import Efc
import Efc.Extra
import Efc.StaticCheck
import Efc.Never
import Efc.RunCheck
import Efc.NameCheck
import Efc.Fragment
import Efc.First

open Efc

/-- The result of extraction, or the error. -/
def extracted (fixSince : Bool) (sg : Except String Sig) (sφ : Except String SFormula) (drop := true) :
    IO (Except String (Sig × Enf.TNFormula)) := do
  let nf := (do
    let sg ← sg
    let lf ← lformula fixSince drop (← typeFormula sg (← sφ >>= Formula.init >>= convertVars ∘ simpFirst))
    let nf ← Enf.enforce sg Span.zero true lf
    pure (sg, nf))
  match nf with
  | .error e => return .error e
  | .ok (sg, nf) => return (← (Enf.extract sg nf).run).map (sg, ·)

/-- Write `content` to `dir/name`, and draw it with Graphviz if it is small, as `edg_dir` does. -/
def emitGraph (dir name content : String) (haveDot : Bool) : IO Unit := do
  let path := s!"{dir}/{name}"
  IO.FS.writeFile path content
  let lines := content.splitOn "\n"
  let nodes := (lines.filter fun l => (l.splitOn "[label=").length > 1 && (l.splitOn "->").length == 1).length
  let svg := String.ofList (path.toList.take (path.length - 4)) ++ ".svg"
  if haveDot then
    if nodes ≤ 260 then
      discard <| IO.Process.output { cmd := "timeout", args := #["90", "dot", "-Tsvg", path, "-o", svg] }
    else if (name.splitOn "focus").length > 1 then
      discard <| IO.Process.output { cmd := "sfdp", args := #["-Tsvg", "-Goverlap=prism", path, "-o", svg] }

/-- Print a stage of the compiler, or the error. -/
def emit {α} [ToSexp α] : Except String α → IO UInt32
  | .ok x => do IO.println (toSexp x).render; return 0
  | .error e => do IO.eprintln e; return 1

/-- The constructors of a filter (with their polarity) that `filterOf` does not translate
    exactly: `+` where it gives something weaker (sound for a trigger), `!` where not. -/
partial def inexact (pos : Bool := true) (f : Enf.TF) : List String :=
  let bad (k : String) (ok : Bool) := [if ok then s!"+{k}" else s!"!{k}"]
  match f.form with
  | .TT | .FF | .eqConst .. | .pred .. | .pred' .. => []
  | .neg g => inexact (!pos) g
  | .label _ g => inexact pos g
  | .and _ gs | .or _ gs => gs.flatMap (inexact pos)
  | .imp _ g h => inexact (!pos) g ++ inexact pos h
  | .exists _ g => bad "exists" false ++ inexact pos g
  | .forall _ g => bad "forall" false ++ inexact pos g
  | .eventually i g => bad "eventually" (!pos || !i.hasZero && false) ++ inexact pos g
  | .next .. => bad "next" (!pos)
  | .flet .. | .flet' .. => []
  | _ => bad "temporal" pos

/-- The constructs of the formula before `pullLets` that `pullLets` treats specially. -/
partial def pullFeatures (f : TyFormula) : List String :=
  let sub := match f.form with
    | .TT | .FF | .eqConst .. | .pred .. => []
    | .pred' _ _ g => pullFeatures g
    | .flet' _ _ _ g h => pullFeatures g ++ pullFeatures h
    | .flet _ _ _ g h => pullFeatures g ++ pullFeatures h
    | .neg g | .exists _ g | .forall _ g | .prev _ g | .next _ g | .once _ g | .eventually _ g
    | .historically _ g | .always _ g | .type g _ | .label _ g | .agg _ _ _ _ g | .top _ _ _ _ g => pullFeatures g
    | .imp _ g h | .since _ _ g h | .until _ _ g h => pullFeatures g ++ pullFeatures h
    | .and _ gs | .or _ gs => gs.flatMap pullFeatures
  let here := match f.form with
    | .pred' .. => ["pred'"]
    | .flet' .. => ["flet'"]
    | .flet _ ty _ g _ =>
      if Enftype.isSuppressable ty || Enftype.isCausable ty || height g > 1 then ["flet-pulled"] else ["flet-inline"]
    | .exists x g => if (fv g).contains x then ["exists"] else ["exists-void"]
    | .forall x g => if (fv g).contains x then ["forall"] else ["forall-void"]
    | .prev .. => ["prev"] | .once .. => ["once"] | .historically .. => ["historically"]
    | .agg .. => ["agg"] | .top .. => ["top"] | .since .. => ["since"] | .until .. => ["until"]
    | .next .. => ["next"] | .eventually .. => ["eventually"] | .always .. => ["always"]
    | .type .. => ["type"] | .label .. => ["label"]
    | _ => []
  here ++ sub

def main (args : List String) : IO UInt32 := do
  match args with
  | stage :: f :: rest =>
    let src ← IO.FS.readFile f
    let sg ← match rest with
      | sf :: _ => pure (parseSig (← IO.FS.readFile sf))
      | [] => pure (.ok Sig.initial)
    let sφ := parseFormula src
    match stage with
    | "dump-sformula" => emit sφ
    | "dump-formula" => emit (simpFirst <$> (sφ >>= Formula.init))
    | "dump-convert" => emit (sφ >>= Formula.init >>= convertVars ∘ simpFirst)
    | "dump-typed" => emit (do typeFormula (← sg) (← sφ >>= Formula.init >>= convertVars ∘ simpFirst))
    | "front-stages" =>
      -- which passes of `lformula` change the formula (up to α, without types)?
      let r := (do
        let sg ← sg
        let g ← typeFormula sg (← sφ >>= Formula.init >>= convertVars ∘ simpFirst)
        let mut prev := g
        let mut out : List String := []
        for n in [1, 2, 3, 4, 5, 6, 7, 8] do
          let cur ← prepull true (n := n) g
          out := out ++ [if F.alpha [] (erase prev) (erase cur) then "=" else s!"{n}"]
          prev := cur
        pure out)
      match r with
      | .ok out => IO.println (" ".intercalate out); return 0
      | .error e => IO.println s!"error {e}"; return 0
    | "pull-stats" =>
      match (do prepull true (n := 8) (← typeFormula (← sg) (← sφ >>= Formula.init >>= convertVars ∘ simpFirst))) with
      | .ok f =>
        let fs := pullFeatures f
        let ks := fs.eraseDups
        let pulled := match (pullLets false [] f).run' 0 with
          | .ok (lets, _) => s!"userlets:{(lets.filter (·.enftype.isSome)).length} lets:{lets.length}"
          | .error e => s!"pullerror:{e}"
        IO.println (" ".intercalate (ks.map fun k => s!"{k}:{(fs.filter (· == k)).length}") ++ " " ++ pulled); return 0
      | .error e => IO.println s!"error {e}"; return 0
    | "debug-prime" =>
      let fs := (← IO.getEnv "EFC_FIX_SINCE") == some "1"
      match (do
        let g ← typeFormula (← sg) (← sφ >>= Formula.init >>= convertVars ∘ simpFirst)
        let f2 ← convertVars (pushNegs true g)
        let f4 := vsimp false (dropDead false ((convertLets [] f2).run' []))
        let f5 ← unrollLet true [] f4 false
        pure (fixIf fs (pushQ false f5))) with
      | .ok f8 => IO.println (repr (F.primeWhy [] f8)); return 0
      | .error e => IO.println s!"error {e}"; return 0
    | "dump-prepull" =>
      let n := ((← IO.getEnv "PREPULL_N").bind String.toNat?).getD 8
      let drop := (← IO.getEnv "PREPULL_DROP") != some "0"
      emit (do prepull true (n := n) (drop := drop) (← typeFormula (← sg) (← sφ >>= Formula.init >>= convertVars ∘ simpFirst)))
    | "dump-ef" =>
      let fixSince := (← IO.getEnv "EFC_FIX_SINCE").isSome
      let py ← match rest with
        | _ :: pf :: _ => some <$> IO.FS.readFile pf
        | _ => pure none
      -- EFC_STRICT: the program of the verified fragment (`Fragment.build`)
      let strict := (← IO.getEnv "EFC_STRICT").isSome
      let nf := (do
        let sg ← sg
        let lf ← lformula fixSince (!strict) (← typeFormula sg (← sφ >>= Formula.init >>= convertVars ∘ simpFirst))
        let nf ← Enf.enforce sg Span.zero true lf
        pure (sg, nf))
      match nf with
      | .error e => IO.eprintln e; return 1
      | .ok (sg, nf) =>
        match ← (Enf.extract sg nf).run with
        | .error e => IO.eprintln e; return 1
        | .ok t =>
          match EF.compileChecked sg py t strict >>= EF.Program.toString with
          | .ok s => IO.print s; return 0
          | .error e => IO.eprintln e; return 1
    | "dump-filterstats" =>
      -- the constructors of trigger filters that `filterOf` does not translate exactly
      match ← extracted false sg sφ with
      | .error e => IO.eprintln e; return 1
      | .ok (_, t) =>
        let trigs : List Enf.Trigger := t.clauses.map (·.trigger) ++ t.letMap.flatMap fun (_, d) =>
          let sw : Option Enf.Switch → List Enf.Trigger
            | some (.once _ x) | some (.prev _ x) | some (.now x) | some (.agg _ x) | some (.top _ x) => [x]
            | some (.since _ x y) => [x, y]
            | none => []
          sw d.switchPos ++ sw d.switchNeg ++ d.filterTrigger.toList ++ d.clauses.map (·.trigger)
        let cl := t.clauses.flatMap fun c => inexact true c.trigger.filter
        let defs := (trigs.drop t.clauses.length).flatMap fun tr => inexact true tr.filter
        -- since tables: is the remove clause (guards of the left trigger, its filter negated)
        -- exact? Its guards must have only variables and constants as arguments, and its
        -- filter must be stronger than the negated formula (`filterWeaker false`).
        let sinces := t.letMap.flatMap fun (n, d) =>
          let sw : Option Enf.Switch → List (String × Enf.Trigger)
            | some (.since _ l _) => [(n, l)]
            | _ => []
          sw d.switchPos ++ sw d.switchNeg
        let rm := sinces.filterMap fun (n, l) =>
          let fOk := EF.filterWeaker false (EF.simplifyNeg l.filter)
          let gOk := l.guards.all (·.all EF.exactGuard)
          if fOk && gOk then none else some s!"{n}(filter {fOk}, guards {gOk})"
        IO.println s!"{trigs.length} rules {cl} defs {defs} since {sinces.length} inexact-remove {rm}"
        return 0
    | "complexity" | "edg-dot" | "edg-dir" | "in-fragment" | "time-fragment" | "debug-arity" =>
      let timing := (← IO.getEnv "EFC_TIME").isSome
      let t0 ← IO.monoMsNow
      let tick (l : String) : IO Unit := do
        if timing then IO.eprintln s!"[time] {l} {(← IO.monoMsNow) - t0} ms"
      let fixSince := (← IO.getEnv "EFC_FIX_SINCE").isSome
      let dropMonotone := (← IO.getEnv "EFC_DROP_MONOTONE").isSome
      -- the verified fragment keeps the lets' parameters (`lformula … (drop := false)`)
      match ← extracted fixSince sg sφ (drop := stage != "in-fragment" && stage != "time-fragment" && stage != "debug-arity") with
      | .error e => IO.eprintln e; return 1
      | .ok (sg, t) =>
        let py ← match stage, rest with
          | "edg-dot", _ => pure none
          | "edg-dir", _ :: _ :: pf :: _ => some <$> IO.FS.readFile pf
          | "complexity", _ :: pf :: _ | "in-fragment", _ :: pf :: _ | "time-fragment", _ :: pf :: _ | "debug-arity", _ :: pf :: _ =>
            some <$> IO.FS.readFile pf
          | _, _ => pure none
        let edg := EF.EdgG.build (Enf.predMap t.letMap) t.clauses
        match stage, rest with
        | "edg-dot", _ :: out :: _ =>
          IO.eprint edg.summary
          IO.FS.writeFile out edg.toDot
          IO.eprintln s!"[enfflash] EDG written to {out}"
          return 0
        | "debug-arity", _ =>
          -- the arity claims that conflict (`Arity.ok`)
          match typeFormula sg (← IO.ofExcept (sφ >>= Formula.init >>= convertVars ∘ simpFirst)) with
          | .error e => IO.println e; return 1
          | .ok f0 =>
          match Fragment.build fixSince sg f0 py t with
          | .error e => IO.println e; return 1
          | .ok o =>
          let L := Arity.claims sg f0 o.sf o.l o.pg o.tnf' o.lf
          IO.println s!"{L.length} claims"
          for (p, a) in L do
            for (q, b) in L do
              if p == q && a != b then IO.println s!"conflict {p}: {a} vs {b} ({o.sf.names[p]?})"
          for x in o.tnf'.letNames do
            for b in [true, false] do
              let c := Arity.evNum sg f0 o.sf o.pg o.tnf' ((if b then "Cau_" else "Sup_") ++ x)
              let n := Arity.evNum sg f0 o.sf o.pg o.tnf' x
              if L.lookup c != L.lookup n then IO.println s!"obligation {b} {x}: {c} {L.lookup c} vs {n} {L.lookup n}"
          return 0
        | "time-fragment", _ =>
          -- each part of `Fragment.build` and `Fragment.checks`, timed (to find the slow ones)
          let t0 ← IO.monoMsNow
          let tm (l : String) (b : Unit → Bool) : IO Unit := do
            let t1 ← IO.monoMsNow
            let v ← IO.lazyPure b
            IO.eprintln s!"[time] {l}: {v} {(← IO.monoMsNow) - t1} ms (at {t1 - t0})"
          match (do pure (← typeFormula sg (← sφ >>= Formula.init >>= convertVars ∘ simpFirst))) with
          | .error e => IO.println e; return 1
          | .ok f0 =>
          let t1 ← IO.monoMsNow
          match lformulaChecked fixSince false f0 with
          | .error e => IO.println e; return 1
          | .ok lf =>
          IO.eprintln s!"[time] lformulaChecked {(← IO.monoMsNow) - t1} ms"
          let tr ← IO.monoMsNow
          let rv ← IO.lazyPure fun _ => EF.revalidate sg t true
          IO.eprintln s!"[time] revalidate {(← IO.monoMsNow) - tr} ms {match rv with | .ok _ => "ok" | .error _ => "err"}"
          let tr ← IO.monoMsNow
          let lp ← IO.lazyPure fun _ => EF.letPols t
          IO.eprintln s!"[time] letPols {(← IO.monoMsNow) - tr} ms {lp.length}"
          let tr ← IO.monoMsNow
          let rv ← IO.lazyPure fun _ => EF.revalidateClauses sg t
          IO.eprintln s!"[time] revalidateClauses {(← IO.monoMsNow) - tr} ms {match rv with | .ok _ => "ok" | .error _ => "err"}"
          match EF.revalidate sg t true with
          | .error e => IO.println e; return 1
          | .ok tv =>
          tm "heldObl" fun _ => (EF.heldObl tv)
          tm "heldNamesOk" fun _ => (EF.heldNamesOk tv)
          tm "nowRecipesOk" fun _ => (EF.nowRecipesOk tv)
          tm "letsOrdered" fun _ => (EF.letsOrdered tv)
          tm "oblNamesOk" fun _ => (EF.oblNamesOk tv)
          tm "replayBodiesOk" fun _ => (EF.replayBodiesOk tv)
          tm "switchReservedOk" fun _ => (EF.switchReservedOk tv)
          tm "oblRecipesOk" fun _ => (EF.oblRecipesOk tv)
          tm "recipeBodiesOk" fun _ => (EF.recipeBodiesOk tv)
          tm "compile" fun _ => (match EF.compile sg py tv with | .ok _ => true | .error _ => false)
          tm "pfWith" fun _ => (EF.polsFrontOkWith (EF.letPols t) lf)
          tm "pfFast" fun _ => (EF.polsFrontOkFast lf t)
          tm "pf" fun _ => (EF.polsFrontOk lf t)
          tm "nodup" fun _ => (decide (lf.lets.map (·.name)).Nodup)
          IO.eprintln s!"[size] lf.lets {lf.lets.length}"
          tm "occsScoped" fun _ => (EF.occsScoped lf.lets)
          tm "pf.main" fun _ => ((EF.F.occs true lf.formula).all (EF.letPols t).contains)
          tm "pf.lets" fun _ => (let pols := EF.letPols t; lf.lets.all fun d =>
            [true, false].all fun q => !pols.contains (d.name, q) || (EF.F.occs q d.body).all pols.contains)
          tm "rf.obl" fun _ => ((EF.oblPols tv).all (fun xb => (EF.letPols t).contains xb && lf.lets.any (·.name == xb.1)))
          tm "rf.checks" fun _ => (tv.letChecks.all fun (r, _) => r.parts.all fun p => oneTypeEach p.body && lf.lets.any fun d =>
            d.name == r.name && (F.allVars p.body).all fun v => (F.allVars d.body).contains v || d.args.any (·.1 == v))
          tm "linkOk" fun _ => (EF.linkOk lf t)
          tm "polsFrontOk" fun _ => (EF.polsFrontOk lf t)
          tm "letVarsOk" fun _ => (EF.letVarsOk sg lf t)
          tm "aggLetsOk" fun _ => (EF.aggLetsOk sg lf t)
          tm "recipesFrontAll" fun _ => (EF.recipesFrontAll sg lf t)
          tm "futureAll" fun _ => (EF.futureAll sg lf t)
          let t2 ← IO.monoMsNow
          match EF.compileChecked sg py t (strict := true) with
          | .error e => IO.println e; return 1
          | .ok pg =>
          IO.eprintln s!"[time] compileChecked {(← IO.monoMsNow) - t2} ms"
          tm "negAll" fun _ => (EF.negAll sg lf t pg)
          let t3 ← IO.monoMsNow
          match EF.revalidate sg t true, (Load.loadGo pg).run {} with
          | .ok t', .ok (l, sf) =>
            IO.eprintln s!"[time] revalidate+loadGo {(← IO.monoMsNow) - t3} ms"
            tm "load" fun _ => (match Load.load pg with | .ok _ => true | .error _ => false)
            tm "negLets" fun _ => ((EF.negLets t').length > 0)
            tm "posUnread" fun _ => (EF.posUnread t')
            tm "negNamesOk" fun _ => (EF.negNamesOk lf t')
            tm "negOk" fun _ => (EF.negOk lf t' pg)
            tm "letPols" fun _ => ((EF.letPols t).length > 0)
            IO.eprintln s!"[size] letPols {(EF.letPols t).length} dedup {(EF.letPols t).eraseDups.length} letNames {t.letNames.length} clauses {t.clauses.length}"
            tm "recipesFrontOk" fun _ => (EF.recipesFrontOk lf t t')
            tm "evsApart" fun _ => (EF.evsApart f0 t)
            tm "posApart" fun _ => (EF.posApart f0 t')
            tm "extraOk" fun _ => (EF.extraOk lf t')
            tm "ordersOk" fun _ => (StaticCheck.ordersOk sf)
            tm "eventsOk" fun _ => (StaticCheck.eventsOk sf lf f0 fixSince)
            tm "stagesOk" fun _ => (StaticCheck.stagesOk sf sg t' pg f0)
            tm "varsOk" fun _ => (StaticCheck.varsOk sf sg t' lf f0)
            tm "staticOk" fun _ => (StaticCheck.staticOk sf l pg sg t' lf f0 fixSince)
            let fn := frontNames false f0
            tm "frontNames" fun _ => (fn.1.length + fn.2.length > 0)
            tm "sanInj vars" fun _ => (NameCheck.sanInj fn.1)
            tm "sanInj evs" fun _ => (NameCheck.sanInj (fn.2 ++ (EF.letPols t).map (·.1)))
            tm "evsNum" fun _ => (NameCheck.evsNum sf sg t' pg f0 (fn.2 ++ (EF.letPols t).map (·.1)))
            tm "plainOk" fun _ => (NameCheck.plainOk sf l lf f0 fixSince)
            tm "inlPolsOk" fun _ => (NameCheck.inlPolsOk lf t f0)
            tm "neverOk" fun _ => (Never.neverOk sf l sg t')
            tm "namesOk" fun _ => (RunCheck.namesOk l)
            tm "tpArOk" fun _ => (RunCheck.tpArOk l)
            tm "checksOk" fun _ => (RunCheck.checksOk l)
            tm "cmpsOk" fun _ => (RunCheck.cmpsOk sf l)
            tm "tpOk" fun _ => (RunCheck.tpOk sf l t')
            tm "Check.ok" fun _ => (Check.ok l)
            tm "flowOk" fun _ => (Check.flowOk l (Check.stableOf sg l))
            tm "meaningOk" fun _ => (Check.meaningOk l)
            tm "ruleOk" fun _ => (Check.ruleOk l)
            return 0
          | _, _ => IO.println "revalidate or load fails"; return 1
        | "in-fragment", _ =>
          -- is the program in the fragment the proof covers (`compileChecked (strict := true)`)?
          -- and is the typed formula α-equivalent to the input (`frontOk`)?
          let conv := (do
            let f ← sφ >>= Formula.init
            let g ← typeFormula sg (← convertVars (simpFirst f))
            pure (frontOk (simpFirst f) g))
          tick "extracted"
          if !(match conv with | .ok true => true | _ => false) then
            IO.println "verified fragment: no (convertVars and typeFormula are not an α-renaming)"; return 0
          tick "frontOk"
          -- the checks once (`Fragment.why`); the detailed path below only says why not
          if (← IO.getEnv "EFC_LET_STATS").isNone then
            let f ← IO.ofExcept (sφ >>= Formula.init)
            match typeFormula sg (← IO.ofExcept (convertVars (simpFirst f))) with
            | .ok f0 =>
              -- the program the verified mode runs (`verifiedBuild`, as `compileExport`)
              match verifiedBuild fixSince sg f f0 py t with
              | .ok _ =>
                tick "verifiedBuild"
                IO.println "verified fragment: yes"; return 0
              | .error e =>
                if (Fragment.why fixSince sg f0 py t).isNone then
                  IO.println s!"verified fragment: no ({e})"; return 0
            | .error _ => pure ()
          -- and does `lformula` pass its checks (`lformulaChecked`)?
          let lc := (do
            let f0 ← typeFormula sg (← sφ >>= Formula.init >>= convertVars ∘ simpFirst)
            pure (f0, ← lformulaChecked fixSince false f0))
          match lc with
          | .error e => IO.println s!"verified fragment: no ({e})"; return (0 : UInt32)
          | .ok (f0, lf) =>
          tick "lformulaChecked"
          match EF.compileFront sg py lf t with
          | .ok pg =>
            tick "compileFront"
            if !EF.evsApart f0 t then
              IO.println "verified fragment: no (a name of the formula is that of an obligation)"; return 0
            match EF.revalidate sg t true, (Load.loadGo pg).run {} with
            | .ok t', .ok (l, sf) =>
              tick "revalidate+load"
              if !EF.extraOk lf t' then
                IO.println "verified fragment: no (a raised let has a type or a free variable)"; return 0
              tick "extraOk"
              if !StaticCheck.staticOk sf l pg sg t' lf f0 fixSince then
                let parts := [("orders", StaticCheck.ordersOk sf), ("calls", StaticCheck.callsOk sf),
                  ("tp", StaticCheck.tpOk sf), ("events", StaticCheck.eventsOk sf lf f0 fixSince),
                  ("windows", StaticCheck.windowsOk l), ("stages", StaticCheck.stagesOk sf sg t' pg f0),
                  ("vars", StaticCheck.varsOk sf sg t' lf f0)]
                IO.println s!"verified fragment: no (a static check of the loaded program fails: {(parts.filter (!·.2)).map (·.1)})"; return 0
              tick "staticOk"
              if !Never.neverOk sf l sg t' then
                IO.println "verified fragment: no (an obligation never raised has a rule or a number in use)"; return 0
              if !RunCheck.namesOk l then
                IO.println "verified fragment: no (a relation has no name)"; return 0
              tick "never+namesOk"
              if !NameCheck.nameOk sf l sg pg lf f0 t t' (frontNames false f0) fixSince then
                let fn := frontNames false f0
                let parts := [("vars apart", NameCheck.sanInj fn.1),
                  ("events apart", NameCheck.sanInj (fn.2 ++ (EF.letPols t).map (·.1))),
                  ("numbered", NameCheck.evsNum sf sg t' pg f0 (fn.2 ++ (EF.letPols t).map (·.1))),
                  ("plain", NameCheck.plainOk sf l lf f0 fixSince), ("inlined pols", NameCheck.inlPolsOk lf t f0)]
                IO.println s!"verified fragment: no (a name of the formula is not numbered apart or not plain: {(parts.filter (!·.2)).map (·.1)})"; return 0
              tick "nameOk"
              if !RunCheck.tpArOk l then
                IO.println "verified fragment: no (_tp is not unary)"; return 0
              if !RunCheck.checksOk l then
                IO.println "verified fragment: no (a check has no test)"; return 0
              if !RunCheck.cmpsOk sf l then
                IO.println "verified fragment: no (a comparison has no relation)"; return 0
              if !RunCheck.tpOk sf l t' then
                IO.println "verified fragment: no (_tp is not the engine's)"; return 0
            | _, _ => IO.println "verified fragment: no (revalidate or load fails)"; return 0
            tick "runChecks"
            if let some e := Fragment.why fixSince sg f0 py t then
              IO.println s!"verified fragment: no ({e})"; return 0
            tick "Fragment.why"
            IO.println "verified fragment: yes"
            -- with `EFC_LET_STATS`, the lets of the program the proof is about (for the proof's design)
            if (← IO.getEnv "EFC_LET_STATS").isSome then
              match EF.revalidate sg t true with
              | .error _ => pure ()
              | .ok t' =>
                let kind : Option Enf.Switch → String
                  | some (.now _) => "now" | some (.once ..) => "once" | some (.prev ..) => "prev"
                  | some (.since ..) => "since" | some (.agg ..) => "agg" | some (.top ..) => "top"
                  | none => "-"
                let mainM : List String := match t'.mainReplay with
                  | some (_, m, _) => m.map (fun (x : String × Enf.LetD) => x.1) | none => []
                IO.println s!"lets {t'.letNames.length} main-map {mainM.length} checks {t'.letChecks.length}"
                let kept := pg.items.map EF.Item.defName
                let dropped := ((EF.letPols t').map (·.1)).eraseDups.filter fun x => !kept.contains (EF.san x)
                IO.println s!"occurring-dropped {dropped}"
                match EF.compileStages sg t' with
                | .ok (its, _, _) =>
                  let df := its.filterMap fun | .let_ d => (if d.isFilter && !kept.contains d.name then some d.name else none) | _ => none
                  IO.println s!"dropped-filter {df}"
                | .error _ => pure ()
                for (k, d) in t'.letMap do
                  let pols := (EF.letPols t').filter (·.1 == k) |>.map (fun p => if p.2 then "-" else "+")
                  let parts := (t'.letChecks.filter (·.1.name == k)).map fun (r, _) =>
                    s!"{r.parts.length}{if r.extra.isSome then "x" else ""}:{r.parts.map fun (p : Enf.LetPart) => if p.t.isCausable then "C" else "S"}"
                  IO.println s!"  {k}: pos={kind d.switchPos} neg={kind d.switchNeg} pols={pols} inMain={mainM.contains k} recipes={parts}"
            return 0
          | .error e => IO.println s!"verified fragment: no ({e})"; return 0
        | "complexity", _ =>
          match EF.compileChecked sg py t with
          | .ok pg => IO.print (EF.complexityReport pg); return 0
          | .error e => IO.eprintln e; return 1
        | "edg-dir", _ :: dir :: _ =>
          match EF.compileChecked sg py t with
          | .error e => IO.eprintln e; return 1
          | .ok pg =>
            IO.FS.createDirAll dir
            let haveDot := (← IO.Process.output { cmd := "sh", args := #["-c", "command -v dot >/dev/null 2>&1"] }).exitCode == 0
            emitGraph dir "edg.dot" edg.toDot haveDot
            emitGraph dir "focus.dot" edg.focusedDot haveDot
            for s in edg.cyclic do emitGraph dir s!"scc_{s}.dot" (edg.sccDot s) haveDot
            for (name, content) in EF.rdgExport dropMonotone pg do emitGraph dir name content haveDot
            IO.eprint edg.summary
            IO.eprintln s!"[enfflash] EDG graphs written to {dir}/ ({if haveDot then "DOT + rendered SVG" else "DOT only — install graphviz for SVG"})"
            return 0
        | _, _ => IO.eprintln s!"usage: efc {stage} FORMULA SIG ..."; return 2
    | "dump-core" =>
      let fixSince := (← IO.getEnv "EFC_FIX_SINCE").isSome
      let py ← match rest with
        | _ :: pf :: _ => some <$> IO.FS.readFile pf
        | _ => pure none
      match ← extracted fixSince sg sφ with
      | .error e => IO.eprintln e; return 1
      | .ok (sg, t) =>
        match EF.compileChecked sg py t >>= Load.load with
        | .ok l =>
          if let .error e := Check.run l (Check.stableOf sg l) then IO.eprintln s!"check: {e}"; return 1
          IO.print l.dump; return 0
        | .error e => IO.eprintln e; return 1
    | "dump-tnformula" =>
      let fixSince := (← IO.getEnv "EFC_FIX_SINCE").isSome
      let nf := (do
        let sg ← sg
        let lf ← lformula fixSince true (← typeFormula sg (← sφ >>= Formula.init >>= convertVars ∘ simpFirst))
        let nf ← Enf.enforce sg Span.zero true lf
        pure (sg, nf))
      match nf with
      | .error e => IO.eprintln e; return 1
      | .ok (sg, nf) =>
        match ← (Enf.extract sg nf).run with
        | .ok t => IO.println (toSexp t).render; return 0
        | .error e => IO.eprintln e; return 1
    | "dump-nformula" =>
      let fixSince := (← IO.getEnv "EFC_FIX_SINCE").isSome
      emit (do
        let sg ← sg
        let lf ← lformula fixSince true (← typeFormula sg (← sφ >>= Formula.init >>= convertVars ∘ simpFirst))
        Enf.enforce sg Span.zero true lf)
    | "dump-lformula" =>
      let fixSince := (← IO.getEnv "EFC_FIX_SINCE").isSome
      let strict := (← IO.getEnv "EFC_STRICT").isSome
      emit (do lformula fixSince (!strict) (← typeFormula (← sg) (← sφ >>= Formula.init >>= convertVars ∘ simpFirst)))
    | _ => IO.eprintln s!"unknown stage {stage}"; return 2
  | _ =>
    IO.eprintln "usage: efc dump-STAGE FORMULA [SIG]\n       efc complexity FORMULA SIG [PY]\n       efc edg-dot FORMULA SIG OUT.dot\n       efc edg-dir FORMULA SIG DIR [PY]   (EFC_DROP_MONOTONE=1 for -drop-monotone-deps)"
    return 2
