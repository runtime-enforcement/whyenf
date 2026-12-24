import Efc
import Efc.Extra
import Efc.StaticCheck
import Efc.Never
import Efc.RunCheck
import Efc.NameCheck
import Efc.Fragment

open Efc

/-- The result of extraction, or the error. -/
def extracted (fixSince : Bool) (sg : Except String Sig) (sφ : Except String SFormula) (drop := true) :
    IO (Except String (Sig × Enf.TNFormula)) := do
  let nf := (do
    let sg ← sg
    let lf ← lformula fixSince drop (← typeFormula sg (← sφ >>= Formula.init >>= convertVars))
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
    | "dump-formula" => emit (sφ >>= Formula.init)
    | "dump-convert" => emit (sφ >>= Formula.init >>= convertVars)
    | "dump-typed" => emit (do typeFormula (← sg) (← sφ >>= Formula.init >>= convertVars))
    | "front-stages" =>
      -- which passes of `lformula` change the formula (up to α, without types)?
      let r := (do
        let sg ← sg
        let g ← typeFormula sg (← sφ >>= Formula.init >>= convertVars)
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
      match (do prepull true (n := 8) (← typeFormula (← sg) (← sφ >>= Formula.init >>= convertVars))) with
      | .ok f =>
        let fs := pullFeatures f
        let ks := fs.eraseDups
        let pulled := match (pullLets false [] f).run' 0 with
          | .ok (lets, _) => s!"userlets:{(lets.filter (·.enftype.isSome)).length} lets:{lets.length}"
          | .error e => s!"pullerror:{e}"
        IO.println (" ".intercalate (ks.map fun k => s!"{k}:{(fs.filter (· == k)).length}") ++ " " ++ pulled); return 0
      | .error e => IO.println s!"error {e}"; return 0
    | "dump-prepull" =>
      let n := ((← IO.getEnv "PREPULL_N").bind String.toNat?).getD 8
      emit (do prepull true (n := n) (← typeFormula (← sg) (← sφ >>= Formula.init >>= convertVars)))
    | "dump-ef" =>
      let fixSince := (← IO.getEnv "EFC_FIX_SINCE").isSome
      let py ← match rest with
        | _ :: pf :: _ => some <$> IO.FS.readFile pf
        | _ => pure none
      -- EFC_STRICT: the program of the verified fragment (`Fragment.build`)
      let strict := (← IO.getEnv "EFC_STRICT").isSome
      let nf := (do
        let sg ← sg
        let lf ← lformula fixSince (!strict) (← typeFormula sg (← sφ >>= Formula.init >>= convertVars))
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
    | "complexity" | "edg-dot" | "edg-dir" | "in-fragment" =>
      let fixSince := (← IO.getEnv "EFC_FIX_SINCE").isSome
      let dropMonotone := (← IO.getEnv "EFC_DROP_MONOTONE").isSome
      -- the verified fragment keeps the lets' parameters (`lformula … (drop := false)`)
      match ← extracted fixSince sg sφ (drop := stage != "in-fragment") with
      | .error e => IO.eprintln e; return 1
      | .ok (sg, t) =>
        let py ← match stage, rest with
          | "edg-dot", _ => pure none
          | "edg-dir", _ :: _ :: pf :: _ => some <$> IO.FS.readFile pf
          | "complexity", _ :: pf :: _ | "in-fragment", _ :: pf :: _ => some <$> IO.FS.readFile pf
          | _, _ => pure none
        let edg := EF.EdgG.build (Enf.predMap t.letMap) t.clauses
        match stage, rest with
        | "edg-dot", _ :: out :: _ =>
          IO.eprint edg.summary
          IO.FS.writeFile out edg.toDot
          IO.eprintln s!"[enfflash] EDG written to {out}"
          return 0
        | "in-fragment", _ =>
          -- is the program in the fragment the proof covers (`compileChecked (strict := true)`)?
          -- and is the typed formula α-equivalent to the input (`frontOk`)?
          let conv := (do
            let f ← sφ >>= Formula.init
            let g ← typeFormula sg (← convertVars f)
            pure (frontOk f g))
          if !(match conv with | .ok true => true | _ => false) then
            IO.println "verified fragment: no (convertVars and typeFormula are not an α-renaming)"; return 0
          -- and does `lformula` pass its checks (`lformulaChecked`)?
          let lc := (do
            let f0 ← typeFormula sg (← sφ >>= Formula.init >>= convertVars)
            pure (f0, ← lformulaChecked fixSince false f0))
          match lc with
          | .error e => IO.println s!"verified fragment: no ({e})"; return (0 : UInt32)
          | .ok (f0, lf) =>
          match EF.compileFront sg py lf t with
          | .ok pg =>
            if !EF.evsApart f0 t then
              IO.println "verified fragment: no (a name of the formula is that of an obligation)"; return 0
            match EF.revalidate sg t true, (Load.loadGo pg).run {} with
            | .ok t', .ok (l, sf) =>
              if !EF.extraOk lf t' then
                IO.println "verified fragment: no (a raised let has a type or a free variable)"; return 0
              if !StaticCheck.staticOk sf l pg sg t' lf f0 fixSince then
                let parts := [("orders", StaticCheck.ordersOk sf), ("calls", StaticCheck.callsOk sf),
                  ("tp", StaticCheck.tpOk sf), ("events", StaticCheck.eventsOk sf lf f0 fixSince),
                  ("windows", StaticCheck.windowsOk l), ("stages", StaticCheck.stagesOk sf sg t' pg f0),
                  ("vars", StaticCheck.varsOk sf sg t' lf f0)]
                IO.println s!"verified fragment: no (a static check of the loaded program fails: {(parts.filter (!·.2)).map (·.1)})"; return 0
              if !Never.neverOk sf l sg t' then
                IO.println "verified fragment: no (an obligation never raised has a rule or a number in use)"; return 0
              if !RunCheck.namesOk l then
                IO.println "verified fragment: no (a relation has no name)"; return 0
              if !NameCheck.nameOk sf l sg pg lf f0 t t' (frontNames true f0) fixSince then
                IO.println "verified fragment: no (a name of the formula is not numbered apart or not plain)"; return 0
              if !RunCheck.tpArOk l then
                IO.println "verified fragment: no (_tp is not unary)"; return 0
              if !RunCheck.checksOk l then
                IO.println "verified fragment: no (a check has no test)"; return 0
              if !RunCheck.cmpsOk sf l then
                IO.println "verified fragment: no (a comparison has no relation)"; return 0
              if !RunCheck.tpOk sf l t' then
                IO.println "verified fragment: no (_tp is not the engine's)"; return 0
            | _, _ => IO.println "verified fragment: no (revalidate or load fails)"; return 0
            if let some e := Fragment.why fixSince sg f0 py t then
              IO.println s!"verified fragment: no ({e})"; return 0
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
          match EF.compileChecked sg py t >>= fun pg => (EF.Program.toString pg).map (pg, ·) with
          | .error e => IO.eprintln e; return 1
          | .ok (pg, text) =>
            IO.FS.createDirAll dir
            IO.FS.writeFile s!"{dir}/policy.ef" text
            let haveDot := (← IO.Process.output { cmd := "sh", args := #["-c", "command -v dot >/dev/null 2>&1"] }).exitCode == 0
            emitGraph dir "edg.dot" edg.toDot haveDot
            emitGraph dir "focus.dot" edg.focusedDot haveDot
            for s in edg.cyclic do emitGraph dir s!"scc_{s}.dot" (edg.sccDot s) haveDot
            for (name, content) in EF.rdgExport dropMonotone pg do emitGraph dir name content haveDot
            IO.eprint edg.summary
            IO.eprintln s!"[enfflash] EDG graphs + policy.ef written to {dir}/ ({if haveDot then "DOT + rendered SVG" else "DOT only — install graphviz for SVG"})"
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
        let lf ← lformula fixSince true (← typeFormula sg (← sφ >>= Formula.init >>= convertVars))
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
        let lf ← lformula fixSince true (← typeFormula sg (← sφ >>= Formula.init >>= convertVars))
        Enf.enforce sg Span.zero true lf)
    | "dump-lformula" =>
      let fixSince := (← IO.getEnv "EFC_FIX_SINCE").isSome
      let strict := (← IO.getEnv "EFC_STRICT").isSome
      emit (do lformula fixSince (!strict) (← typeFormula (← sg) (← sφ >>= Formula.init >>= convertVars)))
    | _ => IO.eprintln s!"unknown stage {stage}"; return 2
  | _ =>
    IO.eprintln "usage: efc dump-STAGE FORMULA [SIG]\n       efc complexity FORMULA SIG [PY]\n       efc edg-dot FORMULA SIG OUT.dot\n       efc edg-dir FORMULA SIG DIR [PY]   (EFC_DROP_MONOTONE=1 for -drop-monotone-deps)"
    return 2
