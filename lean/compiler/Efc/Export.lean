import Efc.Check
import Efc.Typing
import Efc.Fragment
import Efc.First
import Efc.Encode
import trusted.Program.Compiler.Signature

/-! # The compiler for policies: from the formula to the bytes of the program (`Core.Compiled`,
`trusted/Ef/Program.lean`)

What enfflash calls is in `trusted/Program/Compiler` (`Export.lean`, `FFI.lean`). -/

namespace Efc

/-- The verified mode's front: the formula `f` given (parsed, `Formula.init`), simplified
    (`simpFirst`) and typed into `f0` (`typedCopy`), and its enforcement, for
    `Enf.extract`. The front end's checks (`lformulaChecked`) come first, as the extraction needs what they say of the
    lets (`NoCircle`). If `f` cannot be enforced, its merged form is tried (`mergeImps`). -/
def verifiedFront (fs : Bool) (sg : Sig) (f : Formula) : Except String (TyFormula × Enf.NFormula) :=
  let go (merge : Bool) := do
    let f0 ← typedCopy sg (firstPass merge f)
    let nf ← Enf.enforce sg Span.zero true (← lformulaChecked fs false f0 (sg.usedNames f0))
    pure (f0, nf)
  match go false with
  | .ok r => .ok r
  | .error e => match go true with
    | .ok r => .ok r
    | .error _ => .error e

/-- **The program the verified mode runs**, given the extraction's result `t`: the checks of the
    end theorem (`../proofs/Proof/Glue.lean`) on `f` and `f0`, then `Fragment.build`. -/
def verifiedBuild (fs : Bool) (sg : Sig) (f : Formula) (f0 : TyFormula) (py : Option String)
    (t : Enf.TNFormula) : Except String Fragment.Out := do
  if !(frontOk (firstPass false f) f0 || frontOk (firstPass true f) f0) then throw "convertVars and typeFormula are not an α-renaming"
  if !((fv f).isEmpty && F.secsOk f) then throw "the formula is not closed or has an interval not in seconds"
  if !(decide ((F.allVars f).length + (F.allVars f0).length < 4294967296)) then throw "too many variables"
  if !((fNames f).all (· ∈ fNames f0) && (fNames f0).all (· ∈ fNames f)) then
    throw "convertVars and typeFormula change the formula's names"
  if let some e := Fragment.why fs sg f0 py t then throw e
  let o ← Fragment.build fs sg f0 py t
  Check.run o.l (Check.stableOf sg o.l)
  pure o

/-- **What the verified mode runs**, with `extract` for the extraction (which is in `IO`): the program and its
    bytes. `compileExportWith` calls this function, and `Compiles` is about this function. -/
def compileWith {m : Type → Type} [Monad m] (extract : Enf.NFormula → m (Except String Enf.TNFormula))
    (py : Option String) (fs : Bool) (sg : Sig) (f : Formula) : m (Except String (Fragment.Out × Core.Compiled)) :=
  match verifiedFront fs sg f with
  | .error e => pure (.error e)
  | .ok (f0, nf) => do
    match ← extract nf with
    | .error e => pure (.error e)
    | .ok t => pure (do
        let o ← verifiedBuild fs sg f f0 py t
        let c ← Encode.checked sg o.l
        pure (o, c))

/-- The program for one solution of the extraction, if it passes all checks. -/
def stages (py : Option String) (fs : Bool) (sg : Sig) (f : Formula) (f0 : TyFormula) (t : Enf.TNFormula) :
    Except String (Fragment.Out × Core.Compiled) :=
  match verifiedBuild fs sg f f0 py t with
  | .error e => .error e
  | .ok o => match Encode.checked sg o.l with
    | .error e => .error e
    | .ok c => if c.names.contains "~tp" then .error "the program has a relation named ~tp" else .ok (o, c)

/-- The enforcement once more, now with the tables of temporal LETs and aggregations as guards (`allowTable`): `Enf.enforce`
    allows them only if it finds no solution without them. Nothing if `nf` is of such a run already. -/
def secondRun (fs : Bool) (sg : Sig) (f0 : TyFormula) (nf : Enf.NFormula) : Option Enf.NFormula :=
  if nf.mainReplay.any (·.1.2.1) then none else
  match lformulaChecked fs false f0 (sg.usedNames f0) >>= Enf.types { sg, b := Span.zero, allowTable := true } with
  | .ok (.possible [nf']) => some nf'
  | _ => none

/-- The first solution that passes `stages`: of `nf`, then of `secondRun`. -/
def firstStage (py : Option String) (fs : Bool) (sg : Sig) (f : Formula) (f0 : TyFormula) (nf : Enf.NFormula) :
    Option (Fragment.Out × Core.Compiled) :=
  (Enf.firstGood (stages py fs sg f f0) sg nf).or
    ((secondRun fs sg f0 nf).bind (Enf.firstGood (stages py fs sg f f0) sg))

/-- `compileWith`, and if the extraction's result is refused, the first solution that is not (`firstStage`). So
    whether the policy is accepted does not depend on z3's answers. -/
def compileAny {m : Type → Type} [Monad m] (extract : Enf.NFormula → m (Except String Enf.TNFormula))
    (py : Option String) (fs : Bool) (sg : Sig) (f : Formula) : m (Except String (Fragment.Out × Core.Compiled)) :=
  match verifiedFront fs sg f with
  | .error e => pure (.error e)
  | .ok (f0, nf) => do
    match (← extract nf) >>= stages py fs sg f f0 with
    | .ok r => pure (.ok r)
    | .error e => pure (match firstStage py fs sg f f0 nf with
      | some r => .ok r
      | none => .error e)

/-- **The compiler can give `c` for the policy `f`**: with some result `t` of the extraction,
    which is not verified (`verifiedBuild` checks `t`). The tool runs `compileExportWith`
    (`trusted/Program/Compiler/Export.lean`). -/
def Compiles (py : Option String) (fs : Bool) (sg : Sig) (f : Formula) (c : Core.Compiled) : Prop :=
  ∃ (t : Except String Enf.TNFormula) (o : Fragment.Out),
    compileWith (m := Id) (fun _ => t) py fs sg f = .ok (o, c)

/-- A solution that passes `stages` is a result of `compileWith`. -/
theorem compileWith_of {t : Enf.TNFormula} {py : Option String} {fs : Bool} {sg : Sig} {f : Formula} {f0 nf}
    {r : Fragment.Out × Core.Compiled} (hv : verifiedFront fs sg f = .ok (f0, nf)) (h : stages py fs sg f f0 t = .ok r) :
    compileWith (m := Id) (fun _ => .ok t) py fs sg f = .ok r := by
  unfold stages at h
  unfold compileWith
  rw [hv]
  dsimp only [bind, pure]
  split at h
  · cases h
  rename_i o ho
  split at h
  · cases h
  rename_i c hc
  split at h
  · cases h
  cases h
  rw [ho]
  dsimp only [Except.bind]
  rw [hc]
  rfl

theorem firstGood_ok {α} {build : Enf.TNFormula → Except String α} {sg nf r} (h : Enf.firstGood build sg nf = some r) :
    ∃ t, build t = .ok r := by
  unfold Enf.firstGood at h
  split at h
  · cases h
  obtain ⟨⟨cs, c, d⟩, -, h⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at h
  split at h
  · rename_i t _ _
    refine ⟨t, ?_⟩
    cases hb : build t with
    | error e => rw [hb] at h; cases h
    | ok b => rw [hb] at h; cases h; rfl
  · cases h

/-- What `compileAny` gives, `compileWith` gives for some result of the extraction. -/
theorem compileAny_ok {t : Except String Enf.TNFormula} {py : Option String} {fs : Bool} {sg : Sig} {f : Formula}
    {r : Fragment.Out × Core.Compiled} (h : compileAny (m := Id) (fun _ => t) py fs sg f = .ok r) :
    ∃ t', compileWith (m := Id) (fun _ => t') py fs sg f = .ok r := by
  unfold compileAny at h
  split at h
  · cases h
  rename_i f0 nf hv
  dsimp only [bind, pure] at h
  split at h
  · rename_i r' hr
    cases h
    cases t with
    | error e => cases hr
    | ok t => exact ⟨.ok t, compileWith_of hv hr⟩
  · split at h
    · rename_i r' hg
      cases h
      obtain ⟨t', ht'⟩ : ∃ t, stages py fs sg f f0 t = .ok r := by
        rcases Option.or_eq_some_iff.1 hg with hg | ⟨-, hg⟩
        · exact firstGood_ok hg
        · obtain ⟨nf', -, hg⟩ := Option.bind_eq_some_iff.1 hg
          exact firstGood_ok hg
      exact ⟨.ok t', compileWith_of hv ht'⟩
    · cases h

/-- **If some solution passes all checks, `compileAny` gives a program**, whatever the extraction (and z3) says. -/
theorem compileAny_of {ex : Enf.NFormula → Except String Enf.TNFormula} {py : Option String} {fs : Bool} {sg : Sig} {f : Formula}
    {f0 nf sols cs c d t q r} (hv : verifiedFront fs sg f = .ok (f0, nf)) (hs : nf.sols = .possible sols) (hm : (cs, c, d) ∈ sols)
    (ht : Enf.solution sg nf cs c d = .ok (some (t, q))) (hr : stages py fs sg f f0 t = .ok r) :
    ∃ r', compileAny (m := Id) ex py fs sg f = .ok r' := by
  unfold compileAny
  rw [hv]
  dsimp only [bind, pure]
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · rename_i hn
      have hn := (Option.or_eq_none_iff.1 hn).1
      unfold Enf.firstGood at hn
      rw [hs] at hn
      have := List.findSome?_eq_none_iff.1 hn _ hm
      dsimp only at this
      rw [ht] at this
      dsimp only at this
      rw [hr] at this
      cases this

end Efc
