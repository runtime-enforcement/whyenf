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
    (`simpFirst`) and typed into `f0` (`convertVars`, `typeFormula`), and its enforcement, for
    `Enf.extract`. The front end's checks (`lformulaChecked`) come first, as the extraction needs what they say of the
    lets (`NoCircle`). If `f` cannot be enforced, its merged form is tried (`mergeImps`). -/
def verifiedFront (fs : Bool) (sg : Sig) (f : Formula) : Except String (TyFormula × Enf.NFormula) :=
  let go (merge : Bool) := do
    let f0 ← typeFormula sg (← convertVars (firstPass merge f))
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

/-- `compileWith`, and if the extraction's result is refused, the first solution that is not (`Enf.firstGood`). So
    whether the policy is accepted does not depend on z3's answers. -/
def compileAny {m : Type → Type} [Monad m] (extract : Enf.NFormula → m (Except String Enf.TNFormula))
    (py : Option String) (fs : Bool) (sg : Sig) (f : Formula) : m (Except String (Fragment.Out × Core.Compiled)) :=
  match verifiedFront fs sg f with
  | .error e => pure (.error e)
  | .ok (f0, nf) => do
    match (← extract nf) >>= stages py fs sg f f0 with
    | .ok r => pure (.ok r)
    | .error e => pure (match Enf.firstGood (stages py fs sg f f0) sg nf with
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
      unfold Enf.firstGood at hg
      split at hg
      · cases hg
      obtain ⟨⟨cs, c, d⟩, -, hg⟩ := List.exists_of_findSome?_eq_some hg
      dsimp only at hg
      split at hg
      · rename_i t' _ _
        refine ⟨.ok t', compileWith_of hv ?_⟩
        cases hb : stages py fs sg f f0 t' with
        | error e => rw [hb] at hg; cases hg
        | ok b => rw [hb] at hg; cases hg; rfl
      · cases hg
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
      unfold Enf.firstGood at hn
      rw [hs] at hn
      have := List.findSome?_eq_none_iff.1 hn _ hm
      dsimp only at this
      rw [ht] at this
      dsimp only at this
      rw [hr] at this
      cases this

end Efc
