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

/-- **The compiler can give `c` for the policy `f`**: with some result `t` of the extraction,
    which is not verified (`verifiedBuild` checks `t`). The tool runs `compileExportWith`
    (`trusted/Program/Compiler/Export.lean`). -/
def Compiles (py : Option String) (fs : Bool) (sg : Sig) (f : Formula) (c : Core.Compiled) : Prop :=
  ∃ (t : Except String Enf.TNFormula) (o : Fragment.Out),
    compileWith (m := Id) (fun _ => t) py fs sg f = .ok (o, c)

end Efc
