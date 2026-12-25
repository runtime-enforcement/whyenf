import Efc.Check
import Efc.Parser
import Efc.Typing
import Efc.Fragment

/-! # The compiler as a library for the engine

`efc_compile` compiles a formula and gives the engine its program as Lean objects
(`Core.Loaded`), with the Python functions it calls; `enfflash --core --formula …`
links this library and copies them into its own types (`enfflash/src/lean_ffi.rs`). -/

namespace Efc

structure Export where
  loaded : Core.Loaded
  pyPreamble : String
  funs : List EF.FunDecl
  tfuns : List EF.TFunDecl
  events : List EF.EventDecl

/-- The verified mode's front: the formula `f` given (parsed, `Formula.init`), typed into `f0`
    (`convertVars`, `typeFormula`), and its enforcement, for `Enf.extract`. -/
def verifiedFront (fs : Bool) (sg : Sig) (f : Formula) : Except String (TyFormula × Enf.NFormula) := do
  let f0 ← typeFormula sg (← convertVars f)
  let nf ← Enf.enforce sg Span.zero true (← lformula fs false f0)
  pure (f0, nf)

/-- **The program the verified mode runs**, given the extraction's result `t`: the checks of the
    end theorem (`../lean-verified/Spec/Verified.lean`) on `f` and `f0`, then `Fragment.build`. -/
def verifiedBuild (fs : Bool) (sg : Sig) (f : Formula) (f0 : TyFormula) (py : Option String)
    (t : Enf.TNFormula) : Except String Fragment.Out := do
  if !frontOk f f0 then throw "convertVars and typeFormula are not an α-renaming"
  if !((fv f).isEmpty && F.secsOk f) then throw "the formula is not closed or has an interval not in seconds"
  if !(decide ((F.allVars f).length + (F.allVars f0).length < 4294967296)) then throw "too many variables"
  if !((fNames f).all (· ∈ fNames f0) && (fNames f0).all (· ∈ fNames f)) then
    throw "convertVars and typeFormula change the formula's names"
  if let some e := Fragment.why fs sg f0 py t then throw e
  let o ← Fragment.build fs sg f0 py t
  Check.run o.l (Check.stableOf sg o.l)
  pure o

/-- Compile `formula` with the signature `sig` and the Python file `py` (if `hasPy`). In the
    verified fragment, the program is `verifiedBuild`'s, the one the end theorem covers (set
    `EFC_NO_STRICT` for the OCaml-mode program instead); otherwise the OCaml mode's, and the
    reason is printed on stderr. -/
@[export efc_compile]
def compileExport (formula sig py : String) (hasPy fixSince : UInt8) : IO (Except String Export) := do
  let pyo := if hasPy != 0 then some py else none
  let fs := fixSince != 0
  let verified ← (do
    let pre := (do
      let sg ← parseSig sig
      let f ← parseFormula formula >>= Formula.init
      let (f0, nf) ← verifiedFront fs sg f
      pure (sg, f, f0, nf))
    match pre with
    | .error e => pure (.error e)
    | .ok (sg, f, f0, nf) =>
      match ← (Enf.extract sg nf).run with
      | .error e => pure (.error e)
      | .ok t => pure (verifiedBuild fs sg f f0 pyo t) : IO (Except String Fragment.Out))
  match verified with
  | .ok _ => if (← IO.getEnv "EFC_REPORT").isSome then IO.eprintln "in the verified fragment: yes"
  | .error e => IO.eprintln s!"warning: not in the verified fragment ({e}); running the unverified program"
  if let .ok o := verified then
    if (← IO.getEnv "EFC_NO_STRICT").isNone then
      return .ok { loaded := o.l, pyPreamble := o.pg.pyPreamble, funs := o.pg.funDecls,
                   tfuns := o.pg.tfunDecls, events := o.pg.eventDecls }
  -- otherwise the OCaml mode's program
  let nf := (do
    let sg ← parseSig sig
    let lf ← lformula fs true
      (← typeFormula sg (← parseFormula formula >>= Formula.init >>= convertVars))
    let nf ← Enf.enforce sg Span.zero true lf
    pure (sg, nf))
  match nf with
  | .error e => return .error e
  | .ok (sg, nf) =>
    match ← (Enf.extract sg nf).run with
    | .error e => return .error e
    | .ok t =>
      return (do
        let pg ← EF.compileChecked sg pyo t
        let l ← Load.load pg
        -- what the proof of the engine assumes (lean-verified/Proof)
        Check.run l (Check.stableOf sg l)
        pure { loaded := l, pyPreamble := pg.pyPreamble, funs := pg.funDecls, tfuns := pg.tfunDecls,
               events := pg.eventDecls })

end Efc
