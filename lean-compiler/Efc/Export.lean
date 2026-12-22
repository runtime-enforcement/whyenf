import Efc.Check
import Efc.Parser
import Efc.Typing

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

/-- Compile `formula` with the signature `sig` and the Python file `py` (if `hasPy`). -/
@[export efc_compile]
def compileExport (formula sig py : String) (hasPy fixSince : UInt8) : IO (Except String Export) := do
  let nf := (do
    let sg ← parseSig sig
    let lf ← lformula (fixSince != 0) true
      (← typeFormula sg (← parseFormula formula >>= Formula.init >>= convertVars))
    let nf ← Enf.enforce sg Span.zero true lf
    pure (sg, nf))
  match nf with
  | .error e => return .error e
  | .ok (sg, nf) =>
    match ← (Enf.extract sg nf).run with
    | .error e => return .error e
    | .ok t =>
      let pyo := if hasPy != 0 then some py else none
      return (do
        let pg ← EF.compileChecked sg pyo t
        let l ← Load.load pg
        -- what the proof of the engine assumes (lean-verified/Proof)
        Check.run l (Check.stableOf sg l)
        pure { loaded := l, pyPreamble := pg.pyPreamble, funs := pg.funDecls, tfuns := pg.tfunDecls,
               events := pg.eventDecls })

end Efc
