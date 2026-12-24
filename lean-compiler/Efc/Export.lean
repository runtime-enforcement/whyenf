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

/-- Compile `formula` with the signature `sig` and the Python file `py` (if `hasPy`). In the
    verified fragment, the program is the one the end theorem covers (`Fragment.build`; set
    `EFC_NO_STRICT` for the OCaml-mode program instead, `EFC_REPORT` to print which). -/
@[export efc_compile]
def compileExport (formula sig py : String) (hasPy fixSince : UInt8) : IO (Except String Export) := do
  let pyo := if hasPy != 0 then some py else none
  let fs := fixSince != 0
  -- the program the end theorem covers, if the formula is in the verified fragment: the verified
  -- mode's enforcement (`lformula … (drop := false)`), then `Fragment.build`
  let verified ← (do
    let pre := (do
      let sg ← parseSig sig
      let f ← parseFormula formula >>= Formula.init
      let f0 ← typeFormula sg (← convertVars f)
      if !frontOk f f0 then throw "convertVars and typeFormula are not an α-renaming"
      let nf ← Enf.enforce sg Span.zero true (← lformula fs false f0)
      pure (sg, f0, nf))
    match pre with
    | .error e => pure (.error e)
    | .ok (sg, f0, nf) =>
      match ← (Enf.extract sg nf).run with
      | .error e => pure (.error e)
      | .ok t =>
        pure (do
          if let some e := Fragment.why fs sg f0 pyo t then throw e
          let o ← Fragment.build fs sg f0 pyo t
          Check.run o.l (Check.stableOf sg o.l)
          pure (o : Fragment.Out)) : IO (Except String Fragment.Out))
  if (← IO.getEnv "EFC_REPORT").isSome then
    IO.eprintln s!"verified fragment: {match verified with | .ok _ => "yes" | .error e => s!"no ({e})"}"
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
