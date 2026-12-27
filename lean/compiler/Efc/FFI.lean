/-
  **What enfflash gets from the compiler**: one block of bytes (`compileBytes`). `enfflash/src/lean_ffi.rs`
  splits it; `enfflash/core/src/load.rs` reads the tables and the program. And, for `--complexity`, the
  text of `efc complexity` (`complexityBytes`; an estimate, which no theorem covers).
-/
import Efc.Export
import Efc.Pol
import Efc.Types
import Efc.Graphs
import Efc.Explain
import Efc.EfInput

namespace Efc

/-- **The binary's verified compilation**: `Pol.compileFullWith` on the policy as the theorem has it (`Pol.desugar` of the
    parser's formula), with the signature as the theorem has it. Its program and its tables, which the tool runs, are
    `Pol.compileToWith`'s (what the theorem calls `CompilesTo`); the rest of its result (the Python preamble, the
    declarations, the labels) comes from the same compilation. -/
def polVerified : Verified := fun ex pyo fs sg text f => do
  match Pol.desugar f with
  | .error e => pure (.error e)
  | .ok φ =>
    -- One compilation: the program and the tables that the tool runs are `compileToWith`'s result by definition
    -- (`compileToWith` is `compileFullWith` without the rest), so there is nothing to compare; the declarations, the labels
    -- and the Python come from the same run.
    Pol.compileFullWith ex pyo fs { events := Pol.sigEvents sg, text := text } φ

/-- The result of `compileExportWith polVerified` as bytes: `0` and the message in UTF-8, or `1` and the five blocks
    (tables, program and Python of `Encode`, the types of `Types`, and the rules' labels for `--label`), each after
    its length in eight bytes. -/
@[export efc_compile_bytes]
def compileBytes (formula sig py : String) (hasPy fixSince unverified : UInt8) : IO ByteArray := do
  match ← compileExportWith polVerified formula sig py hasPy fixSince unverified with
  | .error e =>
    let e := Explain.explain formula sig (fixSince != 0) (unverified != 0) e
    pure ⟨(0 :: e.toUTF8.toList).toArray⟩
  | .ok x =>
    let t := x.compiled.tables
    let p := x.compiled.program
    let y := Encode.python x.pyPreamble x.funs x.tfuns
    let z := Types.block x (match parseSig sig with | .ok sg => sg | .error _ => [])
      (match parseFormula formula with | .ok f => Types.applied f | .error _ => x.declared.map (·.name))
    let w := Bytes.list (Bytes.list (Bytes.opt Bytes.str)) x.labels
    pure ⟨(1 :: (Bytes.le 8 t.length ++ (t ++ (Bytes.le 8 p.length ++ (p ++ (Bytes.le 8 y.length ++ (y ++
      (Bytes.le 8 z.length ++ (z ++ (Bytes.le 8 w.length ++ w)))))))))).toArray⟩

/-- The result of extraction, or the error (`efc complexity`, `edg-dot`, … and `complexityBytes`). -/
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

/-- A `.ef` file (`--program`), as bytes in the form of `compileBytes`: `0` and the message, or `1` and the five
    blocks. The types block lists the file's events; `py` is the file of `--func`, if `hasPy`. The labels block is
    empty unless `label` (`--label`): only then are the labels looked for, and a file refused if they cannot be told. -/
@[export efc_load_ef_bytes]
def loadEfBytes (text py : String) (hasPy label : UInt8) : IO ByteArray := do
  match EfInput.load text (if hasPy != 0 then some py else none) (label != 0) with
  | .error e => pure ⟨(0 :: e.toUTF8.toList).toArray⟩
  | .ok (c, y, z, labels) =>
    let t := c.tables
    let p := c.program
    let w := Bytes.list (Bytes.list (Bytes.opt Bytes.str)) labels
    pure ⟨(1 :: (Bytes.le 8 t.length ++ (t ++ (Bytes.le 8 p.length ++ (p ++ (Bytes.le 8 y.length ++ (y ++
      (Bytes.le 8 z.length ++ (z ++ (Bytes.le 8 w.length ++ w)))))))))).toArray⟩

/-- What `efc complexity` prints, as bytes in the form of `compileBytes`: `0` and the message, or `1` and the
    text. The policy need not be in the verified fragment. -/
@[export efc_complexity_bytes]
def complexityBytes (formula sig py : String) (hasPy fixSince : UInt8) : IO ByteArray := do
  let r ← match ← extracted (fixSince != 0) (parseSig sig) (parseFormula formula) with
    | .error e => pure (.error e)
    | .ok (sg, t) => pure (EF.complexityReport <$> EF.compileChecked sg (if hasPy != 0 then some py else none) t)
  pure ⟨match r with
    | .error e => (0 :: e.toUTF8.toList).toArray
    | .ok s => (1 :: s.toUTF8.toList).toArray⟩

end Efc
