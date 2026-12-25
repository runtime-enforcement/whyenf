/-
  **What enfflash gets from the compiler**: one block of bytes (`compileBytes`). `enfflash/src/lean_ffi.rs`
  splits it; `enfflash/core/src/load.rs` reads the tables and the program. And, for `--complexity`, the
  text of `efc complexity` (`complexityBytes`; an estimate, which no theorem covers).
-/
import Efc.Export
import Efc.Types
import Efc.Graphs
import Efc.Explain

namespace Efc

/-- The result of `compileExport` as bytes: `0` and the message in UTF-8, or `1` and the five blocks
    (tables, program and Python of `Encode`, the types of `Types`, and the rules' labels for `--label`), each after
    its length in eight bytes. -/
@[export efc_compile_bytes]
def compileBytes (formula sig py : String) (hasPy fixSince unverified : UInt8) : IO ByteArray := do
  match ← compileExport formula sig py hasPy fixSince unverified with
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
