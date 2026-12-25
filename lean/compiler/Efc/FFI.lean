/-
  **What enfflash gets from the compiler**: one block of bytes (`compileBytes`). `enfflash/src/lean_ffi.rs`
  splits it; `enfflash/core/src/load.rs` reads the tables and the program.
-/
import Efc.Export

namespace Efc

/-- The result of `compileExport` as bytes: `0` and the message in UTF-8, or `1` and the three blocks of
    `Encode` (tables, program, Python), each after its length in eight bytes. -/
@[export efc_compile_bytes]
def compileBytes (formula sig py : String) (hasPy fixSince unverified : UInt8) : IO ByteArray := do
  match ← compileExport formula sig py hasPy fixSince unverified with
  | .error e => pure ⟨(0 :: e.toUTF8.toList).toArray⟩
  | .ok x =>
    let t := x.compiled.tables
    let p := x.compiled.program
    let y := Encode.python x.pyPreamble x.funs x.tfuns
    pure ⟨(1 :: (Bytes.le 8 t.length ++ (t ++ (Bytes.le 8 p.length ++ (p ++ (Bytes.le 8 y.length ++ y)))))).toArray⟩

end Efc
