/-
  **Numbers and floats as bytes**, for the encoder (`Encode.lean`). The rest is in `../../trusted/Program/Compiler/Bytes.lean`.
-/
import trusted.Program.Compiler.Bytes

namespace Efc.Bytes

/-- A number of `k` bytes. -/
def nat (k n : Nat) : List UInt8 := if n < 256 ^ k then 1 :: le k n else [0]

/-- An integer of 64 bits: `n` or `-1 - n`. -/
def int : Int → List UInt8
  | .ofNat n => if n < 2 ^ 63 then 1 :: le 8 n else [0]
  | .negSucc n => if n < 2 ^ 63 then 2 :: le 8 n else [0]

/-- The bits of a float. -/
def float (f : Float) : List UInt8 := le 8 f.toBits.toNat

end Efc.Bytes
