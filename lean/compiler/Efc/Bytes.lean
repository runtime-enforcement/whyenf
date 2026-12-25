/-
  **The bytes of a program: the common part of the encoder.** A constructor is one byte; a list has the byte 1
  before each element and 0 at its end; a number has the byte 1 and a fixed number of bytes, the lowest first,
  or is the byte 0 if it does not fit, which no reader accepts.
-/
namespace Efc.Bytes

/-- The `k` lowest bytes of `n`, the lowest first. -/
def le : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => UInt8.ofNat n :: le k (n / 256)

/-- A number of `k` bytes. -/
def nat (k n : Nat) : List UInt8 := if n < 256 ^ k then 1 :: le k n else [0]

/-- An integer of 64 bits: `n` or `-1 - n`. -/
def int : Int → List UInt8
  | .ofNat n => if n < 2 ^ 63 then 1 :: le 8 n else [0]
  | .negSucc n => if n < 2 ^ 63 then 2 :: le 8 n else [0]

def bool (b : Bool) : List UInt8 := [if b then 1 else 0]

def list {α : Type} (enc : α → List UInt8) : List α → List UInt8
  | [] => [0]
  | a :: l => 1 :: (enc a ++ list enc l)

def opt {α : Type} (enc : α → List UInt8) : Option α → List UInt8
  | none => [0]
  | some a => 1 :: enc a

/-- A string in UTF-8. -/
def str (s : String) : List UInt8 := list (fun b => [b]) s.toByteArray.data.toList

/-- The bits of a float. -/
def float (f : Float) : List UInt8 := le 8 f.toBits.toNat

end Efc.Bytes
