/-
  **The values of the Rust tool** (`value.Value`) as values of the engine: the value of each constant of the compiler.
-/
import Spec.Vals
import Proof.Named.Tool.Names
import trusted.Ef.Engine
import EnfflashCore.Extracted.Types

namespace EnfflashVerified.New
open Aeneas Aeneas.Std enfflash_core

/-- An integer that fits in 64 bits, and `0` for the others (the compiler accepts none of these). -/
def i64 (i : ℤ) : I64 := if h : -2 ^ 63 ≤ i ∧ i < 2 ^ 63 then IScalar.ofIntCore i (by simpa using h) else 0#i64

theorem i64_val {i : ℤ} (h : -2 ^ 63 ≤ i ∧ i < 2 ^ 63) : (i64 i).val = i := by
  unfold i64; rw [dif_pos h]; simp

/-- The bytes `l`, if they fit in memory. -/
def vecIf {α : Type} (l : List α) : alloc.vec.Vec α := if h : l.length ≤ Usize.max then alloc.vec.Vec.from l h else alloc.vec.Vec.new α

theorem vecIf_val {α : Type} {l : List α} (h : l.length ≤ Usize.max) : (vecIf l).val = l := by
  unfold vecIf; rw [dif_pos h]; simp

theorem i64_inj {i j : ℤ} (hi : -2 ^ 63 ≤ i ∧ i < 2 ^ 63) (hj : -2 ^ 63 ≤ j ∧ j < 2 ^ 63) (h : i64 i = i64 j) : i = j := by
  rw [← i64_val hi, ← i64_val hj, h]

theorem utf8_length (s : String) : (Named.utf8 s).length = s.toUTF8.size :=
  (List.length_map _).trans Array.length_toList

theorem vecIf_utf8 {s : String} (h : s.toUTF8.size < 2 ^ 32) : (vecIf (Named.utf8 s)).val = Named.utf8 s :=
  vecIf_val (by rw [utf8_length]; scalar_tac)

instance instValue : Vals value.Value where
  of
    | .int i => .Int (i64 i)
    | .bool b => .Bool b
    | .float f => .Float (UScalar.ofNatCore f.toBits.toNat (by simpa using f.toBits.toNat_lt))
    | .str s => .Str (vecIf (Named.utf8 s))
  apart {a b} h e := by
    cases a <;> cases b <;> simp only [Efc.Check.valsApart, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
      Bool.false_eq_true] at h
    · exact h.1.1 (i64_inj h.1.2 h.2 (by injection e))
    · injection e with e
      exact h.1.1 (Gen.utf8_inj (by rw [← vecIf_utf8 h.1.2, ← vecIf_utf8 h.2, e]))
    · exact h (by injection e)

/-- Constants equal for the compiler have one value: floats are compared by their bits there too. -/
theorem constsOk : ConstsOk value.Value := by
  intro a b h
  cases a <;> cases b <;> simp only [Efc.Dom.beq, beq_iff_eq, Bool.false_eq_true] at h
  · subst h; rfl
  · subst h; rfl
  · show EnfflashVerified.Value.Float _ = EnfflashVerified.Value.Float _
    simp only [h]

end EnfflashVerified.New
