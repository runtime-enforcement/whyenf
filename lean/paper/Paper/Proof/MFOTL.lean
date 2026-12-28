/-
  Lemmas about intervals (§2.2).
-/
import Paper.MFOTL
import Paper.Proof.Traces

namespace Paper
open Draft (Signature Vocabulary Names Term Formula Interval Str Event DB DBOf Enforcer Val)
open EnfflashVerified.EfNew (Seq Trace runA)

end Paper

namespace Draft.Interval
open Draft (Signature Vocabulary Names Term Formula Interval Str Event DB DBOf Enforcer Val)
open EnfflashVerified.EfNew (Seq Trace runA)
variable {Voc : Vocabulary}

theorem mem_def {I : Interval} {n : ℕ} : n ∈ I ↔ I.lo ≤ n ∧ ∀ h ∈ I.hi, n ≤ h := Iff.rfl

@[simp] theorem mem_icc {a : ℕ} {b : ℕ∞} {h : (a : ℕ∞) ≤ b} {n : ℕ} : n ∈ icc a b h ↔ a ≤ n ∧ (n : ℕ∞) ≤ b := by
  induction b using ENat.recTopCoe with
  | top => simp [icc, mem_def]
  | coe m => simp [icc, mem_def]

@[simp] theorem mem_univ (n : ℕ) : n ∈ univ := by simp [univ, mem_def]

/-- Every non-empty interval (`lo ≤ hi`, as `IsMFOTL` asks) is `[a, b]` for some `a ≤ b ∈ ℕ ∪ {∞}`. -/
theorem eq_icc (I : Interval) (hI : ∀ h ∈ I.hi, I.lo ≤ h) : ∃ a b h, I = icc a b h := by
  obtain ⟨lo, _ | hi⟩ := I
  · exact ⟨lo, ⊤, le_top, by simp [icc]⟩
  · exact ⟨lo, hi, by exact_mod_cast hI hi rfl, by simp [icc]⟩

end Draft.Interval

namespace Paper
open Draft (Signature Vocabulary Names Term Formula Interval Str Event DB DBOf Enforcer Val)
open EnfflashVerified.EfNew (Seq Trace runA)
variable {Voc : Vocabulary}

end Paper
