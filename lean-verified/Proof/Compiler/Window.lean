/-
  The window of a table (`intervalToWindow`, in seconds) is the interval of its formula
  (`interval`): `interval_window`.
-/
import Spec.Formula
import Efc.Compile

namespace EnfflashVerified
open Paper

/-- The window of a table as the engine reads it: `[a, b]`, `[0, ∞)` if none. -/
def winNat : Option (Int × Option Int) → ℕ × ℕ∞
  | some (a, b) => (a.toNat, match b with | none => ⊤ | some b => (b.toNat : ℕ∞))
  | none => (0, ⊤)

theorem seconds_min {s : Efc.Span} {k : ℕ} (h : seconds s = some k) : s.minSeconds = (k : Int) := by
  cases s with
  | second u =>
    simp only [seconds] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; simp [Efc.Span.minSeconds]; omega
    · cases h
  | minute u o =>
    simp only [seconds] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; simp [Efc.Span.minSeconds]; omega
    · cases h
  | hour u o =>
    simp only [seconds] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; simp [Efc.Span.minSeconds]; omega
    · cases h
  | _ => simp [seconds] at h

/-- **The window of a table is the interval of its formula.** -/
theorem interval_window {iv : Efc.Interval} {I : Interval} (h : interval iv = some I) :
    ∃ hle, I = Interval.icc (winNat (Efc.EF.intervalToWindow iv)).1 (winNat (Efc.EF.intervalToWindow iv)).2 hle := by
  cases iv with
  | B a b =>
    simp only [interval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ka, ha, kb, hb, h⟩ := h
    split at h
    · rename_i hab
      simp only [Option.some.injEq] at h; subst h
      have hw : Efc.EF.intervalToWindow (.B a b) = some ((ka : Int), some (kb : Int)) := by
        simp [Efc.EF.intervalToWindow, Efc.EF.Interval.right, Efc.Enf.Interval.left, seconds_min ha,
          seconds_min hb]
      rw [hw]
      refine ⟨by simp only [winNat, Int.toNat_natCast]; exact_mod_cast hab, ?_⟩
      simp only [winNat, Int.toNat_natCast]
    · cases h
  | U a =>
    simp only [interval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ka, ha, h⟩ := h
    simp only [Option.some.injEq] at h; subst h
    by_cases h0 : ka = 0
    · subst h0
      have hw : Efc.EF.intervalToWindow (.U a) = none := by
        simp [Efc.EF.intervalToWindow, Efc.EF.Interval.right, Efc.Enf.Interval.left, seconds_min ha]
      rw [hw]; exact ⟨le_top, rfl⟩
    · have hw : Efc.EF.intervalToWindow (.U a) = some ((ka : Int), none) := by
        simp [Efc.EF.intervalToWindow, Efc.EF.Interval.right, Efc.Enf.Interval.left, seconds_min ha, h0]
      rw [hw]; exact ⟨le_top, rfl⟩

end EnfflashVerified
