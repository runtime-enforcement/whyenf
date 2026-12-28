/-
  The window of a table (`intervalToWindow`, in seconds) is the interval of its formula
  (`interval`): `interval_window`.
-/
import Spec.Formula
import Proof.FormMean
import Efc.Compile

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)


/-- The window of a table as the engine reads it: `[a, b]`, none if there is none. -/
def winNat (w : Option (Int × Option Int)) : Option (ℕ × Option ℕ) := w.map fun ab => (ab.1.toNat, ab.2.map Int.toNat)

theorem seconds_minW {s : Efc.Span} {k : ℕ} (h : seconds s = some k) : s.minSeconds = (k : Int) := by
  cases s <;> simp only [seconds] at h <;> split_ifs at h <;> cases h <;> simp only [Efc.Span.minSeconds] <;> omega

/-- **The window of a table is the interval of its formula.** -/
theorem interval_window {iv : Efc.Interval} {I : Draft.Interval} (h : interval iv = some I) :
    I = Mean.winI (winNat (Efc.EF.intervalToWindow iv)) := by
  cases iv with
  | B a b =>
    simp only [interval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ka, ha, kb, hb, h⟩ := h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      have hw : Efc.EF.intervalToWindow (.B a b) = some ((ka : Int), some (kb : Int)) := by
        simp [Efc.EF.intervalToWindow, Efc.EF.Interval.right, Efc.Enf.Interval.left, seconds_minW ha,
          seconds_minW hb]
      rw [hw]; rfl
    · cases h
  | U a =>
    simp only [interval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ka, ha, h⟩ := h
    simp only [Option.some.injEq] at h; subst h
    by_cases h0 : ka = 0
    · subst h0
      have hw : Efc.EF.intervalToWindow (.U a) = none := by
        simp [Efc.EF.intervalToWindow, Efc.EF.Interval.right, Efc.Enf.Interval.left, seconds_minW ha]
      rw [hw]; rfl
    · have hw : Efc.EF.intervalToWindow (.U a) = some ((ka : Int), none) := by
        simp [Efc.EF.intervalToWindow, Efc.EF.Interval.right, Efc.Enf.Interval.left, seconds_minW ha, h0]
      rw [hw]; rfl

end EnfflashVerified
