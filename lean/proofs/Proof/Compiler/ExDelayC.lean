/-
  `exDelay`, part C: the interval of a deferred effect, bounded by `setB`, lies in the
  interval of its formula (`setB_mem`).
-/
import Spec.Formula
import Efc.Enforce

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

theorem seconds_min : ∀ {s : Efc.Span} {n : ℕ}, seconds s = some n → s.minSeconds = (n : Int)
  | .second u, n, h | .minute u o, n, h | .hour u o, n, h | .day u o, n, h | .month u o, n, h
  | .year u o, n, h => by
    simp only [seconds] at h
    split_ifs at h with h0
    cases h
    simp only [Efc.Span.minSeconds]
    omega

theorem setB_mem {i0 : Efc.Interval} {I : Draft.Interval} (hI : interval i0 = some I) {cb a b : Efc.Span}
    (hs : Enf.setB cb i0 = .B a b) (d : ℕ) (ha : a.minSeconds ≤ d) (hb : (d : Int) ≤ b.minSeconds) : d ∈ I := by
  cases i0 with
  | B a' b' =>
    simp only [Enf.setB] at hs
    cases hs
    simp only [interval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hI
    obtain ⟨an, han, bn, hbn, hI⟩ := hI
    split_ifs at hI with hab
    cases hI
    rw [seconds_min han] at ha
    rw [seconds_min hbn] at hb
    show an ≤ d ∧ ∀ h ∈ some bn, d ≤ h
    exact ⟨by omega, fun h hh => by cases hh; omega⟩
  | U a' =>
    simp only [interval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hI
    obtain ⟨an, han, rfl⟩ := hI
    have ha' : a' = a := by
      simp only [Enf.setB] at hs
      split_ifs at hs <;> cases hs <;> rfl
    subst ha'
    rw [seconds_min han] at ha
    show an ≤ d ∧ ∀ h ∈ (none : Option ℕ), d ≤ h
    exact ⟨by omega, fun h hh => by cases hh⟩

theorem setB_left {i0 : Efc.Interval} {I : Draft.Interval} (hI : interval i0 = some I) {cb a b : Efc.Span}
    (hs : Enf.setB cb i0 = .B a b) : ∃ an : ℕ, a.minSeconds = (an : Int) := by
  cases i0 with
  | B a' b' =>
    simp only [Enf.setB] at hs
    cases hs
    simp only [interval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hI
    obtain ⟨an, han, -⟩ := hI
    exact ⟨an, seconds_min han⟩
  | U a' =>
    simp only [interval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hI
    obtain ⟨an, han, -⟩ := hI
    have ha' : a' = a := by
      simp only [Enf.setB] at hs
      split_ifs at hs <;> cases hs <;> rfl
    subst ha'
    exact ⟨an, seconds_min han⟩

end EnfflashVerified
