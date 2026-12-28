/-
  The time arithmetic of the excuse of `◇_[a,b] φ` deferred to `τⱼ + b`: a held row added at
  `j'` within the window `[0, b-a]` of `τⱼ + b`, with `j ≤ j'` (from `_held ≥ _start` when
  `a = 0`), puts `φ` at `j'` at a distance in `[a, b]` of `j` (`until_of_held`).
-/
import Spec.MFOTL

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)


variable {Voc : Vocabulary}

theorem until_of_held {σ : Str Voc} (hm : Monotone σ.τ) {I : Draft.Interval} {aa bb : ℕ}
    (hab : aa ≤ bb) (hI : ∀ d, aa ≤ d → d ≤ bb → d ∈ I) {j j' t : ℕ} (ht : t = σ.τ j + bb) (hle : σ.τ j' ≤ t)
    (hlo : t - σ.τ j' ≤ bb - aa) (hjj : aa = 0 → j ≤ j') {φ : UFormula Voc} {v : Voc.𝕍 → Voc.𝔻}
    (hφ : φ.sat σ v j') : (Draft.Formula.«until» I .top φ : UFormula Voc).sat σ v j := by
  subst ht
  have hj : j ≤ j' := by
    rcases Nat.eq_zero_or_pos aa with h0 | hpos
    · exact hjj h0
    · by_contra hlt
      have := hm (show j' ≤ j by omega)
      omega
  exact ⟨j', hj, hI _ (by omega) (by omega), hφ, fun _ _ _ => trivial⟩

end EnfflashVerified
