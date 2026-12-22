/-
  The time arithmetic of the excuse of `◇_[a,b] φ` deferred to `τⱼ + b`: a held row added at
  `j'` within the window `[0, b-a]` of `τⱼ + b`, with `j ≤ j'` (from `_held ≥ _start` when
  `a = 0`), puts `φ` at `j'` at a distance in `[a, b]` of `j` (`until_of_held`).
-/
import Spec.MFOTL

namespace EnfflashVerified
open Paper

variable {Voc : Vocabulary}

theorem until_of_held {σ : Str Voc.toSignature} (hm : Monotone σ.τ) {I : Interval} {aa bb : ℕ}
    (hab : aa ≤ bb) (hI : ∀ d, aa ≤ d → d ≤ bb → d ∈ I) {j j' t : ℕ} (ht : t = σ.τ j + bb) (hle : σ.τ j' ≤ t)
    (hlo : t - σ.τ j' ≤ bb - aa) (hjj : aa = 0 → j ≤ j') {φ : UFormula Voc} {v : Val Voc}
    (hφ : φ.sat σ v j') : (UFormula.«until» I .top φ).sat σ v j := by
  subst ht
  have hj : j ≤ j' := by
    rcases Nat.eq_zero_or_pos aa with h0 | hpos
    · exact hjj h0
    · by_contra hlt
      have := hm (show j' ≤ j by omega)
      omega
  exact ⟨j', hj, hI _ (by omega) (by omega), hφ, fun _ _ _ => trivial⟩

end EnfflashVerified
