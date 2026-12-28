/-
  Formulas hold alike on structures that agree on the names they read or bind (`Draft.Formula.names`,
  `Draft.Formula.sat_agree`), with the names in any larger set.
-/
import Spec.MFOTL
import Paper.Proof.LetNormal

namespace EnfflashVerified
open Draft (Vocabulary Str)

variable {Voc : Vocabulary}

/-- **Formulas hold alike on structures that agree on their names.** -/
theorem sat_agree (φ : UFormula Voc) (S₁ S₂ : Str Voc) (E : Set Voc.ℰ)
    (hτ : S₁.τ = S₂.τ) (hD : ∀ i (ev : Voc.ℰ × List Voc.𝔻), ev.1 ∈ E → (ev ∈ S₁.D i ↔ ev ∈ S₂.D i))
    (hE : φ.names ⊆ E) (v : Voc.𝕍 → Voc.𝔻) (i : ℕ) : φ.sat S₁ v i ↔ φ.sat S₂ v i :=
  φ.sat_agree S₁ S₂ v i ⟨hτ, fun j ev h => hD j ev (hE h)⟩

end EnfflashVerified
