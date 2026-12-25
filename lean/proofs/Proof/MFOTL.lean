/-
  The formulas of the paper keep their meaning in MFOTL with `until`.
-/
import Proof.Engine
import Spec.MFOTL

namespace EnfflashVerified
open Paper

variable {Voc : Vocabulary}

theorem fv_ofPaper : ∀ φ : Formula Voc, (UFormula.ofPaper φ).fv = φ.fv
  | .top | .pred _ _ | .agg .. => rfl
  | .eq x _ => by simp [UFormula.ofPaper, UFormula.fv, Formula.fv, Term.vars]
  | .neg φ | .ex _ φ | .next _ φ | .prev _ φ => by
    simp only [UFormula.ofPaper, UFormula.fv, Formula.fv, fv_ofPaper φ]
  | .eventually _ φ => by
    simp [UFormula.ofPaper, UFormula.eventually, UFormula.fv, Formula.fv, fv_ofPaper φ]
  | .and φ ψ | .since _ φ ψ => by
    simp only [UFormula.ofPaper, UFormula.fv, Formula.fv, fv_ofPaper φ, fv_ofPaper ψ]
  | .letin _ _ _ ψ => by simp only [UFormula.ofPaper, UFormula.fv, Formula.fv, fv_ofPaper ψ]

theorem sat_ofPaper : ∀ (φ : Formula Voc) (σ : Str Voc.toSignature) (v : Val Voc) (i : ℕ),
    (UFormula.ofPaper φ).sat σ v i ↔ φ.sat σ v i
  | .top, _, _, _ | .pred _ _, _, _, _ | .eq _ _, _, _, _ => Iff.rfl
  | .neg φ, σ, v, i => by simp only [UFormula.ofPaper, UFormula.sat, Formula.sat, sat_ofPaper φ]
  | .and φ ψ, σ, v, i => by
    simp only [UFormula.ofPaper, UFormula.sat, Formula.sat, sat_ofPaper φ, sat_ofPaper ψ]
  | .ex x φ, σ, v, i => by simp only [UFormula.ofPaper, UFormula.sat, Formula.sat, sat_ofPaper φ]
  | .next I φ, σ, v, i => by simp only [UFormula.ofPaper, UFormula.sat, Formula.sat, sat_ofPaper φ]
  | .prev I φ, σ, v, i => by simp only [UFormula.ofPaper, UFormula.sat, Formula.sat, sat_ofPaper φ]
  | .eventually I φ, σ, v, i => by
    simp only [UFormula.ofPaper, UFormula.eventually, UFormula.sat, Formula.sat, sat_ofPaper φ]
    constructor
    · rintro ⟨j, hj, hI, h, _⟩; exact ⟨j, hj, hI, h⟩
    · rintro ⟨j, hj, hI, h⟩; exact ⟨j, hj, hI, h, fun _ _ _ => trivial⟩
  | .since I φ ψ, σ, v, i => by
    simp only [UFormula.ofPaper, UFormula.sat, Formula.sat, sat_ofPaper φ, sat_ofPaper ψ]
  | .letin e xs φ ψ, σ, v, i => by
    simp only [UFormula.ofPaper, UFormula.sat, Formula.sat, fv_ofPaper φ]
    have : (fun v' j => (UFormula.ofPaper φ).sat σ v' j) = (fun v' j => φ.sat σ v' j) := by
      funext v' j; exact propext (sat_ofPaper φ σ v' j)
    rw [this]; exact sat_ofPaper ψ _ v i
  | .agg ys ω ss gs φ, σ, v, i => by
    simp only [UFormula.ofPaper, UFormula.sat, Formula.sat, fv_ofPaper φ]
    have : ∀ v', (UFormula.ofPaper φ).sat σ v' i ↔ φ.sat σ v' i := fun v' => sat_ofPaper φ σ v' i
    simp only [this]

end EnfflashVerified
