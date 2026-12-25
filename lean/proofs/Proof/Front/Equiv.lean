/-
  **Equivalent formulas** (`Equiv`, for the front end's normal forms): the same free variables,
  and the same models on every structure. It is a congruence for every connective, `let` and
  aggregations included (they read their body's free variables).
-/
import Spec.Formula

namespace EnfflashVerified.Front
open Paper

variable {Voc : Vocabulary}

def Equiv (φ ψ : UFormula Voc) : Prop :=
  φ.fv = ψ.fv ∧ ∀ σ v i, φ.sat σ v i ↔ ψ.sat σ v i

namespace Equiv

theorem refl (φ : UFormula Voc) : Equiv φ φ := ⟨rfl, fun _ _ _ => Iff.rfl⟩
theorem symm {φ ψ : UFormula Voc} (h : Equiv φ ψ) : Equiv ψ φ :=
  ⟨h.1.symm, fun σ v i => (h.2 σ v i).symm⟩
theorem trans {φ ψ χ : UFormula Voc} (h : Equiv φ ψ) (h' : Equiv ψ χ) : Equiv φ χ :=
  ⟨h.1.trans h'.1, fun σ v i => (h.2 σ v i).trans (h'.2 σ v i)⟩

theorem neg {φ ψ : UFormula Voc} (h : Equiv φ ψ) : Equiv (.neg φ) (.neg ψ) :=
  ⟨h.1, fun σ v i => not_congr (h.2 σ v i)⟩
theorem and {φ ψ φ' ψ' : UFormula Voc} (h : Equiv φ ψ) (h' : Equiv φ' ψ') :
    Equiv (.and φ φ') (.and ψ ψ') :=
  ⟨by simp only [UFormula.fv, h.1, h'.1], fun σ v i => and_congr (h.2 σ v i) (h'.2 σ v i)⟩
theorem ex {φ ψ : UFormula Voc} (x : Voc.𝕍) (h : Equiv φ ψ) : Equiv (.ex x φ) (.ex x ψ) :=
  ⟨by simp only [UFormula.fv, h.1], fun σ v i => exists_congr fun d => h.2 σ _ i⟩
theorem next {φ ψ : UFormula Voc} (I : Interval) (h : Equiv φ ψ) : Equiv (.next I φ) (.next I ψ) :=
  ⟨h.1, fun σ v i => and_congr (h.2 σ v _) Iff.rfl⟩
theorem prev {φ ψ : UFormula Voc} (I : Interval) (h : Equiv φ ψ) : Equiv (.prev I φ) (.prev I ψ) :=
  ⟨h.1, fun σ v i => and_congr Iff.rfl (and_congr (h.2 σ v _) Iff.rfl)⟩
theorem since {φ ψ φ' ψ' : UFormula Voc} (I : Interval) (h : Equiv φ ψ) (h' : Equiv φ' ψ') :
    Equiv (.since I φ φ') (.since I ψ ψ') :=
  ⟨by simp only [UFormula.fv, h.1, h'.1], fun σ v i => by
    simp only [UFormula.sat, h.2, h'.2]⟩
theorem «until» {φ ψ φ' ψ' : UFormula Voc} (I : Interval) (h : Equiv φ ψ) (h' : Equiv φ' ψ') :
    Equiv (.«until» I φ φ') (.«until» I ψ ψ') :=
  ⟨by simp only [UFormula.fv, h.1, h'.1], fun σ v i => by
    simp only [UFormula.sat, h.2, h'.2]⟩

/-- Structures whose events agree give the same models. -/
theorem sat_congr_str : ∀ (φ : UFormula Voc) {σ σ' : Str Voc.toSignature}, σ = σ' →
    ∀ v i, φ.sat σ v i ↔ φ.sat σ' v i := by
  intro φ σ σ' h v i; subst h; rfl

theorem letin {φ ψ φ' ψ' : UFormula Voc} (e : Voc.ℰ) (xs : List Voc.𝕍) (h : Equiv φ ψ)
    (h' : Equiv φ' ψ') : Equiv (.letin e xs φ φ') (.letin e xs ψ ψ') := by
  refine ⟨h'.1, fun σ v i => ?_⟩
  simp only [UFormula.sat]
  have hs : σ.extend e xs φ.fv (fun v' j => φ.sat σ v' j) = σ.extend e xs ψ.fv (fun v' j => ψ.sat σ v' j) := by
    rw [h.1]; congr 1; funext v' j; exact propext (h.2 σ v' j)
  rw [hs]; exact h'.2 _ v i

theorem agg {φ ψ : UFormula Voc} (ys : List Voc.𝕍) (ω : Voc.Ω) (ss : List (Term Voc)) (gs : List Voc.𝕍)
    (h : Equiv φ ψ) : Equiv (.agg ys ω ss gs φ) (.agg ys ω ss gs ψ) := by
  refine ⟨rfl, fun σ v i => ?_⟩
  have hG : {v' : Val Voc | (∀ x, (v' x).isSome ↔ x ∈ φ.fv) ∧ gs.map v' = gs.map v ∧ φ.sat σ v' i} =
      {v' : Val Voc | (∀ x, (v' x).isSome ↔ x ∈ ψ.fv) ∧ gs.map v' = gs.map v ∧ ψ.sat σ v' i} := by
    ext v'; simp only [Set.mem_setOf_eq, h.1, h.2 σ v' i]
  simp only [UFormula.sat]
  rw [hG]

end Equiv

/-- `¬¬φ ≡ φ`. -/
theorem neg_neg (φ : UFormula Voc) : Equiv (.neg (.neg φ)) φ :=
  ⟨rfl, fun _ _ _ => not_not⟩

end EnfflashVerified.Front
