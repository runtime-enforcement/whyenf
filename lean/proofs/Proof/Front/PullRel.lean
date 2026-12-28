/-
  The relation `pullLets` keeps between a formula and its pulled form: `Rel σ₁ σ₂ φ ψ`, `ψ` holds
  on `σ₁` where `φ` holds on `σ₂`; it goes
  through every connective (`rel_*`), and from a let list to a larger one (`rel_widen`).
-/
import Proof.Front.LetEnv
import Proof.Front.Quant

namespace EnfflashVerified.Front
open Draft (Vocabulary Term Formula Str Interval)
open Logic

variable {Voc : Vocabulary}

/-- `ψ` on `σ₁` means `φ` on `σ₂`. -/
def Rel (σ₁ σ₂ : Str Voc) (φ ψ : UFormula Voc) : Prop :=
  ∀ (v : Voc.𝕍 → Voc.𝔻) (i : ℕ), ψ.sat σ₁ v i ↔ φ.sat σ₂ v i

section
variable {σ₁ σ₂ : Str Voc}

theorem rel_refl (σ : Str Voc) (φ : UFormula Voc) : Rel σ σ φ φ := fun _ _ => Iff.rfl

theorem rel_top : Rel σ₁ σ₂ (.top : UFormula Voc) .top := fun _ _ => Iff.rfl

theorem rel_neg {φ ψ : UFormula Voc} (h : Rel σ₁ σ₂ φ ψ) : Rel σ₁ σ₂ (.neg φ) (.neg ψ) := by
  intro v i; simp only [Formula.sat]; rw [h v i]

theorem rel_and {φ ψ φ' ψ' : UFormula Voc} (h : Rel σ₁ σ₂ φ ψ) (h' : Rel σ₁ σ₂ φ' ψ') :
    Rel σ₁ σ₂ (.and φ φ') (.and ψ ψ') := by
  intro v i; simp only [Formula.sat]
  rw [h v i, h' v i]

theorem rel_ex (x : Voc.𝕍) {φ ψ : UFormula Voc} (h : Rel σ₁ σ₂ φ ψ) : Rel σ₁ σ₂ (.ex x φ) (.ex x ψ) := by
  intro v i; simp only [Formula.sat]
  exact exists_congr fun d => h _ i

theorem rel_next {I : Interval} {φ ψ : UFormula Voc} (hτ : σ₁.τ = σ₂.τ) (h : Rel σ₁ σ₂ φ ψ) :
    Rel σ₁ σ₂ (.next I φ) (.next I ψ) := by
  intro v i; simp only [Formula.sat]; rw [h v, hτ]

theorem rel_prev {I : Interval} {φ ψ : UFormula Voc} (hτ : σ₁.τ = σ₂.τ) (h : Rel σ₁ σ₂ φ ψ) :
    Rel σ₁ σ₂ (.prev I φ) (.prev I ψ) := by
  intro v i; simp only [Formula.sat]; rw [h v, hτ]

theorem rel_since {I : Interval} {φ ψ φ' ψ' : UFormula Voc} (hτ : σ₁.τ = σ₂.τ) (h : Rel σ₁ σ₂ φ ψ)
    (h' : Rel σ₁ σ₂ φ' ψ') : Rel σ₁ σ₂ (.since I φ φ') (.since I ψ ψ') := by
  intro v i; simp only [Formula.sat]
  simp only [h v, h' v, hτ]

/-- An aggregation over related bodies with the same free variables. -/
theorem rel_agg {ys : List Voc.𝕍} {ω : Voc.Ω} {ss : List (Term Voc.toNames)} {gs : List Voc.𝕍} {φ ψ : UFormula Voc}
    (h : Rel σ₁ σ₂ φ ψ) (hfv : ψ.fv = φ.fv) : Rel σ₁ σ₂ (.agg ys ω ss gs φ) (.agg ys ω ss gs ψ) := by
  intro v i
  simp only [Formula.sat]
  simp only [hfv, h _ i]

theorem rel_until {I : Interval} {φ ψ φ' ψ' : UFormula Voc} (hτ : σ₁.τ = σ₂.τ) (h : Rel σ₁ σ₂ φ ψ)
    (h' : Rel σ₁ σ₂ φ' ψ') : Rel σ₁ σ₂ (.«until» I φ φ') (.«until» I ψ ψ') := by
  intro v i; simp only [Formula.sat]
  simp only [h v, h' v, hτ]

theorem rel_exB : ∀ (B : List Voc.𝕍) {φ ψ : UFormula Voc}, Rel σ₁ σ₂ φ ψ → Rel σ₁ σ₂ (exB B φ) (exB B ψ)
  | [], _, _, h => h
  | x :: B, _, _, h => by rw [exB_cons, exB_cons]; exact rel_ex x (rel_exB B h)

/-- `Rel` and an equivalence. -/
theorem rel_equiv {φ φ' ψ : UFormula Voc} (he : ∀ v i, φ'.sat σ₂ v i ↔ φ.sat σ₂ v i)
    (h : Rel σ₁ σ₂ φ' ψ) : Rel σ₁ σ₂ φ ψ := by
  intro v i; rw [h v i, he]

end

/-- **Widening**: what a part of the formula gives on its lets `K`, it gives on a let list `L`
    that has `K` as a sublist, when the names of `L` are distinct and not free in the part, and no
    event has them. -/
theorem rel_widen {K L : List (LetB Voc)} (hKL : K.Sublist L) (hnd : (L.map (·.1)).Nodup) {F : Set Voc.ℰ}
    (hF : ∀ e ∈ F, e ∉ lnames L) {φ ψ : UFormula Voc} (hwf : WfL F K) (hn : ψ.names ⊆ F ∪ lnames K)
    {X X' : Set Voc.ℰ} (hX : X ⊆ X')
    (h : ∀ σ, NoEv σ (lnames K ∪ X) → Rel (extL K σ) σ φ ψ) :
    ∀ σ, NoEv σ (lnames L ∪ X') → Rel (extL L σ) σ φ ψ := by
  intro σ hno v i
  have hsub : lnames K ⊆ lnames L := fun e he => by
    simp only [lnames, Set.mem_setOf_eq, List.mem_map] at he ⊢
    obtain ⟨b, hb, rfl⟩ := he; exact ⟨b, hKL.subset hb, rfl⟩
  rw [(sub_agree hKL hnd (hno.mono Set.subset_union_left) hF hwf).sat ψ hn v i]
  exact h σ (hno.mono (Set.union_subset_union hsub hX)) v i

end EnfflashVerified.Front
