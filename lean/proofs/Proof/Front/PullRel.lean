/-
  The relation `pullLets` keeps between a formula and its pulled form: `Rel σ₁ σ₂ φ ψ`, `ψ` holds
  on `σ₁` where `φ` holds on `σ₂`, at valuations defined on the free variables of `φ`; it goes
  through every connective (`rel_*`), and from a let list to a larger one (`rel_widen`).
-/
import Proof.Front.LetEnv
import Proof.Front.Quant

namespace EnfflashVerified.Front
open Paper Logic

variable {Voc : Vocabulary}

/-- `ψ` on `σ₁` means `φ` on `σ₂`, at valuations defined on the free variables of `φ`. -/
def Rel (σ₁ σ₂ : Str Voc.toSignature) (φ ψ : UFormula Voc) : Prop :=
  ∀ v : Val Voc, v.Covers φ.fv → ∀ i, ψ.sat σ₁ v i ↔ φ.sat σ₂ v i

section
variable {σ₁ σ₂ : Str Voc.toSignature}

theorem covers_mono {v : Val Voc} {X Y : Set Voc.𝕍} (h : v.Covers X) (hY : Y ⊆ X) : v.Covers Y :=
  fun x hx => h x (hY hx)

theorem covers_upd {v : Val Voc} {X : Set Voc.𝕍} (x : Voc.𝕍) (d : Voc.𝔻) (h : v.Covers (X \ {x})) :
    (v.upd x d).Covers X := by
  intro y hy
  by_cases hyx : y = x
  · subst hyx; simp [Val.upd]
  · simp only [Val.upd, Function.update_of_ne hyx]; exact h y ⟨hy, hyx⟩

theorem rel_refl (σ : Str Voc.toSignature) (φ : UFormula Voc) : Rel σ σ φ φ := fun _ _ _ => Iff.rfl

theorem rel_top : Rel σ₁ σ₂ (.top : UFormula Voc) .top := fun _ _ _ => Iff.rfl

theorem rel_neg {φ ψ : UFormula Voc} (h : Rel σ₁ σ₂ φ ψ) : Rel σ₁ σ₂ (.neg φ) (.neg ψ) := by
  intro v hv i; simp only [UFormula.sat]; rw [h v hv i]

theorem rel_and {φ ψ φ' ψ' : UFormula Voc} (h : Rel σ₁ σ₂ φ ψ) (h' : Rel σ₁ σ₂ φ' ψ') :
    Rel σ₁ σ₂ (.and φ φ') (.and ψ ψ') := by
  intro v hv i; simp only [UFormula.sat]
  rw [h v ((covers_mono hv Set.subset_union_left)) i, h' v ((covers_mono hv Set.subset_union_right)) i]

theorem rel_ex (x : Voc.𝕍) {φ ψ : UFormula Voc} (h : Rel σ₁ σ₂ φ ψ) : Rel σ₁ σ₂ (.ex x φ) (.ex x ψ) := by
  intro v hv i; simp only [UFormula.sat]
  exact exists_congr fun d => h _ (covers_upd x d hv) i

theorem rel_next {I : Interval} {φ ψ : UFormula Voc} (hτ : σ₁.τ = σ₂.τ) (h : Rel σ₁ σ₂ φ ψ) :
    Rel σ₁ σ₂ (.next I φ) (.next I ψ) := by
  intro v hv i; simp only [UFormula.sat]; rw [h v hv, hτ]

theorem rel_prev {I : Interval} {φ ψ : UFormula Voc} (hτ : σ₁.τ = σ₂.τ) (h : Rel σ₁ σ₂ φ ψ) :
    Rel σ₁ σ₂ (.prev I φ) (.prev I ψ) := by
  intro v hv i; simp only [UFormula.sat]; rw [h v hv, hτ]

theorem rel_since {I : Interval} {φ ψ φ' ψ' : UFormula Voc} (hτ : σ₁.τ = σ₂.τ) (h : Rel σ₁ σ₂ φ ψ)
    (h' : Rel σ₁ σ₂ φ' ψ') : Rel σ₁ σ₂ (.since I φ φ') (.since I ψ ψ') := by
  intro v hv i; simp only [UFormula.sat]
  simp only [h v ((covers_mono hv Set.subset_union_left)), h' v ((covers_mono hv Set.subset_union_right)), hτ]

/-- An aggregation over related bodies with the same free variables. -/
theorem rel_agg {ys : List Voc.𝕍} {ω : Voc.Ω} {ss : List (Term Voc)} {gs : List Voc.𝕍} {φ ψ : UFormula Voc}
    (h : Rel σ₁ σ₂ φ ψ) (hfv : ψ.fv = φ.fv) : Rel σ₁ σ₂ (.agg ys ω ss gs φ) (.agg ys ω ss gs ψ) := by
  intro v _ i
  simp only [UFormula.sat]
  have hset : {v' : Val Voc | (∀ x, (v' x).isSome = true ↔ x ∈ ψ.fv) ∧ gs.map v' = gs.map v ∧ ψ.sat σ₁ v' i} =
      {v' | (∀ x, (v' x).isSome = true ↔ x ∈ φ.fv) ∧ gs.map v' = gs.map v ∧ φ.sat σ₂ v' i} := by
    ext v'
    simp only [Set.mem_setOf_eq, hfv]
    constructor
    · rintro ⟨hd, hg, hs⟩; exact ⟨hd, hg, (h v' (fun x hx => (hd x).2 hx) i).1 hs⟩
    · rintro ⟨hd, hg, hs⟩; exact ⟨hd, hg, (h v' (fun x hx => (hd x).2 hx) i).2 hs⟩
  rw [hset]

theorem rel_until {I : Interval} {φ ψ φ' ψ' : UFormula Voc} (hτ : σ₁.τ = σ₂.τ) (h : Rel σ₁ σ₂ φ ψ)
    (h' : Rel σ₁ σ₂ φ' ψ') : Rel σ₁ σ₂ (.«until» I φ φ') (.«until» I ψ ψ') := by
  intro v hv i; simp only [UFormula.sat]
  simp only [h v ((covers_mono hv Set.subset_union_left)), h' v ((covers_mono hv Set.subset_union_right)), hτ]

theorem rel_exB : ∀ (B : List Voc.𝕍) {φ ψ : UFormula Voc}, Rel σ₁ σ₂ φ ψ → Rel σ₁ σ₂ (exB B φ) (exB B ψ)
  | [], _, _, h => h
  | x :: B, _, _, h => by rw [exB_cons, exB_cons]; exact rel_ex x (rel_exB B h)

/-- `Rel` and an equivalence. -/
theorem rel_equiv {φ φ' ψ : UFormula Voc} (he : ∀ v i, φ'.sat σ₂ v i ↔ φ.sat σ₂ v i) (hfv : φ'.fv = φ.fv)
    (h : Rel σ₁ σ₂ φ' ψ) : Rel σ₁ σ₂ φ ψ := by
  intro v hv i; rw [h v (hfv ▸ hv) i, he]

end

/-- **Widening**: what a part of the formula gives on its lets `K`, it gives on a let list `L`
    that has `K` as a sublist, when the names of `L` are distinct and not free in the part, and no
    event has them. -/
theorem rel_widen {K L : List (LetB Voc)} (hKL : K.Sublist L) (hnd : (L.map (·.1)).Nodup) {F : Set Voc.ℰ}
    (hF : ∀ e ∈ F, e ∉ lnames L) {φ ψ : UFormula Voc} (hwf : WfL F K) (hn : ψ.names ⊆ F ∪ lnames K)
    {X X' : Set Voc.ℰ} (hX : X ⊆ X')
    (h : ∀ σ, NoEv σ (lnames K ∪ X) → Rel (extL K σ) σ φ ψ) :
    ∀ σ, NoEv σ (lnames L ∪ X') → Rel (extL L σ) σ φ ψ := by
  intro σ hno v hv i
  have hsub : lnames K ⊆ lnames L := fun e he => by
    simp only [lnames, Set.mem_setOf_eq, List.mem_map] at he ⊢
    obtain ⟨b, hb, rfl⟩ := he; exact ⟨b, hKL.subset hb, rfl⟩
  rw [(sub_agree hKL hnd (hno.mono Set.subset_union_left) hF hwf).sat ψ hn v i]
  exact h σ (hno.mono (Set.union_subset_union hsub hX)) v hv i

end EnfflashVerified.Front
