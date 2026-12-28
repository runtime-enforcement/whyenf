/-
  **Structures extended by lets** (for `pullLets`): `extL L σ` is `σ` extended by the lets `L` in
  turn, so `let L in ψ` holds on `σ` iff `ψ` holds on `extL L σ` (`letins_sat`). Two structures
  that agree on the names `G` still agree on `G` and the names of `K` once both are extended by
  lets `K` whose bodies use only `G` and the lets before them (`ext_agree`); and extending by a list
  `L` or by a sublist `K` of it agrees on the free names and those of `K` (`sub_agree`).
-/
import Proof.Logic.Agree
import Proof.Logic.LetChain

namespace EnfflashVerified.Front
open Draft (Vocabulary Term Formula Str Interval)
open Logic

variable {Voc : Vocabulary}

/-- `σ` extended by the lets `L`, the first first. -/
def extL : List (LetB Voc) → Str Voc → Str Voc
  | [], σ => σ
  | (e, xs, B) :: L, σ => extL L (σ.extend e xs (fun v j => B.sat σ v j))

theorem letins_sat : ∀ (L : List (LetB Voc)) (ψ : UFormula Voc) (σ : Str Voc) (v : Voc.𝕍 → Voc.𝔻) (i : ℕ),
    (letins L ψ).sat σ v i ↔ ψ.sat (extL L σ) v i
  | [], _, _, _, _ => Iff.rfl
  | (e, xs, B) :: L, ψ, σ, v, i => by
    simp only [letins, Formula.sat, extL]; exact letins_sat L ψ _ v i

theorem extL_append : ∀ (L1 L2 : List (LetB Voc)) (σ : Str Voc),
    extL (L1 ++ L2) σ = extL L2 (extL L1 σ)
  | [], _, _ => rfl
  | (e, xs, B) :: L1, L2, σ => by simp only [List.cons_append, extL]; exact extL_append L1 L2 _

theorem extL_τ : ∀ (L : List (LetB Voc)) (σ : Str Voc), (extL L σ).τ = σ.τ
  | [], _ => rfl
  | (e, xs, B) :: L, σ => by simp only [extL]; rw [extL_τ L _]; rfl

/-- The names of the lets. -/
def lnames (L : List (LetB Voc)) : Set Voc.ℰ := {e | e ∈ L.map (·.1)}

/-- Events of names not of the lets are untouched. -/
theorem extL_other : ∀ (L : List (LetB Voc)) (σ : Str Voc) (j : ℕ) (ev : Voc.ℰ × List Voc.𝔻),
    ev.1 ∉ lnames L → (ev ∈ (extL L σ).D j ↔ ev ∈ σ.D j)
  | [], _, _, _, _ => Iff.rfl
  | (e, xs, B) :: L, σ, j, ev, h => by
    simp only [lnames, List.map_cons, List.mem_cons, Set.mem_setOf_eq, not_or] at h
    simp only [extL]
    rw [extL_other L _ j ev h.2]
    simp only [Str.extend, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (h' | ⟨v', rfl, -⟩)
      · exact h'
      · exact absurd rfl h.1
    · exact .inl

/-- Two structures agree on the names `G`. -/
abbrev Agree (σ₁ σ₂ : Str Voc) (G : Set Voc.ℰ) : Prop := σ₁.Agree σ₂ G

theorem Agree.sat {σ₁ σ₂ : Str Voc} {G : Set Voc.ℰ} (h : Agree σ₁ σ₂ G) (φ : UFormula Voc)
    (hφ : φ.names ⊆ G) (v : Voc.𝕍 → Voc.𝔻) (i : ℕ) : φ.sat σ₁ v i ↔ φ.sat σ₂ v i :=
  sat_agree φ σ₁ σ₂ G h.1 h.2 hφ v i

theorem Agree.mono {σ₁ σ₂ : Str Voc} {G G' : Set Voc.ℰ} (h : Agree σ₁ σ₂ G) (hG : G' ⊆ G) :
    Agree σ₁ σ₂ G' := ⟨h.1, fun i ev he => h.2 i ev (hG he)⟩

theorem Agree.symm {σ₁ σ₂ : Str Voc} {G : Set Voc.ℰ} (h : Agree σ₁ σ₂ G) : Agree σ₂ σ₁ G :=
  ⟨h.1.symm, fun i ev he => (h.2 i ev he).symm⟩

theorem Agree.trans {σ₁ σ₂ σ₃ : Str Voc} {G : Set Voc.ℰ} (h : Agree σ₁ σ₂ G) (h' : Agree σ₂ σ₃ G) :
    Agree σ₁ σ₃ G := ⟨h.1.trans h'.1, fun i ev he => (h.2 i ev he).trans (h'.2 i ev he)⟩

/-- The bodies of `K` use only the names `G` and those of the lets before them. -/
def WfL (G : Set Voc.ℰ) : List (LetB Voc) → Prop
  | [] => True
  | (e, _, B) :: K => B.names ⊆ G ∧ WfL (G ∪ {e}) K

theorem WfL.mono : ∀ {G G' : Set Voc.ℰ} {K : List (LetB Voc)}, G ⊆ G' → WfL G K → WfL G' K
  | _, _, [], _, _ => trivial
  | _, _, (e, _, B) :: K, hG, ⟨h1, h2⟩ => ⟨h1.trans hG, WfL.mono (Set.union_subset_union_left _ hG) h2⟩

theorem WfL.append : ∀ {G : Set Voc.ℰ} {K1 K2 : List (LetB Voc)}, WfL G K1 → WfL (G ∪ lnames K1) K2 →
    WfL G (K1 ++ K2)
  | G, [], K2, _, h2 => by simpa [lnames] using h2
  | G, (e, _, B) :: K1, K2, ⟨h1, h1'⟩, h2 => by
    refine ⟨h1, WfL.append h1' (WfL.mono ?_ h2)⟩
    intro x hx
    simp only [lnames, List.map_cons, List.mem_cons, Set.mem_union, Set.mem_setOf_eq,
      Set.mem_singleton_iff] at hx ⊢
    tauto

theorem extend_agree {σ₁ σ₂ : Str Voc} {G : Set Voc.ℰ} (h : Agree σ₁ σ₂ G) (e : Voc.ℰ)
    (xs : List Voc.𝕍) (B : UFormula Voc) (hB : B.names ⊆ G) :
    Agree (σ₁.extend e xs (fun v j => B.sat σ₁ v j)) (σ₂.extend e xs (fun v j => B.sat σ₂ v j)) G := by
  refine ⟨h.1, fun i ev hev => ?_⟩
  simp only [Str.extend, Set.mem_union, Set.mem_setOf_eq]
  have hs : ∀ v', B.sat σ₁ v' i ↔ B.sat σ₂ v' i := fun v' => h.sat B hB v' i
  rw [h.2 i ev hev]
  constructor
  · rintro (h' | ⟨v', h1, h4⟩)
    · exact .inl h'
    · exact .inr ⟨v', h1, (hs v').1 h4⟩
  · rintro (h' | ⟨v', h1, h4⟩)
    · exact .inl h'
    · exact .inr ⟨v', h1, (hs v').2 h4⟩

/-- **Extending by the same lets keeps agreement**, on the names the bodies use and the lets'. -/
theorem ext_agree : ∀ {σ₁ σ₂ : Str Voc} {G : Set Voc.ℰ} (K : List (LetB Voc)),
    Agree σ₁ σ₂ (G ∪ lnames K) → WfL G K → Agree (extL K σ₁) (extL K σ₂) (G ∪ lnames K)
  | _, _, _, [], h, _ => h
  | σ₁, σ₂, G, (e, xs, B) :: K, h, ⟨hB, hK⟩ => by
    simp only [extL]
    have e1 : G ∪ lnames ((e, xs, B) :: K) = (G ∪ {e}) ∪ lnames K := by
      ext x; simp only [lnames, List.map_cons, List.mem_cons, Set.mem_union, Set.mem_setOf_eq,
        Set.mem_singleton_iff]; tauto
    rw [e1] at h ⊢
    refine ext_agree K (extend_agree h e xs B (hB.trans fun x hx => .inl (.inl hx))) hK

/-- No event has a name of `E`. -/
def NoEv (σ : Str Voc) (E : Set Voc.ℰ) : Prop := ∀ j, ∀ ev ∈ σ.D j, ev.1 ∉ E

theorem NoEv.mono {σ : Str Voc} {E E' : Set Voc.ℰ} (h : NoEv σ E) (hs : E' ⊆ E) : NoEv σ E' :=
  fun j ev hev he => h j ev hev (hs he)

theorem noEv_extend {σ : Str Voc} {E : Set Voc.ℰ} (h : NoEv σ E) (e : Voc.ℰ) (he : e ∉ E)
    (xs : List Voc.𝕍) (P : (Voc.𝕍 → Voc.𝔻) → ℕ → Prop) : NoEv (σ.extend e xs P) E := by
  intro j ev hev
  simp only [Str.extend, Set.mem_union, Set.mem_setOf_eq] at hev
  rcases hev with hev | ⟨v', rfl, -⟩
  · exact h j ev hev
  · exact he

theorem noEv_extL : ∀ (L : List (LetB Voc)) {σ : Str Voc} {E : Set Voc.ℰ}, NoEv σ E →
    (∀ e ∈ lnames L, e ∉ E) → NoEv (extL L σ) E
  | [], _, _, h, _ => h
  | (e, xs, B) :: L, σ, E, h, hL => by
    simp only [extL]
    exact noEv_extL L (noEv_extend h e (hL e (by simp [lnames])) xs _)
      (fun x hx => hL x (by simp only [lnames, List.map_cons, List.mem_cons, Set.mem_setOf_eq] at hx ⊢; exact .inr hx))

/-- Two structures without events of the names `E` agree on `E`. -/
theorem agree_noEv {σ₁ σ₂ : Str Voc} {E : Set Voc.ℰ} (hτ : σ₁.τ = σ₂.τ) (h1 : NoEv σ₁ E)
    (h2 : NoEv σ₂ E) : Agree σ₁ σ₂ E :=
  ⟨hτ, fun i ev he => ⟨fun h => absurd he (h1 i ev h), fun h => absurd he (h2 i ev h)⟩⟩

/-- `σ` and `σ` extended by `L` agree on names not of `L`. -/
theorem agree_extL (L : List (LetB Voc)) (σ : Str Voc) (G : Set Voc.ℰ)
    (hG : ∀ e ∈ G, e ∉ lnames L) : Agree (extL L σ) σ G :=
  ⟨extL_τ L σ, fun i ev he => extL_other L σ i ev (hG _ he)⟩

theorem lnames_append (L1 L2 : List (LetB Voc)) : lnames (L1 ++ L2) = lnames L1 ∪ lnames L2 := by
  ext x; simp [lnames]

/-- **Extending by a list or by a sublist of it agrees** on the free names `F` and those of the
    sublist, when no event has a let's name, the names are distinct and not free, and the
    sublist's bodies use only the free names and its lets before them. -/
theorem sub_agree : ∀ {K L : List (LetB Voc)} (_ : K.Sublist L) {σ : Str Voc} {F : Set Voc.ℰ},
    (L.map (·.1)).Nodup → NoEv σ (lnames L) → (∀ e ∈ F, e ∉ lnames L) → WfL F K →
    Agree (extL L σ) (extL K σ) (F ∪ lnames K)
  | _, _, .slnil, σ, F, _, _, _, _ => ⟨rfl, fun _ _ _ => Iff.rfl⟩
  | K, (e, xs, B) :: L, .cons _ hKL, σ, F, hnd, hno, hF, hK => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [extL]
    let σe := σ.extend e xs (fun v j => B.sat σ v j)
    have heL : e ∉ lnames L := hnd.1
    have hno' : NoEv σe (lnames L) := noEv_extend (fun j ev hev h => hno j ev hev (by
      simp only [lnames, List.map_cons, List.mem_cons, Set.mem_setOf_eq] at h ⊢; exact .inr h)) e heL xs _
    have hF' : ∀ x ∈ F, x ∉ lnames L := fun x hx h => hF x hx (by
      simp only [lnames, List.map_cons, List.mem_cons, Set.mem_setOf_eq] at h ⊢; exact .inr h)
    have h1 := sub_agree hKL hnd.2 hno' hF' hK
    -- `σe` and `σ` agree on the free names and those of `K` (none is `e`)
    have hKn : ∀ x ∈ lnames K, x ∈ lnames L := fun x hx => by
      simp only [lnames, Set.mem_setOf_eq] at hx ⊢; exact (hKL.map _).subset hx
    have hag : Agree σe σ (F ∪ lnames K) := by
      refine ⟨rfl, fun i ev hev => ?_⟩
      simp only [σe, Str.extend, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro (h | ⟨v', he, -⟩)
        · exact h
        · exfalso
          replace he : ev.1 = e := congrArg Prod.fst he
          rcases hev with hev | hev
          · exact hF _ hev (by rw [he]; simp [lnames])
          · exact heL (he ▸ hKn _ hev)
      · exact .inl
    exact h1.trans (ext_agree K hag hK)
  | _, (e', xs, B) :: L, .cons₂ _ hKL, σ, F, hnd, hno, hF, ⟨hB, hK⟩ => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [extL]
    let σe := σ.extend e' xs (fun v j => B.sat σ v j)
    have heL : e' ∉ lnames L := hnd.1
    have hno' : NoEv σe (lnames L) := noEv_extend (fun j ev hev h => hno j ev hev (by
      simp only [lnames, List.map_cons, List.mem_cons, Set.mem_setOf_eq] at h ⊢; exact .inr h)) e' heL xs _
    have hF' : ∀ x ∈ F ∪ {e'}, x ∉ lnames L := by
      intro x hx h
      rcases hx with hx | hx
      · exact hF x hx (by simp only [lnames, List.map_cons, List.mem_cons, Set.mem_setOf_eq] at h ⊢; exact .inr h)
      · rw [Set.mem_singleton_iff] at hx; subst hx; exact heL h
    have h1 := sub_agree hKL hnd.2 hno' hF' hK
    have e1 : ∀ K : List (LetB Voc), F ∪ lnames ((e', xs, B) :: K) = (F ∪ {e'}) ∪ lnames K := by
      intro K; ext x; simp only [lnames, List.map_cons, List.mem_cons, Set.mem_union, Set.mem_setOf_eq,
        Set.mem_singleton_iff]; tauto
    rw [e1]; exact h1

/-- The values of the columns are the arguments of the let's event. -/
theorem eval_vars (v : Voc.𝕍 → Voc.𝔻) (xs : List Voc.𝕍) :
    (xs.map Term.var).map (Term.eval Voc v) = xs.map v := by
  rw [List.map_map]; exact List.map_congr_left fun x _ => by simp [Term.eval]

/-- **A lifted let**: its event at the valuation holds on the structure extended by the lets iff
    its body holds on the structure before it (the columns include the body's free variables). -/
theorem lift_sat (La : List (LetB Voc)) (E : Voc.ℰ) (xs : List Voc.𝕍) (B : UFormula Voc)
    (σ : Str Voc) (v : Voc.𝕍 → Voc.𝔻) (i : ℕ) (hE : E ∉ lnames La) (hσ : NoEv σ {E})
    (hB : B.fv ⊆ {x | x ∈ xs}) :
    (Formula.pred E (xs.map Term.var) : UFormula Voc).sat (extL (La ++ [(E, xs, B)]) σ) v i ↔
      B.sat (extL La σ) v i := by
  rw [extL_append]
  simp only [extL, Formula.sat, Str.extend, Set.mem_union, Set.mem_setOf_eq]
  rw [eval_vars]
  constructor
  · rintro (hev | ⟨v', he, hs⟩)
    · rw [extL_other La σ i _ hE] at hev
      exact absurd rfl (hσ i _ hev)
    · have hmap : xs.map v' = xs.map v := (congrArg Prod.snd he).symm
      exact (Mean.sat_congr B _ v' v i fun y hy => List.map_inj_left.1 hmap y (hB hy)).1 hs
  · intro hs; exact .inr ⟨v, rfl, hs⟩

end EnfflashVerified.Front
