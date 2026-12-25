/-
  **Quantifiers** (for `pushQuants`): prefixes of quantifiers (`qU`), their negation (`neg_qU`),
  blocks of existentials (`exB_sat`: some variant of the valuation on the block), and
  **mini-scoping** (`minis_conj`, `minis_disj`): `∃B. φ₁ ∧ … ∧ φₙ ≡ ∃B₂. (∃O₁. φ₁) ∧ … ∧ (∃Oₙ. φₙ)`
  when each variable of `B` free in `φₖ` is in `B₂` or `Oₖ`, and a variable of `Oₖ` is free in no
  other `φⱼ`.
-/
import Proof.Front.Equiv
import Proof.FormMean

namespace EnfflashVerified.Front
open Paper Classical

variable {Voc : Vocabulary}

/-- `∀x. φ` if `b`, `∃x. φ` otherwise. -/
def quant (b : Bool) (x : Voc.𝕍) (φ : UFormula Voc) : UFormula Voc :=
  if b then .neg (.ex x (.neg φ)) else .ex x φ

/-- The prefix `qs` (outermost first). -/
def qU : List (Bool × Voc.𝕍) → UFormula Voc → UFormula Voc
  | [], φ => φ
  | (b, x) :: qs, φ => quant b x (qU qs φ)

def negq (qs : List (Bool × Voc.𝕍)) : List (Bool × Voc.𝕍) := qs.map fun (b, x) => (!b, x)

theorem qU_append : ∀ (qs rs : List (Bool × Voc.𝕍)) (φ : UFormula Voc), qU (qs ++ rs) φ = qU qs (qU rs φ)
  | [], _, _ => rfl
  | (b, x) :: qs, rs, φ => by simp only [List.cons_append, qU, qU_append qs rs φ]

theorem quant_congr (b : Bool) (x : Voc.𝕍) {φ ψ : UFormula Voc} (h : Equiv φ ψ) :
    Equiv (quant b x φ) (quant b x ψ) := by
  cases b
  · exact Equiv.ex x h
  · exact (Equiv.ex x h.neg).neg

theorem qU_congr : ∀ (qs : List (Bool × Voc.𝕍)) {φ ψ : UFormula Voc}, Equiv φ ψ → Equiv (qU qs φ) (qU qs ψ)
  | [], _, _, h => h
  | (b, x) :: qs, _, _, h => quant_congr b x (qU_congr qs h)

theorem neg_qU : ∀ (qs : List (Bool × Voc.𝕍)) (φ : UFormula Voc), Equiv (.neg (qU (negq qs) φ)) (qU qs (.neg φ))
  | [], φ => Equiv.refl _
  | (b, x) :: qs, φ => by
    have ih := neg_qU qs φ
    cases b
    · show Equiv (.neg (.neg (.ex x (.neg (qU (negq qs) φ))))) (.ex x (qU qs (.neg φ)))
      exact (neg_neg _).trans (Equiv.ex x ih)
    · show Equiv (.neg (.ex x (qU (negq qs) φ))) (.neg (.ex x (.neg (qU qs (.neg φ)))))
      exact (Equiv.ex x ((neg_neg _).symm.trans ih.neg)).neg

theorem fv_quant (b : Bool) (x : Voc.𝕍) (φ : UFormula Voc) : (quant b x φ).fv = φ.fv \ {x} := by
  cases b <;> rfl

theorem fv_qU : ∀ (qs : List (Bool × Voc.𝕍)) (φ : UFormula Voc), (qU qs φ).fv = φ.fv \ {x | ∃ b, (b, x) ∈ qs}
  | [], φ => by simp [qU]
  | (b, x) :: qs, φ => by
    simp only [qU, fv_quant, fv_qU qs φ]
    ext y; simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun ⟨b', h⟩ => h.elim (fun h => h3 h.2) (fun h => h2 ⟨b', h⟩)⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun ⟨b', h⟩ => h2 ⟨b', .inr h⟩⟩, fun h => h2 ⟨b, .inl ⟨rfl, h⟩⟩⟩

/-- `w` is `v` but on `B`, where it has values. -/
def Var (B : List Voc.𝕍) (v w : Val Voc) : Prop := (∀ y, y ∉ B → w y = v y) ∧ ∀ y ∈ B, (w y).isSome

/-- `∃B. φ`. -/
def exB (B : List Voc.𝕍) (φ : UFormula Voc) : UFormula Voc := qU (B.map (false, ·)) φ

theorem exB_cons (x : Voc.𝕍) (B : List Voc.𝕍) (φ : UFormula Voc) : exB (x :: B) φ = .ex x (exB B φ) := rfl

theorem exB_sat : ∀ (B : List Voc.𝕍) (φ : UFormula Voc) (σ : Str Voc.toSignature) (v : Val Voc) (i : ℕ),
    (exB B φ).sat σ v i ↔ ∃ w, Var B v w ∧ φ.sat σ w i
  | [], φ, σ, v, i => by
    constructor
    · intro h; exact ⟨v, ⟨fun _ _ => rfl, fun _ h => by cases h⟩, h⟩
    · rintro ⟨w, ⟨h1, -⟩, h⟩
      have : w = v := funext fun y => h1 y (by simp)
      subst this; exact h
  | x :: B, φ, σ, v, i => by
    rw [exB_cons]
    simp only [UFormula.sat, exB_sat B φ σ _ i]
    constructor
    · rintro ⟨d, w, ⟨h1, h2⟩, h⟩
      refine ⟨w, ⟨fun y hy => ?_, fun y hy => ?_⟩, h⟩
      · have hyx : y ≠ x := fun e => hy (e ▸ List.mem_cons_self)
        rw [h1 y (fun h => hy (List.mem_cons_of_mem _ h))]
        simp [Val.upd, Function.update_of_ne hyx]
      · rcases List.mem_cons.1 hy with rfl | hy
        · by_cases hB : y ∈ B
          · exact h2 y hB
          · rw [h1 y hB]; simp [Val.upd]
        · exact h2 y hy
    · rintro ⟨w, ⟨h1, h2⟩, h⟩
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (h2 x List.mem_cons_self)
      refine ⟨d, w, ⟨fun y hy => ?_, fun y hy => h2 y (List.mem_cons_of_mem _ hy)⟩, h⟩
      by_cases hyx : y = x
      · subst hyx; simp [Val.upd, hd]
      · rw [h1 y (by simp [hyx, hy])]; simp [Val.upd, Function.update_of_ne hyx]

theorem fv_exB (B : List Voc.𝕍) (φ : UFormula Voc) : (exB B φ).fv = φ.fv \ {x | x ∈ B} := by
  rw [exB, fv_qU]; ext y; simp

/-- `φ₁ ∧ … ∧ φₙ`, as the spec writes it. -/
def conjU : List (UFormula Voc) → UFormula Voc
  | [] => .top
  | [φ] => φ
  | φ :: ψ :: φs => .and φ (conjU (ψ :: φs))

/-- `φ₁ ∨ … ∨ φₙ`, as the spec writes it. -/
def disjU : List (UFormula Voc) → UFormula Voc
  | [] => .neg .top
  | [φ] => φ
  | φ :: ψ :: φs => .neg (.and (.neg φ) (.neg (disjU (ψ :: φs))))

theorem conjU_sat : ∀ (φs : List (UFormula Voc)) (σ : Str Voc.toSignature) (v : Val Voc) (i : ℕ),
    (conjU φs).sat σ v i ↔ ∀ φ ∈ φs, φ.sat σ v i
  | [], _, _, _ => by simp [conjU, UFormula.sat]
  | [φ], _, _, _ => by simp [conjU]
  | φ :: ψ :: φs, σ, v, i => by
    simp only [conjU, UFormula.sat]
    rw [conjU_sat (ψ :: φs)]
    simp

theorem disjU_sat : ∀ (φs : List (UFormula Voc)) (σ : Str Voc.toSignature) (v : Val Voc) (i : ℕ),
    (disjU φs).sat σ v i ↔ ∃ φ ∈ φs, φ.sat σ v i
  | [], _, _, _ => by simp [disjU, UFormula.sat]
  | [φ], _, _, _ => by simp [disjU]
  | φ :: ψ :: φs, σ, v, i => by
    simp only [disjU, UFormula.sat]
    rw [disjU_sat (ψ :: φs)]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · intro h; by_contra hc; exact h ⟨fun h1 => hc (.inl h1), fun h2 => hc (.inr h2)⟩
    · rintro (h | h) ⟨h1, h2⟩
      · exact h1 h
      · exact h2 h

theorem fv_conjU : ∀ (φs : List (UFormula Voc)), (conjU φs).fv = {y | ∃ φ ∈ φs, y ∈ φ.fv}
  | [] => by simp [conjU, UFormula.fv]
  | [φ] => by simp [conjU]
  | φ :: ψ :: φs => by
    simp only [conjU, UFormula.fv, fv_conjU (ψ :: φs)]
    ext y; simp

theorem fv_disjU : ∀ (φs : List (UFormula Voc)), (disjU φs).fv = {y | ∃ φ ∈ φs, y ∈ φ.fv}
  | [] => by simp [disjU, UFormula.fv]
  | [φ] => by simp [disjU]
  | φ :: ψ :: φs => by
    simp only [disjU, UFormula.fv, fv_disjU (ψ :: φs)]
    ext y; simp

section minis
variable (B B2 : List Voc.𝕍) (ps : List (List Voc.𝕍 × UFormula Voc))
  (h1 : ∀ p ∈ ps, ∀ y ∈ p.2.fv, y ∈ B → y ∈ B2 ∨ y ∈ p.1)
  (h2 : ∀ p ∈ ps, ∀ p' ∈ ps, p ≠ p' → ∀ y ∈ p.1, y ∉ p'.2.fv)
  (h4 : ∀ y ∈ B2, y ∈ B) (h5 : ∀ p ∈ ps, ∀ y ∈ p.1, y ∈ B)

include h1 h4 h5 in
theorem minis_fv : (exB B (conjU (ps.map (·.2)))).fv = (exB B2 (conjU (ps.map fun p => exB p.1 p.2))).fv := by
  simp only [fv_exB, fv_conjU, List.mem_map]
  ext y
  simp only [Set.mem_diff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨_, ⟨p, hp, rfl⟩, hy⟩, hB⟩
    exact ⟨⟨_, ⟨p, hp, rfl⟩, by rw [fv_exB]; exact ⟨hy, fun h => hB (h5 p hp y h)⟩⟩, fun h => hB (h4 y h)⟩
  · rintro ⟨⟨_, ⟨p, hp, rfl⟩, hy⟩, hB2⟩
    rw [fv_exB] at hy
    refine ⟨⟨_, ⟨p, hp, rfl⟩, hy.1⟩, fun hB => ?_⟩
    rcases h1 p hp y hy.1 hB with h | h
    · exact hB2 h
    · exact hy.2 h

include h1 h4 h5 in
/-- From a model of the left side, one of the right side, conjunct by conjunct. -/
theorem minis_left {σ : Str Voc.toSignature} {v w : Val Voc} {i : ℕ} (hw : Var B v w) :
    ∃ w1, Var B2 v w1 ∧ ∀ p ∈ ps, p.2.sat σ w i → (exB p.1 p.2).sat σ w1 i := by
  refine ⟨fun y => if y ∈ B2 then w y else v y, ⟨fun y hy => by simp [hy], fun y hy => by
    simp only [hy, if_true]; exact hw.2 y (h4 y hy)⟩, fun p hp hs => ?_⟩
  rw [exB_sat]
  refine ⟨fun y => if y ∈ p.1 then w y else (if y ∈ B2 then w y else v y),
    ⟨fun y hy => by simp [hy], fun y hy => by simp only [hy, if_true]; exact hw.2 y (h5 p hp y hy)⟩, ?_⟩
  refine (Mean.sat_congr p.2 σ _ _ i fun y hy => ?_).1 hs
  by_cases hp1 : y ∈ p.1
  · simp [hp1]
  · simp only [hp1, if_false]
    by_cases hb : y ∈ B2
    · simp [hb]
    · simp only [hb, if_false]
      by_cases hB : y ∈ B
      · rcases h1 p hp y hy hB with h | h
        · exact absurd h hb
        · exact absurd h hp1
      · exact hw.1 y hB

include h1 h2 h4 h5 in
theorem minis_conj [Nonempty Voc.𝔻] :
    Equiv (exB B (conjU (ps.map (·.2)))) (exB B2 (conjU (ps.map fun p => exB p.1 p.2))) := by
  refine ⟨minis_fv B B2 ps h1 h4 h5, fun σ v i => ?_⟩
  rw [exB_sat, exB_sat]
  constructor
  · rintro ⟨w, hw, hs⟩
    rw [conjU_sat] at hs
    obtain ⟨w1, hw1, hP⟩ := minis_left B B2 ps h1 h4 h5 (σ := σ) (i := i) hw
    refine ⟨w1, hw1, ?_⟩
    rw [conjU_sat]
    simp only [List.mem_map]
    rintro _ ⟨p, hp, rfl⟩
    exact hP p hp (hs _ (List.mem_map_of_mem hp))
  · rintro ⟨w1, hw1, hs⟩
    rw [conjU_sat] at hs
    have hW : ∀ p ∈ ps, ∃ w2, Var p.1 w1 w2 ∧ p.2.sat σ w2 i := fun p hp =>
      (exB_sat p.1 p.2 σ w1 i).1 (hs _ (List.mem_map_of_mem (f := fun p => exB p.1 p.2) hp))
    let d0 : Voc.𝔻 := Classical.arbitrary _
    let W : ∀ p, p ∈ ps → Val Voc := fun p hp => (hW p hp).choose
    let w : Val Voc := fun y =>
      if h : ∃ p ∈ ps, y ∈ p.1 then W h.choose h.choose_spec.1 y
      else if y ∈ B ∧ y ∉ B2 then some d0 else w1 y
    refine ⟨w, ⟨fun y hy => ?_, fun y hy => ?_⟩, ?_⟩
    · have hn : ¬ ∃ p ∈ ps, y ∈ p.1 := fun ⟨p, hp, h⟩ => hy (h5 p hp y h)
      simp only [w, hn, dif_neg, not_false_eq_true, hy, false_and, if_false]
      exact hw1.1 y (fun h => hy (h4 y h))
    · simp only [w]
      split
      · rename_i h
        exact (hW _ h.choose_spec.1).choose_spec.1.2 y h.choose_spec.2
      · split
        · rfl
        · rename_i _ h'
          have : y ∈ B2 := by by_contra hb; exact h' ⟨hy, hb⟩
          exact hw1.2 y this
    · rw [conjU_sat]
      simp only [List.mem_map]
      rintro _ ⟨p, hp, rfl⟩
      have hs2 := (hW p hp).choose_spec
      refine (Mean.sat_congr p.2 σ _ _ i fun y hy => ?_).2 hs2.2
      simp only [w]
      split
      · rename_i h
        by_cases hpe : h.choose = p
        · have : W h.choose h.choose_spec.1 = W p hp := by subst hpe; rfl
          rw [this]
        · exact absurd hy (h2 _ h.choose_spec.1 p hp hpe y h.choose_spec.2)
      · rename_i h
        have hp1 : y ∉ p.1 := fun hy1 => h ⟨p, hp, hy1⟩
        rw [hs2.1.1 y hp1]
        split
        · rename_i hb
          rcases h1 p hp y hy hb.1 with h' | h'
          · exact absurd h' hb.2
          · exact absurd h' hp1
        · rfl

include h1 h4 h5 in
theorem minis_disj [Nonempty Voc.𝔻] :
    Equiv (exB B (disjU (ps.map (·.2)))) (exB B2 (disjU (ps.map fun p => exB p.1 p.2))) := by
  refine ⟨?_, fun σ v i => ?_⟩
  · have := minis_fv B B2 ps h1 h4 h5
    simp only [fv_exB, fv_conjU, fv_disjU] at this ⊢
    exact this
  rw [exB_sat, exB_sat]
  constructor
  · rintro ⟨w, hw, hs⟩
    rw [disjU_sat] at hs
    obtain ⟨_, ⟨p, hp, rfl⟩, hs⟩ := by simpa only [List.mem_map] using hs
    obtain ⟨w1, hw1, hp'⟩ := minis_left B B2 ps h1 h4 h5 (σ := σ) (i := i) hw
    refine ⟨w1, hw1, ?_⟩
    rw [disjU_sat]
    exact ⟨_, List.mem_map_of_mem (f := fun p => exB p.1 p.2) hp, hp' p hp hs⟩
  · rintro ⟨w1, hw1, hs⟩
    rw [disjU_sat] at hs
    obtain ⟨_, ⟨p, hp, rfl⟩, hs⟩ := by simpa only [List.mem_map] using hs
    obtain ⟨w2, hw2, hs2⟩ := (exB_sat p.1 p.2 σ w1 i).1 hs
    let d0 : Voc.𝔻 := Classical.arbitrary _
    let w : Val Voc := fun y => if y ∈ p.1 then w2 y else if y ∈ B ∧ y ∉ B2 then some d0 else w1 y
    refine ⟨w, ⟨fun y hy => ?_, fun y hy => ?_⟩, ?_⟩
    · have hp1 : y ∉ p.1 := fun h => hy (h5 p hp y h)
      simp only [w, hp1, if_false, hy, false_and]
      exact hw1.1 y (fun h => hy (h4 y h))
    · simp only [w]
      split
      · exact hw2.2 y ‹_›
      · split
        · rfl
        · rename_i _ h'
          have : y ∈ B2 := by by_contra hb; exact h' ⟨hy, hb⟩
          exact hw1.2 y this
    · rw [disjU_sat]
      refine ⟨p.2, List.mem_map_of_mem hp, (Mean.sat_congr p.2 σ _ _ i fun y hy => ?_).2 hs2⟩
      simp only [w]
      split
      · rfl
      · rename_i hp1
        rw [hw2.1 y hp1]
        split
        · rename_i hb
          rcases h1 p hp y hy hb.1 with h' | h'
          · exact absurd h' hb.2
          · exact absurd h' hp1
        · rfl

end minis

/-- `∀B. φ`. -/
def allB (B : List Voc.𝕍) (φ : UFormula Voc) : UFormula Voc := qU (B.map (true, ·)) φ

theorem negq_all (B : List Voc.𝕍) : negq (B.map (true, ·)) = B.map (false, ·) := by
  simp [negq, Function.comp_def]

theorem allB_eq (B : List Voc.𝕍) (φ : UFormula Voc) : Equiv (allB B φ) (.neg (exB B (.neg φ))) := by
  have h := neg_qU (B.map (true, ·)) (.neg φ)
  rw [negq_all] at h
  exact (qU_congr _ (neg_neg φ).symm).trans h.symm

theorem conjU_congr : ∀ {φs ψs : List (UFormula Voc)}, List.Forall₂ Equiv φs ψs → Equiv (conjU φs) (conjU ψs)
  | [], [], _ => Equiv.refl _
  | [_], [_], .cons h .nil => h
  | _ :: _ :: _, _ :: _ :: _, .cons h hs => Equiv.and h (conjU_congr hs)
  | [_], _ :: _ :: _, .cons _ h => by cases h
  | _ :: _ :: _, [_], .cons _ h => by cases h

theorem disjU_congr : ∀ {φs ψs : List (UFormula Voc)}, List.Forall₂ Equiv φs ψs → Equiv (disjU φs) (disjU ψs)
  | [], [], _ => Equiv.refl _
  | [_], [_], .cons h .nil => h
  | _ :: _ :: _, _ :: _ :: _, .cons h hs => (Equiv.and h.neg (disjU_congr hs).neg).neg
  | [_], _ :: _ :: _, .cons _ h => by cases h
  | _ :: _ :: _, [_], .cons _ h => by cases h

theorem neg_conjU (φs : List (UFormula Voc)) : Equiv (.neg (conjU φs)) (disjU (φs.map .neg)) := by
  refine ⟨?_, fun σ v i => ?_⟩
  · show (conjU φs).fv = _
    rw [fv_conjU, fv_disjU]; ext y; simp [UFormula.fv]
  · simp only [UFormula.sat, conjU_sat, disjU_sat, List.mem_map]
    constructor
    · intro h; by_contra hc; exact h fun φ hφ => by_contra fun hn => hc ⟨_, ⟨φ, hφ, rfl⟩, hn⟩
    · rintro ⟨_, ⟨φ, hφ, rfl⟩, hn⟩ h; exact hn (h φ hφ)

theorem neg_disjU (φs : List (UFormula Voc)) : Equiv (.neg (disjU φs)) (conjU (φs.map .neg)) := by
  refine ⟨?_, fun σ v i => ?_⟩
  · show (disjU φs).fv = _
    rw [fv_conjU, fv_disjU]; ext y; simp [UFormula.fv]
  · simp only [UFormula.sat, conjU_sat, disjU_sat, List.mem_map]
    constructor
    · rintro h _ ⟨φ, hφ, rfl⟩ hs; exact h ⟨φ, hφ, hs⟩
    · rintro h ⟨φ, hφ, hs⟩; exact h _ ⟨φ, hφ, rfl⟩ hs

theorem forall₂_map {α : Type} {l : List α} {f g : α → UFormula Voc} (h : ∀ a ∈ l, Equiv (f a) (g a)) :
    List.Forall₂ Equiv (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

section minisAll
variable (B B2 : List Voc.𝕍) (ps : List (List Voc.𝕍 × UFormula Voc))
  (h1 : ∀ p ∈ ps, ∀ y ∈ p.2.fv, y ∈ B → y ∈ B2 ∨ y ∈ p.1)
  (h2 : ∀ p ∈ ps, ∀ p' ∈ ps, p ≠ p' → ∀ y ∈ p.1, y ∉ p'.2.fv)
  (h4 : ∀ y ∈ B2, y ∈ B) (h5 : ∀ p ∈ ps, ∀ y ∈ p.1, y ∈ B)

/-- The negated conjuncts. -/
def negPs (ps : List (List Voc.𝕍 × UFormula Voc)) : List (List Voc.𝕍 × UFormula Voc) :=
  ps.map fun p => (p.1, .neg p.2)

include h1 in
theorem negPs_h1 : ∀ p ∈ negPs ps, ∀ y ∈ p.2.fv, y ∈ B → y ∈ B2 ∨ y ∈ p.1 := by
  intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact h1 q hq

include h2 in
theorem negPs_h2 : ∀ p ∈ negPs ps, ∀ p' ∈ negPs ps, p ≠ p' → ∀ y ∈ p.1, y ∉ p'.2.fv := by
  intro p hp p' hp' hne
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hp'
  exact h2 q hq q' hq' (fun h => hne (h ▸ rfl))

include h5 in
theorem negPs_h5 : ∀ p ∈ negPs ps, ∀ y ∈ p.1, y ∈ B := by
  intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact h5 q hq

theorem exB_neg_all (O : List Voc.𝕍) (φ : UFormula Voc) : Equiv (exB O (.neg φ)) (.neg (allB O φ)) :=
  (neg_neg _).symm.trans (allB_eq O φ).symm.neg

include h1 h4 h5 in
theorem minis_conj_all [Nonempty Voc.𝔻] :
    Equiv (allB B (conjU (ps.map (·.2)))) (allB B2 (conjU (ps.map fun p => allB p.1 p.2))) := by
  have hd := minis_disj B B2 (negPs ps) (negPs_h1 B B2 ps h1) h4 (negPs_h5 B ps h5)
  have hA : (negPs ps).map (·.2) = (ps.map (·.2)).map .neg := by simp [negPs]
  have hC : List.Forall₂ Equiv ((negPs ps).map fun p => exB p.1 p.2)
      ((ps.map fun p => allB p.1 p.2).map .neg) := by
    simp only [negPs, List.map_map]
    exact forall₂_map fun p _ => exB_neg_all p.1 p.2
  rw [hA] at hd
  exact (allB_eq B _).trans ((qU_congr _ (neg_conjU _)).neg.trans (hd.neg.trans
    ((qU_congr _ ((disjU_congr hC).trans (neg_conjU _).symm)).neg.trans (allB_eq B2 _).symm)))

include h1 h2 h4 h5 in
theorem minis_disj_all [Nonempty Voc.𝔻] :
    Equiv (allB B (disjU (ps.map (·.2)))) (allB B2 (disjU (ps.map fun p => allB p.1 p.2))) := by
  have hd := minis_conj B B2 (negPs ps) (negPs_h1 B B2 ps h1) (negPs_h2 ps h2) h4 (negPs_h5 B ps h5)
  have hA : (negPs ps).map (·.2) = (ps.map (·.2)).map .neg := by simp [negPs]
  have hC : List.Forall₂ Equiv ((negPs ps).map fun p => exB p.1 p.2)
      ((ps.map fun p => allB p.1 p.2).map .neg) := by
    simp only [negPs, List.map_map]
    exact forall₂_map fun p _ => exB_neg_all p.1 p.2
  rw [hA] at hd
  exact (allB_eq B _).trans ((qU_congr _ (neg_disjU _)).neg.trans (hd.neg.trans
    ((qU_congr _ ((conjU_congr hC).trans (neg_disjU _).symm)).neg.trans (allB_eq B2 _).symm)))

end minisAll

/-- `∃B` commutes with `●_I`. -/
theorem exB_prev (B : List Voc.𝕍) (I : Interval) (φ : UFormula Voc) :
    Equiv (exB B (.prev I φ)) (.prev I (exB B φ)) := by
  refine ⟨by simp only [fv_exB, UFormula.fv], fun σ v i => ?_⟩
  simp only [exB_sat, UFormula.sat]
  constructor
  · rintro ⟨w, hw, h1, h2, h3⟩; exact ⟨h1, ⟨w, hw, h2⟩, h3⟩
  · rintro ⟨h1, ⟨w, hw, h2⟩, h3⟩; exact ⟨w, hw, h1, h2, h3⟩

/-- `∃B` commutes with `◆_I`. -/
theorem exB_once (B : List Voc.𝕍) (I : Interval) (φ : UFormula Voc) :
    Equiv (exB B (.since I .top φ)) (.since I .top (exB B φ)) := by
  refine ⟨by simp only [fv_exB, UFormula.fv, Set.empty_union], fun σ v i => ?_⟩
  simp only [exB_sat, UFormula.sat]
  constructor
  · rintro ⟨w, hw, j, hj, h1, h2, h3⟩; exact ⟨j, hj, h1, ⟨w, hw, h2⟩, h3⟩
  · rintro ⟨j, hj, h1, ⟨w, hw, h2⟩, h3⟩; exact ⟨w, hw, j, hj, h1, h2, h3⟩

theorem exB_congr (B : List Voc.𝕍) {φ ψ : UFormula Voc} (h : Equiv φ ψ) : Equiv (exB B φ) (exB B ψ) :=
  qU_congr _ h

theorem allB_congr (B : List Voc.𝕍) {φ ψ : UFormula Voc} (h : Equiv φ ψ) : Equiv (allB B φ) (allB B ψ) :=
  qU_congr _ h

/-- `∀B` commutes with `■_I`. -/
theorem allB_hist (B : List Voc.𝕍) (I : Interval) (φ : UFormula Voc) :
    Equiv (allB B (.neg (.since I .top (.neg φ)))) (.neg (.since I .top (.neg (allB B φ)))) :=
  (allB_eq B _).trans ((exB_congr B (neg_neg _)).trans ((exB_once B I _).trans
    (Equiv.since I (Equiv.refl _) ((neg_neg _).symm.trans (allB_eq B φ).symm.neg)))).neg

/-- `∃B. ∃O. φ ≡ ∃B. φ` if `O ⊆ B`. -/
theorem exB_exB (B O : List Voc.𝕍) (hO : ∀ y ∈ O, y ∈ B) (φ : UFormula Voc) :
    Equiv (exB B (exB O φ)) (exB B φ) := by
  refine ⟨?_, fun σ v i => ?_⟩
  · simp only [fv_exB]; ext y; simp only [Set.mem_diff, Set.mem_setOf_eq]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (hO y h)⟩, h2⟩⟩
  simp only [exB_sat]
  constructor
  · rintro ⟨w, hw, w2, hw2, h⟩
    refine ⟨w2, ⟨fun y hy => ?_, fun y hy => ?_⟩, h⟩
    · rw [hw2.1 y (fun h => hy (hO y h))]; exact hw.1 y hy
    · by_cases hy' : y ∈ O
      · exact hw2.2 y hy'
      · rw [hw2.1 y hy']; exact hw.2 y hy
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, w, ⟨fun _ _ => rfl, fun y hy => hw.2 y (hO y hy)⟩, h⟩

theorem allB_allB (B O : List Voc.𝕍) (hO : ∀ y ∈ O, y ∈ B) (φ : UFormula Voc) :
    Equiv (allB B (allB O φ)) (allB B φ) :=
  (allB_eq B _).trans ((exB_congr B (((allB_eq O φ).neg).trans (neg_neg _))).trans
    (exB_exB B O hO _)).neg |>.trans (allB_eq B φ).symm

/-- A quantifier over a variable that is not free is void. -/
theorem quant_void [Nonempty Voc.𝔻] (b : Bool) (x : Voc.𝕍) (φ : UFormula Voc) (hx : x ∉ φ.fv) :
    Equiv (quant b x φ) φ := by
  have hex : ∀ ψ : UFormula Voc, x ∉ ψ.fv → Equiv (.ex x ψ) ψ := fun ψ hψ => by
    refine ⟨?_, fun σ v i => ?_⟩
    · ext y; simp only [UFormula.fv, Set.mem_diff, Set.mem_singleton_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, fun e => hψ (e ▸ h)⟩⟩
    simp only [UFormula.sat]
    have hc : ∀ d, ψ.sat σ (v.upd x d) i ↔ ψ.sat σ v i := fun d =>
      Mean.sat_congr ψ σ _ _ i fun y hy => by
        simp [Val.upd, Function.update_of_ne (fun e : y = x => hψ (e ▸ hy))]
    exact ⟨fun ⟨d, h⟩ => (hc d).1 h, fun h => ⟨Classical.arbitrary _, (hc _).2 h⟩⟩
  cases b
  · exact hex φ hx
  · exact ((hex _ (by simpa [UFormula.fv] using hx)).neg).trans (neg_neg φ)

/-- Quantifiers commute with a let (its definition does not read the valuation). -/
theorem letin_quant (e : Voc.ℰ) (xs : List Voc.𝕍) (a : UFormula Voc) (b : Bool) (x : Voc.𝕍)
    (ψ : UFormula Voc) : Equiv (.letin e xs a (quant b x ψ)) (quant b x (.letin e xs a ψ)) := by
  cases b <;> exact ⟨rfl, fun _ _ _ => Iff.rfl⟩

theorem letin_qU (e : Voc.ℰ) (xs : List Voc.𝕍) (a : UFormula Voc) :
    ∀ (qs : List (Bool × Voc.𝕍)) (ψ : UFormula Voc), Equiv (.letin e xs a (qU qs ψ)) (qU qs (.letin e xs a ψ))
  | [], ψ => Equiv.refl _
  | (b, x) :: qs, ψ => (letin_quant e xs a b x _).trans (quant_congr b x (letin_qU e xs a qs ψ))

end EnfflashVerified.Front
