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

end EnfflashVerified.Front
