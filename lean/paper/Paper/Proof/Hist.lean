/-
  Histories, and what compiled triggers and lets compute on them.
-/
import Paper.Proof.Basic2

namespace Paper
open Draft (Signature Vocabulary Names Term Formula Interval Str Event DB DBOf Enforcer Val)
open EnfflashVerified.EfNew (Seq Trace runA)
open Draft (REv Tables)

open Classical

variable {Voc : Vocabulary}

theorem trigSem_top (S : Str Voc) (j : ℕ) (ψ : Formula Voc) :
    TrigSem S j [[]] ψ = {v | v.dom = ψ.fv ∧ ψ.sat S v.tot j} := rfl

theorem trigSem_ne (S : Str Voc) (j : ℕ) {π : GDisj Voc} (hπ : π ≠ [[]])
    (ψ : Formula Voc) :
    TrigSem S j π ψ =
      {v | (∃ κ ∈ π, v.dom = κ.toFormula.fv ∪ ψ.fv ∧ κ.toFormula.sat S v.tot j) ∧ ψ.sat S v.tot j} := by
  unfold TrigSem; split
  · exact absurd rfl hπ
  · rfl

/-- **Compiled guards.** If `Guards^m_X(Φ) = (π, ψ)` with `fv(Φ) ⊆ X`, the trigger
    `(π, ψ)` fires for exactly the valuations on `X` that satisfy `Φ`. -/
theorem trigSem_guards {m : Set Voc.ℰ} {X : Set Voc.𝕍} {Φ : Formula Voc} {π : GDisj Voc}
    {ψ : Formula Voc} (h : Guards m X Φ = some (π, ψ)) (hX : Φ.fv ⊆ X)
    (S : Str Voc) (j : ℕ) :
    TrigSem S j π ψ = {v | v.dom = X ∧ Φ.sat S v.tot j} := by
  have hg := Guards_spec h
  obtain ⟨hb, he⟩ := lemma_4_2 h
  have hfvψ : ψ.fv ⊆ X := hg.fv_filter.trans hX
  -- every disjunct has exactly the variables `X`
  have hκX : ∀ κ ∈ π, κ.toFormula.fv = X := by
    intro κ hκ
    refine le_antisymm ((hg.fv_sub κ hκ).trans hX) fun x hx => Binds.mem_fv (hb κ hκ x hx)
  by_cases hπ : π = [[]]
  · subst hπ
    have hX0 : X = ∅ := by
      rw [← hκX [] (by simp)]; simp [GConj.toFormula, Formula.fv]
    have hψ0 : ψ.fv = ∅ := Set.subset_eq_empty hfvψ hX0
    rw [trigSem_top]
    ext v
    simp only [Set.mem_setOf_eq, hψ0, hX0]
    refine and_congr_right fun _ => ?_
    have := he S v.tot j
    simp only [Formula.sat, sat_disj, sat_conj] at this
    rw [← this]; simp
  · rw [trigSem_ne S j hπ]
    ext v
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨κ, hκ, hd, hs⟩, hψ⟩
      refine ⟨by rw [hd, hκX κ hκ, Set.union_eq_left.2 hfvψ], (he S v.tot j).1 ⟨?_, hψ⟩⟩
      rw [sat_disj]; exact ⟨κ, hκ, hs⟩
    · rintro ⟨hd, hΦ⟩
      obtain ⟨hπ', hψ⟩ := (he S v.tot j).2 hΦ
      rw [sat_disj] at hπ'
      obtain ⟨κ, hκ, hs⟩ := hπ'
      exact ⟨⟨κ, hκ, by rw [hd, hκX κ hκ, Set.union_eq_left.2 hfvψ], hs⟩, hψ⟩

/-! ## Histories -/

/-- The structure of a history `H` (time-points `0 … |H|-1`) with current
    time-point `(τ, D)` at `|H|`, and no events afterwards. -/
noncomputable def strOf (H : List (ℕ × Set (REv Voc))) (τ : ℕ) (D : Set (REv Voc)) :
    Str Voc where
  τ := fun k => if h : k < H.length then H[k].1 else τ
  D := fun k => if h : k < H.length then H[k].2 else if k = H.length then D else ∅

section
variable (H : List (ℕ × Set (REv Voc))) (τ : ℕ) (D : Set (REv Voc))

theorem strOf_τ_lt {k : ℕ} (hk : k < H.length) : (strOf H τ D).τ k = H[k].1 := by
  simp [strOf, hk]
theorem strOf_D_lt {k : ℕ} (hk : k < H.length) : (strOf H τ D).D k = H[k].2 := by
  simp [strOf, hk]
theorem strOf_τ_len : (strOf H τ D).τ H.length = τ := by simp [strOf]
theorem strOf_D_len : (strOf H τ D).D H.length = D := by simp [strOf]

theorem strOf_past (τ' : ℕ) (D' : Set (REv Voc)) {m : ℕ} (hm : m < H.length) :
    PastAgree (strOf H τ D) (strOf H τ' D') m := by
  intro k hk
  rw [strOf_τ_lt H τ D (by omega), strOf_τ_lt H τ' D' (by omega), strOf_D_lt H τ D (by omega),
    strOf_D_lt H τ' D' (by omega)]
  exact ⟨rfl, rfl⟩

theorem strOf_snoc_past (τ' : ℕ) (D' : Set (REv Voc)) :
    PastAgree (strOf H τ D) (strOf (H ++ [(τ, D)]) τ' D') H.length := by
  intro k hk
  rcases Nat.lt_or_eq_of_le hk with hk | rfl
  · rw [strOf_τ_lt H τ D hk, strOf_τ_lt _ τ' D' (by simp; omega), strOf_D_lt H τ D hk,
      strOf_D_lt _ τ' D' (by simp; omega)]
    simp [List.getElem_append_left hk]
  · rw [strOf_τ_len, strOf_D_len, strOf_τ_lt _ τ' D' (by simp), strOf_D_lt _ τ' D' (by simp)]
    simp

end

/-- The tuples `r` such that `φ` holds at `m` for `x̄ ↦ r`. -/
def RowsAt (S : Str Voc) (m : ℕ) (φ : Formula Voc) (xs : List Voc.𝕍) :
    Set (List Voc.𝔻) :=
  {r | ∃ v : Voc.𝕍 → Voc.𝔻, xs.map v = r ∧ φ.sat S v m}

theorem RowsAt.congr {S S' : Str Voc} {m m' : ℕ} {φ φ' : Formula Voc}
    {xs : List Voc.𝕍} (h : ∀ v, φ.sat S v m ↔ φ'.sat S' v m') :
    RowsAt S m φ xs = RowsAt S' m' φ' xs := by
  ext r; simp only [RowsAt, Set.mem_setOf_eq, h]

/-- The content of the table of the let `d` after the history `H`. -/
def TabFor (ℒ : List (LetDef Voc)) (H : List (ℕ × Set (REv Voc))) (d : LetDef Voc) :
    Set (ℕ × List Voc.𝔻) :=
  match d.φ with
  | .since _ φl φr =>
    {tr | ∃ m < H.length, tr.1 = (strOf H 0 ∅).τ m ∧
      tr.2 ∈ RowsAt (applyLets ℒ (strOf H 0 ∅)) m φr d.xs ∧
      ∀ m', m < m' → m' < H.length → tr.2 ∈ RowsAt (applyLets ℒ (strOf H 0 ∅)) m' φl d.xs}
  | .prev _ φ =>
    {tr | ∃ m, m + 1 = H.length ∧ tr.1 = (strOf H 0 ∅).τ m ∧
      tr.2 ∈ RowsAt (applyLets ℒ (strOf H 0 ∅)) m φ d.xs}
  | _ => ∅

/-- The tables after the history `H`. -/
def TablesOf (ℒ : List (LetDef Voc)) (H : List (ℕ × Set (REv Voc))) : Tables Voc :=
  fun q => {tr | ∃ d ∈ ℒ, d.e = q ∧ tr ∈ TabFor ℒ H d}

theorem TablesOf_nil (ℒ : List (LetDef Voc)) : TablesOf ℒ [] = fun _ => ∅ := by
  funext q; ext tr
  simp only [TablesOf, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro d _ _
  unfold TabFor
  split <;> simp

end Paper
