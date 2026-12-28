/-
  The meaning of a program's definitions, part 2: tables over time. A table that, at each
  time-point `i`, loses the rows in `Rm i` and gains `(τ i, r)` for the rows `r` in `A i`
  holds, before the commit at `i`, the rows added at some `j < i` and not removed since
  (`table_inv`). What the table reads at `i` is then `(¬Rm) S_[n,b] A` (`table_read`), and a
  lagged table, which keeps the last time-point only, reads `●_[n,b] C` (`lagged_read`).
-/
import trusted.Ef.Algorithm2

namespace EnfflashVerified.Mean
open Draft (Vocabulary window)

variable {Voc : Vocabulary}
local notation "α" => List Voc.𝔻

/-- The table before the commit at `i`. -/
def tabAt (τ : ℕ → ℕ) (A Rm : ℕ → Set α) : ℕ → Set (ℕ × α)
  | 0 => ∅
  | i + 1 => (tabAt τ A Rm i \ {tr | tr.2 ∈ Rm i}) ∪ {tr | tr.1 = τ i ∧ tr.2 ∈ A i}

theorem table_inv (τ : ℕ → ℕ) (A Rm : ℕ → Set α) :
    ∀ i, tabAt τ A Rm i = {tr | ∃ j < i, tr.1 = τ j ∧ tr.2 ∈ A j ∧ ∀ k, j < k → k < i → tr.2 ∉ Rm k}
  | 0 => by simp [tabAt]
  | i + 1 => by
    rw [tabAt, table_inv τ A Rm i]
    ext ⟨t, r⟩
    simp only [Set.mem_union, Set.mem_diff, Set.mem_setOf_eq]
    constructor
    · rintro (⟨⟨j, hj, ht, ha, hk⟩, hr⟩ | ⟨ht, ha⟩)
      · refine ⟨j, by omega, ht, ha, fun k h1 h2 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
        · exact hk k h1 h2
        · exact hr
      · exact ⟨i, by omega, ht, ha, fun k h1 h2 => by omega⟩
    · rintro ⟨j, hj, ht, ha, hk⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact .inl ⟨⟨j, hj, ht, ha, fun k h1 h2 => hk k h1 (by omega)⟩, hk i hj (by omega)⟩
      · exact .inr ⟨ht, ha⟩

/-- **What a table reads at `i`** (`Draft.Eval`): `(window T τ w \ Rm) ∪ (A if n = 0)`, for the window `w = [n, b]`, is
    the rows added at some `j ≤ i` with `τ i - τ j ∈ [n, b]`, not removed after `j` up to `i`. No window is `[0, *]`. -/
theorem table_read (τ : ℕ → ℕ) (hτ : Monotone τ) (A Rm : ℕ → Set α) (w : Option (ℕ × Option ℕ)) (i : ℕ) :
    (window (tabAt τ A Rm i) (τ i) w \ Rm i) ∪ {r | (∀ nb ∈ w, nb.1 = 0) ∧ r ∈ A i} =
      {r | ∃ j ≤ i, (∀ nb ∈ w, nb.1 ≤ τ i - τ j ∧ ∀ b ∈ nb.2, τ i - τ j ≤ b) ∧ r ∈ A j ∧
        ∀ k, j < k → k ≤ i → r ∉ Rm k} := by
  rw [table_inv]
  ext r
  simp only [window, Set.mem_union, Set.mem_diff, Set.mem_setOf_eq]
  constructor
  · rintro (⟨⟨t, _, ⟨j, hj, rfl, ha, hk⟩, hw⟩, hr⟩ | ⟨h, ha⟩)
    · refine ⟨j, hj.le, hw, ha, fun k h1 h2 => ?_⟩
      rcases Nat.lt_or_eq_of_le h2 with h2 | rfl
      · exact hk k h1 h2
      · exact hr
    · exact ⟨i, le_rfl, fun nb hnb => ⟨by rw [h nb hnb]; exact Nat.zero_le _, fun b _ => by simp⟩, ha,
        fun k h1 h2 => by omega⟩
  · rintro ⟨j, hj, hw, ha, hk⟩
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact .inl ⟨⟨τ j, hτ hj.le, ⟨j, hj, rfl, ha, fun k h1 h2 => hk k h1 h2.le⟩, hw⟩, hk i hj le_rfl⟩
    · exact .inr ⟨fun nb hnb => by simpa using (hw nb hnb).1, ha⟩

/-- The lagged table before the commit at `i`: the rows of `C` at `i - 1`. -/
def lagAt (τ : ℕ → ℕ) (C : ℕ → Set α) : ℕ → Set (ℕ × α)
  | 0 => ∅
  | i + 1 => {tr | tr.1 = τ i ∧ tr.2 ∈ C i}

/-- **What a lagged table reads at `i`.** -/
theorem lagged_read (τ : ℕ → ℕ) (hτ : Monotone τ) (C : ℕ → Set α) (w : Option (ℕ × Option ℕ)) (i : ℕ) :
    window (lagAt τ C i) (τ i) w =
      {r | i > 0 ∧ r ∈ C (i - 1) ∧ ∀ nb ∈ w, nb.1 ≤ τ i - τ (i - 1) ∧ ∀ b ∈ nb.2, τ i - τ (i - 1) ≤ b} := by
  cases i with
  | zero => simp [lagAt, window]
  | succ i =>
    ext r
    simp only [lagAt, window, Set.mem_setOf_eq, Nat.add_sub_cancel]
    constructor
    · rintro ⟨t, _, ⟨rfl, hc⟩, hw⟩; exact ⟨by omega, hc, hw⟩
    · rintro ⟨_, hc, hw⟩; exact ⟨τ i, hτ (by omega), ⟨rfl, hc⟩, hw⟩

end EnfflashVerified.Mean
