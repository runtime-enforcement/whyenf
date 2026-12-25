/-
  The meaning of a program's definitions, part 2: tables over time. A table that, at each
  time-point `i`, loses the rows in `Rm i` and gains `(τ i, r)` for the rows `r` in `A i`
  holds, before the commit at `i`, the rows added at some `j < i` and not removed since
  (`table_inv`). What the table reads at `i` is then `(¬Rm) S_[n,b] A` (`table_read`), and a
  lagged table, which keeps the last time-point only, reads `●_[n,b] C` (`lagged_read`).
-/
import Paper.EFSemantics

namespace EnfflashVerified.Mean
open Paper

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

/-- **What a table reads at `i`**: `(window T τ n b \ Rm) ∪ (A if n = 0)` is the rows added
    at some `j ≤ i` with `τ i - τ j ∈ [n, b]`, not removed after `j` up to `i`. -/
theorem table_read (τ : ℕ → ℕ) (hτ : Monotone τ) (A Rm : ℕ → Set α) (n : ℕ) (b : ℕ∞) (i : ℕ) :
    (window (tabAt τ A Rm i) (τ i) n b \ Rm i) ∪ (if n = 0 then A i else ∅) =
      {r | ∃ j ≤ i, n ≤ τ i - τ j ∧ ((τ i - τ j : ℕ) : ℕ∞) ≤ b ∧ r ∈ A j ∧
        ∀ k, j < k → k ≤ i → r ∉ Rm k} := by
  rw [table_inv]
  ext r
  simp only [window, Set.mem_union, Set.mem_diff, Set.mem_setOf_eq]
  constructor
  · rintro (⟨⟨t, ⟨j, hj, rfl, ha, hk⟩, _, hn, hb⟩, hr⟩ | h)
    · refine ⟨j, hj.le, hn, hb, ha, fun k h1 h2 => ?_⟩
      rcases Nat.lt_or_eq_of_le h2 with h2 | rfl
      · exact hk k h1 h2
      · exact hr
    · split at h
      · subst_vars; exact ⟨i, le_rfl, by simp, by simp, h, fun k h1 h2 => by omega⟩
      · cases h
  · rintro ⟨j, hj, hn, hb, ha, hk⟩
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact .inl ⟨⟨τ j, ⟨j, hj, rfl, ha, fun k h1 h2 => hk k h1 h2.le⟩, hτ hj.le, hn, hb⟩,
        hk i hj le_rfl⟩
    · have : n = 0 := by simpa using hn
      subst this
      exact .inr (by simpa using ha)

/-- The lagged table before the commit at `i`: the rows of `C` at `i - 1`. -/
def lagAt (τ : ℕ → ℕ) (C : ℕ → Set α) : ℕ → Set (ℕ × α)
  | 0 => ∅
  | i + 1 => {tr | tr.1 = τ i ∧ tr.2 ∈ C i}

/-- **What a lagged table reads at `i`.** -/
theorem lagged_read (τ : ℕ → ℕ) (hτ : Monotone τ) (C : ℕ → Set α) (n : ℕ) (b : ℕ∞) (i : ℕ) :
    window (lagAt τ C i) (τ i) n b =
      {r | i > 0 ∧ r ∈ C (i - 1) ∧ n ≤ τ i - τ (i - 1) ∧ ((τ i - τ (i - 1) : ℕ) : ℕ∞) ≤ b} := by
  cases i with
  | zero => simp [lagAt, window]
  | succ i =>
    ext r
    simp only [lagAt, window, Set.mem_setOf_eq, Nat.add_sub_cancel]
    constructor
    · rintro ⟨t, ⟨rfl, hc⟩, _, hn, hb⟩; exact ⟨by omega, hc, hn, hb⟩
    · rintro ⟨_, hc, hn, hb⟩; exact ⟨τ i, ⟨rfl, hc⟩, hτ (by omega), hn, hb⟩

end EnfflashVerified.Mean
