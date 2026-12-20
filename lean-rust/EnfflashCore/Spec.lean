/-
  What a sliding window contains, independently of how it is computed.

  The observations made are a multiset `T` of pairs `(time, row)`.  Its support is
  the table `T(p)` of the semantics of EF (`Paper.Tables`).
-/
import Mathlib
import Paper.EFSemantics

namespace EnfflashCore
open Classical

variable {R : Type}

/-- The observations made, with their times. -/
abbrev Obs (R : Type) := Multiset (ℕ × R)

/-- The number of observations of `r` at a time that satisfies `p`. -/
noncomputable def num (T : Obs R) (p : ℕ → Prop) (r : R) : ℕ :=
  (T.filter fun x => x.2 = r ∧ p x.1).card

/-- The rows observed at a time that satisfies `p`, with repetitions. -/
noncomputable def rowsAt (T : Obs R) (p : ℕ → Prop) : Multiset R :=
  (T.filter fun x => p x.1).map Prod.snd

/-- `a ≤ now - t ≤ b`, for an observation made at `t`. -/
def InWin (a : ℕ) (b : Option ℕ) (now t : ℕ) : Prop :=
  t + a ≤ now ∧ ∀ b' ∈ b, now ≤ t + b'

theorem num_le_card (T : Obs R) (p : ℕ → Prop) (r : R) : num T p r ≤ T.card :=
  Multiset.card_le_card (Multiset.filter_le _ _)

theorem num_congr {T : Obs R} {p q : ℕ → Prop} (h : ∀ x ∈ T, (p x.1 ↔ q x.1)) (r : R) :
    num T p r = num T q r := by
  unfold num
  congr 1
  exact Multiset.filter_congr fun x hx => by rw [h x hx]

theorem num_mono {T : Obs R} {p q : ℕ → Prop} (h : ∀ t, p t → q t) (r : R) :
    num T p r ≤ num T q r :=
  Multiset.card_le_card (Multiset.monotone_filter_right _ fun _ hx => ⟨hx.1, h _ hx.2⟩)

/-- Counting two disjoint cases separately. -/
theorem num_split {T : Obs R} {p q s : ℕ → Prop} (h : ∀ x ∈ T, (p x.1 ↔ q x.1 ∨ s x.1))
    (hd : ∀ t, q t → ¬ s t) (r : R) : num T p r = num T q r + num T s r := by
  unfold num
  rw [← Multiset.card_add, Multiset.filter_add_filter]
  have h₀ : T.filter (fun x => (x.2 = r ∧ q x.1) ∧ (x.2 = r ∧ s x.1)) = 0 := by
    rw [Multiset.filter_eq_nil]
    rintro x _ ⟨⟨_, hq⟩, _, hs⟩
    exact hd _ hq hs
  rw [h₀, add_zero]
  congr 1
  refine Multiset.filter_congr fun x hx => ?_
  rw [h x hx]; tauto

theorem num_pos {T : Obs R} {p : ℕ → Prop} {r : R} :
    num T p r ≠ 0 ↔ ∃ t, (t, r) ∈ T ∧ p t := by
  unfold num
  rw [Ne, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  push Not
  constructor
  · rintro ⟨⟨t, r'⟩, hx, rfl, hp⟩; exact ⟨t, hx, hp⟩
  · rintro ⟨t, hx, hp⟩; exact ⟨(t, r), hx, rfl, hp⟩

theorem count_rowsAt (T : Obs R) (p : ℕ → Prop) (r : R) : (rowsAt T p).count r = num T p r := by
  unfold rowsAt num
  rw [Multiset.count_map, Multiset.filter_filter]
  congr 1
  exact Multiset.filter_congr fun x _ => by constructor <;> rintro ⟨h, h'⟩ <;> simp_all

theorem card_rowsAt_le (T : Obs R) (p : ℕ → Prop) : (rowsAt T p).card ≤ T.card := by
  unfold rowsAt
  rw [Multiset.card_map]
  exact Multiset.card_le_card (Multiset.filter_le _ _)

theorem rowsAt_congr {T : Obs R} {p q : ℕ → Prop} (h : ∀ x ∈ T, (p x.1 ↔ q x.1)) :
    rowsAt T p = rowsAt T q := by
  unfold rowsAt
  rw [Multiset.filter_congr h]

/-! ### Observing a row, and forgetting one -/

theorem num_cons (T : Obs R) (p : ℕ → Prop) (t : ℕ) (r r' : R) :
    num ((t, r) ::ₘ T) p r' = num T p r' + if r = r' ∧ p t then 1 else 0 := by
  unfold num
  by_cases h : r = r' ∧ p t
  · rw [Multiset.filter_cons_of_pos (p := fun x : ℕ × R => x.2 = r' ∧ p x.1) T h, if_pos h,
      Multiset.card_cons]
  · rw [Multiset.filter_cons_of_neg (p := fun x : ℕ × R => x.2 = r' ∧ p x.1) T h, if_neg h,
      add_zero]

theorem rowsAt_cons (T : Obs R) (p : ℕ → Prop) (t : ℕ) (r : R) :
    rowsAt ((t, r) ::ₘ T) p = if p t then r ::ₘ rowsAt T p else rowsAt T p := by
  unfold rowsAt
  by_cases h : p t
  · rw [if_pos h, Multiset.filter_cons_of_pos (p := fun x : ℕ × R => p x.1) T h, Multiset.map_cons]
  · rw [if_neg h, Multiset.filter_cons_of_neg (p := fun x : ℕ × R => p x.1) T h]

/-- `T` without the observations of `r`. -/
noncomputable def forget (T : Obs R) (r : R) : Obs R := T.filter fun x => x.2 ≠ r

theorem num_forget (T : Obs R) (p : ℕ → Prop) (r r' : R) :
    num (forget T r) p r' = if r' = r then 0 else num T p r' := by
  unfold num forget
  rw [Multiset.filter_filter]
  split_ifs with h
  · subst h
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    rintro x _ ⟨⟨h, _⟩, h'⟩; exact h' h
  · congr 1
    exact Multiset.filter_congr fun x _ => ⟨fun h => h.1, fun h' => ⟨h', fun e => h (h'.1 ▸ e)⟩⟩

theorem rowsAt_forget (T : Obs R) (p : ℕ → Prop) (r : R) :
    rowsAt (forget T r) p = (rowsAt T p).filter (· ≠ r) := by
  unfold rowsAt forget
  rw [Multiset.filter_map, Multiset.filter_filter, Multiset.filter_filter]
  congr 1
  exact Multiset.filter_congr fun x _ => by simp [and_comm]

theorem mem_forget {T : Obs R} {r : R} {x : ℕ × R} : x ∈ forget T r ↔ x ∈ T ∧ x.2 ≠ r :=
  Multiset.mem_filter

/-! ### The semantics of EF -/

/-- The upper bound of a window as in EF, where `⊤` stands for no bound. -/
def bound : Option ℕ → ℕ∞
  | none => ⊤
  | some b => b

/-- The active rows are those of `\overline{T(p)}^{[a,b]}`. -/
theorem active_eq_window {Voc : Paper.Vocabulary} (T : Obs (List Voc.𝔻)) (a : ℕ) (b : Option ℕ)
    (now : ℕ) :
    {r | num T (InWin a b now) r ≠ 0} = Paper.window {x | x ∈ T} now a (bound b) := by
  ext r
  simp only [Set.mem_setOf_eq, num_pos, InWin, Paper.window]
  constructor
  · rintro ⟨t, ht, h, hb⟩
    refine ⟨t, ht, by omega, by omega, ?_⟩
    cases b with
    | none => exact le_top
    | some b => have := hb b rfl; simp only [bound, Nat.cast_le]; omega
  · rintro ⟨t, ht, h₁, h₂, hb⟩
    refine ⟨t, ht, by omega, ?_⟩
    rintro b' hb'
    cases hb'
    simp only [bound, Nat.cast_le] at hb; omega

end EnfflashCore
