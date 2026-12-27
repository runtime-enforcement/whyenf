import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Efc.Names

/-! # Made names from `startAt used` on are not in `used` (`startAt_fresh`) -/
namespace EnfflashVerified.FreshNames
open Efc.EF (startAt madeNum stems san)

/-- What may stand after a made name: the compiler writes a let `x` also as `x_pos` and `x_neg`. -/
def ends : List String := ["", "_pos", "_neg"]

theorem madeNum_made {s stem e : String} {k : ℕ} (hs : stem ∈ stems) (he : e ∈ ends) (h : san s = stem ++ toString k ++ e) :
    madeNum s = some k := by
  set D := Nat.toDigits 10 k with hD
  have hd : ∀ c ∈ D, c.isDigit = true := fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have h1 : (san s).toList = stem.toList ++ D ++ e.toList := by
    rw [h, String.toList_append, String.toList_append, show toString k = k.repr from rfl, Nat.toList_repr]
  obtain ⟨a, l, hl, ha⟩ : ∃ a l, stem.toList.reverse = a :: l ∧ a.isDigit = false := by
    simp only [stems, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide⟩
  have suf : ∀ x : List Char, x.isSuffixOf (stem.toList ++ D ++ x) = true := fun x => List.isSuffixOf_iff_suffix.2 ⟨_, rfl⟩
  -- without the end
  have h2 : (if ['_', 'p', 'o', 's'].isSuffixOf (san s).toList || ['_', 'n', 'e', 'g'].isSuffixOf (san s).toList then
      (san s).toList.take ((san s).toList.length - 4) else (san s).toList) = stem.toList ++ D := by
    simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · rw [if_neg]
      · rw [h1]; simp
      · rw [h1]
        obtain ⟨c, l', hc⟩ : ∃ c l', D.reverse = c :: l' := List.exists_cons_of_ne_nil (by simp [hD])
        have := hd c (List.mem_reverse.1 (hc ▸ List.mem_cons_self))
        simp only [String.toList_empty, List.append_nil, List.isSuffixOf, List.reverse_append, hc, Bool.or_eq_true, not_or]
        constructor <;> simp [List.isPrefixOf] <;> rintro rfl <;> exact absurd this (by decide)
    · rw [show "_pos".toList = ['_', 'p', 'o', 's'] by simp] at h1
      rw [h1, if_pos (by rw [suf]; rfl), List.take_left' (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
    · rw [show "_neg".toList = ['_', 'n', 'e', 'g'] by simp] at h1
      rw [h1, if_pos (by rw [suf, Bool.or_true]), List.take_left' (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
  have h3 : ((stem.toList ++ D).reverse.takeWhile Char.isDigit).reverse = D := by
    rw [List.reverse_append, List.takeWhile_append_of_pos (fun c hc => hd c (List.mem_reverse.1 hc)), hl,
      List.takeWhile_cons_of_neg (by simp [ha])]
    simp
  unfold madeNum
  simp only [h2, h3, List.length_append, Nat.add_sub_cancel, List.take_left']
  rw [if_neg, hD, Nat.ofDigitChars_ten_toDigits]
  simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true', not_or, Bool.not_eq_false, List.any_eq_true]
  exact ⟨Nat.toDigits_ne_nil, stem, hs, by simp⟩

theorem startAt_gt {used : List String} {s : String} {k : ℕ} (h : s ∈ used) (hk : madeNum s = some k) : k < startAt used := by
  unfold startAt
  generalize hf : (fun n s => match madeNum s with | some k => max n (k + 1) | none => n : ℕ → String → ℕ) = f
  have mono : ∀ (l : List String) n, n ≤ l.foldl f n := fun l => by
    induction l with
    | nil => exact fun n => le_rfl
    | cons a l ih =>
      refine fun n => le_trans ?_ (ih (f n a))
      subst hf; dsimp only; split <;> omega
  generalize 0 = n
  induction used generalizing n with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · refine lt_of_lt_of_le ?_ (mono l _)
      subst hf; simp only [hk]; omega
    · exact ih h _

/-- **Made names are new**: `stem ++ toString k`, for `k` from `startAt used` on, alone or with `_pos` or `_neg`, is not
    (sanitized) in `used`. -/
theorem startAt_fresh {used : List String} {stem e s : String} {k : ℕ} (hs : stem ∈ stems) (hk : startAt used ≤ k)
    (he : e ∈ ends) (h : s ∈ used) : san s ≠ stem ++ toString k ++ e := fun hn =>
  absurd (startAt_gt h (madeNum_made hs he hn)) (by omega)
end EnfflashVerified.FreshNames
#print axioms EnfflashVerified.FreshNames.startAt_fresh
