import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Efc.Names

/-! # Made names from `startAt used` on are not in `used` (`startAt_fresh`) -/
namespace EnfflashVerified.FreshNames
open Efc.EF (startAt madeNum stems san isEnding)

/-- The two endings of a let's parts, and none. -/
def ends : List String := ["", "_pos", "_neg"]

theorem ended {e : String} (he : e ∈ ends) : e = "" ∨ isEnding e.toList = true := by
  simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (by decide)
  · exact .inr (by decide)

/-- An ending begins with `_`. -/
theorem ending_head {e : List Char} (h : isEnding e = true) : ∃ t, e = '_' :: t := by
  rcases e with _ | ⟨c, t⟩
  · simp [isEnding] at h
  · by_cases hc : c = '_'
    · exact ⟨t, by rw [hc]⟩
    · have h1 : isEnding (c :: t) = false := by
        unfold isEnding
        split
        · rename_i heq; cases heq; exact absurd rfl hc
        · simp [List.isPrefixOf, hc, Ne.symm hc]
      rw [h1] at h; cases h

theorem madeNum_made {s stem e : String} {k : ℕ} (hs : stem ∈ stems) (he : e = "" ∨ isEnding e.toList = true)
    (h : san s = stem ++ toString k ++ e) : madeNum s = some k := by
  set D := Nat.toDigits 10 k with hD
  have hd : ∀ c ∈ D, c.isDigit = true := fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have h1 : (san s).toList = stem.toList ++ (D ++ e.toList) := by
    rw [h, String.toList_append, String.toList_append, show toString k = k.repr from rfl, Nat.toList_repr, List.append_assoc]
  have h2 : e.toList.takeWhile Char.isDigit = [] ∧ e.toList.dropWhile Char.isDigit = e.toList := by
    rcases he with rfl | he
    · simp
    · obtain ⟨t, ht⟩ := ending_head he
      rw [ht]; simp [show ('_' : Char).isDigit = false by decide]
  have h3 : (D ++ e.toList).takeWhile Char.isDigit = D := by rw [List.takeWhile_append_of_pos hd, h2.1, List.append_nil]
  have h4 : (D ++ e.toList).dropWhile Char.isDigit = e.toList := by rw [List.dropWhile_append_of_pos hd, h2.2]
  have h5 : D ≠ [] := Nat.toDigits_ne_nil
  have h7 : Nat.ofDigitChars 10 D 0 = k := by rw [hD, Nat.ofDigitChars_ten_toDigits]
  unfold madeNum
  rw [h1]
  simp only [stems, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [stems, List.findSome?, h3, h4, h5, h7, he]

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

/-- **Made names are new**: `stem ++ toString k`, for `k` from `startAt used` on, alone or with an ending, is not (sanitized) in
    `used`. -/
theorem startAt_new {used : List String} {stem e s : String} {k : ℕ} (hs : stem ∈ stems) (hk : startAt used ≤ k)
    (he : e = "" ∨ isEnding e.toList = true) (h : s ∈ used) : san s ≠ stem ++ toString k ++ e := fun hn =>
  absurd (startAt_gt h (madeNum_made hs he hn)) (by omega)

theorem startAt_fresh {used : List String} {stem e s : String} {k : ℕ} (hs : stem ∈ stems) (hk : startAt used ≤ k)
    (he : e ∈ ends) (h : s ∈ used) : san s ≠ stem ++ toString k ++ e := startAt_new hs hk (ended he) h
end EnfflashVerified.FreshNames
#print axioms EnfflashVerified.FreshNames.startAt_new
