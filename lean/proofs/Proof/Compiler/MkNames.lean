/-
  **The numbers of the names that the loader has given** (`mkNames`): names that it does not know get numbers beyond its own
  (`off`, `Xs`), and distinct names distinct numbers.
-/
import Spec.Env
import Proof.Compiler.LoadSem
namespace EnfflashVerified
open Efc LoadProof Aeneas.Std

variable {V : Type} [Vals V]

theorem toU32_some {n : ℕ} (h : n < 2 ^ 32) : u32 n = some (toU32 n) := by
  unfold toU32 u32; rw [dif_pos h]; rfl

theorem toU32_inj {n m : ℕ} (hn : n < 2 ^ 32) (hm : m < 2 ^ 32) (h : toU32 n = toU32 m) : n = m :=
  (u32_inj (toU32_some hn) (toU32_some hm)).1 h

theorem toU32_val {n : ℕ} (h : n < 2 ^ 32) : (toU32 n).val = n := (u32_some (toU32_some h)).1

theorem numOf_le {find : String → Option ℕ} {base : ℕ} {extra : List String}
    (hlt : ∀ s k, find s = some k → k < base) (s : String) : numOf find base extra s ≤ base + extra.length := by
  unfold numOf
  split
  · rename_i k hk; have := hlt s k hk; omega
  · have := List.idxOf_le_length (a := s) (l := extra); omega

/-- **A name that `find` knows, or in `extra`, has a number no other name has.** -/
theorem numOf_unique {find : String → Option ℕ} {base : ℕ} {extra : List String}
    (hlt : ∀ s k, find s = some k → k < base)
    (hinj : ∀ s s' k, find s = some k → find s' = some k → s = s')
    {s : String} (hs : (find s).isSome ∨ s ∈ extra) {s' : String} (hne : s' ≠ s) :
    numOf find base extra s' ≠ numOf find base extra s := by
  intro he
  have hse : (find s).isNone → s ∈ extra := fun hn => by
    rcases hs with hs | hs
    · simp [Option.isNone_iff_eq_none.1 hn] at hs
    · exact hs
  cases h1 : find s with
  | some k =>
    cases h2 : find s' with
    | some k' =>
      simp only [numOf, h1, h2] at he; subst he; exact hne (hinj _ _ _ h2 h1)
    | none => simp only [numOf, h1, h2] at he; have := hlt s k h1; omega
  | none =>
    have hse' := hse (by simp [h1])
    cases h2 : find s' with
    | some k' => simp only [numOf, h1, h2] at he; have := hlt s' k' h2; omega
    | none =>
      simp only [numOf, h1, h2] at he
      have hi : extra.idxOf s' = extra.idxOf s := by omega
      by_cases hs' : s' ∈ extra
      · exact hne ((List.idxOf_inj hs').1 hi)
      · rw [List.idxOf_eq_length hs'] at hi
        have := List.idxOf_lt_length_of_mem hse'; omega

/-- **A name that `find` knows, or in `D`, has a number no other name has**, when `off` is
    above the numbers of `find` and keeps the names of `D` apart from all others. -/
theorem numOfF_unique {find : String → Option ℕ} {base : ℕ} {off : String → ℕ} {D : List String}
    (hlt : ∀ s k, find s = some k → k < base) (hoff : ∀ s, base ≤ off s)
    (hinj : ∀ s s' k, find s = some k → find s' = some k → s = s')
    (hD : ∀ s ∈ D, ∀ s', s' ≠ s → off s' ≠ off s)
    {s : String} (hs : (find s).isSome ∨ s ∈ D) {s' : String} (hne : s' ≠ s) :
    numOfF find off s' ≠ numOfF find off s := by
  intro he
  cases h1 : find s with
  | some k =>
    cases h2 : find s' with
    | some k' => simp only [numOfF, h1, h2] at he; subst he; exact hne (hinj _ _ _ h2 h1)
    | none => simp only [numOfF, h1, h2] at he; have := hlt s k h1; have := hoff s'; omega
  | none =>
    have hsD : s ∈ D := by
      rcases hs with hs | hs
      · simp [h1] at hs
      · exact hs
    cases h2 : find s' with
    | some k' => simp only [numOfF, h1, h2] at he; have := hlt s' k' h2; have := hoff s; omega
    | none => simp only [numOfF, h1, h2] at he; exact hD s hsD s' hne he

theorem offD_apart (base : ℕ) (D : List String) : ∀ s ∈ D, ∀ s', s' ≠ s → offD base D s' ≠ offD base D s := by
  intro s hs s' hne he
  simp only [offD] at he
  have hi : D.idxOf s' = D.idxOf s := by omega
  by_cases hs' : s' ∈ D
  · exact hne ((List.idxOf_inj hs').1 hi)
  · rw [List.idxOf_eq_length hs'] at hi; have := List.idxOf_lt_length_of_mem hs; omega

section
variable {sf : Load.St} (hok : Ok sf) {off : String → ℕ} {Xs : List String} {fnOff : String → ℕ}
include hok

theorem num_lt {n : String} {p : ℕ} (h : sf.numbers.find n = some p) : p < sf.names.size := by
  have := hok.numName n p h
  exact (Array.getElem?_eq_some_iff.1 this).1

theorem num_inj : ∀ s s' k, sf.numbers.find s = some k → sf.numbers.find s' = some k → s = s' :=
  fun s s' k h1 h2 => by
    have a := hok.numName s k h1; have b := hok.numName s' k h2; rw [a] at b; exact Option.some.inj b

theorem mkNames_agree (hnb : sf.names.size < 2 ^ 32) (hvs : sf.nvars + Xs.length < sf.fresh)
    (hcalls : sf.calls.size < 2 ^ 32)
    (hcmp : ∀ op p, CmpIs sf op p → sf.numbers.find (Load.cmpName op) = some p) :
    Agree (mkNames (V := V) sf off Xs fnOff) sf where
  rel n p h := by
    have hp := num_lt hok h
    have := hok.bound; have := hok.apart
    show u32 p = some (toU32 (numOfF sf.numbers.find off n))
    simp only [numOfF, h]; exact toU32_some (by omega)
  var x k h := by
    have hk := hok.vars x k h
    have := hok.apart; have := hok.bound
    show u32 k = some (toU32 (numOf sf.vars.find sf.nvars Xs x))
    simp only [numOf, h]; exact toU32_some (by omega)
  fn f i h := by
    show u32 i = some (toU32 ((sf.calls.findIdx? (· == f)).getD (fnOff f)))
    rw [h]
    have : i < sf.calls.size := (Array.findIdx?_eq_some_iff_findIdx_eq.1 h).1
    exact toU32_some (by omega)
  cmp op p h := by
    have h' := hcmp op p h
    have hp := num_lt hok h'
    have := hok.bound; have := hok.apart
    show u32 p = some (toU32 (numOfF sf.numbers.find off (Load.cmpName op)))
    simp only [numOfF, h']; exact toU32_some (by omega)
  val _ := rfl

theorem mkNames_var_unique (hvs : sf.nvars + Xs.length < sf.fresh) {x : String}
    (hx : (sf.vars.find x).isSome ∨ x ∈ Xs) {y : String} (hne : y ≠ x) :
    (mkNames (V := V) sf off Xs).var y ≠ (mkNames (V := V) sf off Xs).var x := by
  intro e
  have hlt : ∀ s k, sf.vars.find s = some k → k < sf.nvars := hok.vars
  have b1 := numOf_le (extra := Xs) hlt y
  have b2 := numOf_le (extra := Xs) hlt x
  have := hok.apart; have := hok.bound
  exact numOf_unique hlt hok.varsInj hx hne (toU32_inj (by omega) (by omega) e)

theorem numOfF_lt (hoff : ∀ s, sf.names.size ≤ off s) (hoffb : ∀ s, off s < 2 ^ 32) (n : String) :
    numOfF sf.numbers.find off n < 2 ^ 32 := by
  unfold numOfF
  split
  · rename_i k hk; have := num_lt hok hk; have := hoff n; have := hoffb n; omega
  · exact hoffb n

theorem mkNames_rel_unique (hoff : ∀ s, sf.names.size ≤ off s) (hoffb : ∀ s, off s < 2 ^ 32)
    {D : List String} (hD : ∀ s ∈ D, ∀ s', s' ≠ s → off s' ≠ off s) {n : String}
    (hn : (sf.numbers.find n).isSome ∨ n ∈ D) {m : String} (hne : m ≠ n) :
    (mkNames (V := V) sf off Xs).rel m ≠ (mkNames (V := V) sf off Xs).rel n := by
  intro e
  have hlt : ∀ s k, sf.numbers.find s = some k → k < sf.names.size := fun s k h => num_lt hok h
  exact numOfF_unique hlt hoff (num_inj hok) hD hn hne
    (toU32_inj (numOfF_lt hok hoff hoffb m) (numOfF_lt hok hoff hoffb n) e)

end


end EnfflashVerified
