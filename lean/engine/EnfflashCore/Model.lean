/-
  TRUSTED: the models of the collections of `enfflash/core/src/coll.rs`.

  The rows are assumed to be compared, hashed and cloned faithfully, and running
  out of memory is not modelled.
-/
import Aeneas
import Mathlib

namespace EnfflashCore.Model
open Aeneas Aeneas.Std
open Classical

variable {R : Type}

/-- `Counts`: the number of each row; `none` if it is absent. -/
abbrev Counts (R : Type) := R → Option U64

/-- `Schedule`: the rows scheduled for each time.  A time without rows is the
    same as an absent one. -/
abbrev Schedule (R : Type) := U64 → List R

/-- `Purged`: how often the row was scheduled for each time. -/
abbrev Purged := U64 → ℕ

/-- `Buckets`: the rows for each value; none if it is absent. -/
abbrev Buckets (V R : Type) := V → Set R

/-- `Groups`: the keys, once each, with their values.  (Rust orders the keys.) -/
abbrev Groups (R T : Type) := List (R × List T)

/-- `Agenda`: what is planned for each time. -/
abbrev Agenda (T : Type) := U64 → List T

/-- `Map`: the keys, once each, with their values.  (Rust does not order them.) -/
abbrev Map (K T : Type) := List (K × T)

/-- `Stack`, the top first. -/
abbrev Stack (T : Type) := List T

/-- `Changes` -/
abbrev Changes (R : Type) := List (Bool × R)

namespace Schedule

noncomputable def push (s : Schedule R) (t : U64) (r : R) : Schedule R :=
  Function.update s t (s t ++ [r])

/-- Some row is scheduled for a time `n ≤ u`. -/
def Due (s : Schedule R) (u : U64) (n : ℕ) : Prop := ∃ k : U64, k.val = n ∧ n ≤ u.val ∧ s k ≠ []

/-- The earliest time at most `u` with rows. -/
noncomputable def first (s : Schedule R) (u : U64) : Option U64 :=
  if h : ∃ n, s.Due u n then some (Nat.find_spec h).choose else none

/-- Remove the last occurrence of `r` at `t`. -/
noncomputable def unpush (s : Schedule R) (t : U64) (r : R) : Schedule R :=
  Function.update s t ((s t).reverse.erase r).reverse

noncomputable def purge (s : Schedule R) (r : R) : Purged × Schedule R :=
  (fun k => (s k).count r, fun k => (s k).filter (· ≠ r))

def restore (s : Schedule R) (r : R) (p : Purged) : Schedule R :=
  fun k => s k ++ List.replicate (p k) r

theorem first_some {s : Schedule R} {u k : U64} (h : s.first u = some k) :
    k.val ≤ u.val ∧ s k ≠ [] := by
  unfold first at h
  split_ifs at h with h'
  obtain ⟨h₁, h₂, h₃⟩ := (Nat.find_spec h').choose_spec
  cases h
  exact ⟨by omega, h₃⟩

theorem first_none {s : Schedule R} {u : U64} (h : s.first u = none) (k : U64)
    (hk : k.val ≤ u.val) : s k = [] := by
  unfold first at h
  split_ifs at h with h'
  by_contra hne
  exact h' ⟨k.val, k, rfl, hk, hne⟩

end Schedule
end EnfflashCore.Model
