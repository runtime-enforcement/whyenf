/-
  **Models of the Rust collections: the types.** `enfflash/core/src/coll.rs` is not translated by
  Aeneas; what its types and functions are is written here and in `Collections.lean` by hand.

  Rows are assumed to be compared, hashed and cloned faithfully, and running out of memory is not
  modelled.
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

/-- `Groups`: the keys, once each, with their values.  (Rust orders the keys; here the oldest comes first.) -/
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

end Schedule
end EnfflashCore.Model

open EnfflashCore

abbrev coll.Set (R : Type) : Type := _root_.Set R
abbrev coll.Counts (R : Type) : Type := Model.Counts R
abbrev coll.Schedule (R : Type) : Type := Model.Schedule R
abbrev coll.Purged : Type := Model.Purged
abbrev coll.Changes (R : Type) : Type := Model.Changes R
abbrev coll.Rows (R : Type) : Type := Finset R
abbrev coll.Buckets (V : Type) (R : Type) : Type := Model.Buckets V R
abbrev coll.Stack (T : Type) : Type := Model.Stack T
abbrev coll.Groups (R : Type) (T : Type) : Type := Model.Groups R T
abbrev coll.Agenda (T : Type) : Type := Model.Agenda T
abbrev coll.Map (K : Type) (T : Type) : Type := Model.Map K T

/-- `Rc<T>`, shared memory: a `T` that is shared and never changed; as a value, the `T` itself. -/
abbrev alloc.rc.Rc (T : Type) : Type := T
