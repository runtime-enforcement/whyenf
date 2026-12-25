/-
  Lemmas about the models of the collections (`trusted/CollectionTypes.lean`).
-/
import trusted.CollectionTypes

namespace EnfflashCore.Model
open Aeneas Aeneas.Std
open Classical

variable {R : Type}

namespace Schedule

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
