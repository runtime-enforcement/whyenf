/-
  Termination of `fixpoint` sections: `repeat … until unchanged` succeeds when the iterates
  stay in a finite set and only grow.
-/
import Proof.Keep

namespace EnfflashVerified.Fin
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val
  WorkingSet evalList? DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace runA)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

/-- An inflationary sequence of states in a finite set stops changing. -/
theorem repeat_some {f : Acts Voc → Acts Voc} (x : Acts Voc) (F : Set (Acts Voc)) (hF : F.Finite)
    (hg : ∀ y, Grows y (f y)) (hin : ∀ k, f^[k] x ∈ F) : (repeatUntilUnchanged f x).isSome := by
  unfold repeatUntilUnchanged
  split_ifs with hex
  · rfl
  · exfalso
    push_neg at hex
    -- the iterates grow strictly, hence are pairwise distinct
    have hgk : ∀ k m, Grows (f^[k] x) (f^[k + m] x) := by
      intro k m
      induction m with
      | zero => exact Grows.refl _
      | succ m ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
        exact ih.trans (hg _)
    have hstep : ∀ k, Grows (f^[k] x) (f^[k + 1] x) := fun k => by
      rw [Function.iterate_succ_apply']; exact hg _
    have hinj : Function.Injective fun k => f^[k] x := by
      intro k m hkm
      simp only at hkm
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
        have a : Grows (f^[k + 1] x) (f^[k] x) := by
          have := hgk (k + 1) d
          rwa [show k + 1 + d = k + d + 1 by omega, ← hkm] at this
        exact hex k (Keep.grows_antisymm a (hstep k))
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
        have a : Grows (f^[m + 1] x) (f^[m] x) := by
          have := hgk (m + 1) d
          rwa [show m + 1 + d = m + d + 1 by omega, hkm] at this
        exact hex m (Keep.grows_antisymm a (hstep m))
    exact Set.infinite_range_of_injective hinj (hF.subset (Set.range_subset_iff.2 hin))

end EnfflashVerified.Fin
