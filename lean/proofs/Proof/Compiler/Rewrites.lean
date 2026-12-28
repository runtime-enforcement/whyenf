/-
  The rewrites of the items after `compileLets`: `reorderProgram` reorders conjunctions of
  guards, which does not change when a clause holds (`reorder_eholds`).
-/
import Proof.Compiler.Held

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof

variable {V : Type} {S : EnfflashCore.Sem V} {M : EFNames V} {σ : Draft.Str S.voc} {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ}

theorem filter_not_perm {α : Type} (q : α → Bool) (g : List α) :
    (g.filter (fun x => !q x) ++ g.filter q).Perm g := by
  have h := List.filter_append_perm (fun x => !q x) g
  simp only [Bool.not_not] at h
  exact h

theorem reorderConj_perm (g : List EF.GP) : (EF.reorderConj g).Perm g := by
  unfold EF.reorderConj
  exact filter_not_perm _ g

theorem reorderConj_mem {g : List EF.GP} {p : EF.GP} : p ∈ EF.reorderConj g ↔ p ∈ g :=
  (reorderConj_perm g).mem_iff

/-- **Reordering the conjunctions of guards keeps when a clause holds.** -/
theorem reorder_eholds (c : EF.EClause) :
    EHolds M σ v i { c with patterns := c.patterns.map EF.reorderConj } ↔ EHolds M σ v i c := by
  simp only [EHolds, List.map_eq_nil_iff]
  constructor
  · rintro ⟨hp | ⟨g, hg, hall⟩, hf⟩
    · exact ⟨.inl hp, hf⟩
    · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
      exact ⟨.inr ⟨g0, hg0, fun p hp => hall p (reorderConj_mem.2 hp)⟩, hf⟩
  · rintro ⟨hp | ⟨g, hg, hall⟩, hf⟩
    · exact ⟨.inl hp, hf⟩
    · exact ⟨.inr ⟨_, List.mem_map.2 ⟨g, hg, rfl⟩, fun p hp => hall p (reorderConj_mem.1 hp)⟩, hf⟩

end EnfflashVerified
