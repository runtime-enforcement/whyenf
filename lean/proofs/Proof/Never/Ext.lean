/-
  Where the events of the extended structure come from (for `NeverAsked`): those of the base
  structure, and those of the dropped lets.
-/
import Proof.Compiler.Ext
namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V} {M : EFNames V}

theorem extItems_src (kept : List String) : ∀ (its : List EF.Item) (σ : Str S.voc) {i : ℕ}
    {ev : Draft.REv S.voc}, ev ∈ (extItems M kept σ its).D i →
    ev ∈ σ.D i ∨ ∃ a, EF.Item.let_ a ∈ its ∧ ev.1 = M.rel a.name
  | [], σ, i, ev, h => .inl h
  | .let_ a :: its, σ, i, ev, h => by
    simp only [extItems] at h
    split at h
    · rcases extItems_src kept its σ h with h | ⟨b, hb, he⟩
      · exact .inl h
      · exact .inr ⟨b, List.mem_cons_of_mem _ hb, he⟩
    · rcases extItems_src kept its _ h with h | ⟨b, hb, he⟩
      · rcases h with h | ⟨h1, -⟩
        · exact .inl h
        · exact .inr ⟨a, List.mem_cons_self, h1⟩
      · exact .inr ⟨b, List.mem_cons_of_mem _ hb, he⟩
  | .table _ :: its, σ, i, ev, h | .agg _ :: its, σ, i, ev, h | .top _ :: its, σ, i, ev, h => by
    rcases extItems_src kept its σ h with h | ⟨b, hb, he⟩
    · exact .inl h
    · exact .inr ⟨b, List.mem_cons_of_mem _ hb, he⟩

end EnfflashVerified
