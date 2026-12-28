/-
  Where a clause holds from a valuation `E` (`satFrom`, how the engine evaluates excuses), its
  formula holds under a valuation that extends `E` (`satFrom_sat`).
-/
import Proof.FormMean

namespace EnfflashVerified.Mean
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open EnfflashCore

variable {Voc : Vocabulary}

section
variable {S : Str Voc} {i : ℕ} {R : Interpretation Voc} (hR : ∀ p, R p = rowsAt S i p)
include hR

theorem satFrom_sat {E : Val Voc} {c : Clause Voc.toNames} (h : satFrom R E c) :
    ∃ u : Voc.𝕍 → Voc.𝔻, (∀ x a, E x = some a → u x = a) ∧ (clauseF c).sat S u i := by
  obtain ⟨u, hu, hE⟩ := h
  refine ⟨u.tot, fun x a hx => by simp [Val.tot, hE x a hx], ?_⟩
  cases c with
  | filter φ => exact ((filter_sem hR φ _ u).1 hu).2
  | guarded π φ =>
    obtain ⟨κ, hκ, _, h1, h2⟩ := (guarded_sem hR π φ _ u).1 hu
    exact ⟨(disjF_sat _).2 ⟨conjF κ.toList, List.mem_map.2 ⟨κ, hκ, rfl⟩, h1⟩, h2⟩

end

end EnfflashVerified.Mean
