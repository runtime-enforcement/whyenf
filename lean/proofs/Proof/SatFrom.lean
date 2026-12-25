/-
  Where a clause holds from a valuation `E` (`satFrom`, how the engine evaluates excuses), its
  formula holds under a valuation that extends `E` (`satFrom_sat`).
-/
import Proof.FormMean

namespace EnfflashVerified.Mean
open Paper EnfflashCore

variable {Voc : Vocabulary}

section
variable {S : Str Voc.toSignature} {i : ℕ} {R : Interpretation Voc} (hR : ∀ p, R p = rowsAt S i p)
include hR

theorem satFrom_sat {E : Val Voc} {c : Clause Voc} (h : satFrom R E c) :
    ∃ u : Val Voc, (∀ x a, E x = some a → u x = some a) ∧ (clauseF c).sat S u i := by
  cases c with
  | filter φ =>
    exact ⟨E, fun _ _ h => h, by simpa [clauseF] using (filter_sat hR E φ).1 h⟩
  | guarded π φ =>
    obtain ⟨κ, hκ, u, ⟨v, hv, w, hw, hc, rfl⟩, hf⟩ := h
    rw [Set.mem_singleton_iff] at hv; subst v
    obtain ⟨hdom, hat⟩ := (guard_sem hR κ w).1 hw
    have hagree : ∀ x ∈ Fin.guardVars κ, (Val.union E w) x = w x := by
      intro x hx
      rw [← hdom] at hx
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hx
      simp only [Val.union, hb]
      cases hE : E x with
      | none => rfl
      | some a => rw [hc x a b hE hb]; rfl
    refine ⟨Val.union E w, fun x a h => by simp [Val.union, h], ?_⟩
    simp only [clauseF, UFormula.sat]
    refine ⟨(disjF_sat _).2 ⟨conjF κ.toList, List.mem_map.2 ⟨κ, hκ, rfl⟩, ?_⟩, ?_⟩
    · refine (sat_congr _ S _ w i fun x hx => hagree x ?_).2 ((conjF_sat _).2 hat)
      rw [fv_conjF] at hx; exact hx
    · cases φ with
      | none => simp [optF, UFormula.sat]
      | some f => exact (filter_sat hR _ f).1 (hf f rfl)

end

end EnfflashVerified.Mean
