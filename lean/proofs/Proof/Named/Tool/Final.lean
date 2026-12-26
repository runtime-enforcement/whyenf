/-
  **The compiler and the tool enforce the policy** (`enforces`, stated in `trusted/Enforces.lean`): the theorem for any
  type of values (`Gen.enforces`), for the values of the compiler.
-/
import Proof.Named.Tool.Generic
import Proof.Named.Old
import trusted.Enforces

namespace EnfflashVerified.Named
open Paper Aeneas Aeneas.Std enfflash_core

/-- **The compiler and the tool enforce the policy.** -/
theorem enforces : Enforces := by
  intro py fs sg f c hc
  refine ⟨(Gen.enforces_traces (V := V) py fs sg f c hc).1, fun M hM hf => ?_⟩
  obtain ⟨E, hE, φ, hφ, hcl, num, hnum, h⟩ :=
    Gen.enforces (V := V) hc (M := M.gen) (meaning_gen hM) (consts_gen hf) (geq_gen hM)
  refine ⟨E, hE, φ, (formula_gen M E f).symm.trans hφ, hcl, num, hnum, fun H hB inp hinp => ?_⟩
  obtain ⟨σ', hsat, hrun⟩ := h H.gen (behaves_gen hB) (host_gen hf H) (genLog inp) hinp
  exact ⟨σ', hsat, runs_gen hrun⟩

end EnfflashVerified.Named
