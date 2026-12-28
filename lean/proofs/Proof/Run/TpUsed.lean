/-
  A formula whose compiled form reads `_tp` (`TpUsed`) passes the compiler's test for it (`tpUsedB`).
-/
import Efc.RunCheck
import Proof.Compiler.CoverMain

namespace EnfflashVerified
open Efc

theorem tpUsed_b {tnf : Efc.Enf.TNFormula} (h : TpUsed tnf) : RunCheck.tpUsedB tnf = true := by
  obtain ⟨c, hc, e, he, hb⟩ := h
  exact List.any_eq_true.2 ⟨c, hc, List.any_eq_true.2 ⟨e, he, hb⟩⟩

end EnfflashVerified
