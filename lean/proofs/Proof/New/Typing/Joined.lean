/-
  **What `Names` asks of a caused or suppressed event**, for the constraints `ccD` (D1, D2).
-/
import Proof.New.Typing.D1
import Proof.New.Typing.D2
import Proof.New.Typing.Assign
set_option linter.unusedVariables false
open Efc Efc.Enf AuxAll AuxRules
namespace Sat
/-- What `Names` asks of a caused or suppressed event, for `ccD`. -/
theorem ev_cauD {M : LetMap} {v : String → Enftype} {e et} (hm : M.find e = none) (h : v e = et) (hc : et.isCausable = true) :
    (ccD M v).C (AuxRules.evC e et Enftype.caubot) := has_ev hm (ev_cau h hc)
theorem ev_supD {M : LetMap} {v : String → Enftype} {e et} (hm : M.find e = none) (h : v e = et) (hc : et.isSuppressable = true) :
    (ccD M v).C (AuxRules.evC e et Enftype.sup) := has_ev hm (ev_sup h hc)
end Sat
