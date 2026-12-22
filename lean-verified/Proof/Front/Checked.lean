/-
  `lformulaChecked` (`lformula` after the fragment's checks) gives `lformula`'s result.
-/
import Efc.Normalize

namespace EnfflashVerified.Front

theorem lformulaChecked_eq {fs m : Bool} {f : Efc.TyFormula} {lf : Efc.LFormula Efc.TVar}
    (h : Efc.lformulaChecked fs m f = .ok lf) :
    Efc.frontChecks fs m f = .ok () ∧ Efc.lformula fs m f = .ok lf := by
  unfold Efc.lformulaChecked at h
  cases hc : Efc.frontChecks fs m f with
  | error e => rw [hc] at h; cases h
  | ok u => rw [hc] at h; exact ⟨rfl, h⟩

end EnfflashVerified.Front
