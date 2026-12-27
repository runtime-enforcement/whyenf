/-
  `lformulaChecked` (`lformula` after the fragment's checks) gives `lformula`'s result.
-/
import Efc.Normalize

namespace EnfflashVerified.Front

theorem lformulaChecked_eq {used : List String} {fs m : Bool} {f : Efc.TyFormula} {lf : Efc.LFormula Efc.TVar}
    (h : Efc.lformulaChecked fs m f used = .ok lf) :
    Efc.frontChecks fs m f used = .ok () ∧ Efc.lformula fs m f used = .ok lf ∧ Efc.cleanOk lf = true ∧
      Efc.frontOutOk lf = true := by
  unfold Efc.lformulaChecked at h
  cases hc : Efc.frontChecks fs m f used with
  | error e => rw [hc] at h; cases h
  | ok u =>
    rw [hc] at h
    cases hl : Efc.lformula fs m f used with
    | error e => rw [hl] at h; cases h
    | ok lf' =>
      rw [hl] at h
      dsimp only [bind, Except.bind] at h
      by_cases hk : Efc.cleanOk lf' = true
      · rw [if_neg (by simp [hk])] at h
        by_cases hk2 : Efc.frontOutOk lf' = true
        · rw [if_neg (by simp [hk2])] at h
          cases h; exact ⟨rfl, rfl, hk, hk2⟩
        · rw [if_pos (by simpa using hk2)] at h; cases h
      · rw [if_pos (by simpa using hk)] at h; cases h

end EnfflashVerified.Front
