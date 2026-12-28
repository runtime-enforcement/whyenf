import Proof.Front.Checked
import Proof.Front.Pols
import Efc.Extra

/-! **Checks 3 and 4 of `Fragment.checks`**: earlier steps of the compiler demand them. -/

namespace EnfflashVerified.Checks
open Efc

/-- Check 3: the enforcement has a main replay. `compileFront` refuses others (`linkOk`). -/
theorem mainReplay_true {sg : Efc.Sig} {py : Option String} {lf : LFormula TVar} {tnf : Enf.TNFormula} {pg : EF.Program}
    (h : EF.compileFront sg py lf tnf = .ok pg) : tnf.mainReplay.isSome = true := by
  have h := (Front.compileFront_all h).1
  unfold EF.linkOk at h
  split at h
  · rename_i e; rw [e]; rfl
  · cases h

/-- Check 4: the variables of a let's body are its parameters. `lformulaChecked` demands it of every let (`frontOutOk`). -/
theorem extraOk_true {fs : Bool} {f : TyFormula} {evs : List String} {lf : LFormula TVar} (h : lformulaChecked fs false f evs = .ok lf)
    (tnf' : Enf.TNFormula) : EF.extraOk lf tnf' = true := by
  obtain ⟨-, -, -, h⟩ := Front.lformulaChecked_eq h
  unfold frontOutOk at h
  simp only [Bool.and_eq_true] at h
  refine List.all_eq_true.2 fun xb _ => List.all_eq_true.2 fun d hd => Bool.or_eq_true_iff.2 (.inr (List.all_eq_true.2 fun z hz => ?_))
  have := List.all_eq_true.1 (List.all_eq_true.1 h.2 d hd) z hz
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.contains_iff_mem.1 this)
  exact List.any_eq_true.2 ⟨a, ha, by simp⟩

#print axioms mainReplay_true
#print axioms extraOk_true
end EnfflashVerified.Checks
