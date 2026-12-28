import Efc.Pol
import Mathlib.Data.List.Basic

/-! # Check 21 without `builtinsRead` (`builtinsOk_of`): the signature is well formed (`Pol.sigOk`), and each event of the
signature has its arity in the program (check 23, `Sizes.sigArity`) -/
namespace EnfflashVerified.Checks
open Efc Efc.Sizes

theorem builtinOk_of {sg : Efc.Sig} {l : Core.Loaded} {n : String} {p : Efc.Pred} (h : sigArity sg l = true)
    (hn : sg.find? n = some (.pred p)) (hp : p.arity = 1) (used : Bool) : builtinOk sg l used n = true := by
  unfold builtinOk
  by_cases hm : n ∈ l.names
  · have h1 := List.all_eq_true.1 h (n, l.names.idxOf n) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_idxOf hm))
    simp only [hn, Bool.and_eq_true, beq_iff_eq] at h1
    simp [Arity.isEvent, hn, h1.1, hp]
  · simp [hm]

/-- **Check 21** is left with `builtinsRead`. -/
theorem builtinsOk_of {sg : Efc.Sig} {f0 : TyFormula} {l : Core.Loaded} (hs : Pol.sigOk sg = true) (h : sigArity sg l = true)
    (hr : builtinsRead f0 l = true) : builtinsOk sg f0 l = true := by
  have hb := (Bool.and_eq_true_iff.1 hs).1
  have key : ∀ n ∈ ["tp", "ts"], ∃ p, sg.find? n = some (.pred p) ∧ p.arity = 1 := by
    intro n hn
    have h1 := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hb).1 n hn
    split at h1
    · rename_i p hp
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      exact ⟨p, hp, h1.1.1⟩
    · cases h1
  obtain ⟨p, hp, ha⟩ := key "tp" (by simp)
  obtain ⟨q, hq, hc⟩ := key "ts" (by simp)
  simp [builtinsOk, builtinOk_of h hp ha, builtinOk_of h hq hc, hb, hr]

#print axioms builtinsOk_of
end EnfflashVerified.Checks
