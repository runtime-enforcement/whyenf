/-
  C2, assembly: the definitions of the loaded program mean the formulas of the compiler's lets.
-/
import Proof.Compiler.Kinds
import Proof.Compiler.Ext
import Proof.Compiler.CmpOk
import Proof.Compiler.LoadProg

namespace EnfflashVerified
open Paper Efc LoadProof Aeneas.Std

/-- **The parameters of a plain let are arguments of the compiler's let, apart from the fresh
    variables.** -/
theorem snow_params_apart {args : List (Efc.TVar × Option Efc.Ty)} {d : EF.LetDef}
    (hpa : (args.all fun a => !EF.isPrefix (EF.san a.1.1) "_ep") = true)
    (hp : d.params = args.map (fun a => (EF.san a.1.1, a.2.getD a.1.2))) :
    ∀ p ∈ d.params.map (·.1), ∃ x, (∃ t, (x, t) ∈ args) ∧ Apart x ∧ p = EF.san x.1 := by
  intro p hpm
  rw [hp] at hpm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hpm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
  have h1 : (!EF.isPrefix (EF.san a.1.1) "_ep") = true := List.all_eq_true.1 hpa a ha
  exact ⟨a.1, ⟨a.2, ha⟩, apart_of_check h1, rfl⟩

end EnfflashVerified
