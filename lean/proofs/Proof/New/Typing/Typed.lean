/-
  **Block C, main formula**: what the paper's rules type (`Ty`) and the front end hands over (`Sh`), `aux` accepts: it has a solution, from a derivation
  that `replay` gives back, and its clauses are guarded as `Ty` says.
-/
import Proof.New.Typing.ByOf
import Proof.New.Typing.Shape
open Efc Efc.Enf AuxAll AuxRules
namespace GuardKeep
variable [CC]

theorem aux_of {ctx : Ctx} {m : LetMap} {K : Caps} {A P : String → Prop} {u f D W}
    (h21 : quantStep ctx m true = quantStepC ctx m true) (hK : Names ctx m K)
    (hz : ∀ x : TVar, Shape.TOk (dummyForVar x)) (hP : ∀ n, A n → P n ∧ EF.reservedName n = false)
    (hs : ∀ e, A e → m.find e = none → ∀ x, ctx.sg.find? e = some x → ∃ p, x = .pred p)
    (ty : Ty K true u f D W) (sh : Shape.Sh A f) :
    ∃ sols st, aux ctx m .cau f {} = .ok (.possible sols, st) ∧
      ∃ cs c d, (cs, c, d) ∈ sols ∧ CC.C c ∧ By ctx m true f (er d) ∧ replay { ctx with held := st.held } m .cau f d = some cs ∧ InvC K.G u D W cs := by
  obtain ⟨d, h1, h2⟩ := by_of h21 hK ty
  obtain ⟨sols, st, h3, cs, c, d', h4, hC, h5, h6⟩ := solution (Shape.total (P := P) hz hP hs _ f (Nat.lt_succ_self _) sh) h1
  exact ⟨sols, st, h3, cs, c, d', h4, hC, h5 ▸ h1, h6, h2 _ (.inl rfl) _ _ _ h5 h6⟩
end GuardKeep
