/-
  **C10, D1 and D2 joined**: what has a `Ty` and a `Sh`: `aux` gives solutions, `replaySols` gives them back, the constraint of the one of the rules has
  exactly one answer, and `compileLets` gives clauses for every LET of the final map `M` with it.
-/
import Proof.New.Typing.D1
import Proof.New.Typing.D2
import Proof.New.Typing.Assign
set_option linter.unusedVariables false
open Efc Efc.Enf AuxAll AuxRules
namespace GuardKeep

/-- `M`: the final map of the LETs (`nf.letMap`: `m` and the held ones); `v`: the types of events and LETs. -/
theorem compiled {v : String → Enftype} {ctx : Ctx} {m M : LetMap} {K : Caps} {A P : String → Prop} {u f D W}
    (hb : Sat.EtEq) (h21 : quantStep ctx m true = quantStepC ctx m true) (hK : @Names (Sat.ccD M v) ctx m K)
    (hz : ∀ x : TVar, Shape.TOk (dummyForVar x)) (hP : ∀ n, A n → P n ∧ EF.reservedName n = false)
    (hs : ∀ e, A e → m.find e = none → ∀ x, ctx.sg.find? e = some x → ∃ p, x = .pred p)
    (ty : Ty K true u f D W) (sh : Shape.Sh A f) (hN : ∀ p ∈ M, p.2.name = p.1) (rec : List (String × LetRecipe)) :
    ∃ sols st, aux ctx m .cau f {} = .ok (.possible sols, st) ∧
      replaySols { ctx with held := st.held } m .cau f (.possible sols) = .ok (.possible sols) ∧
      ∃ cs c d s out, (cs, c, d) ∈ sols ∧ Constr.solve (Constr.acSimplify c) = [s] ∧ Sat.Fits v s ∧ compileLets M s rec = .ok (some out) ∧
        InvC K.G u D W cs := by
  letI := Sat.ccD M v
  obtain ⟨sols, st, h1, cs, c, d, h2, hC, -, -, h3⟩ := aux_of h21 hK hz hP hs ty sh
  obtain ⟨s, h4, h5⟩ := Sat.solve_one hb hC.1 hC.2.1
  obtain ⟨out, h6⟩ := Sat.compile_ok hb rec hN hC h4 h5
  exact ⟨sols, st, h1, replay_all (b := true) (by first | exact .inl rfl | exact .inr rfl) hz hP hs sh inv_empty h1, cs, c, d, s, out, h2, h4, h5, h6, h3⟩
end GuardKeep

namespace Sat
/-- What `Names` asks of a caused or suppressed event, for `ccD`. -/
theorem ev_cauD {M : LetMap} {v : String → Enftype} {e et} (hm : M.find e = none) (h : v e = et) (hc : et.isCausable = true) :
    (ccD M v).C (AuxRules.evC e et Enftype.caubot) := has_ev hm (ev_cau h hc)
theorem ev_supD {M : LetMap} {v : String → Enftype} {e et} (hm : M.find e = none) (h : v e = et) (hc : et.isSuppressable = true) :
    (ccD M v).C (AuxRules.evC e et Enftype.sup) := has_ev hm (ev_sup h hc)
end Sat
