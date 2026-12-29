/-
  **C10, D1 and D2 joined** (`compiledD`): for what has a `TyD` and a `Sh`, `aux` gives solutions, `replaySols` gives them back, the constraint of the one of the rules
  has exactly one answer, `compileLets` gives clauses for every LET of the final map `M` with it, and the clauses of that solution are those of `Δ`.
-/
import Proof.New.Typing.Joined
import Proof.New.Typing.ByD
set_option linter.unusedVariables false
open Efc Efc.Enf AuxAll AuxRules
namespace GuardKeep

theorem compiledD {v : String → Enftype} {ctx : Ctx} {m M : LetMap} {K : Caps} {A P : String → Prop} {u f D W Δ}
    (hb : Sat.EtEq) (h21 : quantStep ctx m true = quantStepC ctx m true) (hK : @Names (Sat.ccD M v) ctx m K)
    (hz : ∀ x : TVar, Shape.TOk (dummyForVar x)) (hP : ∀ n, A n → P n ∧ EF.reservedName n = false)
    (hs : ∀ e, A e → m.find e = none → ∀ x, ctx.sg.find? e = some x → ∃ p, x = .pred p)
    (ty : TyD K true u f D W Δ) (sh : Shape.Sh A f) (hN : ∀ p ∈ M, p.2.name = p.1) (rec : List (String × LetRecipe)) :
    ∃ sols st, aux ctx m .cau f {} = .ok (.possible sols, st) ∧
      replaySols { ctx with held := st.held } m .cau f (.possible sols) = .ok (.possible sols) ∧
      ∃ cs c d s out, (cs, c, d) ∈ sols ∧ Constr.solve (Constr.acSimplify c) = [s] ∧ Sat.Fits v s ∧ compileLets M s rec = .ok (some out) ∧
        InvC m K.G u D W cs ∧ Mat m Δ cs := by
  letI := Sat.ccD M v
  obtain ⟨d, h1, h2⟩ := by_ofD h21 hK ty
  obtain ⟨sols, st, h3, cs, c, d', h4, hC, h5, h6⟩ := solution (Shape.total (P := P) hz hP hs _ f (Nat.lt_succ_self _) sh) h1
  obtain ⟨s, h7, h8⟩ := Sat.solve_one hb hC.1 hC.2.1
  obtain ⟨out, h9⟩ := Sat.compile_ok hb rec hN hC h7 h8
  have h10 := h2 _ (.inl rfl) _ _ _ h5 h6
  exact ⟨sols, st, h3, replay_all (b := true) (by first | exact .inl rfl | exact .inr rfl) hz hP hs sh inv_empty h3, cs, c, d', s, out, h4, h7, h8, h9, h10.1, h10.2⟩

/-- A name that is no LET keeps its name. -/
theorem RN.event {m : LetMap} {a b : String} (h : RN m a b) (ha : m.find a = none) : b = a := by
  induction h with
  | refl => rfl
  | step pol _ ih => rw [ih]; unfold fixPredicateNames; rw [ha]
end GuardKeep
