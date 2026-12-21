/-
  The comparisons hold as the functions say (`CmpOk`) on a structure where the relation of
  each comparison `op` holds of the pairs its test accepts (`T op`), when the function of `op`
  (`eq`, `neq`, `lt`, `leq`, `gt`, `geq`) gives `1` exactly on those pairs and the test of `==`
  is equality (`cmpOk_of`).
-/
import Proof.Compiler.NamesM

namespace EnfflashVerified
open Paper Efc

variable {V : Type} {S : EnfflashCore.Sem V}

/-- The function of the formulas that a comparison stands for. -/
def opFn : EF.Cmp → String
  | .eq => "eq" | .neq => "neq" | .lt => "lt" | .le => "leq" | .gt => "gt" | .ge => "geq"

theorem tryRelop_some {t : Efc.Enf.TT} {c : Efc.Dom} {l : EF.TE} {op : EF.Cmp} {r : EF.TE}
    (h : EF.tryRelop t c = some (l, op, r)) :
    ∃ a b, t = .app (opFn op) [a, b] ∧ c = .int 1 ∧ l = EF.termToEf a ∧ r = EF.termToEf b := by
  unfold EF.tryRelop at h
  split at h
  · rename_i f a b
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨op', hop, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    refine ⟨a, b, ?_, rfl, rfl, rfl⟩
    split at hop <;> (try cases hop) <;> rfl
  · cases h

theorem eval_app2 (v : Val S.voc) (f : S.voc.𝔽) (a b : Term S.voc) :
    Term.eval v (.app f [a, b]) =
      (do let x ← Term.eval v a; let y ← Term.eval v b
          Term.eval v (.app f [.const x, .const y])) := by
  simp only [Term.eval, Term.evalList]
  cases Term.eval v a <;> cases Term.eval v b <;> rfl

theorem cmpOk_of (M : EFNames V) {N : Names Efc.TVar V} (hC : Compat M N) {σ : Str S.voc.toSignature}
    (T : EF.Cmp → V → V → Prop)
    (hrel : ∀ op i ds, (∃ ev ∈ σ.D i, ev.e = M.cmp op ∧ ev.args = ds) ↔ ∃ x y, ds = [x, y] ∧ T op x y)
    (hfn : ∀ op x y (v : Val S.voc), T op x y ↔
      Term.eval v (.app (M.fn (opFn op)) [.const x, .const y]) = some (M.val (EF.domToEf (.int 1))))
    (heq : ∀ x y, T .eq x y ↔ x = y) : CmpOk M N σ where
  relop t c l op r h v i := by
    obtain ⟨a, b, rfl, rfl, rfl, rfl⟩ := tryRelop_some h
    simp only [UFormula.sat, teT_term hC, term, terms, ← hC.fn, ← hC.val]
    rw [eval_app2]
    simp only [Term.evalList, hrel]
    constructor
    · rintro ⟨ds, hds, x, y, rfl, hT⟩
      cases ha : Term.eval v (term N a) <;> cases hb : Term.eval v (term N b) <;>
        simp only [ha, hb, Option.bind_eq_bind, Option.bind_none, Option.bind_some, reduceCtorEq,
          Option.some.injEq, List.cons.injEq, and_true] at hds
      obtain ⟨rfl, rfl⟩ := hds
      simpa only [Option.bind_eq_bind, Option.bind_some] using (hfn op _ _ v).1 hT
    · intro he
      cases ha : Term.eval v (term N a) <;> cases hb : Term.eval v (term N b) <;>
        simp only [ha, hb, Option.bind_eq_bind, Option.bind_none, Option.bind_some, reduceCtorEq] at he
      exact ⟨_, rfl, _, _, rfl, (hfn op _ _ v).2 he⟩
  eq a c v i := by
    simp only [UFormula.sat, Term.evalList, Term.eval, hrel, heq]
    constructor
    · rintro ⟨ds, hds, x, y, rfl, rfl⟩
      cases ha : Term.eval v a <;> simp_all
    · intro h; exact ⟨[c, c], by simp [h], c, c, rfl, rfl⟩
  eqT a b v i := by
    simp only [UFormula.sat, Term.evalList, hrel, heq]
    constructor
    · rintro ⟨ds, hds, x, y, rfl, rfl⟩
      cases ha : Term.eval v a <;> cases hb : Term.eval v b <;> simp_all
    · rintro ⟨d, ha, hb⟩; exact ⟨[d, d], by simp [ha, hb], d, d, rfl, rfl⟩

end EnfflashVerified
