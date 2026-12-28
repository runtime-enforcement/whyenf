/-
  The comparisons hold as the functions say (`CmpOk`) on a structure where the relation of
  each comparison `op` holds of the pairs its test accepts (`T op`), when the function of `op`
  (`eq`, `neq`, `lt`, `leq`, `gt`, `geq`) gives `1` exactly on those pairs and the test of `==`
  is equality (`cmpOk_of`).
-/
import Proof.Compiler.NamesM
import Spec.Env

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V}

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

theorem cmpOk_of (M : EFNames V) {N : Names Efc.TVar V} (hC : Compat M N) {σ : Draft.Str S.voc}
    (T : EF.Cmp → V → V → Prop)
    (hrel : ∀ op i ds, (M.cmp op, ds) ∈ σ.D i ↔ ∃ x y, ds = [x, y] ∧ T op x y)
    (hfn : ∀ op x y (v : S.voc.𝕍 → S.voc.𝔻), T op x y ↔
      Term.eval S.voc v (.app (M.fn (opFn op)) [.const x, .const y]) = M.val (EF.domToEf (.int 1)))
    (heq : ∀ x y, T .eq x y ↔ x = y) : CmpOk M N σ where
  relop t c l op r h v i := by
    obtain ⟨a, b, rfl, rfl, rfl, rfl⟩ := tryRelop_some h
    simp only [Draft.Formula.sat, teT_term hC, term, terms, ← hC.fn, ← hC.val]
    refine (hrel op i _).trans ⟨?_, fun he => ⟨_, _, rfl, (hfn op _ _ v).2 ?_⟩⟩
    · rintro ⟨x, y, hds, hT⟩
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hds
      obtain ⟨rfl, rfl⟩ := hds
      simpa [Term.eval] using (hfn op _ _ v).1 hT
    · simpa [Term.eval] using he
  eq a c v i := by
    refine (hrel .eq i _).trans ⟨?_, fun h => ⟨_, _, rfl, (heq _ _).2 (by simpa [Draft.Formula.sat, Term.eval] using h)⟩⟩
    rintro ⟨x, y, hds, hT⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hds
    obtain ⟨rfl, rfl⟩ := hds
    have := (heq _ _).1 hT
    simpa [Draft.Formula.sat, Term.eval] using this
  eqT a b v i := by
    refine (hrel .eq i _).trans ⟨?_, fun h => ⟨_, _, rfl, (heq _ _).2 h⟩⟩
    rintro ⟨x, y, hds, hT⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hds
    obtain ⟨rfl, rfl⟩ := hds
    exact (heq _ _).1 hT

end EnfflashVerified
