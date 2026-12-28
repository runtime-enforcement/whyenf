/-
  The variables of a rule's arguments, loaded, are numbered below `fresh` (`termsIs_fresh`): so
  the valuation the engine's clause gives keeps them.
-/
import Proof.Compiler.RuleEff

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof

variable {V : Type} [Vals V]

variable {S : Sem V} {M : EFNames V}

mutual
theorem termIs_fresh {sf : Load.St} (hok : LoadProof.Ok sf) (hA : Agree M sf) :
    ∀ {e : EF.TE} {ct : Core.Term}, TermIs sf e ct →
      ∀ y ∈ (teT (S := S) M e).vars, ∃ x ∈ EF.teVars e, y = M.var x ∧ y.val < sf.fresh
  | .var x, .var k, h, y, hy => by
    simp only [teT, Term.vars, Set.mem_singleton_iff] at hy; subst hy
    have hk := (u32_some (hA.var x k h)).1
    refine ⟨x, by simp [EF.teVars], rfl, ?_⟩
    rw [hk]; exact lt_trans (hok.vars x k h) hok.apart
  | .lit _, .const _, _, y, hy => by simp [teT, Term.vars] at hy
  | .app _ es, .app _ cts, ⟨_, h⟩, y, hy => by
    simp only [teT, Term.vars_app] at hy
    obtain ⟨x, hx, e⟩ := termsIs_fresh hok hA h y hy
    exact ⟨x, by simpa [EF.teVars] using hx, e⟩
  | .var _, .const _, h, _, _ => h.elim
  | .var _, .app _ _, h, _, _ => h.elim
  | .lit _, .var _, h, _, _ => h.elim
  | .lit _, .app _ _, h, _, _ => h.elim
  | .app _ _, .var _, h, _, _ => h.elim
  | .app _ _, .const _, h, _, _ => h.elim
theorem termsIs_fresh {sf : Load.St} (hok : LoadProof.Ok sf) (hA : Agree M sf) :
    ∀ {es : List EF.TE} {cts : List Core.Term}, TermIs.TermsIs sf es cts →
      ∀ y ∈ Term.varsList (teTs (S := S) M es), ∃ x ∈ EF.tesVars es, y = M.var x ∧ y.val < sf.fresh
  | [], [], _, y, hy => by simp [teTs, Term.varsList] at hy
  | e :: es, ct :: cts, ⟨h1, h2⟩, y, hy => by
    simp only [teTs, Term.varsList, Set.mem_setOf_eq, List.mem_cons, exists_eq_or_imp] at hy
    rcases hy with hy | hy
    · obtain ⟨x, hx, e'⟩ := termIs_fresh hok hA h1 y hy
      exact ⟨x, by simp [EF.tesVars, hx], e'⟩
    · obtain ⟨x, hx, e'⟩ := termsIs_fresh hok hA h2 y hy
      exact ⟨x, by simp [EF.tesVars, hx], e'⟩
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim
end

/-- The variables of the arguments of a loaded rule are among those of its parameters, below
    `fresh`. -/
theorem argsIn_vars {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hA : Agree M sf) {es : List EF.TE}
    {cts : List Core.Term} (h : ArgsIn s0 sf es cts) :
    ∀ y ∈ Term.varsList (teTs (S := S) M es), ∃ x ∈ EF.tesVars es, y = M.var x ∧ y.val < sf.fresh := by
  obtain ⟨s1, t1, hr, h01, h1f⟩ := h
  have hok1 := (h01 hok0).2.1
  have hokt := (mapM_step (fun _ _ _ _ h => term_step h) hr hok1).2.1
  have hoksf := (h1f hokt).2.1
  exact termsIs_fresh hoksf hA (mapM_term_is hr hok1 (h1f hokt).1)

end EnfflashVerified
