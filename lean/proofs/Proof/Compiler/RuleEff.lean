/-
  The effect of a compiled rule, read back (`rule_eff`): the rule the engine runs for the effect
  `e` of a compiler clause has the event, sign, arguments and time of the logic's effect that
  corresponds to `e` (`EffCorr`).
-/
import Proof.Compiler.RuleSem
import Proof.Compiler.LoadRules
import Proof.Compiler.Replay1
import Proof.Bridge

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof Trace

variable {V : Type} [Vals V]

variable {S : Sem V} {M : EFNames V} {N : Names Efc.TVar V}

theorem raction_cause : (EF.RAction.cause == EF.RAction.cause) = true := rfl
theorem raction_sup : (EF.RAction.suppress == EF.RAction.cause) = false := rfl

theorem mapM_term_is : ∀ {es : List EF.TE} {s t sf : Load.St} {r : List Core.Term},
    Runs (es.mapM Load.term) s r t → Ok s → Le t sf → TermIs.TermsIs sf es r
  | [], s, t, sf, r, h, _, _ => by
    simp only [List.mapM_nil] at h; obtain ⟨rfl, rfl⟩ := runs_pure h; trivial
  | e :: es, s, t, sf, r, h, hok, hle => by
    simp only [List.mapM_cons] at h
    obtain ⟨a, t1, h1, h2⟩ := runs_bind h
    obtain ⟨xs, t2, h3, h4⟩ := runs_bind h2
    obtain ⟨rfl, rfl⟩ := runs_pure h4
    have s1 := term_step h1
    have hok1 := (s1 hok).2.1
    have s2 := mapM_step (fun _ _ _ _ h => term_step h) h3
    exact ⟨term_is h1 hok ((s2 hok1).1.trans hle), mapM_term_is h3 hok1 hle⟩

/-- The arguments of a loaded rule, lifted and read back, are its `.ef` arguments. -/
theorem argsIn_abs {s0 sf : Load.St} (hA : Agree M sf) (hok0 : Ok s0) {es : List EF.TE} {cts : List Core.Term}
    (h : ArgsIn s0 sf es cts) {ets : eval.Terms V} (hl : liftTerms cts = some ets) :
    Terms.abs S ets = teTs M es := by
  obtain ⟨s1, t1, hr, h01, h1f⟩ := h
  have hok1 := (h01 hok0).2.1
  have hokt := (mapM_step (fun _ _ _ _ h => term_step h) hr hok1).2.1
  exact lift_terms hA (mapM_term_is hr hok1 (h1f hokt).1) hl

/-- **The effect of a compiled rule, read back, is the logic's effect for it.** -/
theorem rule_eff (hA : Agree M sf) (hC : Compat M N) {s0 : Load.St} (hok0 : Ok s0)
    {σ : Draft.Str S.voc} {e : Enf.Effect} {trig : EF.EClause} {labelOf : String → Option String}
    {r : EF.RuleDef} (hr : EF.effectRule labelOf trig e = some r) {known : List String} {r' : EF.RuleDef}
    (href : RuleRef M σ (EF.guardObligation known r) r') {exs : List (List Core.Clause)} {cr : Core.Rule}
    (hof : RuleOf s0 sf exs r' cr) {er : engine.Rule V} (hl : liftRule cr = some er)
    {ctx : Enf.Ctx} {m : Enf.LetMap} {l : Logic.LEff S.voc} (hcorr : EffCorr N ctx m e l)
    (cl : Draft.Clause S.voc.toNames) :
    ∃ ξ, (ruleClause (signOf er.cause) er.event (Terms.abs S er.args) (whenBack er.when).1
      (whenBack er.when).2 cl ξ).eff = l := by
  -- the fields of `r'` are those of `r`
  have hshape : r' = { r with trigger := r'.trigger } := by
    rw [href.1, guardObligation_shape known r]
  have fe : r'.event = r.event := by rw [hshape]
  have fp : r'.params = r.params := by rw [hshape]
  have fa : r'.action = r.action := by rw [hshape]
  have fd : r'.delay = r.delay := by rw [hshape]
  have fo : r'.tpOffset = r.tpOffset := by rw [hshape]
  obtain ⟨-, ⟨hev, -⟩, hcause, hargs, x, hwhen, -⟩ := hof
  simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hl
  obtain ⟨ev, hev', ets, hets, w, hw, ec, -, rfl⟩ := hl
  have hevM : ev = M.rel r'.event := by
    have := hA.rel _ _ hev; rw [hev'] at this; exact (Option.some.inj this).symm ▸ rfl
  have hargsM := argsIn_abs (S := S) hA hok0 hargs hets
  simp only
  rw [hevM, hargsM, fe, fp, hcause, fa]
  have hwhen' : LoadProof.WhenIs r x cr.when := by
    cases hcw : cr.when <;> rw [hcw] at hwhen <;> simp only [LoadProof.WhenIs] at hwhen ⊢ <;> rw [← fd, ← fo] <;>
      exact hwhen
  clear hwhen hshape fe fp fa fd fo href hcause hev hargs hargsM hevM hev' hets
  unfold EF.effectRule at hr
  cases e with
  | cau n ts =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hr
    subst hr
    simp only [EffCorr] at hcorr; subst hcorr
    cases hcw : cr.when with
    | now =>
      rw [hcw] at hw; simp only [liftWhen, Option.some.injEq] at hw; subst hw
      exact ⟨.top, by simp [ruleClause, whenBack, signOf, raction_cause, hC.rel, teTs_map (S := S) (M := M) (N := N) hC]⟩
    | delay n x' => rw [hcw] at hwhen'; obtain ⟨-, d, hd, -⟩ := hwhen'; cases hd
    | next n x' => rw [hcw] at hwhen'; obtain ⟨-, -, hd⟩ := hwhen'; cases hd
  | sup n ts =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hr
    subst hr
    simp only [EffCorr] at hcorr; subst hcorr
    cases hcw : cr.when with
    | now =>
      rw [hcw] at hw; simp only [liftWhen, Option.some.injEq] at hw; subst hw
      exact ⟨.top, by simp [ruleClause, whenBack, signOf, raction_sup, hC.rel, teTs_map (S := S) (M := M) (N := N) hC]⟩
    | delay n x' => rw [hcw] at hwhen'; obtain ⟨-, d, hd, -⟩ := hwhen'; cases hd
    | next n x' => rw [hcw] at hwhen'; obtain ⟨-, -, hd⟩ := hwhen'; cases hd
  | evCau i n ts h | evSup i n ts h =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hr
    subst hr
    simp only [EffCorr] at hcorr
    obtain ⟨b, ξ, rfl, hdel, -⟩ := hcorr
    cases i with
    | U _ => simp [delayOf] at hdel
    | B a bs =>
      simp only [delayOf, Option.some.injEq] at hdel
      cases hcw : cr.when with
      | now => rw [hcw] at hwhen'; obtain ⟨hd, -⟩ := hwhen'; simp [EF.Interval.right] at hd
      | next n' x' => rw [hcw] at hwhen'; obtain ⟨-, hd, -⟩ := hwhen'; simp [EF.Interval.right] at hd
      | delay n' x' =>
        rw [hcw] at hwhen'
        obtain ⟨-, d, hd, -, rfl⟩ := hwhen'
        simp only [EF.Interval.right, Option.map_some, Option.some.injEq] at hd
        rw [hcw] at hw
        simp only [liftWhen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hw
        obtain ⟨u, hu, y, -, rfl⟩ := hw
        have hu' := u64_some hu
        refine ⟨ξ, ?_⟩
        simp only [ruleClause, whenBack, signOf, raction_cause, raction_sup, hC.rel,
          teTs_map (S := S) (M := M) (N := N) hC, hu', ← hd, hdel, Int.toNat_natCast]
        rfl
  | nextCau is n ts | nextSup is n ts =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hr
    subst hr
    simp only [EffCorr] at hcorr
    obtain ⟨ξ, rfl⟩ := hcorr
    cases hcw : cr.when with
    | now => rw [hcw] at hwhen'; obtain ⟨-, hd⟩ := hwhen'; cases hd
    | delay n' x' => rw [hcw] at hwhen'; obtain ⟨-, d, hd, -⟩ := hwhen'; cases hd
    | next n' x' =>
      rw [hcw] at hwhen'
      obtain ⟨-, -, hd⟩ := hwhen'
      simp only [Option.some.injEq] at hd
      rw [hcw] at hw
      simp only [liftWhen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hw
      obtain ⟨u, hu, y, -, rfl⟩ := hw
      have hu' := u64_some hu
      refine ⟨ξ, ?_⟩
      simp only [ruleClause, whenBack, signOf, raction_cause, raction_sup, hC.rel,
        teTs_map (S := S) (M := M) (N := N) hC, hu', hd]
      rfl
  | nextTT _ => simp only [EffCorr] at hcorr
end EnfflashVerified
