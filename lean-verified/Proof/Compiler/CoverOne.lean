/-
  The trigger condition of `Covered` for one clause of the logic and the rule of the engine that
  its effect becomes (`covered_trig`): `clause_trigger` with the effect transferred by
  `keep_eff`, with the excuse `ξ'` of the rule read back (`⊥` without a held let, the clause's
  own excuse with one).
-/
import Proof.Compiler.Trigger
import Proof.Compiler.HeldVars
import Proof.Compiler.OblGuard

namespace EnfflashVerified
open Paper Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof Logic Trace

variable {S : Sem V} {M : EFNames V} {N : Names Efc.TVar V}

/-- **The trigger condition of `Covered`** for the clause `c` and the loaded rule `cr` of its
    effect `e`. -/
theorem covered_trig (hC : Compat M N) {σ S' σP σC : Str S.voc.toSignature} (hσ : CmpOk M N σ)
    {P : Str S.voc.toSignature → Prop} (hP : P S') {ctx : Enf.Ctx} {m : Enf.LetMap}
    {c : LClause S.voc} {cl : Enf.Clause} {e : Enf.Effect} (hcorr : Corr P N ctx m c cl e)
    (htrans : ∀ τ : UFormula S.voc, formula N (EF.triggerFormula cl.trigger) = some τ →
      ∀ w i, τ.sat S' w i → τ.sat σ w i)
    {trig : EF.EClause} (ht : EF.triggerToClause cl.trigger = .ok trig)
    {labelOf : String → Option String} {r : EF.RuleDef} (hr : EF.effectRule labelOf trig e = some r)
    (known : List String) {r' : EF.RuleDef} (href : RuleRef M σ (EF.guardObligation known r) r')
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hA : Agree M sf)
    (hR : Reord M sf.orders σP σC) {exs : List (List Core.Clause)} {cr : Core.Rule}
    (hof : RuleOf s0 sf exs r' cr) {er : engine.Rule V} (hl : liftRule cr = some er)
    (hS : ∀ i, SameAt M σ σP i (EF.clauseNames r'.trigger)) (dl : ℕ → ℕ) {Vs : Set U32}
    (hcov : ∀ v i, (Mean.clauseF (clauseBack S er.trigger)).sat σC v i → v.Covers Vs)
    (hstart : ∀ w i, (EF.Effect.held e).any (·.marker) = true → GPHolds M σ w i (EF.outTp "_start"))
    (hobl : ∀ w i, (r.action == .cause && EF.isPrefix r.event "Cau_") = true →
      (r.delay.isSome || r.tpOffset.isSome) = false → known.contains (EF.dropPrefix r.event 4) = true →
      ¬ (feF M (.not (.lookup (EF.dropPrefix r.event 4) r.params))).sat σ w i → c.eff.Holds S' dl w i)
    (ξ' : UFormula S.voc)
    (hξ : ∀ (w w' : Val S.voc) i, (∀ x ∈ ruleOut (EF.guardObligation known r), (M.var x).val < sf.fresh →
        w' (M.var x) = w (M.var x)) → ξ'.sat S' w' i → c.eff.xi.sat S' w i) :
    ∀ w i, w.Covers c.vars → c.trig.sat S' w i →
      c.eff.Holds S' dl w i ∨ ∃ w' : Val S.voc,
        ((ruleClause (signOf er.cause) er.event (Terms.abs S er.args) (whenBack er.when).1
          (whenBack er.when).2 (clauseBack S er.trigger) ξ').eff.Holds S' dl w' i → c.eff.Holds S' dl w i) ∧
        w'.Covers Vs ∧ (Mean.clauseF (clauseBack S er.trigger)).sat σC w' i := by
  have hL : Loaded M σP σC r'.trigger er.trigger sf.fresh := by
    obtain ⟨hin, -⟩ := hof
    have hlc : liftClause cr.trigger = some er.trigger := by
      simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hl
      obtain ⟨_, _, _, _, _, _, c', hc, rfl⟩ := hl
      exact hc
    exact loadedIn_Loaded hok0 hoksf hA hR hin hlc
  have hkeep := keep_eff hA hC hok0 hr href hof hl hcorr.2.1 dl ξ' hξ
  exact clause_trigger hC hσ hP hcorr htrans ht hr known href hL hS dl hcov hstart hobl _
    (fun w w' i h hE => hkeep w w' i h hE)

end EnfflashVerified
