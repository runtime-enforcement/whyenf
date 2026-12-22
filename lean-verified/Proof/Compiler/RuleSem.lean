/-
  The trigger of a compiled rule: from the trigger of the compiler's clause to the clause the
  engine runs for the rule (`rule_trigger_loaded`), through the `_start` guard of a rule with
  a marked excuse, the guard of an obligation by its let, and the refinements of compression.
-/
import Proof.Compiler.RuleRef
import Proof.Compiler.Refined
open Paper Efc
namespace EnfflashVerified

variable {S : EnfflashCore.Sem V} {M : EFNames V} {σ : Str S.voc.toSignature}

theorem addGuard_fwd {g : EF.GP} {c : EF.EClause} {v : Val S.voc} {i : ℕ} (h : EHolds M σ v i c)
    (hg : GPHolds M σ v i g) : EHolds M σ v i (EF.addGuard g c) := by
  obtain ⟨hp, hf⟩ := h
  refine ⟨?_, hf⟩
  cases hc : c.patterns with
  | nil =>
    simp only [EF.addGuard, hc]
    exact .inr ⟨[g], .head _, fun q hq => by simp at hq; subst hq; exact hg⟩
  | cons k ks =>
    simp only [EF.addGuard, hc]
    rw [hc] at hp
    rcases hp with hp | ⟨g', hg', hall⟩
    · cases hp
    · refine .inr ⟨g' ++ [g], List.mem_map.2 ⟨g', hg', rfl⟩, fun q hq => ?_⟩
      rcases List.mem_append.1 hq with hq | hq
      · exact hall q hq
      · simp at hq; subst hq; exact hg

/-- The trigger of a rule its obligation guard keeps: with the guard where it adds one. -/
theorem guardObligation_trigger (known : List String) (r : EF.RuleDef) {v : Val S.voc} {i : ℕ}
    (h : EHolds M σ v i r.trigger)
    (hg : (feF M (.not (.lookup (EF.dropPrefix r.event 4) r.params))).sat σ v i) :
    EHolds M σ v i (EF.guardObligation known r).trigger := by
  unfold EF.guardObligation
  simp only []
  split_ifs
  · exact h
  · refine ⟨h.1, ?_⟩
    have h2 := h.2
    revert h2
    cases r.trigger.filter with
    | bool b => cases b <;> simp_all [feF]; exact fun h2 => ⟨h2, hg⟩
    | _ => intro h2; exact ⟨h2, hg⟩
  · exact h
  · exact h

theorem guardObligation_shape (known : List String) (r : EF.RuleDef) :
    EF.guardObligation known r = { r with trigger := (EF.guardObligation known r).trigger } := by
  unfold EF.guardObligation
  simp only []
  split_ifs <;> rfl

theorem fixRuleDefaults_mem {evs : List EF.EventDecl} {rs : List EF.RuleDef} {r' : EF.RuleDef}
    (h : r' ∈ EF.fixRuleDefaults evs rs) :
    ∃ r ∈ rs, r'.trigger = r.trigger ∧ r'.event = r.event ∧ r'.action = r.action ∧
      r'.delay = r.delay ∧ r'.tpOffset = r.tpOffset ∧ r'.validate = r.validate := by
  simp only [EF.fixRuleDefaults, List.mem_map] at h
  obtain ⟨r, hr, rfl⟩ := h
  refine ⟨r, hr, ?_⟩
  split
  · split <;> simp
  · simp

/-- What `effectRule` makes of an effect. -/
theorem effectRule_out {labelOf : String → Option String} {trig : EF.EClause} {e : Enf.Effect}
    {r : EF.RuleDef} (h : EF.effectRule labelOf trig e = some r) :
    r.trigger = (if (EF.Effect.held e).any (·.marker) then EF.addGuard (EF.outTp "_start") trig else trig) ∧
      r.validate = (EF.Effect.held e).map EF.validateOfHeld := by
  unfold EF.effectRule at h
  cases e <;> simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
    Option.bind_none, reduceCtorEq] at h <;> (subst h; exact ⟨rfl, rfl⟩)

theorem clauseRules_mem {c : Enf.Clause} {rs : List EF.RuleDef} (h : EF.clauseRules c = .ok rs) :
    ∃ trig labelOf, EF.triggerToClause c.trigger = .ok trig ∧
      rs = c.effects.filterMap (EF.effectRule labelOf trig) := by
  unfold EF.clauseRules at h
  obtain ⟨trig, ht, h⟩ := bind_ok' h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  exact ⟨trig, _, ht, h.symm⟩

variable {N : Names Efc.TVar V}

/-- **The trigger of a compiled rule implies the clause the engine runs for it**: where the
    trigger of the compiler's clause holds (with `_start` the time-point if the rule's excuse is
    marked, and the obligation's let false if the rule guards it), the engine's clause for the
    rule holds under a valuation that keeps the variables of the rule's arguments and
    validation filter. -/
theorem rule_trigger_loaded (hC : Compat M N) (hσ : CmpOk M N σ) {σP σC : Str S.voc.toSignature}
    {cl : Enf.Clause} {trig : EF.EClause} (ht : EF.triggerToClause cl.trigger = .ok trig)
    {labelOf : String → Option String} {e : Enf.Effect} {r : EF.RuleDef}
    (hr : EF.effectRule labelOf trig e = some r) {r1 : EF.RuleDef} (h1 : r1.trigger = r.trigger)
    (known : List String) {r' : EF.RuleDef} (href : RuleRef M σ (EF.guardObligation known r1) r')
    {ec : enfflash_core.eval.Clause V} {fr : Nat} (hL : Loaded M σP σC r'.trigger ec fr)
    (hS : ∀ i, SameAt M σ σP i (EF.clauseNames r'.trigger)) {v : Val S.voc} {i : ℕ}
    (hs : THolds N σ v i cl.trigger)
    (hstart : (EF.Effect.held e).any (·.marker) = true → GPHolds M σ v i (EF.outTp "_start"))
    (hguard : (feF M (.not (.lookup (EF.dropPrefix r1.event 4) r1.params))).sat σ v i) :
    ∃ v', (∀ x ∈ ruleOut (EF.guardObligation known r1), (M.var x).val < fr → v' (M.var x) = v (M.var x)) ∧
      (Mean.clauseF (clauseBack S ec)).sat σC v' i := by
  have e0 := triggerToClause_weaker hC hσ ht v i hs
  have e1 : EHolds M σ v i r1.trigger := by
    rw [h1, (effectRule_out hr).1]
    split
    · rename_i hm; exact addGuard_fwd e0 (hstart hm)
    · exact e0
  have e2 := guardObligation_trigger known r1 e1 hguard
  obtain ⟨v', hv', hc⟩ := eholds_ref_loaded href.2.1 hL hS e2
  exact ⟨v', fun x hx hlt => hv' _ ⟨x, hx, rfl⟩ hlt, hc⟩
