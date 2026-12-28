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
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof Logic Trace

variable {V : Type} [Vals V]

variable {S : Sem V} {M : EFNames V} {N : Names Efc.TVar V}

/-- **The trigger condition of `Covered`** for the clause `c` and the loaded rule `cr` of its
    effect `e`. -/
theorem covered_trig (hC : Compat M N) (hid : IdentVar N) {σ S' σP σC : Draft.Str S.voc}
    (hσ : CmpOk M N σ)
    {ctx : Enf.Ctx} {m : Enf.LetMap}
    {c : LClause S.voc} {cl : Enf.Clause} {e : Enf.Effect} (hec : EffCorr N ctx m e c.eff)
    {τ : UFormula S.voc} (hτ : formula N (EF.triggerFormula cl.trigger) = some τ)
    (Θ : ℕ → (S.voc.𝕍 → S.voc.𝔻) → Prop)
    (htσ : ∀ w i, Θ i w → c.trig.sat S' w i → τ.sat σ w i)
    {trig : EF.EClause} (ht : EF.triggerToClause cl.trigger = .ok trig)
    {labelOf : String → Option String} {r : EF.RuleDef} (hr : EF.effectRule labelOf trig e = some r)
    (known : List String) {r' : EF.RuleDef} (href : RuleRef M σ (EF.guardObligation known r) r')
    {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hoksf : LoadProof.Ok sf) (hA : Agree M sf)
    (hR : Reord M sf.orders σP σC) {exs : List (List Core.Clause)} {cr : Core.Rule}
    (hof : RuleOf s0 sf exs r' cr) {er : engine.Rule V} (hl : liftRule cr = some er)
    (hS : ∀ i, SameAt M σ σP i (EF.clauseNames r'.trigger)) (dl : ℕ → ℕ)
    (hstart : ∀ i, (EF.Effect.held e).any (·.marker) = true →
      ∃ d, ∀ w : (S.voc.𝕍 → S.voc.𝔻), w (M.var "_start") = d → GPHolds M σ w i (EF.outTp "_start"))
    (hsv : ∀ x, x ≠ "_start" → M.var x ≠ M.var "_start")
    (hsf : ∀ x ∈ Efc.fv (EF.triggerFormula cl.trigger), EF.san x.1 ≠ "_start")
    (hpar : ∀ x ∈ EF.tesVars r.params, x ≠ "_start")
    (hobl : ∀ w i, (r.action == .cause && EF.isPrefix r.event "Cau_") = true →
      (r.delay.isSome || r.tpOffset.isSome) = false → known.contains (EF.dropPrefix r.event 4) = true →
      ¬ (feF M (.not (.lookup (EF.dropPrefix r.event 4) r.params))).sat σ w i → c.eff.Holds S' dl w i)
    (ξ' : UFormula S.voc)
    (hξ : ∀ (w w' : (S.voc.𝕍 → S.voc.𝔻)) i, (∀ x ∈ ruleOut (EF.guardObligation known r), x ≠ "_start" →
        (M.var x).val < sf.fresh → w' (M.var x) = w (M.var x)) → ξ'.sat S' w' i → c.eff.xi.sat S' w i) :
    ∀ w i, Θ i w → c.trig.sat S' w i →
      c.eff.Holds S' dl w i ∨ ∃ w' : (S.voc.𝕍 → S.voc.𝔻),
        ((ruleClause (signOf er.cause) er.event (Terms.abs S er.args) (whenBack er.when).1
          (whenBack er.when).2 (clauseBack S er.trigger) ξ').eff.Holds S' dl w' i → c.eff.Holds S' dl w i) ∧
        (Mean.clauseF (clauseBack S er.trigger)).sat σC w' i := by
  have hL : Loaded M σP σC r'.trigger er.trigger sf.fresh := by
    obtain ⟨hin, -⟩ := hof
    have hlc : liftClause cr.trigger = some er.trigger := by
      simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hl
      obtain ⟨_, _, _, _, _, _, c', hc, rfl⟩ := hl
      exact hc
    exact loadedIn_Loaded hok0 hoksf hA hR hin hlc
  have hkeep := keep_eff hA hC hok0 hr href hof hl hec dl ξ' hpar hξ
  exact clause_trigger_gen hC hid hσ hec hτ Θ htσ ht hr known href hL hS dl hstart hsv hsf hobl _
    (fun w w' i h hE => hkeep w w' i h hE)

end EnfflashVerified

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof Logic Trace

variable {V : Type} [Vals V]

variable {S : Sem V} {M : EFNames V} {N : Names Efc.TVar V}

/-- **An immediate cause is that of a `cau` effect.** -/
theorem immediate_cau {labelOf : String → Option String} {trig : EF.EClause} {e : Enf.Effect}
    {r : EF.RuleDef} (hr : EF.effectRule labelOf trig e = some r) {ctx : Enf.Ctx} {m : Enf.LetMap}
    {l : LEff S.voc} (hcorr : EffCorr N ctx m e l) (ha : (r.action == .cause) = true)
    (hd : (r.delay.isSome || r.tpOffset.isSome) = false) :
    ∃ n ts, e = .cau n ts ∧ r.event = EF.san n ∧ r.params = ts.map EF.termToEf := by
  unfold EF.effectRule at hr
  cases e with
  | cau n ts =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hr
    subst hr; exact ⟨n, ts, rfl, rfl, rfl⟩
  | sup n ts =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hr
    subst hr; exact absurd ha (show (EF.RAction.suppress == EF.RAction.cause) ≠ true by decide)
  | evCau i n ts h =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hr
    subst hr
    obtain ⟨b, ξ, -, hdl, -⟩ := hcorr
    cases i with
    | B a b' => simp [EF.Interval.right] at hd
    | U a => simp [delayOf] at hdl
  | evSup i n ts h =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hr
    subst hr; exact absurd ha (show (EF.RAction.suppress == EF.RAction.cause) ≠ true by decide)
  | nextCau is n ts =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hr
    subst hr; simp at hd
  | nextSup is n ts =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hr
    subst hr; exact absurd ha (show (EF.RAction.suppress == EF.RAction.cause) ≠ true by decide)
  | nextTT is => simp at hr

theorem isPrefix_eq {s p : String} (h : EF.isPrefix s p = true) : s = p ++ EF.dropPrefix s p.length := by
  unfold EF.isPrefix at h
  unfold EF.dropPrefix
  obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 h
  apply String.ext
  rw [String.toList_append, String.toList_ofList, ← ht]
  simp [String.length]

/-- **Where an obligation's guard fails, the clause's effect holds on `withObl σ Γ`**
    (`hobl` of `covered_trig`), for an effect that the compiler checked. -/
theorem hobl_main (hC : Compat M N) {tnf : Enf.TNFormula} (hchk : EF.oblEffectsOk tnf = true)
    {cl : Enf.Clause} (hcl : cl ∈ tnf.clauses) {e : Enf.Effect} (he : e ∈ cl.effects)
    {ctx : Enf.Ctx} {m : Enf.LetMap} {c : LClause S.voc} (hcorr : EffCorr N ctx m e c.eff)
    {labelOf : String → Option String} {trig : EF.EClause} {r : EF.RuleDef}
    (hr : EF.effectRule labelOf trig e = some r) {σ : Draft.Str S.voc} {Γ : Set (Obl S.voc)}
    (hΓ : ∀ x ∈ tnf.letNames, (N.ev x, N.ev ("Cau_" ++ x), Sign.plus) ∈ Γ)
    (har : ∀ x ∈ tnf.letNames, S.voc.ι (N.ev ("Cau_" ++ x)) = S.voc.ι (N.ev x)) (known : List String) (dl : ℕ → ℕ) :
    ∀ w i, (r.action == .cause && EF.isPrefix r.event "Cau_") = true →
      (r.delay.isSome || r.tpOffset.isSome) = false → known.contains (EF.dropPrefix r.event 4) = true →
      ¬ (feF M (.not (.lookup (EF.dropPrefix r.event 4) r.params))).sat σ w i →
      c.eff.Holds (withObl σ Γ) dl w i := by
  intro w i h1 h2 _ hg
  simp only [Bool.and_eq_true] at h1
  obtain ⟨n, ts, rfl, hev, hpar⟩ := immediate_cau hr hcorr h1.1 h2
  have hck : (!EF.isPrefix (EF.san n) "Cau_" || (EF.isPrefix n "Cau_" &&
      tnf.letNames.contains (EF.dropPrefix n 4))) = true := by
    unfold EF.oblEffectsOk at hchk
    have := List.all_eq_true.1 (List.all_eq_true.1 hchk cl hcl) _ he
    simpa using this
  rw [hev] at h1
  simp only [h1.2, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.contains_iff_mem] at hck
  obtain ⟨hp, hx⟩ := hck
  have hn : n = "Cau_" ++ EF.dropPrefix n 4 := isPrefix_eq hp
  rw [hev, hpar, hn] at hg
  rw [hn] at hev
  have hcau := obl_guard hC (hΓ _ hx) ts hg
  simp only [EffCorr] at hcorr
  rw [hcorr, hn]
  exact hcau

end EnfflashVerified
