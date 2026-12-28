/-
  The trigger condition of `Covered` for a clause of the logic (`clause_trigger`): where its
  trigger holds on `S'`, either its effect holds already (the obligation guard of the rule fails,
  so the let of the obligation holds) or the clause of the engine's rule holds on the run, under
  a valuation that covers what the rule binds and keeps the effect.
-/
import Proof.Compiler.ArgVars
import Proof.Compiler.FvVars
import Proof.Compiler.FilterLet
import Proof.Compiler.Agg
import Proof.Final

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof Logic Trace

variable {V : Type} [Vals V]

variable {S : Sem V} {M : EFNames V} {N : Names Efc.TVar V}

/-- A held effect's rule has a delay. -/
theorem held_delay {ctx : Enf.Ctx} {m : Enf.LetMap} {e : Enf.Effect} {l : LEff S.voc}
    (hcorr : EffCorr N ctx m e l) {hh : Enf.Held} (hhe : EF.Effect.held e = some hh)
    {labelOf : String → Option String} {trig : EF.EClause} {r : EF.RuleDef}
    (hr : EF.effectRule labelOf trig e = some r) : r.delay.isSome = true := by
  unfold EF.effectRule at hr
  cases e with
  | evCau i n ts h | evSup i n ts h =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hr
    subst hr
    obtain ⟨b, ξ, -, hdl, -⟩ := hcorr
    cases i with
    | B a b' => rfl
    | U a => simp [delayOf] at hdl
  | _ => simp [EF.Effect.held] at hhe

theorem clause_trigger_gen (hC : Compat M N) (hid : IdentVar N) {σ S' σP σC : Draft.Str S.voc}
    (hσ : CmpOk M N σ)
    {ctx : Enf.Ctx} {m : Enf.LetMap}
    {c : LClause S.voc} {cl : Enf.Clause} {e : Enf.Effect} (hec : EffCorr N ctx m e c.eff)
    {τ : UFormula S.voc} (hτ : formula N (EF.triggerFormula cl.trigger) = some τ)
    (Θ : ℕ → (S.voc.𝕍 → S.voc.𝔻) → Prop)
    (htσ : ∀ w i, Θ i w → c.trig.sat S' w i → τ.sat σ w i)
    {trig : EF.EClause} (ht : EF.triggerToClause cl.trigger = .ok trig)
    {labelOf : String → Option String} {r : EF.RuleDef} (hr : EF.effectRule labelOf trig e = some r)
    (known : List String) {r' : EF.RuleDef} (href : RuleRef M σ (EF.guardObligation known r) r')
    {ec : enfflash_core.eval.Clause V} {fr : Nat} (hL : Loaded M σP σC r'.trigger ec fr)
    (hS : ∀ i, SameAt M σ σP i (EF.clauseNames r'.trigger)) (dl : ℕ → ℕ)
    (hstart : ∀ i, (EF.Effect.held e).any (·.marker) = true →
      ∃ d, ∀ w : (S.voc.𝕍 → S.voc.𝔻), w (M.var "_start") = d → GPHolds M σ w i (EF.outTp "_start"))
    (hsv : ∀ x, x ≠ "_start" → M.var x ≠ M.var "_start")
    (hsf : ∀ x ∈ Efc.fv (EF.triggerFormula cl.trigger), EF.san x.1 ≠ "_start")
    (hobl : ∀ w i, (r.action == .cause && EF.isPrefix r.event "Cau_") = true →
      (r.delay.isSome || r.tpOffset.isSome) = false → known.contains (EF.dropPrefix r.event 4) = true →
      ¬ (feF M (.not (.lookup (EF.dropPrefix r.event 4) r.params))).sat σ w i → c.eff.Holds S' dl w i)
    (E' : (S.voc.𝕍 → S.voc.𝔻) → ℕ → Prop)
    (hkeep : ∀ w w' i, (∀ x ∈ ruleOut (EF.guardObligation known r), x ≠ "_start" → (M.var x).val < fr →
      w' (M.var x) = w (M.var x)) → E' w' i → c.eff.Holds S' dl w i) :
    ∀ w i, Θ i w → c.trig.sat S' w i →
      c.eff.Holds S' dl w i ∨ ∃ w' : (S.voc.𝕍 → S.voc.𝔻), (E' w' i → c.eff.Holds S' dl w i) ∧
        (Mean.clauseF (clauseBack S ec)).sat σC w' i := by
  intro w i hΘ htr
  have hτσ := htσ w i hΘ htr
  by_cases hg : (r.action == .cause && EF.isPrefix r.event "Cau_") = true ∧
      (r.delay.isSome || r.tpOffset.isSome) = false ∧ known.contains (EF.dropPrefix r.event 4) = true ∧
      ¬ (feF M (.not (.lookup (EF.dropPrefix r.event 4) r.params))).sat σ w i
  · exact .inl (hobl w i hg.1 hg.2.1 hg.2.2.1 hg.2.2.2)
  · have hguard : (r.action == .cause && EF.isPrefix r.event "Cau_") = true →
        (r.delay.isSome || r.tpOffset.isSome) = false → known.contains (EF.dropPrefix r.event 4) = true →
        (feF M (.not (.lookup (EF.dropPrefix r.event 4) r.params))).sat σ w i := by
      intro h1 h2 h3; by_contra h4; exact hg ⟨h1, h2, h3, h4⟩
    -- the valuation with `_start` at the time-point, for a rule with a marked held excuse
    obtain ⟨w₀, hw₀, hst, hnm⟩ : ∃ w₀ : (S.voc.𝕍 → S.voc.𝔻), (∀ y, y ≠ M.var "_start" → w₀ y = w y) ∧
        ((EF.Effect.held e).any (·.marker) = true → GPHolds M σ w₀ i (EF.outTp "_start")) ∧
        ((EF.Effect.held e).any (·.marker) = false → w₀ = w) := by
      cases hm : (EF.Effect.held e).any (·.marker)
      · exact ⟨w, fun _ _ => rfl, (fun h => by cases h), fun _ => rfl⟩
      · obtain ⟨d, hd⟩ := hstart i hm
        exact ⟨Function.update w (M.var "_start") d, fun y hy => Function.update_of_ne hy _ _,
          fun _ => hd _ (by simp), (fun h => by cases h)⟩
    have hτ₀ : τ.sat σ w₀ i := by
      refine (Mean.sat_congr τ σ w₀ w i fun y hy => hw₀ y ?_).2 hτσ
      obtain ⟨x, hx, rfl⟩ := formula_fvc hid _ hτ y hy
      rw [← hC.var]; exact hsv _ (hsf x hx)
    have hs := trigger_of_formula (S := S) hτ hτ₀
    have hguard₀ : (r.action == .cause && EF.isPrefix r.event "Cau_") = true →
        (r.delay.isSome || r.tpOffset.isSome) = false → known.contains (EF.dropPrefix r.event 4) = true →
        (feF M (.not (.lookup (EF.dropPrefix r.event 4) r.params))).sat σ w₀ i := by
      intro h1 h2 h3
      cases hm : (EF.Effect.held e).any (·.marker)
      · rw [hnm hm]; exact hguard h1 h2 h3
      · cases hhe : EF.Effect.held e with
        | none => rw [hhe] at hm; cases hm
        | some hh =>
          have := held_delay hec hhe hr
          simp [this] at h2
    obtain ⟨v', hv', hsat⟩ := rule_trigger_loaded hC hσ ht hr rfl known href hL hS hs hst hguard₀
    refine .inr ⟨v', hkeep w v' i (fun x hx hne hlt => ?_), hsat⟩
    rw [hv' x hx hlt]; exact hw₀ _ (hsv x hne)

theorem clause_trigger (hC : Compat M N) (hid : IdentVar N) {σ S' σP σC : Draft.Str S.voc}
    (hσ : CmpOk M N σ)
    {P : Draft.Str S.voc → Prop} (hP : P S') {ctx : Enf.Ctx} {m : Enf.LetMap}
    {c : LClause S.voc} {cl : Enf.Clause} {e : Enf.Effect} (hcorr : Corr P N ctx m c cl e)
    (htrans : ∀ τ : UFormula S.voc, formula N (EF.triggerFormula cl.trigger) = some τ →
      ∀ w i, τ.sat S' w i → τ.sat σ w i)
    {trig : EF.EClause} (ht : EF.triggerToClause cl.trigger = .ok trig)
    {labelOf : String → Option String} {r : EF.RuleDef} (hr : EF.effectRule labelOf trig e = some r)
    (known : List String) {r' : EF.RuleDef} (href : RuleRef M σ (EF.guardObligation known r) r')
    {ec : enfflash_core.eval.Clause V} {fr : Nat} (hL : Loaded M σP σC r'.trigger ec fr)
    (hS : ∀ i, SameAt M σ σP i (EF.clauseNames r'.trigger)) (dl : ℕ → ℕ)
    (hstart : ∀ i, (EF.Effect.held e).any (·.marker) = true →
      ∃ d, ∀ w : (S.voc.𝕍 → S.voc.𝔻), w (M.var "_start") = d → GPHolds M σ w i (EF.outTp "_start"))
    (hsv : ∀ x, x ≠ "_start" → M.var x ≠ M.var "_start")
    (hsf : ∀ x ∈ Efc.fv (EF.triggerFormula cl.trigger), EF.san x.1 ≠ "_start")
    (hobl : ∀ w i, (r.action == .cause && EF.isPrefix r.event "Cau_") = true →
      (r.delay.isSome || r.tpOffset.isSome) = false → known.contains (EF.dropPrefix r.event 4) = true →
      ¬ (feF M (.not (.lookup (EF.dropPrefix r.event 4) r.params))).sat σ w i → c.eff.Holds S' dl w i)
    (E' : (S.voc.𝕍 → S.voc.𝔻) → ℕ → Prop)
    (hkeep : ∀ w w' i, (∀ x ∈ ruleOut (EF.guardObligation known r), x ≠ "_start" → (M.var x).val < fr →
      w' (M.var x) = w (M.var x)) → E' w' i → c.eff.Holds S' dl w i) :
    ∀ w i, c.trig.sat S' w i →
      c.eff.Holds S' dl w i ∨ ∃ w' : (S.voc.𝕍 → S.voc.𝔻), (E' w' i → c.eff.Holds S' dl w i) ∧
        (Mean.clauseF (clauseBack S ec)).sat σC w' i := by
  intro w i htr
  obtain ⟨-, hec, -, τ, hτ, -, hmon⟩ := hcorr
  exact clause_trigger_gen hC hid hσ hec hτ (fun _ _ => True)
    (fun w i _ htr => htrans τ hτ w i (hmon S' hP w i htr)) ht hr known href hL hS dl hstart hsv hsf
    hobl E' hkeep w i trivial htr

theorem ruleClause_args {Voc : Vocabulary} (α : Sign) (p : Voc.ℰ) (ts : List (Term Voc.toNames)) (dl nx : Option ℕ)
    (c : Draft.Clause Voc.toNames) (ξ : UFormula Voc) : (ruleClause α p ts dl nx c ξ).eff.args = ts := by
  unfold ruleClause; split <;> rfl

/-- The effect `l` with the excuse `ξ`. -/
def Logic.LEff.withX {Voc : Vocabulary} : LEff Voc → UFormula Voc → LEff Voc
  | .now α e ts, _ => .now α e ts
  | .ev α b e ts _, ξ => .ev α b e ts ξ
  | .nexts α n e ts _, ξ => .nexts α n e ts ξ

/-- The excuse of a deferred effect (`⊤` for one now, which has none). -/
def Logic.LEff.xi {Voc : Vocabulary} : LEff Voc → UFormula Voc
  | .now .. => .top
  | .ev _ _ _ _ ξ | .nexts _ _ _ _ ξ => ξ

theorem ruleClause_withX {Voc : Vocabulary} (α : Sign) (p : Voc.ℰ) (ts : List (Term Voc.toNames)) (dl nx : Option ℕ)
    (c : Draft.Clause Voc.toNames) (ξ ξ' : UFormula Voc) :
    (ruleClause α p ts dl nx c ξ').eff = (ruleClause α p ts dl nx c ξ).eff.withX ξ' := by
  unfold ruleClause; split <;> rfl

theorem signed_congr {Voc : Vocabulary} {S : Draft.Str Voc} {α : Sign} {e : Voc.ℰ} {ts : List (Term Voc.toNames)}
    {w w' : Voc.𝕍 → Voc.𝔻} {j : ℕ} (h : ∀ y ∈ Term.varsList ts, w y = w' y) :
    Signed α e ts S w j ↔ Signed α e ts S w' j := by
  have hp := Mean.sat_congr (.pred e ts) S w w' j fun y hy => h y (by simpa [Draft.Formula.fv, Term.varsList] using hy)
  cases α with
  | plus => exact hp
  | minus => exact not_congr hp

/-- **An effect with another excuse gives the effect** under valuations that agree on its
    arguments, if the other excuse gives its excuse. -/
theorem holds_withX {Voc : Vocabulary} {S : Draft.Str Voc} {dl : ℕ → ℕ} {l : LEff Voc} {ξ' : UFormula Voc}
    {w w' : Voc.𝕍 → Voc.𝔻} {i : ℕ} (hag : ∀ y ∈ Term.varsList l.args, w y = w' y)
    (hξ : ξ'.sat S w' i → l.xi.sat S w i) (h : (l.withX ξ').Holds S dl w' i) : l.Holds S dl w i := by
  cases l with
  | now α e ts => exact (signed_congr hag).2 h
  | ev α b e ts ξ =>
    rcases h with h | ⟨h1, h2, h3⟩
    · exact .inl (hξ h)
    · exact .inr ⟨h1, h2, (signed_congr hag).2 h3⟩
  | nexts α n e ts ξ =>
    obtain ⟨h1, h | h⟩ := h
    · exact ⟨h1, .inl (hξ h)⟩
    · exact ⟨h1, .inr ((signed_congr hag).2 h)⟩

/-- Valuations that agree on the variables of a loaded rule's parameters (below `fresh`) agree
    on its arguments. -/
theorem keep_args {s0 sf : Load.St} (hok0 : LoadProof.Ok s0) (hA : Agree M sf) {es : List EF.TE}
    {cts : List Core.Term} (h : ArgsIn s0 sf es cts) {w w' : (S.voc.𝕍 → S.voc.𝔻)}
    (hag : ∀ x ∈ EF.tesVars es, (M.var x).val < sf.fresh → w' (M.var x) = w (M.var x)) :
    ∀ y ∈ Term.varsList (teTs (S := S) M es), w y = w' y := by
  intro y hy
  obtain ⟨x, hx, rfl, hlt⟩ := argsIn_vars hok0 hA h y hy
  exact (hag x hx hlt).symm

/-- **The effect of a rule, with an excuse `ξ'`, gives the clause's effect** under the engine's
    valuation, which agrees on the rule's parameters, if `ξ'` gives the clause's excuse there. -/
theorem keep_eff {sf : Load.St} (hA : Agree M sf) (hC : Compat M N) {s0 : Load.St} (hok0 : LoadProof.Ok s0)
    {σ S' : Draft.Str S.voc} {e : Enf.Effect} {trig : EF.EClause} {labelOf : String → Option String}
    {r : EF.RuleDef} (hr : EF.effectRule labelOf trig e = some r) {known : List String} {r' : EF.RuleDef}
    (href : RuleRef M σ (EF.guardObligation known r) r') {exs : List (List Core.Clause)} {cr : Core.Rule}
    (hof : RuleOf s0 sf exs r' cr) {er : engine.Rule V} (hl : liftRule cr = some er)
    {ctx : Enf.Ctx} {m : Enf.LetMap} {l : LEff S.voc} (hcorr : EffCorr N ctx m e l) (dl : ℕ → ℕ)
    (ξ' : UFormula S.voc) (hpar : ∀ x ∈ EF.tesVars r.params, x ≠ "_start")
    (hξ : ∀ (w w' : (S.voc.𝕍 → S.voc.𝔻)) i, (∀ x ∈ ruleOut (EF.guardObligation known r), x ≠ "_start" →
        (M.var x).val < sf.fresh → w' (M.var x) = w (M.var x)) → ξ'.sat S' w' i → l.xi.sat S' w i) :
    ∀ (w w' : (S.voc.𝕍 → S.voc.𝔻)) i, (∀ x ∈ ruleOut (EF.guardObligation known r), x ≠ "_start" →
        (M.var x).val < sf.fresh → w' (M.var x) = w (M.var x)) →
      (ruleClause (signOf er.cause) er.event (Terms.abs S er.args) (whenBack er.when).1
        (whenBack er.when).2 (clauseBack S er.trigger) ξ').eff.Holds S' dl w' i → l.Holds S' dl w i := by
  obtain ⟨ξ, heq⟩ := rule_eff hA hC hok0 hr href hof hl hcorr (clauseBack S er.trigger)
  intro w w' i hag h
  rw [ruleClause_withX _ _ _ _ _ _ ξ, heq] at h
  have hshape : r' = { EF.guardObligation known r with trigger := r'.trigger } := href.1
  have fp : r'.params = (EF.guardObligation known r).params := by rw [hshape]
  obtain ⟨-, -, -, hargs, -⟩ := hof
  have hargsM : l.args = teTs M r'.params := by
    have := congrArg LEff.args heq
    rw [← this, ruleClause_args]
    simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨_, _, ets, hets, _, _, _, _, rfl⟩ := hl
    exact argsIn_abs hA hok0 hargs hets
  refine holds_withX (fun y hy => ?_) (hξ w w' i hag) h
  rw [hargsM] at hy
  have fp' : (EF.guardObligation known r).params = r.params := by rw [guardObligation_shape known r]
  refine keep_args hok0 hA hargs (fun x hx hlt => hag x ?_ (hpar x (by rw [← fp', ← fp]; exact hx)) hlt) y hy
  simp only [ruleOut, List.mem_append]; left; rw [← fp]; exact hx

end EnfflashVerified
