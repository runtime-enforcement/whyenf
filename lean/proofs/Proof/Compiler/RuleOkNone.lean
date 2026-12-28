/-
  `RuleOk` for a rule of the program read back (`ruleok_of`): the fields that do not depend on
  the run come from `rule_static` and `rule_plain`; the excuse fields are given. For a rule
  without a validation filter (`ruleok_none`) the excuse is `⊥`, which no rule's excuse applies
  to (`ex_next`).
-/
import Proof.RuleStatic
import Proof.Compiler.ExNext
import Proof.Compiler.HeldVars

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open EnfflashCore.Ext Trace Efc LoadProof
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)

variable {V : Type} [Vals V]

section
variable {R : Type} (S : Sem V) {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, runA (enforcer (readback S l prog kinds ws tpv) Cau Sup) ρ k = some (some st, σ)}

/-- **`RuleOk` for a rule read back**, given its excuse's fields. -/
theorem ruleok_of (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hr : Efc.Check.ruleOk l = true)
    (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    {r₀ : Efc.Core.Rule} (hr₀ : r₀ ∈ Efc.Check.rules l.prog) {er : engine.Rule V} (hl : liftRule r₀ = some er)
    (k : ℕ) (ξ : EnfflashVerified.UFormula S.voc) (SX : Draft.Str S.voc)
    (hx : ∀ Vs : Set U32, Mean.ABinds (clauseBack S er.trigger) Vs →
      (∀ n ∈ Efc.Load.firstNums r₀.trigger, ∀ x, u32 n = some x → x ∈ Vs) →
      (∀ (v w : S.voc.𝕍 → S.voc.𝔻) j, (∀ y ∈ Vs, v y = w y) → ξ.sat SX v j → ξ.sat SX w j) ∧
      (∀ N, (whenBack er.when).1 = none → (whenBack er.when).2 = some N → ∀ j (v : Draft.Val S.voc), v.Covers Vs →
        (Mean.clauseF (clauseBack S er.trigger)).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v.tot j →
        (readback S l prog kinds ws tpv).applies ((readback S l prog kinds ws tpv).excuse (ruleBack S k er))
          (tablesAt (readback S l prog kinds ws tpv) (TI _ Cau Sup hρ hall (j + N)) (τI _ Cau Sup hρ hall (j + N))) v → ξ.sat SX v.tot j) ∧
      (∀ N, (whenBack er.when).1 = some N → ∀ j n (v : Draft.Val S.voc), v.Covers Vs →
        (Mean.clauseF (clauseBack S er.trigger)).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v.tot j →
        j < n → AtTime (readback S l prog kinds ws tpv) Cau Sup hρ hall n (τI _ Cau Sup hρ hall j + N) →
        (readback S l prog kinds ws tpv).applies ((readback S l prog kinds ws tpv).excuse (ruleBack S k er))
          (tablesAt (readback S l prog kinds ws tpv) (TI _ Cau Sup hρ hall n) (τI _ Cau Sup hρ hall j + N)) v → ξ.sat SX v.tot j)) :
    ∃ Vs : Set U32, Mean.ABinds (clauseBack S er.trigger) Vs ∧
      RuleOk (readback S l prog kinds ws tpv) Cau Sup hρ hall (ruleBack S k er) (signOf er.cause) er.event
        (Terms.abs S er.args) (whenBack er.when).1 (whenBack er.when).2 (clauseBack S er.trigger) Vs ξ SX := by
  obtain ⟨Vs, hb, ha, hn⟩ := rule_static S hok hr hr₀ hl
  have hpl := rule_plain S table hr hp hk hr₀ hl (ws := ws) (tpv := tpv)
  obtain ⟨hfv, hxn, hxd⟩ := hx Vs hb hn
  exact ⟨Vs, hb, hb, ha, hpl.1, hfv, hxn, hxd⟩

/-- **The excuse fields for a rule without a validation filter**, with the excuse `⊥`. -/
theorem excuse_none (hp : liftProgram l.prog = some prog) (h0 : l.prog.excuses[0]? = some [])
    {s0 sf : Load.St} {exs : List (List Core.Clause)} {rd : EF.RuleDef} {r₀ : Core.Rule}
    (hof : RuleOf s0 sf exs rd r₀) (hv : rd.validate = none) {er : engine.Rule V} (hl : liftRule r₀ = some er)
    {k : ℕ} (hxk : (readback S l prog kinds ws tpv).excuse (ruleBack S k er) = whenExcuse er.when)
    (SX : Draft.Str S.voc) (Vs : Set U32) :
    (∀ (v w : S.voc.𝕍 → S.voc.𝔻) j, (∀ y ∈ Vs, v y = w y) → (Draft.Formula.neg .top).sat SX v j →
      (Draft.Formula.neg .top).sat SX w j) ∧
    (∀ N, (whenBack er.when).1 = none → (whenBack er.when).2 = some N → ∀ j (v : Draft.Val S.voc), v.Covers Vs →
      (Mean.clauseF (clauseBack S er.trigger)).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v.tot j →
      (readback S l prog kinds ws tpv).applies ((readback S l prog kinds ws tpv).excuse (ruleBack S k er))
        (tablesAt (readback S l prog kinds ws tpv) (TI _ Cau Sup hρ hall (j + N)) (τI _ Cau Sup hρ hall (j + N))) v →
        (Draft.Formula.neg .top).sat SX v.tot j) ∧
    (∀ N, (whenBack er.when).1 = some N → ∀ j n (v : Draft.Val S.voc), v.Covers Vs →
      (Mean.clauseF (clauseBack S er.trigger)).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v.tot j →
      j < n → AtTime (readback S l prog kinds ws tpv) Cau Sup hρ hall n (τI _ Cau Sup hρ hall j + N) →
      (readback S l prog kinds ws tpv).applies ((readback S l prog kinds ws tpv).excuse (ruleBack S k er))
        (tablesAt (readback S l prog kinds ws tpv) (TI _ Cau Sup hρ hall n) (τI _ Cau Sup hρ hall j + N)) v →
        (Draft.Formula.neg .top).sat SX v.tot j) := by
  have hnow : ∀ {a b : Option ℕ}, whenBack er.when = (a, b) → (a.isSome ∨ b.isSome) → er.when ≠ .Now := by
    intro a b h hab hn; rw [hn] at h; simp only [whenBack, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp at hab
  refine ⟨fun _ _ _ _ h => h, fun N h1 h2 j v _ _ happ => ?_, fun N h1 j n v _ _ _ _ happ => ?_⟩
  · exact absurd happ (ex_next S hp h0 hof hv hl (hnow (Prod.ext h1 h2) (by simp)) hxk)
  · exact absurd happ (ex_next S hp h0 hof hv hl
      (hnow (b := (whenBack er.when).2) (Prod.ext h1 rfl) (by simp)) hxk)

end

end EnfflashVerified

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof Logic Trace

variable {V : Type} [Vals V]

/-- A held effect's rule has no time-point offset. -/
theorem held_tpOffset {labelOf : String → Option String} {trig : EF.EClause} {e : Enf.Effect} {hh : Enf.Held}
    (hhe : EF.Effect.held e = some hh) {r : EF.RuleDef} (h : EF.effectRule labelOf trig e = some r) :
    r.tpOffset = none := by
  unfold EF.effectRule at h
  cases e <;> simp only [EF.Effect.held, reduceCtorEq] at hhe <;>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h <;>
    (subst h; rfl)

/-- **A held effect's rule, loaded, is deferred by a delay**: it acts neither now (it has a
    validation filter) nor at a later time-point. -/
theorem held_when {labelOf : String → Option String} {trig : EF.EClause} {e : Enf.Effect}
    {hh : Enf.Held} (hhe : EF.Effect.held e = some hh) {r : EF.RuleDef} (hr : EF.effectRule labelOf trig e = some r)
    {known : List String} {S : Sem V} {M : EFNames V} {σ : Draft.Str S.voc} {r' : EF.RuleDef}
    (href : RuleRef M σ (EF.guardObligation known r) r') {s0 sf : Load.St} {exs : List (List Core.Clause)}
    {cr : Core.Rule} (hof : RuleOf s0 sf exs r' cr) (hnow : cr.when = .now → r'.validate = none)
    {er : engine.Rule V} (hl : liftRule cr = some er) :
    (whenBack er.when).2 = none ∧ er.when ≠ .Now := by
  have hshape : r' = { EF.guardObligation known r with trigger := r'.trigger } := href.1
  have htp : r'.tpOffset = none := by
    rw [hshape]; show (EF.guardObligation known r).tpOffset = none
    rw [guardObligation_shape known r]; exact (held_tpOffset hhe hr :)
  have hv : r'.validate = some (EF.validateOfHeld hh) := by
    rw [hshape]; show (EF.guardObligation known r).validate = _
    rw [guardObligation_shape known r, (effectRule_out hr).2, hhe]; rfl
  obtain ⟨-, -, -, -, x, hw, -⟩ := hof
  simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hl
  obtain ⟨_, _, _, _, w, hw', _, _, rfl⟩ := hl
  cases hc : cr.when with
  | now => rw [hv] at hnow; exact absurd (hnow hc) (by simp)
  | delay n y =>
    rw [hc] at hw'
    simp only [liftWhen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hw'
    obtain ⟨_, _, _, _, rfl⟩ := hw'
    exact ⟨rfl, by simp⟩
  | next n y =>
    rw [hc] at hw
    obtain ⟨-, -, h⟩ := hw
    rw [htp] at h; cases h

end EnfflashVerified
