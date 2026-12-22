/-
  The fields of `RuleOk` that do not depend on the run (`rule_static`): the trigger of a rule
  read back binds a set of variables that has those of its arguments, which then evaluate if
  functions have the arities they are used with (`FunTyped`); caused events have the arity of
  their relation (`arity_plain`) on structures whose rows do (`Mean.Arity`).
-/
import Proof.RulePlain
import Proof.Bridge

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

/-- The functions of the semantics have the arities that the rules' arguments use. -/
def FunTyped (S : Sem V) (l : Efc.Core.Loaded) : Prop :=
  ∀ r₀ ∈ Efc.Check.rules l.prog, ∀ ets : eval.Terms V, liftTerms r₀.args = some ets → TermsArity (Terms.abs S ets)

theorem rule_static (S : Sem V) {l : Efc.Core.Loaded} (hok : Efc.Check.ok l = true) (hr : Efc.Check.ruleOk l = true)
    (hF : FunTyped S l) {r₀ : Efc.Core.Rule} (hr₀ : r₀ ∈ Efc.Check.rules l.prog) {er : engine.Rule V}
    (hl : liftRule r₀ = some er) :
    ∃ Vs : Set U32, Mean.ABinds (clauseBack S er.trigger) Vs ∧ Paper.Term.varsList (Terms.abs S er.args) ⊆ Vs ∧
      (∀ v : Paper.Val S.voc, v.Covers Vs → (Paper.Term.evalList v (Terms.abs S er.args)).isSome) ∧
      ∀ n ∈ Efc.Load.firstNums r₀.trigger, ∀ x, u32 n = some x → x ∈ Vs := by
  simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hl
  obtain ⟨_, _, ets, hts, _, _, c', hc, rfl⟩ := hl
  obtain ⟨Vs, hb, ha, hn⟩ := rule_binds_back S hc ((passes hok).conjRules r₀ hr₀) ((rulePasses hr).binds r₀ hr₀) hts
  exact ⟨Vs, hb, ha, fun v hv => evalList_isSome (hF r₀ hr₀ ets hts) fun x hx => hv x (ha hx), hn⟩

/-- **Where the trigger of a rule read back holds, its valuation covers the variables it binds.** -/
theorem rule_covers (S : Sem V) {l : Efc.Core.Loaded} (hok : Efc.Check.ok l = true) (hr : Efc.Check.ruleOk l = true)
    {r₀ : Efc.Core.Rule} (hr₀ : r₀ ∈ Efc.Check.rules l.prog) {er : engine.Rule V} (hl : liftRule r₀ = some er)
    {Vs : Set U32} (hb : Mean.ABinds (clauseBack S er.trigger) Vs) {σ : Paper.Str S.voc.toSignature}
    {v : Paper.Val S.voc} {i : ℕ} (hs : (Mean.clauseF (clauseBack S er.trigger)).sat σ v i) : v.Covers Vs := by
  simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hl
  obtain ⟨_, _, ets, hts, _, _, c', hc, rfl⟩ := hl
  have hconj' := conjOk_lift hc ((passes hok).conjRules r₀ hr₀)
  rcases clauseBack_eq S hconj' with ⟨hg, he⟩ | ⟨π, he, -⟩
  · simp only [he] at hb hs
    intro x hx
    rw [← hb] at hx
    obtain ⟨n, hn, -⟩ := filter_abs_vars S hc hx
    have hb' := (rulePasses hr).binds r₀ hr₀
    unfold Efc.Check.ruleBinds at hb'
    have hg0 : r₀.trigger.guards = [] := by
      have := (liftClause_some hc).1
      rw [hg] at this
      exact List.forall₂_nil_right_iff.1 this
    simp only [hg0, Bool.and_eq_true, List.isEmpty_iff] at hb'
    rw [hb'.1] at hn; cases hn
  · simp only [he] at hb hs
    obtain ⟨hd, -⟩ := hs
    obtain ⟨ψ, hψ, hsψ⟩ := (Mean.disjF_sat _).1 hd
    obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 hψ
    rw [Mean.conjF_sat] at hsψ
    rw [← (hb κ hκ).1]
    rintro x ⟨γ, hγ, hx⟩
    exact Mean.atom_covers γ (hsψ γ hγ) x hx

section
open Paper Ext Trace
variable {Voc : Vocabulary} {X : XProgram Voc} {Cau Sup : Set Voc.ℰ} {ρ : Paper.Trace Voc.toSignature}
  {hρ : ρ.length = ⊤} {hall : ∀ k, ∃ st σ, (enforcer X Cau Sup).run ρ k = some (some st, σ)}

/-- Caused events have the arity of their relation. -/
theorem arity_plain (hA : Mean.Arity X (τI X Cau Sup hρ hall) (DI X Cau Sup hρ hall) (CI X Cau Sup hρ hall)
      (NI X Cau Sup hρ hall)) {p : Voc.ℰ} (hnd : ∀ d ∈ X.prog.defs, d.1 ≠ p) (j : ℕ) (a : List Voc.𝔻)
    (h : (p, a) ∈ CI X Cau Sup hρ hall j) : a.length = Voc.ι p := by
  have hRI : Mean.RI X (τI X Cau Sup hρ hall) (DI X Cau Sup hρ hall) (CI X Cau Sup hρ hall)
      (NI X Cau Sup hρ hall) j p = {r | (p, r) ∈ (DI X Cau Sup hρ hall j \ NI X Cau Sup hρ hall j) ∪
        CI X Cau Sup hρ hall j} := xinterp_event X.prog _ hnd
  exact hA j p a (by rw [hRI]; exact .inr h)
end

end EnfflashVerified
