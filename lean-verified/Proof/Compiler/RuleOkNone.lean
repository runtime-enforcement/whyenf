/-
  `RuleOk` for a rule of the program read back (`ruleok_of`): the fields that do not depend on
  the run come from `rule_static` and `rule_plain`; the excuse fields are given. For a rule
  without a validation filter (`ruleok_none`) the excuse is `⊥`, which no rule's excuse applies
  to (`ex_next`).
-/
import Proof.RuleStatic
import Proof.Compiler.ExNext

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open EnfflashCore.Ext Trace Efc LoadProof

section
variable {R : Type} (S : Sem V) {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : ℕ → V}
  {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature} {hρ : ρ.length = ⊤}
  {hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)}

/-- **`RuleOk` for a rule read back**, given its excuse's fields. -/
theorem ruleok_of (table : ℕ → table.Table V R) (hok : Efc.Check.ok l = true) (hr : Efc.Check.ruleOk l = true)
    (hF : FunTyped S l) (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    {r₀ : Efc.Core.Rule} (hr₀ : r₀ ∈ Efc.Check.rules l.prog) {er : engine.Rule V} (hl : liftRule r₀ = some er)
    (k : ℕ) (ξ : EnfflashVerified.UFormula S.voc) (SX : Paper.Str S.voc.toSignature)
    (hx : ∀ Vs : Set U32, Mean.ABinds (clauseBack S er.trigger) Vs →
      (∀ n ∈ Efc.Load.firstNums r₀.trigger, ∀ x, u32 n = some x → x ∈ Vs) →
      (∀ (v w : Paper.Val S.voc) j, (∀ y ∈ Vs, v y = w y) → ξ.sat SX v j → ξ.sat SX w j) ∧
      (∀ N, (whenBack er.when).1 = none → (whenBack er.when).2 = some N → ∀ j v, v.Covers Vs →
        (Mean.clauseF (clauseBack S er.trigger)).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v j →
        (readback S l prog kinds ws tpv).applies ((readback S l prog kinds ws tpv).excuse (ruleBack S k er))
          (tablesAt (readback S l prog kinds ws tpv) (TI _ Cau Sup hρ hall (j + N)) (τI _ Cau Sup hρ hall (j + N))) v → ξ.sat SX v j) ∧
      (∀ N, (whenBack er.when).1 = some N → ∀ j n v, v.Covers Vs →
        (Mean.clauseF (clauseBack S er.trigger)).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v j →
        j < n → AtTime (readback S l prog kinds ws tpv) Cau Sup hρ hall n (τI _ Cau Sup hρ hall j + N) →
        (readback S l prog kinds ws tpv).applies ((readback S l prog kinds ws tpv).excuse (ruleBack S k er))
          (tablesAt (readback S l prog kinds ws tpv) (TI _ Cau Sup hρ hall n) (τI _ Cau Sup hρ hall j + N)) v → ξ.sat SX v j)) :
    ∃ Vs : Set U32, Mean.ABinds (clauseBack S er.trigger) Vs ∧
      RuleOk (readback S l prog kinds ws tpv) Cau Sup hρ hall (ruleBack S k er) (signOf er.cause) er.event
        (Terms.abs S er.args) (whenBack er.when).1 (whenBack er.when).2 (clauseBack S er.trigger) Vs ξ SX := by
  obtain ⟨Vs, hb, ha, hev, hn⟩ := rule_static S hok hr hF hr₀ hl
  have hpl := rule_plain S table hr hp hk hr₀ hl (ws := ws) (tpv := tpv)
  obtain ⟨hfv, hxn, hxd⟩ := hx Vs hb hn
  exact ⟨Vs, hb, hb, ha, hev, hpl.1, fun _ j a h => arity_plain hAr hpl.1 j a h, hfv, hxn, hxd⟩

/-- **The excuse fields for a rule without a validation filter**, with the excuse `⊥`. -/
theorem excuse_none (hp : liftProgram l.prog = some prog) (h0 : l.prog.excuses[0]? = some [])
    {s0 sf : Load.St} {exs : List (List Core.Clause)} {rd : EF.RuleDef} {r₀ : Core.Rule}
    (hof : RuleOf s0 sf exs rd r₀) (hv : rd.validate = none) {er : engine.Rule V} (hl : liftRule r₀ = some er)
    {k : ℕ} (hxk : (readback S l prog kinds ws tpv).excuse (ruleBack S k er) = whenExcuse er.when)
    (SX : Paper.Str S.voc.toSignature) (Vs : Set U32) :
    (∀ (v w : Paper.Val S.voc) j, (∀ y ∈ Vs, v y = w y) → (EnfflashVerified.UFormula.neg .top).sat SX v j →
      (EnfflashVerified.UFormula.neg .top).sat SX w j) ∧
    (∀ N, (whenBack er.when).1 = none → (whenBack er.when).2 = some N → ∀ j v, v.Covers Vs →
      (Mean.clauseF (clauseBack S er.trigger)).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v j →
      (readback S l prog kinds ws tpv).applies ((readback S l prog kinds ws tpv).excuse (ruleBack S k er))
        (tablesAt (readback S l prog kinds ws tpv) (TI _ Cau Sup hρ hall (j + N)) (τI _ Cau Sup hρ hall (j + N))) v →
        (EnfflashVerified.UFormula.neg .top).sat SX v j) ∧
    (∀ N, (whenBack er.when).1 = some N → ∀ j n v, v.Covers Vs →
      (Mean.clauseF (clauseBack S er.trigger)).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v j →
      j < n → AtTime (readback S l prog kinds ws tpv) Cau Sup hρ hall n (τI _ Cau Sup hρ hall j + N) →
      (readback S l prog kinds ws tpv).applies ((readback S l prog kinds ws tpv).excuse (ruleBack S k er))
        (tablesAt (readback S l prog kinds ws tpv) (TI _ Cau Sup hρ hall n) (τI _ Cau Sup hρ hall j + N)) v →
        (EnfflashVerified.UFormula.neg .top).sat SX v j) := by
  have hnow : ∀ {a b : Option ℕ}, whenBack er.when = (a, b) → (a.isSome ∨ b.isSome) → er.when ≠ .Now := by
    intro a b h hab hn; rw [hn] at h; simp only [whenBack, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp at hab
  refine ⟨fun _ _ _ _ h => h, fun N h1 h2 j v _ _ happ => ?_, fun N h1 j n v _ _ _ _ happ => ?_⟩
  · exact absurd happ (ex_next S hp h0 hof hv hl (hnow (Prod.ext h1 h2) (by simp)) hxk)
  · exact absurd happ (ex_next S hp h0 hof hv hl
      (hnow (b := (whenBack er.when).2) (Prod.ext h1 rfl) (by simp)) hxk)

end

end EnfflashVerified
