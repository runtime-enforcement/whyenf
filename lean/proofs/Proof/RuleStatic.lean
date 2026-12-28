/-
  The fields of `RuleOk` that do not depend on the run (`rule_static`): the trigger of a rule
  read back binds a set of variables that has those of its arguments, and those that the loader counts
  as the trigger's (`firstNums`).
-/
import Proof.RulePlain
import Proof.Bridge
import Spec.Env

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable {V : Type} [Vals V]

theorem rule_static (S : Sem V) {l : Efc.Core.Loaded} (hok : Efc.Check.ok l = true) (hr : Efc.Check.ruleOk l = true)
    {r₀ : Efc.Core.Rule} (hr₀ : r₀ ∈ Efc.Check.rules l.prog) {er : engine.Rule V} (hl : liftRule r₀ = some er) :
    ∃ Vs : Set U32, Mean.ABinds (clauseBack S er.trigger) Vs ∧ Draft.Term.varsList (Terms.abs S er.args) ⊆ Vs ∧
      ∀ n ∈ Efc.Load.firstNums r₀.trigger, ∀ x, u32 n = some x → x ∈ Vs := by
  simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hl
  obtain ⟨_, _, ets, hts, _, _, c', hc, rfl⟩ := hl
  exact rule_binds_back S hc ((passes hok).conjRules r₀ hr₀) ((rulePasses hr).binds r₀ hr₀) hts

end EnfflashVerified
