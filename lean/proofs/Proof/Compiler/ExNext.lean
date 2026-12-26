/-
  The excuse index of a rule read back is the one the loader gave it (`excuse_index`), and a
  rule without a validation filter is never excused (`ex_next`, for `RuleOk.exNext`).
-/
import Proof.Compiler.LoadRules
import Proof.Cover
import Proof.Excuse

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open Efc LoadProof

variable {V : Type} [Vals V]

/-- A deferred rule's excuse index, lifted, is the one the loader gave it. -/
theorem excuse_index {s0 sf : Load.St} {exs : List (List Core.Clause)} {rd : EF.RuleDef} {cr : Core.Rule}
    (h : RuleOf s0 sf exs rd cr) {er : engine.Rule V} (hl : liftRule cr = some er)
    (hw : er.when ≠ .Now) : ExcuseIs s0 sf exs rd cr.trigger (whenExcuse er.when) := by
  obtain ⟨-, -, -, -, e, hwi, hex⟩ := h
  simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hl
  obtain ⟨_, _, _, _, w, hw', _, _, rfl⟩ := hl
  cases hc : cr.when with
  | now => rw [hc] at hw'; cases hw'; exact absurd rfl hw
  | delay n x =>
    rw [hc] at hw' hwi
    simp only [liftWhen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hw'
    obtain ⟨_, _, y, hy, rfl⟩ := hw'
    simp only [whenExcuse, usize_some hy]
    rw [hwi.1]; exact hex
  | next n x =>
    rw [hc] at hw' hwi
    simp only [liftWhen, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hw'
    obtain ⟨_, _, y, hy, rfl⟩ := hw'
    simp only [whenExcuse, usize_some hy]
    rw [hwi.1]; exact hex

/-- **A rule without a validation filter is never excused.** -/
theorem ex_next {R : Type} (S : Sem V) {l : Efc.Core.Loaded} {prog : engine.Program V}
    {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
    (hp : liftProgram l.prog = some prog) (h0 : l.prog.excuses[0]? = some [])
    {s0 sf : Load.St} {exs : List (List Core.Clause)} {rd : EF.RuleDef} {cr : Core.Rule}
    (h : RuleOf s0 sf exs rd cr) (hv : rd.validate = none) {er : engine.Rule V} (hl : liftRule cr = some er)
    (hw : er.when ≠ .Now) {k : ℕ}
    (hx : (readback S l prog kinds ws tpv).excuse (ruleBack S k er) = whenExcuse er.when)
    {RI : Paper.Interpretation S.voc} {E : Paper.Val S.voc} :
    ¬ (readback S l prog kinds ws tpv).applies ((readback S l prog kinds ws tpv).excuse (ruleBack S k er)) RI E := by
  have := excuse_index h hl hw
  unfold ExcuseIs at this
  rw [hv] at this
  rw [hx, this]
  exact applies_zero S hp h0

end EnfflashVerified
