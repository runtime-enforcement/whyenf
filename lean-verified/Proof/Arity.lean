/-
  Arities. If the semantics gives each name the width the program gives it (`Typed`), every
  effect of a rule of the program read back is an event of the right arity (`effOk_arity`).
-/
import Proof.EvOk
import Proof.RulesBack
import Proof.Values

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable (S : Sem V)

/-- The semantics gives each relation of rows the width the program gives it (check relations,
    such as comparisons, keep the arity of their tests). -/
def Typed (l : Efc.Core.Loaded) : Prop :=
  ∀ (p : U32) (w : ℕ), Efc.Check.width l.rels p.val = some w → S.ι p = w

theorem terms_abs_length : ∀ {args : List Efc.Core.Term} {ts : eval.Terms V}, liftTerms args = some ts →
    (Terms.abs S ts).length = args.length
  | [], ts, h => by simp only [liftTerms, Option.some.injEq] at h; subst h; rfl
  | t :: args, ts, h => by
    simp only [liftTerms, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t', _, ts', hts, rfl⟩ := h
    simp [Terms.abs, terms_abs_length hts]

section
variable {R : Type} (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : ℕ → V}
  (hok : Efc.Check.ok l = true) (hp : liftProgram l.prog = some prog)

include hok hp in
/-- **The effects of the rules read back have the arity of their name.** -/
theorem effOk_arity (hι : Typed S l) :
    Keep.EffOk (readback S l prog kinds ws tpv) (fun e => e.2.length = S.ι e.1) := by
  intro ℓ α p ts delay next c hit v a ha
  obtain ⟨r₀, hr₀, r', hl, i, he⟩ := writes_back S hp hit (by simp [Keep.writes])
  simp only [ruleBack, Paper.Item.rule.injEq] at he
  obtain ⟨_, _, rfl, rfl, _⟩ := he
  simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hl
  obtain ⟨p', hp', ts', hts, _, _, _, _, rfl⟩ := hl
  have hw := ((passes hok).rules r₀ hr₀).2.1
  show a.length = S.ι p'
  rw [Fin.evalList_length ha, terms_abs_length S hts, hι p' _ (by rw [(u32_some hp').1]; exact hw)]

end

end EnfflashVerified
