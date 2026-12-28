/-
  From an effect of a clause of the compiler to the rule the engine runs for it
  (`effect_rule`, `rule_index`, `rule_loaded`): the effect has a rule (`effectRule`), which is,
  guarded, in the list that `compile_rules` relates to the program's rules; the rule at that
  index is loaded into a section.
-/
import Proof.Compiler.RuleEff
import Proof.Compiler.Future

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval EnfflashCore LoadProof

variable {V : Type} [Vals V]

variable {S : Sem V} {N : Names Efc.TVar V}

/-- An effect that corresponds to one of the logic has a rule, among those of its clause. -/
theorem effect_rule {ctx : Enf.Ctx} {m : Enf.LetMap} {e : Enf.Effect} {l : Logic.LEff S.voc}
    (hc : EffCorr N ctx m e l) {cl : Enf.Clause} (he : e ∈ cl.effects) {rs : List EF.RuleDef}
    (hrs : EF.clauseRules cl = .ok rs) :
    ∃ trig labelOf r, EF.triggerToClause cl.trigger = .ok trig ∧ EF.effectRule labelOf trig e = some r ∧
      r ∈ rs := by
  obtain ⟨trig, labelOf, ht, rfl⟩ := clauseRules_mem hrs
  obtain ⟨r, hr⟩ : ∃ r, EF.effectRule labelOf trig e = some r := by
    cases e <;> simp [EF.effectRule, EffCorr] at hc ⊢
  exact ⟨trig, labelOf, r, ht, hr, List.mem_filterMap.2 ⟨e, he, hr⟩⟩

/-- The rule of a clause of the compiler is, guarded, in the list of all of them. -/
theorem rule_in_flatten {cls : List Enf.Clause} {perClause : List (List EF.RuleDef)}
    (h : cls.mapM EF.clauseRules = .ok perClause) {cl : Enf.Clause} (hcl : cl ∈ cls) {r : EF.RuleDef}
    (hr : ∀ rs, EF.clauseRules cl = .ok rs → r ∈ rs) (known : List String) :
    EF.guardObligation known r ∈ perClause.flatten.map (EF.guardObligation known) := by
  obtain ⟨rs, hrs, hrel⟩ := forall₂_mem_left'' (mapM_except_forall₂ h) cl hcl
  exact List.mem_map.2 ⟨r, List.mem_flatten.2 ⟨rs, hrs, hr rs hrel⟩, rfl⟩
where
  forall₂_mem_left'' {α β : Type} {R : α → β → Prop} :
      ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ a ∈ l, ∃ b ∈ l', R a b
    | _, _, .nil, _, h => by cases h
    | _, _, .cons hab hs, a, h => by
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨b, hb, h⟩ := forall₂_mem_left'' hs a h
        exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

/-- An element of a list related to the program's rules has a rule at some index. -/
theorem rule_index {α : Type} {R : α → EF.RuleDef → Prop} {L : List α} {rules : List EF.RuleDef}
    (h : List.Forall₂ R L rules) {x : α} (hx : x ∈ L) :
    ∃ i rd, i < rules.length ∧ rules[i]? = some rd ∧ R x rd := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hlen := h.length_eq
  rcases forall₂_getElem? h i with ⟨h1, -⟩ | ⟨a, b, h1, h2, h3⟩
  · simp [List.getElem?_eq_getElem hi] at h1
  · rw [List.getElem?_eq_getElem hi, Option.some.injEq] at h1; subst h1
    exact ⟨i, b, by omega, h2, h3⟩

/-- **The rule at an index of the program is loaded**, into a section of the loaded program. -/
theorem rule_loaded {pg : EF.Program} {l : Core.Loaded} (h : Load.load pg = .ok l) :
    ∃ s0 sf : Load.St, LoadProof.Ok s0 ∧ Step s0 sf ∧ LoadProof.Ok sf ∧ l.prog.excuses[0]? = some [] ∧
      (Load.loadGo pg).run {} = .ok (l, sf) ∧
      (∀ it ∈ pg.items, (∃ d ∈ l.prog.defs, DefOf s0 sf it d) ∨ FilterOf s0 sf it) ∧
      ∀ i rd, i < pg.rules.length → pg.rules[i]? = some rd →
        ∃ sec ∈ l.prog.sections, ∃ cr ∈ sec.rules, RuleOf s0 sf l.prog.excuses rd cr ∧
          (cr.when = .now → rd.validate = none) := by
  obtain ⟨s0, sf, hok0, hst, hoksf, -, -, hits, -, -, -, hsecs, h0, hin, -, hrun⟩ := load_full h
  refine ⟨s0, sf, hok0, hst, hoksf, h0, hrun, hits, fun i rd hi hrd => ?_⟩
  exact secsOf_rule hsecs i (hin i hi) rd (by simpa using hrd)

end EnfflashVerified
