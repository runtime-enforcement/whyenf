/-
  Towards `Covered` (`Final.lean`): the rules of the loaded program in the program read back.
-/
import Proof.RulesBack
import Proof.RuleBinds

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable {V : Type} [Vals V]

theorem forall₂_flatMap {α β γ δ : Type} {R : α → β → Prop} {Q : γ → δ → Prop} {f : α → List γ} {g : β → List δ} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → (∀ a b, R a b → List.Forall₂ Q (f a) (g b)) →
      List.Forall₂ Q (l.flatMap f) (l'.flatMap g)
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons h hs, H => by
    simp only [List.flatMap_cons]
    exact List.rel_append (H _ _ h) (forall₂_flatMap hs H)

theorem mem_sectionsAux {Voc : Draft.Vocabulary} (its : List (Draft.Item Voc.toNames)) :
    ∀ (cur : Option (Draft.SecKind × List (Draft.Item Voc.toNames))) (sec : Draft.SecKind × List (Draft.Item Voc.toNames)),
    sec ∈ Draft.sections its cur → ∀ it ∈ sec.2, it ∈ its ∨ ∃ g, cur = some g ∧ it ∈ g.2 := by
  induction its with
  | nil =>
    intro cur sec h it hit
    cases cur with
    | none => simp [Draft.sections] at h
    | some g =>
      simp only [Draft.sections, List.mem_singleton] at h; subst h; exact .inr ⟨_, rfl, hit⟩
  | cons x r ih =>
    intro cur sec h it hit
    cases x with
    | sec k =>
      cases cur with
      | none =>
        simp only [Draft.sections] at h
        rcases ih _ sec h it hit with h1 | ⟨g, hg, h2⟩
        · exact .inl (.tail _ h1)
        · cases hg; simp at h2
      | some g =>
        simp only [Draft.sections, List.mem_cons] at h
        rcases h with rfl | h
        · exact .inr ⟨_, rfl, hit⟩
        · rcases ih _ sec h it hit with h1 | ⟨g', hg, h2⟩
          · exact .inl (.tail _ h1)
          · cases hg; simp at h2
    | _ =>
      simp only [Draft.sections] at h
      split at h
      · rcases ih _ sec h it hit with h1 | ⟨g, hg, h2⟩
        · exact .inl (.tail _ h1)
        · cases cur with
          | none => cases hg
          | some g0 =>
            simp only [Option.map_some, Option.some.injEq] at hg; subst hg
            rcases List.mem_append.1 h2 with h2 | h2
            · exact .inr ⟨g0, rfl, h2⟩
            · simp at h2; subst h2; exact .inl (.head _)
      · rcases ih _ sec h it hit with h1 | h1
        · exact .inl (.tail _ h1)
        · exact .inr h1

/-- An item of a section of a program is an item of it. -/
theorem mem_sections_items {Voc : Draft.Vocabulary} {P : Draft.Program Voc.toNames} {sec : Draft.SecKind × List (Draft.Item Voc.toNames)}
    (hs : sec ∈ Draft.sections P.items none) {it : Draft.Item Voc.toNames} (hit : it ∈ sec.2) : it ∈ P.items := by
  rcases mem_sectionsAux P.items none sec hs it hit with h | ⟨g, hg, _⟩
  · exact h
  · cases hg

section
variable {R : Type} (S : Sem V) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hp : liftProgram l.prog = some prog)
include hp

/-- **A rule of a section of the loaded program is a rule of a section of the program read
    back.** -/
theorem rule_in_readback {sec₀ : Efc.Core.Section} (hs : sec₀ ∈ l.prog.sections) {cr : Efc.Core.Rule}
    (hr : cr ∈ sec₀.rules) :
    ∃ k er, liftRule cr = some er ∧ ruleBack S k er ∈ (readback S l prog kinds ws tpv).prog.items ∧
      (∃ sec ∈ (Draft.sections (readback S l prog kinds ws tpv).prog.items none), ruleBack S k er ∈ sec.2) ∧
      (readback S l prog kinds ws tpv).excuse (ruleBack S k er) = whenExcuse er.when := by
  obtain ⟨sec, hsec, hcorr⟩ := forall₂_mem_left (sections_corr S hp (kinds := kinds) (ws := ws) (tpv := tpv)) hs
  obtain ⟨it, hit, k, er, hl, rfl, -, hk⟩ := forall₂_mem_left hcorr.2 hr
  refine ⟨k, er, hl, mem_sections_items hsec hit, ⟨sec, hsec, hit⟩, ?_⟩
  obtain ⟨_, hsecs, _⟩ := liftProgram_some hp
  have hf : List.Forall₂ (fun r₀ r => liftRule r₀ = some r) (Efc.Check.rules l.prog) (allRules prog) := by
    unfold Efc.Check.rules allRules
    exact forall₂_flatMap hsecs fun s₀ s h => by
      simp only [liftSection, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨rs, hrs, rfl⟩ := h
      exact liftList_some hrs
  have ha : (allRules prog)[k]? = some er := by
    rcases forall₂_getElem? hf k with ⟨h1, -⟩ | ⟨a, b, h1, h2, h3⟩
    · rw [hk] at h1; cases h1
    · rw [hk] at h1; cases h1; rw [hl] at h3; cases h3; exact h2
  show ((((allRules prog)[(label k).id.length]?).map (whenExcuse ·.when)).getD 0) = _
  rw [label_length, ha]; rfl

end

end EnfflashVerified
