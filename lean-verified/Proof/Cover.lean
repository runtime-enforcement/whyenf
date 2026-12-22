/-
  Towards `Covered` (`Final.lean`): the rules of the loaded program in the program read back.
-/
import Proof.RulesBack
import Proof.RuleBinds

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

theorem mem_sectionsAux {Voc : Paper.Vocabulary} (its : List (Paper.Item Voc)) :
    ∀ (cur : Option (Paper.SecKind × List (Paper.Item Voc))) (sec : Paper.SecKind × List (Paper.Item Voc)),
    sec ∈ Paper.sectionsAux its cur → ∀ it ∈ sec.2, it ∈ its ∨ ∃ g, cur = some g ∧ it ∈ g.2 := by
  induction its with
  | nil =>
    intro cur sec h it hit
    cases cur with
    | none => simp [Paper.sectionsAux] at h
    | some g =>
      simp only [Paper.sectionsAux, List.mem_singleton] at h; subst h; exact .inr ⟨_, rfl, hit⟩
  | cons x r ih =>
    intro cur sec h it hit
    cases x with
    | sec k =>
      cases cur with
      | none =>
        simp only [Paper.sectionsAux] at h
        rcases ih _ sec h it hit with h1 | ⟨g, hg, h2⟩
        · exact .inl (.tail _ h1)
        · cases hg; simp at h2
      | some g =>
        simp only [Paper.sectionsAux, List.mem_cons] at h
        rcases h with rfl | h
        · exact .inr ⟨_, rfl, hit⟩
        · rcases ih _ sec h it hit with h1 | ⟨g', hg, h2⟩
          · exact .inl (.tail _ h1)
          · cases hg; simp at h2
    | _ =>
      simp only [Paper.sectionsAux] at h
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
theorem mem_sections_items {Voc : Paper.Vocabulary} {P : Paper.Program Voc} {sec : Paper.SecKind × List (Paper.Item Voc)}
    (hs : sec ∈ P.sections) {it : Paper.Item Voc} (hit : it ∈ sec.2) : it ∈ P.items := by
  rcases mem_sectionsAux P.items none sec hs it hit with h | ⟨g, hg, _⟩
  · exact h
  · cases hg

section
variable {R : Type} (S : Sem V) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : ℕ → V}
  (hp : liftProgram l.prog = some prog)
include hp

/-- **A rule of a section of the loaded program is a rule of a section of the program read
    back.** -/
theorem rule_in_readback {sec₀ : Efc.Core.Section} (hs : sec₀ ∈ l.prog.sections) {cr : Efc.Core.Rule}
    (hr : cr ∈ sec₀.rules) :
    ∃ k er, liftRule cr = some er ∧ ruleBack S k er ∈ (readback S l prog kinds ws tpv).prog.items ∧
      ∃ sec ∈ (readback S l prog kinds ws tpv).prog.sections, ruleBack S k er ∈ sec.2 := by
  obtain ⟨sec, hsec, hcorr⟩ := forall₂_mem_left (sections_corr S hp (kinds := kinds) (ws := ws) (tpv := tpv)) hs
  obtain ⟨it, hit, k, er, hl, rfl, -⟩ := forall₂_mem_left hcorr.2 hr
  exact ⟨k, er, hl, mem_sections_items hsec hit, sec, hsec, hit⟩

end

end EnfflashVerified
