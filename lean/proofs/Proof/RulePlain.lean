/-
  The events of the rules are plain in the program read back (`rule_plain`): no definition or
  test defines them, they are not checks, and they are not `_tp`.
-/
import Proof.Cover
import Proof.OutAgree

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open EnfflashCore.Ext Trace

variable {V : Type} [Vals V]

section
variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}

theorem rule_plain (hr : Efc.Check.ruleOk l = true) (hp : liftProgram l.prog = some prog)
    (hk : liftRels table l.rels = some kinds) {r₀ : Efc.Core.Rule} (hr₀ : r₀ ∈ Efc.Check.rules l.prog)
    {er : engine.Rule V} (hl : liftRule r₀ = some er) :
    er.event ∈ plainEvents (readback S l prog kinds ws tpv) := by
  have RP := rulePasses hr
  have hev : er.event.val = r₀.event := by
    simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨_, he, _, _, _, _, _, _, rfl⟩ := hl
    exact (u32_some he).1
  obtain ⟨w, sp, hrow⟩ := RP.rows r₀ hr₀
  have hkind : kinds[r₀.event]? = some (.Rows (table r₀.event)) := by
    rcases liftRels_get hk r₀.event with ⟨h1, -⟩ | ⟨r, k, h1, h2, h3⟩
    · rw [hrow] at h1; cases h1
    · rw [hrow] at h1; cases h1; simp only [liftRel] at h3; cases h3; exact h2
  obtain ⟨hdefs, -, -⟩ := liftProgram_some hp
  refine ⟨fun d hd he => ?_, ?_, fun n a hin => ?_⟩
  · obtain ⟨q, it⟩ := d
    simp only at he; subst he
    obtain ⟨hit, hn⟩ := mem_defs.1 hd
    have hi : (readback S l prog kinds ws tpv).prog.items = (Efc.Check.evalOrder l).filterMap
        (itemOf S prog kinds (winOf ws)) ++ secItems S 0 prog.sections.val := rfl
    rw [hi, List.mem_append] at hit
    rcases hit with hit | hit
    · obtain ⟨p, _, hip⟩ := List.mem_filterMap.1 hit
      rcases itemOf_cases S hip with ⟨d', hd', -, hit'⟩ | ⟨t, ht, -, hit'⟩
      · rw [hit', defName_back, Option.some.injEq] at hn
        obtain ⟨d₀, hd₀, hl'⟩ := forall₂_mem_right hdefs hd'
        have := (u32_some (defLift hl').name).1
        exact RP.notDef r₀ hr₀ d₀ hd₀ (by rw [← this, hn, hev])
      · rw [hit', testName_back, Option.some.injEq] at hn
        obtain ⟨a', -, hka⟩ := testsOf_name ht
        rw [hn, hev, hkind] at hka; cases hka
    · rw [secItems_defName S _ _ _ hit] at hn; cases hn
  · show (match kinds[er.event.val]? with | some (.Check f) => S.test f | _ => ∅) = ∅
    rw [hev, hkind]
  · obtain ⟨-, hn, -⟩ := hin
    rw [hev] at hn
    exact RP.notTp r₀ hr₀ hn
end

end EnfflashVerified
