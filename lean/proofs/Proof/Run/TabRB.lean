/-
  **The table rows of a run of the program read back have the arity of their relation**
  (`readback_tables_ar`), from the columns of its definitions (`defOk`, `Typed`) and the
  arity of the tests.
-/
import Proof.Run.Tables
import Proof.Run.Cmp

namespace EnfflashVerified
open Paper Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open EnfflashCore.Ext Trace Logic LoadProof

variable {V : Type} [Vals V]

section
variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds)

include hok hA hp hk in
theorem readback_cols (hι : Typed S l) : ColsAr (readback S l prog kinds ws tpv) := by
  intro ℓ lag p cols w a r hit
  have hd : (p, Paper.Item.table ℓ lag p cols w a r) ∈ (readback S l prog kinds ws tpv).prog.defs := by
    simp only [Paper.Program.defs, List.mem_filterMap, Option.map_eq_some_iff]
    exact ⟨_, hit, p, rfl, rfl⟩
  have hP := passes hok
  rcases defs_back S table hok hA hp hk _ hd with ⟨d₀, hd₀, d', hl, h2⟩ | ⟨t, ht, h2⟩
  · have hn := liftDef_name hl
    have hdo := hP.defOk d₀ hd₀
    cases d₀ with
    | table p₀ cols₀ a₀ r₀ =>
      simp only [liftDef, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hl
      obtain ⟨pp, hpp, xs, hxs, _, _, _, _, rfl⟩ := hl
      simp only [defBack, Paper.Item.table.injEq] at h2
      obtain ⟨-, -, rfl, rfl, -⟩ := h2
      have hw : Efc.Check.width l.rels p₀ = some cols₀.length := by
        cases r₀ <;> simp only [Efc.Check.defOk, Bool.and_eq_true, beq_iff_eq] at hdo <;>
          first | exact hdo.1 | exact hdo.1.1
      rw [colsBack, List.length_map, (liftList_some hxs).length_eq.symm]
      exact (hι _ _ (by rw [(u32_some hpp).1]; exact hw)).symm
    | lagged p₀ cols₀ a₀ b₀ c₀ =>
      simp only [liftDef, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hl
      obtain ⟨pp, hpp, xs, hxs, _, _, _, _, _, _, rfl⟩ := hl
      simp only [defBack, Paper.Item.table.injEq] at h2
      obtain ⟨-, -, rfl, rfl, -⟩ := h2
      have hw : Efc.Check.width l.rels p₀ = some cols₀.length := by
        simp only [Efc.Check.defOk, Bool.and_eq_true, beq_iff_eq] at hdo; exact hdo.1
      rw [colsBack, List.length_map, (liftList_some hxs).length_eq.symm]
      exact (hι _ _ (by rw [(u32_some hpp).1]; exact hw)).symm
    | let_ p₀ cols₀ c₀ =>
      simp only [liftDef, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hl
      obtain ⟨pp, hpp, xs, hxs, _, _, rfl⟩ := hl
      simp [defBack] at h2
    | agg p₀ f₀ args₀ groups₀ vars₀ c₀ =>
      simp only [liftDef, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hl
      obtain ⟨pp, hpp, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hl
      simp [defBack] at h2
  · simp [testBack] at h2

include hk in
/-- **The fixed rows have the arity of their relation.** -/
theorem readback_fixed_ar (hchecks : RunCheck.checksOk l = true)
    {T : EF.Cmp → V → V → Prop}
    (hTest : ∀ (f' : U32) op, l.tests[f'.val]? = some op → ∀ ds, ds ∈ S.test f' ↔ ∃ x y, ds = [x, y] ∧ T op x y)
    (hιC : ∀ (p : U32) f, l.rels[p.val]? = some (.check f) → S.voc.ι p = 2) :
    ∀ q r, r ∈ (readback S l prog kinds ws tpv).fixed q → r.length = S.voc.ι q := by
  intro q r hfx
  have hfx' : r ∈ (match kinds[q.val]? with
      | some (.Check f) => S.test f
      | _ => ∅) := hfx
  split at hfx'
  · rename_i f hkf
    rcases liftRels_get hk q.val with ⟨-, h2⟩ | ⟨r0, kk, h1, h2, h3⟩
    · rw [h2] at hkf; cases hkf
    rw [h2] at hkf; cases hkf
    cases r0 with
    | rows w sp => simp only [liftRel, Option.some.injEq] at h3; cases h3
    | test a c =>
      simp only [liftRel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h3
      obtain ⟨_, _, _, _, h3⟩ := h3; cases h3
    | check f₀ =>
      simp only [liftRel, Option.map_eq_map, Option.map_eq_some_iff] at h3
      obtain ⟨f', hf', hfe⟩ := h3
      cases hfe
      have hlt : f₀ < l.tests.length := by
        unfold RunCheck.checksOk at hchecks
        have := List.all_eq_true.1 hchecks _ (List.mem_of_getElem? h1)
        simpa using this
      obtain ⟨op, hop⟩ : ∃ op, l.tests[f₀]? = some op := ⟨_, List.getElem?_eq_getElem hlt⟩
      obtain ⟨x, y, rfl, -⟩ := (hTest f op (by rw [(u32_some hf').1]; exact hop) r).1 hfx'
      rw [hιC q f₀ h1]; rfl
  · exact absurd hfx' (Set.notMem_empty _)

include hok hA hp hk in
/-- **The rows of `tablesAt` in a run have the arity of their relation.** -/
theorem readback_tables_ar (hι : Typed S l) (hchecks : RunCheck.checksOk l = true)
    {T : EF.Cmp → V → V → Prop}
    (hTest : ∀ (f' : U32) op, l.tests[f'.val]? = some op → ∀ ds, ds ∈ S.test f' ↔ ∃ x y, ds = [x, y] ∧ T op x y)
    (hιC : ∀ (p : U32) f, l.rels[p.val]? = some (.check f) → S.voc.ι p = 2)
    {Cau Sup : Set U32} {ρ : Paper.Trace S.voc.toSignature} (hρ : ρ.length = ⊤)
    (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)) :
    ∀ n t p r, r ∈ Ext.tablesAt (readback S l prog kinds ws tpv) (TI _ Cau Sup hρ hall n) t p →
      r.length = S.voc.ι p := by
  intro n t p r hr
  refine tablesAt_ar (readback_cols S table hok hA hp hk hι) ?_ (tabs_ar (readback_cols S table hok hA hp hk hι) _ _ _ _ n) t p r hr
  intro q r hfx
  have hfx' : r ∈ (match kinds[q.val]? with
      | some (.Check f) => S.test f
      | _ => ∅) := hfx
  split at hfx'
  · rename_i f hkf
    rcases liftRels_get hk q.val with ⟨-, h2⟩ | ⟨r0, kk, h1, h2, h3⟩
    · rw [h2] at hkf; cases hkf
    rw [h2] at hkf; cases hkf
    cases r0 with
    | rows w sp => simp only [liftRel, Option.some.injEq] at h3; cases h3
    | test a c =>
      simp only [liftRel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h3
      obtain ⟨_, _, _, _, h3⟩ := h3; cases h3
    | check f₀ =>
      simp only [liftRel, Option.map_eq_map, Option.map_eq_some_iff] at h3
      obtain ⟨f', hf', hfe⟩ := h3
      cases hfe
      have hlt : f₀ < l.tests.length := by
        unfold RunCheck.checksOk at hchecks
        have := List.all_eq_true.1 hchecks _ (List.mem_of_getElem? h1)
        simpa using this
      obtain ⟨op, hop⟩ : ∃ op, l.tests[f₀]? = some op := ⟨_, List.getElem?_eq_getElem hlt⟩
      obtain ⟨x, y, rfl, -⟩ := (hTest f op (by rw [(u32_some hf').1]; exact hop) r).1 hfx'
      rw [hιC q f₀ h1]; rfl
  · exact absurd hfx' (Set.notMem_empty _)

end

end EnfflashVerified
