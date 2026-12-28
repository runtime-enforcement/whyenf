/-
  **The comparison events of a run** (`cmp_rows`): the relation of each comparison `op` holds
  of the pairs its test accepts, when the loader declared it (`RunCheck.cmpOk`), the engine's
  test of `op` means `T op` (`hTest`), checks have arity 2 and the input has no check events.
-/
import Proof.Run.Tp

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open EnfflashCore.Ext Trace Logic LoadProof

variable {V : Type} [Vals V]

theorem cmp_beq {a b : EF.Cmp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | (exact absurd h (by decide))

theorem opt_cmp_beq {a : Option EF.Cmp} {b : EF.Cmp} (h : (a == some b) = true) : a = some b := by
  cases a with
  | none => cases h
  | some a => exact congrArg some (cmp_beq h)

section
variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds)

include hok hA hp hk in
/-- A relation without rows is no definition's and no rule's head. -/
theorem norows_free {p : U32} (hw : Efc.Check.width l.rels p.val = none)
    (hnt : ∀ a c, l.rels[p.val]? ≠ some (.test a c)) :
    (∀ d ∈ (defsOf (readback S l prog kinds ws tpv).prog), d.1 ≠ p) ∧ p ∉ Heads (readback S l prog kinds ws tpv) := by
  have hP := passes hok
  obtain ⟨hdefs', hsecs, -⟩ := liftProgram_some hp
  constructor
  · intro d hd e
    have hn := mem_defs_name hd
    rcases defs_back S table hok hA hp hk d hd with ⟨d₀, hd₀, d', hl, h2⟩ | ⟨t, ht, h2⟩
    · rw [h2, defName_back] at hn
      have hn' := Option.some.inj hn
      have := liftDef_name hl
      rw [hn', e, coreDefName_eq] at this
      have hs := hP.names d₀ hd₀
      rw [← this, hw] at hs; cases hs
    · rw [h2, testName_back] at hn
      have hn' := Option.some.inj hn
      obtain ⟨a', -, hka⟩ := testsOf_name ht
      rw [hn', e] at hka
      rcases liftRels_get hk p.val with ⟨-, h2⟩ | ⟨r, kk, h1, h2, h3⟩
      · rw [h2] at hka; cases hka
      rw [h2] at hka; cases hka
      cases r with
      | rows w sp => unfold Efc.Check.width at hw; rw [h1] at hw; cases hw
      | test a c => exact hnt a c h1
      | check f =>
        simp only [liftRel, Option.map_eq_map, Option.map_eq_some_iff] at h3
        obtain ⟨_, _, h3⟩ := h3; cases h3
  · intro hH
    have hH' : ∃ s ∈ (Draft.sections (readback S l prog kinds ws tpv).prog.items none), ∃ ℓ α ts dl nx c vf,
        Draft.Item.rule ℓ α p ts dl nx c vf ∈ s.2 := hH
    obtain ⟨s', hs', ℓ, α, ts, dl, nx, c, vf, hit⟩ := hH'
    obtain ⟨s, hs, -, hits⟩ := sections_back S table hok hA hp hk s' hs'
    obtain ⟨r, hr, k', hrk⟩ := hits _ hit
    simp only [ruleBack, Draft.Item.rule.injEq] at hrk
    obtain ⟨s₀, hs₀, hls⟩ := forall₂_mem_right hsecs hs
    simp only [liftSection, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hls
    obtain ⟨rs, hrs, rfl⟩ := hls
    obtain ⟨r₀, hr₀, hlr⟩ := forall₂_mem_right (liftList_some hrs) hr
    simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hlr
    obtain ⟨evn, hevn, _, _, _, _, _, _, rfl⟩ := hlr
    have h1 : p = evn := hrk.2.2.1
    have hmem : r₀ ∈ Efc.Check.rules l.prog := List.mem_flatMap.2 ⟨s₀, hs₀, hr₀⟩
    have hw' := (hP.rules r₀ hmem).2.1
    rw [← (u32_some hevn).1, ← h1, hw] at hw'
    cases hw'

set_option maxHeartbeats 1000000 in
include hok hA hp hk in
/-- **The events of a comparison's relation** are the pairs its test accepts. -/
theorem cmp_rows {Cau Sup : Set U32} {ρ : Trace S.voc.toSignature} (hρ : ρ.length = ⊤)
    (hall : ∀ k, ∃ st σ, runA (enforcer (readback S l prog kinds ws tpv) Cau Sup) ρ k = some (some st, σ))
    {p : U32} {f : ℕ} (hpf : l.rels[p.val]? = some (.check f)) {P : List V → Prop}
    (hT : ∀ f' : U32, f'.val = f → ∀ ds, ds ∈ S.test f' ↔ P ds)
    (hname : ∀ n, l.names[p.val]? = some n → n ≠ "_tp")
    (hin : ∀ m, ∀ ev ∈ ρ.D m, ev.e ≠ p) (i : ℕ) (ds : List V) :
    (p, ds) ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i ↔ P ds := by
  have hw : Efc.Check.width l.rels p.val = none := by unfold Efc.Check.width; rw [hpf]
  obtain ⟨hdp, hnoH⟩ := norows_free S table hok hA hp hk hw (fun a c h => by rw [hpf] at h; cases h)
  obtain ⟨kk, hkk, f', hf', hkf⟩ : ∃ kk, kinds[p.val]? = some kk ∧ ∃ f' : U32, f'.val = f ∧ kk = .Check f' := by
    rcases liftRels_get hk p.val with ⟨h1, -⟩ | ⟨r, kk, h1, h2, h3⟩
    · rw [h1] at hpf; cases hpf
    rw [h1] at hpf; cases hpf
    simp only [liftRel, Option.map_eq_map, Option.map_eq_some_iff] at h3
    obtain ⟨f', hf', rfl⟩ := h3
    exact ⟨_, h2, f', (u32_some hf').1, rfl⟩
  subst hkf
  constructor
  · intro hev
    rcases os_event_src (readback S l prog kinds ws tpv) Cau Sup hρ hall hdp hev rfl with hD | hH
    · obtain ⟨⟨Din, hDin, hDeq, -⟩, -⟩ := out_at (readback S l prog kinds ws tpv) Cau Sup hρ hall i
      have hD' : (p, ds) ∈ (tpAt (readback S l prog kinds ws tpv) Cau Sup hρ hall i).1.D := hD
      rw [hDeq] at hD'
      rcases (Set.mem_union _ _ _).1 hD' with h0 | hfx
      · obtain ⟨ev0, h0, hr⟩ := (Set.mem_image _ _ _).1 h0
        obtain ⟨m, hm⟩ := hDin h0
        exact absurd (congrArg Prod.fst hr) (hin m ev0 hm)
      · rcases (Set.mem_union _ _ _).1 hfx with hfx | hfx
        · have hfx' : ds ∈ (match kinds[p.val]? with
              | some (.Check f) => S.test f
              | _ => ∅) := hfx
          rw [hkk] at hfx'
          exact (hT f' hf' _).1 hfx'
        · have hn : l.builtins.2.2 = true ∧ l.names[p.val]? = some "_tp" ∧ _ := hfx
          exact absurd rfl (hname _ hn.2.1)
    · exact absurd hH hnoH
  · intro hP
    have hmem : ds ∈ Mean.RI (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
        (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall) i p := by
      rw [Mean.RI, xinterp_event _ _ hdp]
      refine Or.inl ⟨?_, fun hN => hnoH ((run_heads (readback S l prog kinds ws tpv) Cau Sup hρ hall i).2.2 _ hN)⟩
      obtain ⟨⟨Din, hDin, hDeq, -⟩, -⟩ := out_at (readback S l prog kinds ws tpv) Cau Sup hρ hall i
      show (p, ds) ∈ (tpAt (readback S l prog kinds ws tpv) Cau Sup hρ hall i).1.D
      rw [hDeq]
      refine Or.inr (Or.inl ?_)
      show ds ∈ (match kinds[p.val]? with
        | some (.Check f) => S.test f
        | _ => ∅)
      rw [hkk]
      exact (hT f' hf' _).2 hP
    exact hmem

include hok hA hp hk in
/-- **The tables of a comparison's relation** are the pairs its test accepts. -/
theorem cmp_tables {p : U32} {f : ℕ} (hpf : l.rels[p.val]? = some (.check f)) {P : List V → Prop}
    (hT : ∀ f' : U32, f'.val = f → ∀ ds, ds ∈ S.test f' ↔ P ds) (T : Tables S.voc) (t : ℕ) (r : List V)
    (hr : r ∈ Ext.tablesAt (readback S l prog kinds ws tpv) T t p) : P r := by
  have hw : Efc.Check.width l.rels p.val = none := by unfold Efc.Check.width; rw [hpf]
  obtain ⟨hdp, -⟩ := norows_free (ws := ws) (tpv := tpv) S table hok hA hp hk hw
    (fun a c h => by rw [hpf] at h; cases h)
  rcases hr with ⟨ℓ, cols, w, a, r', hit, -⟩ | hfx
  · have hmem : (p, Draft.Item.table ℓ false p cols w a r') ∈ (defsOf (readback S l prog kinds ws tpv).prog) := by
      simp only [defsOf, List.mem_filterMap, Option.map_eq_some_iff]
      exact ⟨_, hit, p, rfl, rfl⟩
    exact absurd rfl (hdp _ hmem)
  · obtain ⟨kk, hkk, f', hf', hkf⟩ : ∃ kk, kinds[p.val]? = some kk ∧ ∃ f' : U32, f'.val = f ∧ kk = .Check f' := by
      rcases liftRels_get hk p.val with ⟨h1, -⟩ | ⟨r, kk, h1, h2, h3⟩
      · rw [h1] at hpf; cases hpf
      rw [h1] at hpf; cases hpf
      simp only [liftRel, Option.map_eq_map, Option.map_eq_some_iff] at h3
      obtain ⟨f', hf', rfl⟩ := h3
      exact ⟨_, h2, f', (u32_some hf').1, rfl⟩
    subst hkf
    have hfx' : r ∈ (match kinds[p.val]? with
        | some (.Check f) => S.test f
        | _ => ∅) := hfx
    rw [hkk] at hfx'
    exact (hT f' hf' _).1 hfx'

end

end EnfflashVerified
