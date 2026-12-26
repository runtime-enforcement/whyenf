/-
  **The `_tp` rows of a run** (`tp_rows`): at the time-point `k`, only `[tpv k]`, and that one if
  the engine outputs `_tp` (`RunCheck.tpOk`), when the input has no `_tp` events.
-/
import Proof.Run.Bound
import Proof.Arity
import Proof.Compiler.CoverMain

namespace EnfflashVerified
open Paper Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open EnfflashCore.Ext Trace Logic LoadProof

variable {V : Type} [Vals V]

theorem tpUsed_b {tnf : Efc.Enf.TNFormula} (h : TpUsed tnf) : RunCheck.tpUsedB tnf = true := by
  obtain ⟨c, hc, e, he, hb⟩ := h
  exact List.any_eq_true.2 ⟨c, hc, List.any_eq_true.2 ⟨e, he, hb⟩⟩

section
variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds)

include hk in
theorem rows_kind {k : ℕ} (hw : Efc.Check.width l.rels k = some 1) :
    ∀ kk, kinds[k]? = some kk → (∀ f, kk ≠ .Check f) ∧ ∀ a c, kk ≠ .Test a c := by
  intro kk hkk
  unfold Efc.Check.width at hw
  rcases liftRels_get hk k with ⟨-, h2⟩ | ⟨r, kk', h1, h2, h3'⟩
  · rw [h2] at hkk; cases hkk
  rw [h2] at hkk; cases hkk
  rw [h1] at hw
  cases r with
  | rows w sp =>
    simp only [liftRel, Option.some.injEq] at h3'
    rw [← h3']
    exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | test a c => simp at hw
  | check f => simp at hw

set_option maxHeartbeats 1000000 in
include hok hA hp hk in
/-- **The `_tp` rows of a run.** -/
theorem tp_rows (hι : Typed S l) {Cau Sup : Set U32} {ρ : Paper.Trace S.voc.toSignature} (hρ : ρ.length = ⊤)
    (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ))
    {p : U32} {k0 : ℕ} (hpk : p.val = k0) (hfree : RunCheck.tpFree l k0 = true)
    (hname : l.names[k0]? = some "_tp") (hin : ∀ m, ∀ ev ∈ ρ.D m, ev.e ≠ p) :
    (∀ k r, r ∈ Mean.rowsAt (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) k p → r = [tpv (plI (readback S l prog kinds ws tpv) Cau Sup hρ hall k)]) ∧
    (l.builtins.2.2 = true → ∀ k, [tpv (plI (readback S l prog kinds ws tpv) Cau Sup hρ hall k)] ∈ Mean.rowsAt (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) k p) := by
  have hf' := hfree
  unfold RunCheck.tpFree at hf'
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hf'
  obtain ⟨⟨hrules, hdefs⟩, hw⟩ := hf'
  obtain ⟨hdefs', hsecs, -⟩ := liftProgram_some hp
  have hdp : ∀ d ∈ (readback S l prog kinds ws tpv).prog.defs, d.1 ≠ p := by
    intro d hd e
    have hn := mem_defs_name hd
    rcases defs_back S table hok hA hp hk d hd with ⟨d₀, hd₀, d', hl, h2⟩ | ⟨t, ht, h2⟩
    · rw [h2, defName_back] at hn
      have hn' := Option.some.inj hn
      have := liftDef_name hl
      rw [hn', e, hpk, coreDefName_eq] at this
      exact hdefs d₀ hd₀ this.symm
    · rw [h2, testName_back] at hn
      have hn' := Option.some.inj hn
      obtain ⟨a', -, hka⟩ := testsOf_name ht
      rw [hn', e, hpk] at hka
      exact (rows_kind table hk hw _ hka).2 _ _ rfl
  have hnoH : p ∉ Heads (readback S l prog kinds ws tpv) := by
    intro hH
    have hH' : ∃ s ∈ (readback S l prog kinds ws tpv).prog.sections, ∃ ℓ α ts dl nx c,
        Paper.Item.rule ℓ α p ts dl nx c ∈ s.2 := hH
    obtain ⟨s', hs', ℓ, α, ts, dl, nx, c, hit⟩ := hH'
    obtain ⟨s, hs, -, hits⟩ := sections_back S table hok hA hp hk s' hs'
    obtain ⟨r, hr, k', hrk⟩ := hits _ hit
    simp only [ruleBack, Paper.Item.rule.injEq] at hrk
    obtain ⟨s₀, hs₀, hls⟩ := forall₂_mem_right hsecs hs
    simp only [liftSection, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hls
    obtain ⟨rs, hrs, rfl⟩ := hls
    obtain ⟨r₀, hr₀, hlr⟩ := forall₂_mem_right (liftList_some hrs) hr
    simp only [liftRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hlr
    obtain ⟨evn, hevn, _, _, _, _, _, _, rfl⟩ := hlr
    have h1 : p = evn := hrk.2.2.1
    have := (u32_some hevn).1
    rw [← h1, hpk] at this
    exact hrules s₀ hs₀ r₀ hr₀ this.symm
  constructor
  · rintro k r ⟨ev, hev, he, rfl⟩
    rcases os_event_src (readback S l prog kinds ws tpv) Cau Sup hρ hall hdp hev he with hD | hH
    · obtain ⟨⟨Din, hDin, hDeq, -⟩, -⟩ := out_at (readback S l prog kinds ws tpv) Cau Sup hρ hall k
      have hD' : (p, ev.args) ∈ (tpAt (readback S l prog kinds ws tpv) Cau Sup hρ hall k).1.D := hD
      rw [hDeq] at hD'
      rcases (Set.mem_union _ _ _).1 hD' with h0 | hfx
      · obtain ⟨ev0, h0, hr⟩ := (Set.mem_image _ _ _).1 h0
        obtain ⟨m, hm⟩ := hDin h0
        exact absurd (congrArg Prod.fst hr) (hin m ev0 hm)
      · rcases (Set.mem_union _ _ _).1 hfx with hfx | hfx
        · have hfx' : ev.args ∈ (match kinds[p.val]? with
              | some (.Check f) => S.test f
              | _ => ∅) := hfx
          rw [hpk] at hfx'
          split at hfx'
          · rename_i f hkf
            exact absurd rfl ((rows_kind table hk hw _ hkf).1 f)
          · exact absurd hfx' (Set.notMem_empty _)
        · have hn : l.builtins.2.2 = true ∧ l.names[p.val]? = some "_tp" ∧
              ev.args = [tpv (tpAt (readback S l prog kinds ws tpv) Cau Sup hρ hall k).1.at] := hfx
          rw [hn.2.2]; rfl
    · exact absurd hH hnoH
  · intro hb k
    have h1 := hι p 1 (by rw [hpk]; exact hw)
    have har : [tpv (plI (readback S l prog kinds ws tpv) Cau Sup hρ hall k)].length = S.voc.ι p := by
      show [tpv (plI (readback S l prog kinds ws tpv) Cau Sup hρ hall k)].length = S.ι p
      rw [h1]; rfl
    have hmem : [tpv (plI (readback S l prog kinds ws tpv) Cau Sup hρ hall k)] ∈ Mean.RI (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
        (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall) k p := by
      rw [Mean.RI, xinterp_event _ _ hdp]
      refine Or.inl ⟨?_, fun hN => hnoH ((run_heads (readback S l prog kinds ws tpv) Cau Sup hρ hall k).2.2 _ hN)⟩
      obtain ⟨⟨Din, hDin, hDeq, -⟩, -⟩ := out_at (readback S l prog kinds ws tpv) Cau Sup hρ hall k
      show (p, [tpv (plI (readback S l prog kinds ws tpv) Cau Sup hρ hall k)]) ∈ (tpAt (readback S l prog kinds ws tpv) Cau Sup hρ hall k).1.D
      rw [hDeq]
      refine Or.inr (Or.inr ?_)
      show l.builtins.2.2 = true ∧ l.names[p.val]? = some "_tp" ∧
        [tpv (plI (readback S l prog kinds ws tpv) Cau Sup hρ hall k)] = [tpv (tpAt (readback S l prog kinds ws tpv) Cau Sup hρ hall k).1.at]
      rw [hpk]
      exact ⟨hb, hname, rfl⟩
    have hev : (⟨p, [tpv (plI (readback S l prog kinds ws tpv) Cau Sup hρ hall k)], har⟩ : Paper.Event S.voc.toSignature) ∈
        (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D k := hmem
    exact ⟨_, hev, rfl, rfl⟩

end

end EnfflashVerified
