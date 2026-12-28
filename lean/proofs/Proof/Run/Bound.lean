/-
  **The events of a run are of relations of the program** (`os_lt`): those of definitions and
  filter lets, of rules' heads, the fixed and `_tp` events, and the input's (assumed).
-/
import Proof.Never.Never
import Proof.Passes
import Efc.RunCheck

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open EnfflashCore.Ext Trace Logic LoadProof

variable {V : Type} [Vals V]

theorem coreDefName_eq (d : Efc.Core.Def) : Never.coreDefName d = Efc.Check.defName d := by
  cases d <;> rfl

theorem width_lt {rels : List Efc.Core.Rel} {p : ℕ} (h : (Efc.Check.width rels p).isSome = true) :
    p < rels.length := by
  unfold Efc.Check.width at h
  cases hq : rels[p]? with
  | none => rw [hq] at h; simp at h
  | some r => exact (List.getElem?_eq_some_iff.1 hq).1

section
variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds)

include hk in
theorem kinds_lt {k : ℕ} {kk : eval.Relation V R} (h : kinds[k]? = some kk) : k < l.rels.length := by
  rcases liftRels_get hk k with ⟨-, h2⟩ | ⟨r, -, h1, -, -⟩
  · rw [h2] at h; cases h
  · exact (List.getElem?_eq_some_iff.1 h1).1

set_option maxHeartbeats 1000000 in
include hok hA hp hk in
/-- **The events of a run are of relations of the program**, if the input's are. -/
theorem os_lt (hnames : Efc.RunCheck.namesOk l = true) {Cau Sup : Set U32} {ρ : Trace S.voc.toSignature}
    (hρ : ρ.length = ⊤)
    (hall : ∀ k, ∃ st σ, runA (enforcer (readback S l prog kinds ws tpv) Cau Sup) ρ k = some (some st, σ))
    (hin : ∀ m, ∀ ev ∈ ρ.D m, ev.e.val < l.rels.length) :
    ∀ i, ∀ ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i, ev.1.val < l.rels.length := by
  intro i ev hev
  have hP := passes hok
  obtain ⟨hdefs', hsecs, -⟩ := liftProgram_some hp
  by_cases hdef : ∃ d ∈ (defsOf (readback S l prog kinds ws tpv).prog), d.1 = ev.1
  · obtain ⟨d, hd, e⟩ := hdef
    have hn := mem_defs_name hd
    rcases defs_back S table hok hA hp hk d hd with ⟨d₀, hd₀, d', hl, h2⟩ | ⟨t, ht, h2⟩
    · rw [h2, defName_back] at hn
      have hn' := Option.some.inj hn
      have := liftDef_name hl
      rw [hn', e, coreDefName_eq] at this
      rw [this]
      exact width_lt (hP.names d₀ hd₀)
    · rw [h2, testName_back] at hn
      have hn' := Option.some.inj hn
      obtain ⟨a', -, hka⟩ := testsOf_name ht
      rw [hn', e] at hka
      exact kinds_lt table hk hka
  · have hdp : ∀ d ∈ (defsOf (readback S l prog kinds ws tpv).prog), d.1 ≠ ev.1 := fun d hd e => hdef ⟨d, hd, e⟩
    rcases os_event_src (readback S l prog kinds ws tpv) Cau Sup hρ hall hdp hev rfl with hD | hH
    · obtain ⟨⟨Din, hDin, hDeq, -⟩, -⟩ := out_at (readback S l prog kinds ws tpv) Cau Sup hρ hall i
      have hD' : (ev.1, ev.2) ∈ (tpAt (readback S l prog kinds ws tpv) Cau Sup hρ hall i).1.D := hD
      rw [hDeq] at hD'
      rcases (Set.mem_union _ _ _).1 hD' with h0 | hfx
      · obtain ⟨ev0, h0, hr⟩ := (Set.mem_image _ _ _).1 h0
        obtain ⟨m, hm⟩ := hDin h0
        have : ev0.e = ev.1 := congrArg Prod.fst hr
        rw [← this]; exact hin m ev0 hm
      · rcases (Set.mem_union _ _ _).1 hfx with hfx | hfx
        · have hfx' : ev.2 ∈ (match kinds[ev.1.val]? with
              | some (.Check f) => S.test f
              | _ => ∅) := hfx
          split at hfx'
          · rename_i f hkf
            exact kinds_lt table hk hkf
          · exact absurd hfx' (Set.notMem_empty _)
        · have hn : l.builtins.2.2 = true ∧ l.names[ev.1.val]? = some "_tp" ∧ ev.2 = [tpv _] := hfx
          have := (List.getElem?_eq_some_iff.1 hn.2.1).1
          have hl : l.names.length = l.rels.length := by
            unfold Efc.RunCheck.namesOk at hnames; simpa using hnames
          omega
    · have hH' : ∃ s ∈ (Draft.sections (readback S l prog kinds ws tpv).prog.items none), ∃ ℓ α ts dl nx c vf,
          Draft.Item.rule ℓ α ev.1 ts dl nx c vf ∈ s.2 := hH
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
      have h1 : ev.1 = evn := hrk.2.2.1
      have hmem : r₀ ∈ Efc.Check.rules l.prog := List.mem_flatMap.2 ⟨s₀, hs₀, hr₀⟩
      have hw := (hP.rules r₀ hmem).2.1
      rw [h1, (u32_some hevn).1]
      exact width_lt (by rw [hw]; rfl)

end

end EnfflashVerified
