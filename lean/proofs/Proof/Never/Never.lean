/-
  **The obligations that no effect raises are never asked** (`never_asked`): the events of
  their names in the structure of a run come from the input (excluded by `Adm`), the fixed
  events, the heads of rules or the dropped lets, and `Never.neverOk` excludes the last three.
-/
import Proof.Never.Ext
import Proof.Provenance
import Proof.Flows
import Proof.ReadDefs
import Proof.EnfLimit
import Proof.Compiler.NamesM
import Proof.Compiler.Unord
import Efc.Never

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open EnfflashCore.Ext Trace Logic LoadProof

variable {V : Type} [Vals V]

theorem mem_defs_name {Voc : Vocabulary} {P : Draft.Program Voc.toNames} {d : Voc.ℰ × Draft.Item Voc.toNames}
    (h : d ∈ defsOf P) : d.2.defName? = some d.1 := by
  simp only [defsOf, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨it, -, q, hq, rfl⟩ := h
  exact hq

theorem liftDef_name {d₀ : Efc.Core.Def} {d' : engine.Def V} (h : liftDef d₀ = some d') :
    (defName d').val = Never.coreDefName d₀ := by
  cases d₀ <;> simp only [liftDef, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  all_goals
    obtain ⟨a, ha, h⟩ := h
    first
    | (obtain ⟨_, _, _, _, rfl⟩ := h; exact (u32_some ha).1)
    | (obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h; exact (u32_some ha).1)
    | (obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact (u32_some ha).1)
    | (obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h; exact (u32_some ha).1)
    | (obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := h; exact (u32_some ha).1)
    | (subst h; exact (u32_some ha).1)

section
variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds)

include hk in
theorem free_kind {k : ℕ} (hf : Never.freeNum l k = true) :
    ∀ kk, kinds[k]? = some kk → (∀ f, kk ≠ .Check f) ∧ ∀ a c, kk ≠ .Test a c := by
  intro kk hkk
  unfold Never.freeNum at hf
  simp only [Bool.and_eq_true] at hf
  have h3 := hf.1.2
  rcases liftRels_get hk k with ⟨-, h2⟩ | ⟨r, kk', h1, h2, h3'⟩
  · rw [h2] at hkk; cases hkk
  rw [h2] at hkk; cases hkk
  rw [h1] at h3
  cases r with
  | rows w sp =>
    simp only [liftRel, Option.some.injEq] at h3'
    rw [← h3']
    exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | test a c => simp at h3
  | check f => simp at h3

set_option maxHeartbeats 1000000 in
include hok hA hp hk in
/-- **No event of the free number `k` is in the structure of a run** but those of the input. -/
theorem never_os {Cau Sup : Set U32} {ρ : Trace S.voc.toSignature} (hρ : ρ.length = ⊤)
    (hall : ∀ k, ∃ st σ, runA (enforcer (readback S l prog kinds ws tpv) Cau Sup) ρ k = some (some st, σ))
    {p : U32} {k : ℕ} (hpk : p.val = k) (hf : Never.freeNum l k = true)
    (hin : ∀ m, ∀ ev ∈ ρ.D m, ev.e ≠ p) :
    ∀ i, ∀ ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i, ev.1 ≠ p := by
  intro i ev hev he
  have hf' := hf
  unfold Never.freeNum at hf'
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hf'
  obtain ⟨⟨⟨hrules, hdefs⟩, -⟩, htp⟩ := hf'
  obtain ⟨hdefs', hsecs, -⟩ := liftProgram_some hp
  have hdp : ∀ d ∈ (defsOf (readback S l prog kinds ws tpv).prog), d.1 ≠ p := by
    intro d hd e
    have hn := mem_defs_name hd
    rcases defs_back S table hok hA hp hk d hd with ⟨d₀, hd₀, d', hl, h2⟩ | ⟨t, ht, h2⟩
    · rw [h2, defName_back] at hn
      have hn' := Option.some.inj hn
      have := liftDef_name hl
      rw [hn', e, hpk] at this
      exact hdefs d₀ hd₀ this.symm
    · rw [h2, testName_back] at hn
      have hn' := Option.some.inj hn
      obtain ⟨a', -, hka⟩ := testsOf_name ht
      rw [hn', e, hpk] at hka
      exact (free_kind table hk hf _ hka).2 _ _ rfl
  rcases os_event_src (readback S l prog kinds ws tpv) Cau Sup hρ hall hdp hev he with hD | hH
  · obtain ⟨⟨Din, hDin, hDeq, -⟩, -⟩ := out_at (readback S l prog kinds ws tpv) Cau Sup hρ hall i
    have hD' : (p, ev.2) ∈ (tpAt (readback S l prog kinds ws tpv) Cau Sup hρ hall i).1.D := hD
    rw [hDeq] at hD'
    rcases (Set.mem_union _ _ _).1 hD' with h0 | hfx
    · obtain ⟨ev0, h0, hr⟩ := (Set.mem_image _ _ _).1 h0
      obtain ⟨m, hm⟩ := hDin h0
      have : ev0.e = p := congrArg Prod.fst hr
      exact hin m ev0 hm this
    · rcases (Set.mem_union _ _ _).1 hfx with hfx | hfx
      · have hfx' : ev.2 ∈ (match kinds[p.val]? with
            | some (.Check f) => S.test f
            | _ => ∅) := hfx
        rw [hpk] at hfx'
        split at hfx'
        · rename_i f hkf
          exact (free_kind table hk hf _ hkf).1 f rfl
        · exact hfx'
      · have hn : l.builtins.2.2 = true ∧ l.names[p.val]? = some "_tp" ∧ ev.2 = [tpv _] := hfx
        rw [hpk] at hn
        exact htp hn.2.1
  · have hH' : ∃ s ∈ (Draft.sections (readback S l prog kinds ws tpv).prog.items none), ∃ ℓ α ts dl nx c vf,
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
    have := (u32_some hevn).1
    rw [← h1, hpk] at this
    exact hrules s₀ hs₀ r₀ hr₀ this.symm

include hok hA hp hk in
/-- **An obligation that no effect raises is never asked in the structure of a run**: its name
    `n` passes `neverName`, and the input has no event of its number. -/
theorem never_asked {M : EFNames V} {sf : Load.St} (hoksf : LoadProof.Ok sf) {off : String → ℕ} {Ys : List String}
    {fnOff : String → ℕ} (hM : M = mkNames sf off Ys fnOff) (hoff : ∀ s, sf.names.size ≤ off s) (hoffb : ∀ s, off s < 2 ^ 32)
    {DO : List String} (hDO : ∀ s ∈ DO, ∀ s', s' ≠ s → off s' ≠ off s) {n : String}
    (hnum : (sf.numbers.find n).isSome ∨ n ∈ DO) {sg : Efc.Sig} {tnf : Efc.Enf.TNFormula}
    (hnever : Never.neverName sf l sg tnf n = true) {items : List EF.Item} {pc : List (List EF.RuleDef)}
    {kn : List String} (hst : EF.compileStages sg tnf = .ok (items, pc, kn)) (kept : List String)
    (oE : S.voc.ℰ → Option (List Nat)) {Cau Sup : Set U32} {ρ : Trace S.voc.toSignature}
    (hρ : ρ.length = ⊤)
    (hall : ∀ k, ∃ st σ, runA (enforcer (readback S l prog kinds ws tpv) Cau Sup) ρ k = some (some st, σ))
    (hσC : ∀ i, ∀ ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i, ev.1.val < sf.names.size)
    (hin : ∀ m, ∀ ev ∈ ρ.D m, ev.e ≠ M.rel n) :
    ∀ i, ∀ ev ∈ (extItems M kept (unord oE (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall)) items).D i,
      ev.1 ≠ M.rel n := by
  intro i ev hev he
  have hnv := hnever
  unfold Never.neverName Never.neverNameAt at hnv
  rw [hst] at hnv
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hnv
  obtain ⟨⟨-, hitems⟩, hfree⟩ := hnv
  rcases extItems_src kept items _ hev with hu | ⟨a, ha, hea⟩
  · have hev' : (ev.1, ordFn (oE ev.1) ev.2) ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i := hu
    have hlt := hσC i _ hev'
    simp only at hlt
    have hsz : sf.names.size < 2 ^ 32 := lt_of_le_of_lt (hoff "") (hoffb "")
    revert hfree
    cases hkn : sf.numbers.find n with
    | none =>
      intro _
      rw [hM] at he
      simp only [mkNames, numOfF, hkn] at he
      rw [he, toU32_val (hoffb n)] at hlt
      exact absurd (hoff n) (by omega)
    | some k =>
      intro hfree
      have hkl : k < sf.names.size := num_lt hoksf hkn
      have hpk : (M.rel n).val = k := by
        rw [hM]; simp only [mkNames, numOfF, hkn]; exact toU32_val (by omega)
      exact never_os S table hok hA hp hk hρ hall hpk hfree hin i _ hev' he
  · have hne : a.name ≠ n := hitems _ ha
    rw [hea] at he
    rw [hM] at he
    exact mkNames_rel_unique (V := V) (Xs := Ys) (D := DO) hoksf hoff hoffb hDO hnum hne he

end

end EnfflashVerified
