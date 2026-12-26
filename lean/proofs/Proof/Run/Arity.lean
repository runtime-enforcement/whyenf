/-
  **The interpretations of a run have the arity of their names** (`readback_arity`, the
  hypothesis `Mean.Arity`): the input events by their type, the fixed events by the tests'
  meaning, `_tp` by `tpArOk`, the caused events by `effOk_arity`, and the definitions by their
  columns (`DefAr`) and the tables' rows (`tabs_ar`).
-/
import Proof.Run.TabRB
import Proof.Provenance
import Proof.EvOk
import Proof.Arity
import Efc.RunCheck
import Proof.Never.Never

namespace EnfflashVerified
open Paper EnfflashCore EnfflashCore.Ext
open Classical

variable {V : Type} [Vals V]

section gen
variable {Voc : Vocabulary}

/-- The rows of `R` have the arity of their names. -/
def RAr (R : Interpretation Voc) : Prop := ∀ p r, r ∈ R p → r.length = Voc.ι p

theorem foldl_ar {T : Tables Voc} {τ : ℕ} : ∀ (ds : List (Voc.ℰ × Item Voc)),
    (∀ d ∈ ds, ∀ R, RAr R → ∀ r ∈ XEval d.2 R T τ, r.length = Voc.ι d.1) →
    ∀ R, RAr R → RAr (ds.foldl (fun R d => Function.update R d.1 (XEval d.2 R T τ)) R)
  | [], _, R, h => h
  | d :: ds, hd, R, h => by
    rw [List.foldl_cons]
    refine foldl_ar ds (fun d' h' => hd d' (List.mem_cons_of_mem _ h')) _ ?_
    intro p r hr
    by_cases hp : p = d.1
    · subst hp; rw [Function.update_self] at hr; exact hd d List.mem_cons_self R h r hr
    · rw [Function.update_of_ne hp] at hr; exact h p r hr

theorem xinterp_ar {P : Program Voc} {𝒮 : WorkingSet Voc}
    (h0 : ∀ e ∈ (𝒮.D \ 𝒮.S) ∪ 𝒮.C, e.2.length = Voc.ι e.1)
    (hd : ∀ d ∈ P.defs, ∀ R, RAr R → ∀ r ∈ XEval d.2 R 𝒮.T 𝒮.τ, r.length = Voc.ι d.1) :
    RAr (XInterp P 𝒮) :=
  foldl_ar P.defs hd _ (fun p r hr => h0 (p, r) hr)

/-- The columns of the definitions. -/
def DefAr (X : XProgram Voc) : Prop := ∀ d ∈ X.prog.defs, match d.2 with
  | .table _ _ p cols _ _ _ => cols.length = Voc.ι p
  | .let_ _ _ p cols _ => cols.length = Voc.ι p
  | .agg _ p _ g _ gs _ => gs.length + (Voc.ι' g).2 = Voc.ι p
  | _ => True

theorem window_sub {s : Set (ℕ × List Voc.𝔻)} {τ n : ℕ} {b : ℕ∞} {r : List Voc.𝔻}
    (h : r ∈ window s τ n b) : ∃ τ', (τ', r) ∈ s := by
  obtain ⟨τ', hm, -⟩ := h; exact ⟨τ', hm⟩

theorem eval_ar {X : XProgram Voc} (hD : DefAr X) {T : Tables Voc} (hT : TabAr T) (τ : ℕ) :
    ∀ d ∈ X.prog.defs, ∀ R, RAr R → ∀ r ∈ XEval d.2 R T τ, r.length = Voc.ι d.1 := by
  intro d hd R _ r hr
  have hn := mem_defs_name hd
  have hc := hD d hd
  obtain ⟨q, it⟩ := d
  simp only at hn hc hr ⊢
  cases it with
  | table ℓ lag p cols w a r' =>
    simp only [Item.defName?, Option.some.injEq] at hn
    subst hn
    cases lag with
    | true =>
      simp only [XEval, Eval] at hr
      obtain ⟨τ', hm⟩ := window_sub hr
      exact hT _ _ hm
    | false =>
      simp only [XEval, Eval] at hr
      rcases hr with ⟨hr, -⟩ | hr
      · obtain ⟨τ', hm⟩ := window_sub hr
        exact hT _ _ hm
      · split_ifs at hr
        · rw [rows_length hr, List.length_map]; exact hc
        · exact absurd hr (Set.notMem_empty _)
  | let_ ℓ fl p cols c =>
    simp only [Item.defName?, Option.some.injEq] at hn
    subst hn
    cases fl with
    | true =>
      simp only [XEval] at hr
      obtain ⟨E, ⟨hE, -⟩, -⟩ := hr
      have := congrArg List.length hE
      simp only [List.length_map] at this
      rw [← this]; exact hc
    | false =>
      simp only [XEval, Eval] at hr
      rw [rows_length hr, List.length_map]; exact hc
  | agg ℓ p cols g ss gs c =>
    simp only [Item.defName?, Option.some.injEq] at hn
    subst hn
    simp only [XEval, Eval] at hr
    obtain ⟨vb, -, gv, hgv, -, -, -, w, -, rfl⟩ := hr
    rw [List.length_append, List.length_ofFn, mapM_len hgv]; exact hc
  | _ => simp [Item.defName?] at hn
end gen

namespace Trace
variable {Voc : Vocabulary} {X : XProgram Voc} {Cau Sup : Set Voc.ℰ} {ρ : Paper.Trace Voc.toSignature}

/-- **Along a run, the duties, caused and suppressed events have `Q`**, if every effect does. -/
theorem run_evOk (hρ : ρ.length = ⊤) (hall : ∀ k, ∃ st σ, (enforcer X Cau Sup).run ρ k = some (some st, σ))
    {Q : REv Voc → Prop} (hQ : Keep.EffOk X Q) : ∀ j,
    (∀ d ∈ (tpAt X Cau Sup hρ hall j).1.Ω, Q d.1.event) ∧ (∀ e ∈ CI X Cau Sup hρ hall j, Q e) ∧
      ∀ e ∈ NI X Cau Sup hρ hall j, Q e
  | j => by
    have hΩ : ∀ d ∈ (tpAt X Cau Sup hρ hall j).1.Ω, Q d.1.event := by
      cases j with
      | zero => rw [duties_zero]; intro d hd; exact absurd hd (Set.notMem_empty d)
      | succ j =>
        rw [duties_at]
        obtain ⟨hs, hO⟩ := sat_at X Cau Sup hρ hall j
        exact (Keep.saturate_evOk hQ _ _ _ _ _ _ _ hO (run_evOk hρ hall hQ j).1 hs).1
    obtain ⟨hs, hO⟩ := sat_at X Cau Sup hρ hall j
    exact ⟨hΩ, (Keep.saturate_evOk hQ _ _ _ _ _ _ _ hO hΩ hs).2⟩
end Trace

open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine Trace Logic LoadProof

section
variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds)

include hok hA hp hk in
theorem readback_defAr (hι : Typed S l)
    (hιT : ∀ (p : U32) args c, l.rels[p.val]? = some (.test args c) → S.voc.ι p = args.length) :
    DefAr (readback S l prog kinds ws tpv) := by
  intro d hd
  have hP := passes hok
  rcases defs_back S table hok hA hp hk d hd with ⟨d₀, hd₀, d', hl, h2⟩ | ⟨t, ht, h2⟩
  · rw [h2]
    have hdo := hP.defOk d₀ hd₀
    cases d₀ with
    | table p₀ cols₀ a₀ r₀ =>
      simp only [liftDef, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hl
      obtain ⟨pp, hpp, xs, hxs, _, _, _, _, rfl⟩ := hl
      have hw : Efc.Check.width l.rels p₀ = some cols₀.length := by
        cases r₀ <;> simp only [Efc.Check.defOk, Bool.and_eq_true, beq_iff_eq] at hdo <;>
          first | exact hdo.1 | exact hdo.1.1
      simp only [defBack]
      rw [colsBack, List.length_map, (liftList_some hxs).length_eq.symm]
      exact (hι _ _ (by rw [(u32_some hpp).1]; exact hw)).symm
    | lagged p₀ cols₀ a₀ b₀ c₀ =>
      simp only [liftDef, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hl
      obtain ⟨pp, hpp, xs, hxs, _, _, _, _, _, _, rfl⟩ := hl
      have hw : Efc.Check.width l.rels p₀ = some cols₀.length := by
        simp only [Efc.Check.defOk, Bool.and_eq_true, beq_iff_eq] at hdo; exact hdo.1
      simp only [defBack]
      rw [colsBack, List.length_map, (liftList_some hxs).length_eq.symm]
      exact (hι _ _ (by rw [(u32_some hpp).1]; exact hw)).symm
    | let_ p₀ cols₀ c₀ =>
      simp only [liftDef, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hl
      obtain ⟨pp, hpp, xs, hxs, _, _, rfl⟩ := hl
      have hw : Efc.Check.width l.rels p₀ = some cols₀.length := by
        simp only [Efc.Check.defOk, Bool.and_eq_true, beq_iff_eq] at hdo; exact hdo.1
      simp only [defBack]
      rw [colsBack, List.length_map, (liftList_some hxs).length_eq.symm]
      exact (hι _ _ (by rw [(u32_some hpp).1]; exact hw)).symm
    | agg p₀ f₀ args₀ groups₀ vars₀ c₀ =>
      simp only [liftDef, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hl
      obtain ⟨pp, hpp, ff, hff, ts, hts, gs, hgs, _, _, _, _, rfl⟩ := hl
      simp only [Efc.Check.defOk, Bool.and_eq_true, decide_eq_true_eq] at hdo
      obtain ⟨⟨⟨hw, -⟩, -⟩, -⟩ := hdo
      cases hwd : Efc.Check.width l.rels p₀ with
      | none => rw [hwd] at hw; cases hw
      | some w =>
      rw [hwd] at hw
      simp only [decide_eq_true_eq] at hw
      simp only [defBack]
      rw [hA.1 _ _ _ _ _ _ hd₀ ff hff, hwd, Option.getD_some, (liftList_some hgs).length_eq.symm,
        hι _ _ (by rw [(u32_some hpp).1]; exact hwd)]
      omega
  · rw [h2]
    simp only [testBack]
    obtain ⟨a', ha', hka⟩ := testsOf_name ht
    rcases liftRels_get hk t.1.val with ⟨-, h2'⟩ | ⟨r0, kk, h1, h2', h3⟩
    · rw [h2'] at hka; cases hka
    rw [h2'] at hka; cases hka
    cases r0 with
    | rows w sp => simp only [liftRel, Option.some.injEq] at h3; cases h3
    | check f => simp only [liftRel, Option.map_eq_map, Option.map_eq_some_iff] at h3; obtain ⟨_, _, h3⟩ := h3; cases h3
    | test args c =>
      simp only [liftRel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h3
      obtain ⟨a'', ha'', c', -, h3⟩ := h3
      cases h3
      rw [List.length_map, ha', (liftList_some ha'').length_eq.symm]
      exact (hιT _ _ _ h1).symm

include hok hA hp hk in
/-- **The rows of every interpretation of a run have the arity of their names.** -/
theorem readback_arity (hι : Typed S l) (hchecks : RunCheck.checksOk l = true) (htpA : RunCheck.tpArOk l = true)
    {T : EF.Cmp → V → V → Prop}
    (hTest : ∀ (f' : U32) op, l.tests[f'.val]? = some op → ∀ ds, ds ∈ S.test f' ↔ ∃ x y, ds = [x, y] ∧ T op x y)
    (hιC : ∀ (p : U32) f, l.rels[p.val]? = some (.check f) → S.voc.ι p = 2)
    (hιT : ∀ (p : U32) args c, l.rels[p.val]? = some (.test args c) → S.voc.ι p = args.length)
    {Cau Sup : Set U32} {ρ : Paper.Trace S.voc.toSignature} (hρ : ρ.length = ⊤)
    (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ)) :
    Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall) := by
  have hcols := readback_cols (ws := ws) (tpv := tpv) S table hok hA hp hk hι
  have hfx := readback_fixed_ar (ws := ws) (tpv := tpv) (prog := prog) S table hk hchecks hTest hιC
  intro i p r hr
  refine xinterp_ar (𝒮 := ⟨_, _, _, _, _⟩) ?_ (eval_ar (readback_defAr S table hok hA hp hk hι hιT)
    (tabs_ar hcols _ _ _ _ i) _) p r hr
  rintro ⟨q, a⟩ (⟨hD, -⟩ | hC)
  · obtain ⟨⟨Din, -, hDeq, -⟩, -⟩ := out_at (readback S l prog kinds ws tpv) Cau Sup hρ hall i
    have hD' : (q, a) ∈ (tpAt (readback S l prog kinds ws tpv) Cau Sup hρ hall i).1.D := hD
    rw [hDeq] at hD'
    rcases (Set.mem_union _ _ _).1 hD' with h0 | hf
    · obtain ⟨ev, -, hr⟩ := (Set.mem_image _ _ _).1 h0
      have h1 : ev.e = q := congrArg Prod.fst hr
      have h2 : ev.args = a := congrArg Prod.snd hr
      subst h1 h2
      exact ev.arity
    · rcases (Set.mem_union _ _ _).1 hf with hf | hf
      · exact hfx q a hf
      · have hn : l.builtins.2.2 = true ∧ l.names[q.val]? = some "_tp" ∧ a = [tpv _] := hf
        obtain ⟨-, hnm, rfl⟩ := hn
        have hlt : q.val < l.names.length := (List.getElem?_eq_some_iff.1 hnm).1
        have := List.all_eq_true.1 htpA q.val (List.mem_range.2 hlt)
        simp only [hnm, bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
        exact (hι q 1 this).symm
  · exact (run_evOk hρ hall (effOk_arity S hok hp hι) i).2.1 _ hC
end

end EnfflashVerified
