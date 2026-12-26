/-
  The rows of a let of the engine on the output trace (`engine_let_row`): every model of its
  clause's formula is a row, by `readback_means`.
-/
import Proof.ReadMean
import Proof.Bridge

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open Efc.Core (Loaded)
open Trace

variable {V : Type} [Vals V]

variable {R : Type} (S : Sem V) (table : ℕ → table.Table V R) {l : Loaded}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l)
  (hp : liftProgram l.prog = some prog) (hk : liftRels table l.rels = some kinds)
include hok hA hp hk

/-- **A let definition of the loaded program reads back as a let of its engine definition.** -/
theorem let_in_readback {p : ℕ} {cols : List ℕ} {body : Efc.Core.Clause}
    (hd : Efc.Core.Def.let_ p cols body ∈ l.prog.defs) :
    ∃ p' xs ec, u32 p = some p' ∧ liftList u32 cols = some xs ∧ liftClause body = some ec ∧
      (p', Paper.Item.let_ none false p' (colsBack S xs.val) (clauseBack S ec)) ∈
        (readback S l prog kinds ws tpv).prog.defs := by
  have P := passes hok
  have O := orderOk_of P.order
  obtain ⟨hdefs, _, _⟩ := liftProgram_some hp
  obtain ⟨d', hd', hl⟩ := forall₂_mem_left hdefs hd
  cases defLift hl with
  | let_ h1 h2 h3 =>
    rename_i p' xs ec
    refine ⟨p', xs, ec, h1, h2, h3, ?_⟩
    rw [mem_defs]
    have hi : (readback S l prog kinds ws tpv).prog.items = (Efc.Check.evalOrder l).filterMap
        (itemOf S prog kinds (winOf ws)) ++ secItems S 0 prog.sections.val := rfl
    rw [hi]
    have hin := O.all _ (items_def hd)
    have hit := itemOf_def S table hok hA hp hk (winOf ws) hd'
    simp only [defName] at hit
    rw [← (u32_some h1).1] at hin
    refine ⟨List.mem_append_left _ (List.mem_filterMap.2 ⟨_, hin, ?_⟩), rfl⟩
    simp only [Efc.Check.defName]; rw [hit]; rfl

/-- **Every model of a let definition's formula is a row of it on the output trace.** -/
theorem engine_let_row (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
    (hm : Efc.Check.meaningOk l = true) {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature}
    (hρ : ρ.length = ⊤)
    (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ))
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    {p : ℕ} {cols : List ℕ} {body : Efc.Core.Clause} (hd : Efc.Core.Def.let_ p cols body ∈ l.prog.defs) :
    ∃ p' xs ec, u32 p = some p' ∧ liftList u32 cols = some xs ∧ liftClause body = some ec ∧
      Mean.Binds (clauseBack S ec) xs.val ∧
      ∀ i (v : Paper.Val S.voc) (r : List S.voc.𝔻), (xs.val.map v) = r.map some →
        (Mean.letF (clauseBack S ec) xs.val).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v i →
        ∃ ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i, ev.e = p' ∧ ev.args = r := by
  obtain ⟨p', xs, ec, h1, h2, h3, hmem⟩ := let_in_readback S table hok hA hp hk (ws := ws) (tpv := tpv) hd
  have hdb := (meaningPasses hm).defs _ hd
  have hcj := (passes hok).conjDefs _ hd
  have hb := binds_back S h3 (conjOk_lift h3 (hcj body (by simp [Efc.Check.defClauses]))) h2
    (by simpa [Efc.Check.defBinds] using hdb)
  refine ⟨p', xs, ec, h1, h2, h3, hb, fun i v r hv hs => ?_⟩
  have hdm := readback_means S table hok hA hp hk stable hflow hm (τI _ Cau Sup hρ hall)
    (τI_mono _ Cau Sup hρ hall) _ _ _ hAr _ hmem i
  simp only [Mean.DefMeans, colsBack, List.map_map] at hdm
  have hr : r ∈ Mean.RI (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall) i p' := by
    rw [hdm]; exact ⟨v, by simpa [Function.comp_def] using hv, by simpa [Function.comp_def] using hs⟩
  exact ⟨⟨p', r, hAr i p' r hr⟩, hr, rfl, rfl⟩

/-- Lifted variables are variables. -/
theorem liftArgs_vars : ∀ {ks : List ℕ} {bs : List (eval.Arg V)},
    List.Forall₂ (fun a b => liftArg a = some b) (ks.map Efc.Core.Arg.var) bs →
    ∃ ys, ks.mapM u32 = some ys ∧ bs = ys.map eval.Arg.Var
  | [], [], .nil => ⟨[], rfl, rfl⟩
  | k :: ks, b :: bs, .cons h hs => by
    obtain ⟨ys, h1, rfl⟩ := liftArgs_vars hs
    simp only [liftArg, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, h1], rfl⟩

/-- **A filter let of the loaded program reads back as a filter let of its engine test.** -/
theorem test_in_readback (hm : Efc.Check.meaningOk l = true) {q : ℕ} {ks : List ℕ} {body : Efc.Core.Clause}
    (hq : l.rels[q]? = some (.test (ks.map Efc.Core.Arg.var) body)) :
    ∃ q' xs ec, u32 q = some q' ∧ liftList u32 ks = some xs ∧ liftClause body = some ec ∧
      Mean.FBinds (clauseBack S ec) xs.val ∧ (q', Paper.Item.let_ none true q' (colsBack S xs.val) (clauseBack S ec)) ∈
        (readback S l prog kinds ws tpv).prog.defs := by
  have P := passes hok
  have O := orderOk_of P.order
  rcases liftRels_get hk q with ⟨h1, _⟩ | ⟨r, k, h1, h2, h3⟩
  · rw [h1] at hq; cases hq
  rw [h1] at hq; cases hq
  simp only [liftRel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h3
  obtain ⟨a', ha', ec, hec, rfl⟩ := h3
  have hq32 : q < 2 ^ 32 := by
    have := (List.getElem?_eq_some_iff.1 h1).1; have := P.small; omega
  obtain ⟨q', hu⟩ : ∃ q', u32 q = some q' :=
    Option.isSome_iff_exists.1 (by unfold u32; rw [dif_pos hq32]; rfl)
  -- the arguments are the variables `ks`
  have hxs : ∃ xs : alloc.vec.Vec U32, liftList u32 ks = some xs ∧ a'.val = xs.val.map eval.Arg.Var := by
    obtain ⟨ys, hys, ha⟩ := liftArgs_vars S table hok hA hp hk (liftList_some ha')
    have hlen : ys.length ≤ Usize.max := by
      have := a'.property; rw [ha, List.length_map] at this; exact this
    refine ⟨.from ys hlen, ?_, ?_⟩
    · unfold liftList vec
      simp [hys, hlen]
    · rw [ha]; simp
  obtain ⟨xs, hxs, ha⟩ := hxs
  have ht : (q', a'.val, ec) ∈ testsOf kinds :=
    testsOf_mem.2 ⟨a', rfl, by rw [(u32_some hu).1]; exact h2⟩
  have hcb : (a'.val.map (argCol S)) = colsBack S xs.val := by
    rw [ha, List.map_map]; rfl
  have hrb := (meaningPasses hm).rels _ (List.mem_of_getElem? h1)
  simp only [Efc.Check.relBinds] at hrb
  have hfb := fbinds_back S ha' hec (conjOk_lift hec (P.conjTests _ _ _ h1)) hrb
  rw [hcb, names_colsBack] at hfb
  refine ⟨q', xs, ec, hu, hxs, hec, hfb, ?_⟩
  rw [mem_defs]
  have hi : (readback S l prog kinds ws tpv).prog.items = (Efc.Check.evalOrder l).filterMap
      (itemOf S prog kinds (winOf ws)) ++ secItems S 0 prog.sections.val := rfl
  rw [hi]
  have hin := O.all _ (items_test h1)
  have hit := itemOf_test S table hok hA hp hk (winOf ws) ht
  rw [← (u32_some hu).1] at hin
  refine ⟨List.mem_append_left _ (List.mem_filterMap.2 ⟨_, hin, ?_⟩), rfl⟩
  rw [hit]; simp [testBack, hcb]

/-- **Every model of a filter let's formula is a row of it on the output trace.** -/
theorem engine_test_row (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
    (hm : Efc.Check.meaningOk l = true) {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature}
    (hρ : ρ.length = ⊤)
    (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ))
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    {q : ℕ} {ks : List ℕ} {body : Efc.Core.Clause}
    (hq : l.rels[q]? = some (.test (ks.map Efc.Core.Arg.var) body)) :
    ∃ q' xs ec, u32 q = some q' ∧ liftList u32 ks = some xs ∧ liftClause body = some ec ∧
      Mean.FBinds (clauseBack S ec) xs.val ∧ ∀ i (v : Paper.Val S.voc) (r : List S.voc.𝔻), (xs.val.map v) = r.map some →
        (Mean.letF (clauseBack S ec) xs.val).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v i →
        ∃ ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i, ev.e = q' ∧ ev.args = r := by
  obtain ⟨q', xs, ec, h1, h2, h3, hfb, hmem⟩ := test_in_readback S table hok hA hp hk (ws := ws) (tpv := tpv) hm hq
  refine ⟨q', xs, ec, h1, h2, h3, hfb, fun i v r hv hs => ?_⟩
  have hdm := readback_means S table hok hA hp hk stable hflow hm (τI _ Cau Sup hρ hall)
    (τI_mono _ Cau Sup hρ hall) _ _ _ hAr _ hmem i
  simp only [Mean.DefMeans, colsBack, List.map_map] at hdm
  have hr : r ∈ Mean.RI (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall) i q' := by
    rw [hdm]; exact ⟨v, by simpa [Function.comp_def] using hv, by simpa [Function.comp_def] using hs⟩
  exact ⟨⟨q', r, hAr i q' r hr⟩, hr, rfl, rfl⟩

/-- **Every row of a let definition on the output trace is a model of its clause's formula.** -/
theorem engine_let_row_rev (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
    (hm : Efc.Check.meaningOk l = true) {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature}
    (hρ : ρ.length = ⊤)
    (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ))
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    {p : ℕ} {cols : List ℕ} {body : Efc.Core.Clause} (hd : Efc.Core.Def.let_ p cols body ∈ l.prog.defs) :
    ∃ p' xs ec, u32 p = some p' ∧ liftList u32 cols = some xs ∧ liftClause body = some ec ∧
      ∀ i (ev : Paper.Event S.voc.toSignature), ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i →
        ev.e = p' → ∃ v : Paper.Val S.voc, xs.val.map v = ev.args.map some ∧
          (Mean.letF (clauseBack S ec) xs.val).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v i := by
  obtain ⟨p', xs, ec, h1, h2, h3, hmem⟩ := let_in_readback S table hok hA hp hk (ws := ws) (tpv := tpv) hd
  refine ⟨p', xs, ec, h1, h2, h3, fun i ev hev he => ?_⟩
  have hdm := readback_means S table hok hA hp hk stable hflow hm (τI _ Cau Sup hρ hall)
    (τI_mono _ Cau Sup hρ hall) _ _ _ hAr _ hmem i
  simp only [Mean.DefMeans, colsBack, List.map_map] at hdm
  have hr : ev.args ∈ Mean.RI (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall) i p' := he ▸ hev
  rw [hdm] at hr
  obtain ⟨v, hv, hs⟩ := hr
  exact ⟨v, by simpa [Function.comp_def] using hv, by simpa [Function.comp_def] using hs⟩

/-- **Every row of a filter let on the output trace is a model of its clause's formula.** -/
theorem engine_test_row_rev (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
    (hm : Efc.Check.meaningOk l = true) {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature}
    (hρ : ρ.length = ⊤)
    (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ))
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    {q : ℕ} {ks : List ℕ} {body : Efc.Core.Clause}
    (hq : l.rels[q]? = some (.test (ks.map Efc.Core.Arg.var) body)) :
    ∃ q' xs ec, u32 q = some q' ∧ liftList u32 ks = some xs ∧ liftClause body = some ec ∧
      ∀ i (ev : Paper.Event S.voc.toSignature), ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i →
        ev.e = q' → ∃ v : Paper.Val S.voc, xs.val.map v = ev.args.map some ∧
          (Mean.letF (clauseBack S ec) xs.val).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v i := by
  obtain ⟨q', xs, ec, h1, h2, h3, -, hmem⟩ := test_in_readback S table hok hA hp hk (ws := ws) (tpv := tpv) hm hq
  refine ⟨q', xs, ec, h1, h2, h3, fun i ev hev he => ?_⟩
  have hdm := readback_means S table hok hA hp hk stable hflow hm (τI _ Cau Sup hρ hall)
    (τI_mono _ Cau Sup hρ hall) _ _ _ hAr _ hmem i
  simp only [Mean.DefMeans, colsBack, List.map_map] at hdm
  have hr : ev.args ∈ Mean.RI (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall) i q' := he ▸ hev
  rw [hdm] at hr
  obtain ⟨v, hv, hs⟩ := hr
  exact ⟨v, by simpa [Function.comp_def] using hv, by simpa [Function.comp_def] using hs⟩

/-- **A table definition of the loaded program is a table of the engine's program.** -/
theorem table_engine {p : ℕ} {cols : List ℕ} {add : Efc.Core.Clause} {rm : Option Efc.Core.Clause}
    (hd : Efc.Core.Def.table p cols add rm ∈ l.prog.defs) :
    ∃ p' xs ea er, u32 p = some p' ∧ liftList u32 cols = some xs ∧ liftClause add = some ea ∧
      liftOpt liftClause rm = some er ∧ engine.Def.Table p' xs ea er ∈ prog.defs.val := by
  obtain ⟨hdefs, _, _⟩ := liftProgram_some hp
  obtain ⟨d', hd', hl⟩ := forall₂_mem_left hdefs hd
  cases defLift hl with
  | table h1 h2 h3 h4 => exact ⟨_, _, _, _, h1, h2, h3, h4, hd'⟩

/-- **A table definition of the loaded program reads back as a table of its engine definition**,
    with the engine's window. -/
theorem table_in_readback {p : ℕ} {cols : List ℕ} {add : Efc.Core.Clause} {rm : Option Efc.Core.Clause}
    (hd : Efc.Core.Def.table p cols add rm ∈ l.prog.defs) :
    ∃ p' xs ea er, u32 p = some p' ∧ liftList u32 cols = some xs ∧ liftClause add = some ea ∧
      liftOpt liftClause rm = some er ∧
      (p', Paper.Item.table none false p' (colsBack S xs.val) (some (winOf ws p')) (clauseBack S ea)
        (er.map (clauseBack S))) ∈ (readback S l prog kinds ws tpv).prog.defs := by
  have P := passes hok
  have O := orderOk_of P.order
  obtain ⟨hdefs, _, _⟩ := liftProgram_some hp
  obtain ⟨d', hd', hl⟩ := forall₂_mem_left hdefs hd
  cases defLift hl with
  | table h1 h2 h3 h4 =>
    rename_i p' xs ea er
    refine ⟨p', xs, ea, er, h1, h2, h3, h4, ?_⟩
    rw [mem_defs]
    have hi : (readback S l prog kinds ws tpv).prog.items = (Efc.Check.evalOrder l).filterMap
        (itemOf S prog kinds (winOf ws)) ++ secItems S 0 prog.sections.val := rfl
    rw [hi]
    have hin := O.all _ (items_def hd)
    have hit := itemOf_def S table hok hA hp hk (winOf ws) hd'
    simp only [defName] at hit
    rw [← (u32_some h1).1] at hin
    refine ⟨List.mem_append_left _ (List.mem_filterMap.2 ⟨_, hin, ?_⟩), rfl⟩
    simp only [Efc.Check.defName]; rw [hit]; rfl

/-- **The rows of a table on the output trace are the models of its formula**: `(¬ rm) S a` in its
    window. -/
theorem engine_table_rows (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
    (hm : Efc.Check.meaningOk l = true) {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature}
    (hρ : ρ.length = ⊤)
    (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ))
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    {p : ℕ} {cols : List ℕ} {add : Efc.Core.Clause} {rm : Option Efc.Core.Clause}
    (hd : Efc.Core.Def.table p cols add rm ∈ l.prog.defs) :
    ∃ p' xs ea er, u32 p = some p' ∧ liftList u32 cols = some xs ∧ liftClause add = some ea ∧
      liftOpt liftClause rm = some er ∧ Mean.Binds (clauseBack S ea) xs.val ∧
      (∀ e ∈ er, Mean.Binds (clauseBack S e) xs.val) ∧
      ∀ i (r : List S.voc.𝔻),
        (∃ ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i, ev.e = p' ∧ ev.args = r) ↔
        ∃ v : Paper.Val S.voc, xs.val.map v = r.map some ∧
          (Mean.winF (winOf ws p').1 (winOf ws p').2 fun I =>
            UFormula.since I (.neg (Mean.rmF xs.val (er.map (clauseBack S))))
              (Mean.letF (clauseBack S ea) xs.val)).sat (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v i := by
  obtain ⟨p', xs, ea, er, h1, h2, h3, h4, hmem⟩ := table_in_readback S table hok hA hp hk (ws := ws) (tpv := tpv) hd
  have hdb := (meaningPasses hm).defs _ hd
  have hcj := (passes hok).conjDefs _ hd
  have hb : Mean.Binds (clauseBack S ea) xs.val := by
    refine binds_back S h3 (conjOk_lift h3 (hcj add (by cases rm <;> simp [Efc.Check.defClauses]))) h2 ?_
    cases rm <;> simp_all [Efc.Check.defBinds]
  have hbr : ∀ e ∈ er, Mean.Binds (clauseBack S e) xs.val := by
    intro e he
    cases rm with
    | none => simp [liftOpt] at h4; subst h4; cases he
    | some rc =>
      simp only [liftOpt, Option.map_eq_map, Option.map_eq_some_iff] at h4
      obtain ⟨e', he', rfl⟩ := h4
      cases he
      refine binds_back S he' (conjOk_lift he' (hcj rc (by simp [Efc.Check.defClauses]))) h2 ?_
      simp only [Efc.Check.defBinds, Bool.and_eq_true] at hdb; exact hdb.2
  refine ⟨p', xs, ea, er, h1, h2, h3, h4, hb, hbr, fun i r => ?_⟩
  have hdm := readback_means S table hok hA hp hk stable hflow hm (τI _ Cau Sup hρ hall)
    (τI_mono _ Cau Sup hρ hall) _ _ _ hAr _ hmem i
  simp only [Mean.DefMeans, colsBack, List.map_map, Option.getD_some] at hdm
  constructor
  · rintro ⟨ev, hev, he, ha⟩
    have hr : ev.args ∈ Mean.RI (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
        (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall) i p' := he ▸ hev
    rw [hdm] at hr
    obtain ⟨v, hv, hs⟩ := hr
    exact ⟨v, by rw [← ha]; simpa [Function.comp_def] using hv, by simpa [Function.comp_def] using hs⟩
  · rintro ⟨v, hv, hs⟩
    have hr : r ∈ Mean.RI (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
        (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall) i p' := by
      rw [hdm]; exact ⟨v, by simpa [Function.comp_def] using hv, by simpa [Function.comp_def] using hs⟩
    exact ⟨⟨p', r, hAr i p' r hr⟩, hr, rfl, rfl⟩

/-- **An aggregation definition of the loaded program reads back as an aggregation of its
    engine definition.** -/
theorem agg_in_readback {p f : ℕ} {args : List Efc.Core.Term} {groups vars : List ℕ}
    {body : Efc.Core.Clause} (hd : Efc.Core.Def.agg p f args groups vars body ∈ l.prog.defs) :
    ∃ p' f' args' groups' vars' ec, u32 p = some p' ∧ u32 f = some f' ∧ liftTerms args = some args' ∧
      liftList u32 groups = some groups' ∧ liftList u32 vars = some vars' ∧ liftClause body = some ec ∧
      (p', Paper.Item.agg none p' [] f' (Terms.abs S args') groups'.val (clauseBack S ec)) ∈
        (readback S l prog kinds ws tpv).prog.defs := by
  have P := passes hok
  have O := orderOk_of P.order
  obtain ⟨hdefs, _, _⟩ := liftProgram_some hp
  obtain ⟨d', hd', hl⟩ := forall₂_mem_left hdefs hd
  cases defLift hl with
  | agg h1 h2 h3 h4 h5 h6 =>
    rename_i p' f' args' groups' vars' ec
    refine ⟨p', f', args', groups', vars', ec, h1, h2, h3, h4, h5, h6, ?_⟩
    rw [mem_defs]
    have hi : (readback S l prog kinds ws tpv).prog.items = (Efc.Check.evalOrder l).filterMap
        (itemOf S prog kinds (winOf ws)) ++ secItems S 0 prog.sections.val := rfl
    rw [hi]
    have hin := O.all _ (items_def hd)
    have hit := itemOf_def S table hok hA hp hk (winOf ws) hd'
    simp only [defName] at hit
    rw [← (u32_some h1).1] at hin
    refine ⟨List.mem_append_left _ (List.mem_filterMap.2 ⟨_, hin, ?_⟩), rfl⟩
    simp only [Efc.Check.defName]; rw [hit]; rfl

/-- **The rows of an aggregation definition on the output trace are those of its formula**, with
    fresh variables `ys` for its results. -/
theorem engine_agg_rows (stable : ℕ → Bool) (hflow : Efc.Check.flowOk l stable = true)
    (hm : Efc.Check.meaningOk l = true) {Cau Sup : Set S.voc.ℰ} {ρ : Paper.Trace S.voc.toSignature}
    (hρ : ρ.length = ⊤)
    (hall : ∀ k, ∃ st σ, (enforcer (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some (some st, σ))
    (hAr : Mean.Arity (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
      (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall))
    {p f : ℕ} {args : List Efc.Core.Term} {groups vars : List ℕ} {body : Efc.Core.Clause}
    (hd : Efc.Core.Def.agg p f args groups vars body ∈ l.prog.defs) :
    ∃ p' f' args' groups' vars' ec, u32 p = some p' ∧ u32 f = some f' ∧ liftTerms args = some args' ∧
      liftList u32 groups = some groups' ∧ liftList u32 vars = some vars' ∧ liftClause body = some ec ∧
      Mean.ABinds (clauseBack S ec) {x | ∃ n ∈ vars, u32 n = some x} ∧
      ∀ ys : List U32, ys.Nodup → (∀ y ∈ ys, y ∉ groups'.val) → ys.length = (S.voc.ι' f').2 →
      ∀ i (r : List V), (∃ ev ∈ (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall).D i, ev.e = p' ∧ ev.args = r) ↔
        ∃ v : Paper.Val S.voc, (groups'.val ++ ys).map v = r.map some ∧
          (UFormula.agg ys f' (Terms.abs S args') groups'.val (Mean.clauseF (clauseBack S ec))).sat
            (OS (readback S l prog kinds ws tpv) Cau Sup hρ hall) v i := by
  obtain ⟨p', f', args', groups', vars', ec, h1, h2, h3, h4, h5, h6, hmem⟩ :=
    agg_in_readback S table hok hA hp hk (ws := ws) (tpv := tpv) hd
  have P := passes hok
  have F := flowPasses hflow
  have hdb := (meaningPasses hm).defs _ hd
  have hcj := P.conjDefs _ hd
  have hdo := P.defOk _ hd
  simp only [Efc.Check.defOk, Bool.and_eq_true] at hdo
  have hb := abinds_back S h6 (conjOk_lift h6 (hcj body (by simp [Efc.Check.defClauses])))
    (F.aggGuards _ _ _ _ _ _ hd) hdo.1.2 (by simpa [Efc.Check.defBinds] using hdb)
  refine ⟨p', f', args', groups', vars', ec, h1, h2, h3, h4, h5, h6, hb, fun ys hyn hdis hlen i r => ?_⟩
  have hdm := readback_means S table hok hA hp hk stable hflow hm (τI _ Cau Sup hρ hall)
    (τI_mono _ Cau Sup hρ hall) _ _ _ hAr _ hmem i
  simp only [Mean.DefMeans] at hdm
  have hdm := hdm ys hyn hdis hlen
  constructor
  · rintro ⟨ev, hev, he, rfl⟩
    have hr : ev.args ∈ Mean.RI (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
        (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall) i p' := he ▸ hev
    rw [hdm] at hr
    exact hr
  · intro hs
    have hr : r ∈ Mean.RI (readback S l prog kinds ws tpv) (τI _ Cau Sup hρ hall) (DI _ Cau Sup hρ hall)
        (CI _ Cau Sup hρ hall) (NI _ Cau Sup hρ hall) i p' := by rw [hdm]; exact hs
    exact ⟨⟨p', r, hAr i p' r hr⟩, hr, rfl, rfl⟩

end EnfflashVerified
