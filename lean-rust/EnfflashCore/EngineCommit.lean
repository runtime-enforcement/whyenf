/-
  The end of a time-point: the tables are kept, and the lagged ones filled
  (`commit` in `enfflash/core/src/engine.rs`).
-/
import EnfflashCore.EngineDuties
import EnfflashCore.Commit

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.eval enfflash_core.table enfflash_core.engine
open Classical

variable {R V F : Type}

/-- The table of `d` after a time-point at `τ` with the relations `RI`, if it was `X`. -/
def keptTable {S : Sem V} (RI : Paper.Interpretation S.voc) (τ : ℕ) (X : Set (ℕ × List V))
    (d : engine.Def V) : Set (ℕ × List V) :=
  match d with
  | .Table _ _ _ _ => updated X τ (removals RI d) (additions RI d)
  | .Lagged _ cols _ _ c => {x | x.1 = τ ∧ x.2 ∈ rowsC RI c cols.val}
  | _ => X

theorem commit_defs {G : Setup R V} {X : Ext.XProgram G.S.voc} (hX : DefsAre G X.prog)
    (T : Paper.Tables G.S.voc) (τ : ℕ) (D C N : Set (Paper.REv G.S.voc)) :
    ∀ d ∈ G.prog.defs.val, Ext.commit X T τ D C N (defName d) =
      keptTable (Paper.Interp X.prog ⟨T, τ, D, C, N⟩) τ (T (defName d)) d := by
  intro d hd
  obtain ⟨it, hit, hI⟩ := hX.defs d hd
  rw [commit_spec X.prog hX.ordered X rfl T τ D C N (defName d, it) hit]
  cases d with
  | Table p cols a r =>
    cases it with
    | table ℓ lag p' cols' w a' r' =>
      cases lag with
      | true => exact hI.elim
      | false =>
        obtain ⟨rfl, hc, ha, _, hr⟩ := hI
        have had : additions (Paper.Interp X.prog ⟨T, τ, D, C, N⟩) (.Table p' cols a r) =
            Paper.rows _ a' (cols'.map Paper.Col.name) := rowsC_rows ha hc
        have hrm : removals (Paper.Interp X.prog ⟨T, τ, D, C, N⟩) (.Table p' cols a r) =
            (match r' with
              | some r => Paper.rows (Paper.Interp X.prog ⟨T, τ, D, C, N⟩) r (cols'.map Paper.Col.name)
              | none => ∅) := by
          cases r with
          | none => cases r' with
            | none => rfl
            | some => exact hr.elim
          | some c => cases r' with
            | none => exact hr.elim
            | some c' => exact rowsC_rows hr hc
        show _ = updated _ _ _ _
        rw [had, hrm]; cases r' <;> rfl
    | _ => exact hI.elim
  | Lagged p cols a b c =>
    cases it with
    | table ℓ lag p' cols' w a' r' =>
      cases lag with
      | false => exact hI.elim
      | true =>
        obtain ⟨rfl, hc, ha, _⟩ := hI
        show _ = {x : ℕ × List V | x.1 = τ ∧ x.2 ∈ rowsC _ c cols.val}
        rw [rowsC_rows ha hc]; rfl
    | _ => exact hI.elim
  | Let p cols c =>
    cases it with
    | let_ => rfl
    | _ => exact hI.elim
  | Agg p f a g v c =>
    cases it with
    | agg => rfl
    | _ => exact hI.elim

section
variable (K : coll.Key V) (I : coll.Tuple R V) {G : Setup R V}
  (hR : Rowlike I G.cells) (hG : Good G)
include hR hG

/-- The invariant while the first `n` definitions have been committed.  `RI` are the
    relations at the end of the time-point. -/
abbrev Kept (G : Setup R V) (τ : ℕ) (T : U32 → Set (ℕ × List V)) (RI : Paper.Interpretation G.S.voc)
    (E : U32 → Set (List V)) (n : ℕ)
    (rels : List (Relation V R)) (dirty active : List Bool) (filled : List (Option U64)) : Prop :=
  Inv G (fun j d t => if j < n then
      Rested G.cells (G.win (defName d)) τ (filled[j]?.getD none) (keptTable RI τ (T (defName d)) d) d t
      else ∃ b, Fresh G.cells (G.win (defName d)) τ (T (defName d)) RI b d t)
    (fun RI b _ d t => RestFresh G.cells RI b d t) E rels dirty active

/-- What the second loop of `commit` fills a table with. -/
def FillOk {S : Sem V} (cells : R → List V) (RI : Paper.Interpretation S.voc) (d : engine.Def V)
    (rows : alloc.vec.Vec R) : Prop :=
  match d with
  | .Lagged _ cols _ _ c => rowSet cells rows.val = rowsC RI c cols.val
  | _ => True

theorem commit_one_spec {T : U32 → Set (ℕ × List V)} {RI : Paper.Interpretation G.S.voc}
    {E : U32 → Set (List V)} {now : U64} {e : engine.Engine V R} (i : Usize)
    (M : Kept G now.val T RI E i.val e.rels.val e.dirty.val e.active.val e.filled.val)
    (rows : alloc.vec.Vec R) (hrows : ∀ d, G.prog.defs.val[i.val]? = some d → FillOk G.cells RI d rows) :
    Ret (engine.Engine.commit_one K I e G.prog now i rows) fun e' =>
      (∃ v w f, e' = { e with rels := v, dirty := w, filled := f }) ∧
      e'.filled.val.length = e.filled.val.length ∧
      Kept G now.val T RI E (i.val + 1) e'.rels.val e'.dirty.val e'.active.val e'.filled.val := by
  unfold engine.Engine.commit_one
  refine (index_ret G.prog.defs i).bind fun d hd => ?_
  have hmem := List.mem_of_getElem? hd
  have hstay : (∀ t b, Fresh G.cells (G.win (defName d)) now.val (T (defName d)) RI b d t →
        Rested G.cells (G.win (defName d)) now.val (e.filled.val[i.val]?.getD none)
          (keptTable RI now.val (T (defName d)) d) d t) →
      (∃ v w f, e = { e with rels := v, dirty := w, filled := f }) ∧
      e.filled.val.length = e.filled.val.length ∧
      Kept G now.val T RI E (i.val + 1) e.rels.val e.dirty.val e.active.val e.filled.val := by
    intro hd'
    refine ⟨⟨_, _, _, rfl⟩, rfl, M.mono rfl fun j d' t hj h => ⟨?_, fun b hb _ => ⟨hb, id⟩⟩⟩
    by_cases hji : j = i.val
    · subst hji
      rw [hd] at hj; cases hj
      rw [if_neg (by omega)] at h
      obtain ⟨b, h⟩ := h
      rw [if_pos (by omega)]; exact hd' t b h
    · rw [ite_succ hji]; exact h
  cases d with
  | Let p xs c => exact ret_ok.2 (hstay fun t _ h => ⟨_, h⟩)
  | Agg p f a g v c => exact ret_ok.2 (hstay fun t _ h => ⟨_, h⟩)
  | Table p xs a r =>
    refine (table_mut_ret e.rels p).bind ?_
    rintro ⟨t, back⟩ ⟨ht, hback⟩
    dsimp only at ht hback
    obtain ⟨h₁, h₂⟩ := M.defs i.val _ t hd ht
    rw [if_neg (by omega)] at h₁
    obtain ⟨_, _, hb, ⟨s₀, s, hT, _, hM⟩, _⟩ := h₁
    obtain ⟨rs, hrs⟩ := M.hasReaders hG ht
    refine (tab_disarm K I hR hT).bind ?_
    rintro t₁ ⟨hT₁, hw₁, hwd₁, hj₁, hr₁, hc₁⟩
    refine ret_ok.2 ⟨⟨_, _, _, rfl⟩, rfl, ?_⟩
    dsimp only
    rw [hback]
    refine M.step hG (restFresh_isLocal G) ht hwd₁
      (fun hp => hc₁.trans (M.quiet p t hp ht)) rfl rfl hrs (fun _ _ => Or.inl hr₁) (tab_hasRows hT₁)
      ?_ ?_ (fun h => absurd rfl (h _ hmem)) (fun _ _ => rfl)
    · intro j d' t' hd' hne _
      have hji : j ≠ i.val := by rintro rfl; rw [hd] at hd'; cases hd'; exact hne rfl
      exact ⟨fun h => by rw [ite_succ hji]; exact h, fun h => ⟨h, rfl, fun b _ h => h⟩⟩
    · intro j d' hd' he
      have : j = i.val := hG.nodup _ _ _ _ hd' hd he
      subst this
      rw [hd] at hd'; cases hd'
      refine ⟨?_, fun b hb hb' => h₂ b hb hb'⟩
      rw [if_pos (by omega)]
      refine ⟨hj₁, by rw [hw₁]; exact hb, s, hT₁, ?_⟩
      rw [hw₁]; exact hM
  | Lagged p xs a b c =>
    refine (table_mut_ret e.rels p).bind ?_
    rintro ⟨t, back⟩ ⟨ht, hback⟩
    dsimp only at ht hback
    obtain ⟨h₁, _⟩ := M.defs i.val _ t hd ht
    rw [if_neg (by omega)] at h₁
    obtain ⟨_, hP⟩ := h₁
    refine (plain_clear K I hR hP).bind ?_
    rintro t₁ ⟨hP₁, hS₁⟩
    have hfill : rowSet G.cells rows.val = rowsC RI c xs.val := hrows _ hd
    have hwd : ∀ r ∈ rows.val, (G.cells r).length = t₁.width.val := by
      intro r hr
      have : G.cells r ∈ rowsC RI c xs.val := by rw [← hfill]; exact ⟨r, hr, rfl⟩
      rw [rowsC_length I hR this, hS₁.width, M.width p t ht]
      exact (hG.defOk _ hmem).1
    refine (plain_fill K I hR hP₁ rows hwd).bind ?_
    rintro t₂ ⟨hP₂, hS₂⟩
    rw [Set.empty_union, hfill] at hP₂
    have hS := hS₁.trans hS₂
    refine (index_mut_ret e.filled i).bind ?_
    rintro ⟨_, b₂⟩ ⟨hfi, h₂⟩
    dsimp only at h₂
    have hlt := (List.getElem?_eq_some_iff.1 hfi).1
    have hP₃ : Plain G.cells { t₂ with changed := false } (rowsC RI c xs.val) :=
      hP₂.take (fun _ _ h => tab_unchanged h) rfl rfl
    refine (replace_spec K I hR hG (restFresh_isLocal G) M hd ht hback hS.width
      hS.quiet ?_ (fun _ _ _ => trivial) hP₃.rows.1 ?_
      (fun v w => { e with rels := v, dirty := w, filled := b₂ (some now) })
      (fun _ _ => ⟨rfl, rfl, rfl⟩) (H' := fun j d t => if j < i.val + 1 then
        Rested G.cells (G.win (defName d)) now.val ((b₂ (some now)).val[j]?.getD none)
          (keptTable RI now.val (T (defName d)) d) d t
        else ∃ b, Fresh G.cells (G.win (defName d)) now.val (T (defName d)) RI b d t)).mono ?_
    · rw [if_pos (by omega), h₂, List.getElem?_set_self hlt]
      exact ⟨_, hP₃, le_refl _, rfl⟩
    · intro j d' t' hji _
      refine ⟨fun h => ?_, fun _ h => h⟩
      rw [ite_succ hji, h₂, List.getElem?_set_ne (Ne.symm hji)]; exact h
    · rintro e' ⟨⟨v, w, rfl⟩, hM₂⟩
      exact ⟨⟨_, _, _, rfl⟩, by dsimp only; rw [h₂, List.length_set], hM₂⟩

variable (J : coll.Functions F V) {funs : F} (hf : Lawful J funs G.S)
include hf

/-- `commit` keeps the tables as they are now, and fills the lagged ones. -/
theorem commit_engine_spec {T : U32 → Set (ℕ × List V)} {E : U32 → Set (List V)} {now : U64}
    {e : engine.Engine V R} (M : Mid G now.val T E e.rels.val e.dirty.val e.active.val)
    (hc : Clean e) :
    Ret (engine.Engine.commit K I J e G.prog funs now) fun e' =>
      (∃ v w f, e' = { e with rels := v, dirty := w, filled := f }) ∧
      e'.filled.val.length = e.filled.val.length ∧
      ∀ T' : U32 → Set (ℕ × List V), (∀ d ∈ G.prog.defs.val,
        T' (defName d) = keptTable (interp G e.rels.val) now.val (T (defName d)) d) →
      Rest G (fun _ => now.val) T' E e'.rels.val e'.dirty.val e'.active.val e'.filled.val := by
  have hrels := M.relsOk hG
  set RI := interp G e.rels.val with hRI
  unfold engine.Engine.commit
  -- what to fill the lagged tables with
  refine Ret.bind (p := fun x : _ × _ × _ × _ × _ × alloc.vec.Vec (alloc.vec.Vec R) =>
    ∃ fills, x = (e, G.prog.defs, G.prog.sections, G.prog.readers, G.prog.excuses, fills) ∧
      ∀ (i : ℕ) d rows, G.prog.defs.val[i]? = some d → fills.val[i]? = some rows →
        FillOk G.cells RI d rows) ?_ ?_
  · unfold engine.Engine.commit_loop0
    refine Ret.vec_loop G.prog.defs (fun n (fills : alloc.vec.Vec (alloc.vec.Vec R)) =>
      fills.val.length = n ∧ ∀ (i : ℕ) d rows, G.prog.defs.val[i]? = some d →
        fills.val[i]? = some rows → FillOk G.cells RI d rows) _ ?_ ?_ ?_
    · rintro fills i hi ⟨hl, hF⟩
      unfold engine.Engine.commit_loop0.body
      simp only [(lt_len _ i).2 hi, if_true]
      refine rgo (index_eq _ i hi) ?_
      refine Ret.bind (p := fun rows => FillOk G.cells RI G.prog.defs.val[i.val] rows) ?_ ?_
      · have hok := hG.defOk _ (List.getElem_mem hi)
        unfold engine.fill
        generalize G.prog.defs.val[i.val] = d at hok ⊢
        cases d with
        | Lagged p cols a b c =>
          exact rows_of_spec K I J hR hf hrels c hok.2 cols
        | Table => exact ret_ok.2 trivial
        | Let => exact ret_ok.2 trivial
        | Agg => exact ret_ok.2 trivial
      · intro rows hrows
        refine (ret_push fills rows).bind fun fills' hf' => ?_
        refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, by rw [hf']; simp [hl], ?_⟩
        intro k d rows' hd hk
        rw [hf'] at hk
        by_cases hlt : k < i.val
        · rw [List.getElem?_append_left (by omega)] at hk; exact hF k d rows' hd hk
        · rw [List.getElem?_append_right (by omega)] at hk
          have hk0 : k - fills.val.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hk).1
            simp at this; omega
          have : k = i.val := by omega
          subst this
          rw [hk0] at hk
          have hk : rows = rows' := by simpa using hk
          subst hk
          rw [List.getElem?_eq_getElem hi] at hd; cases hd
          exact hrows
    · rintro fills i ⟨hl, hF⟩ hi
      unfold engine.Engine.commit_loop0.body
      simp only [(lt_len _ i).not.2 hi, if_false]
      exact ret_ok.2 ⟨_, rfl, hF⟩
    · exact ⟨rfl, fun i d rows _ h => by simp [alloc.vec.Vec.new] at h⟩
  rintro _ ⟨fills, rfl, hF⟩
  unfold engine.Engine.commit_loop1
  refine Ret.vec_loop G.prog.defs (fun n (e' : engine.Engine V R) =>
    (∃ v w f, e' = { e with rels := v, dirty := w, filled := f }) ∧
    e'.filled.val.length = e.filled.val.length ∧
    Kept G now.val T RI E n e'.rels.val e'.dirty.val e'.active.val e'.filled.val) _ ?_ ?_ ?_
  · rintro e₁ i hi ⟨⟨v, w, f, rfl⟩, hl, hM⟩
    unfold engine.Engine.commit_loop1.body
    simp only [(lt_len _ i).2 hi, if_true]
    refine (index_ret fills i).bind fun rows hrows => ?_
    refine (commit_one_spec K I hR hG i hM rows fun d hd => hF _ d rows hd hrows).bind ?_
    rintro e₂ ⟨⟨v', w', f', rfl⟩, hl₂, hM₂⟩
    exact (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, ⟨_, _, _, rfl⟩, hl₂.trans hl, hM₂⟩
  · rintro e₁ i ⟨hS, hl, hM⟩ hi
    unfold engine.Engine.commit_loop1.body
    simp only [(lt_len _ i).not.2 hi, if_false]
    refine ret_ok.2 ⟨hS, hl, fun T' hT' => hM.mono rfl fun j d t hd h => ⟨?_, fun b hb _ => ⟨hb, id⟩⟩⟩
    rw [if_pos (List.getElem?_eq_some_iff.1 hd).1] at h
    rw [hT' d (List.mem_of_getElem? hd)]; exact h
  · refine ⟨⟨_, _, _, rfl⟩, rfl, ?_⟩
    refine ⟨M.kinds, M.width, M.quiet, M.dirtyLen, M.activeLen, M.tabs, M.events, ?_⟩
    intro i d t hd ht
    have hlt := (List.getElem?_eq_some_iff.1 hd).1
    have hda : i < e.dirty.val.length := by rw [M.dirtyLen]; exact hlt
    have haa : i < e.active.val.length := by rw [M.activeLen]; exact hlt
    have hdf : e.dirty.val[i]? = some false := by
      have := hc i
      rw [List.getElem?_eq_getElem hda] at this ⊢
      cases h : e.dirty.val[i] with
      | false => rfl
      | true => rw [h] at this; exact absurd rfl this
    have hF := (M.defs i d t hd ht).2 _ hdf (List.getElem?_eq_getElem haa)
    refine ⟨by rw [if_neg (by omega)]; exact ⟨_, hF⟩, fun b _ hb => ?_⟩
    rw [List.getElem?_eq_getElem haa] at hb
    cases hb
    cases d with
    | Table => exact hF.2.2.2
    | Lagged => trivial
    | Let => exact hF
    | Agg => exact hF

end

end EnfflashCore
