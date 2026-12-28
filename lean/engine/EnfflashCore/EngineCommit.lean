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
def keptTable {S : Sem V} (RI : Draft.Interpretation S.voc) (τ : ℕ) (X : Set (ℕ × List V))
    (d : engine.Def V) : Set (ℕ × List V) :=
  match d with
  | .Table _ _ _ _ => updated X τ (removals RI d) (additions RI d)
  | .Lagged _ cols _ _ c => {x | x.1 = τ ∧ x.2 ∈ rowsC RI c cols.val}
  | _ => X

theorem commit_defs {G : Setup R V} {X : Ext.XProgram G.S.voc} (hX : DefsAre G X.prog)
    (T : Draft.Tables G.S.voc) (τ : ℕ) (D C N : Set (Draft.REv G.S.voc)) :
    ∀ d ∈ G.prog.defs.val, Ext.commit X T τ D C N (defName d) =
      keptTable (Draft.Interp (V := G.S.voc) X.prog ⟨T, τ, D, C, N⟩) τ (T (defName d)) d := by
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
        have had : additions (Draft.Interp (V := G.S.voc) X.prog ⟨T, τ, D, C, N⟩) (.Table p' cols a r) =
            Draft.rows (V := G.S.voc) _ a' (cols'.map Draft.Col.var) := rowsC_rows ha hc
        have hrm : removals (Draft.Interp (V := G.S.voc) X.prog ⟨T, τ, D, C, N⟩) (.Table p' cols a r) =
            {x | ∃ c ∈ r', x ∈ Draft.rows (V := G.S.voc) (Draft.Interp (V := G.S.voc) X.prog ⟨T, τ, D, C, N⟩) c
              (cols'.map Draft.Col.var)} := by
          cases r with
          | none => cases r' with
            | none => ext x; simp [removals]
            | some => exact hr.elim
          | some c => cases r' with
            | none => exact hr.elim
            | some c' => exact (rowsC_rows hr hc).trans (by ext x; simp)
        show _ = updated _ _ _ _
        rw [had, hrm]; rfl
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

/-- Before `t` is committed: if `d` is not lagged, it is as `d` defines it when the relations
    are `RI`; if it is lagged, and it is not filled again (`fill = some none`), it has the rows
    of its clause. -/
def Pending {S : Sem V} (cells : R → List V) (win : Option (ℕ × Option ℕ)) (τ : ℕ) (X : Set (ℕ × List V))
    (RI : Draft.Interpretation S.voc) (fill : Option (Option (alloc.vec.Vec R))) (d : engine.Def V)
    (t : Table V R) : Prop :=
  match d with
  | .Lagged _ cols _ _ c => (∃ A, Plain cells t A) ∧ (fill = some none → Plain cells t (rowsC RI c cols.val))
  | _ => ∃ b, Fresh cells win τ X RI b d t

/-- Before `t` is committed, it need not be evaluated again: a lagged table, filled from the
    relations `RI`, would be filled with the same rows from `RI'`. -/
def KeptFresh {S : Sem V} (cells : R → List V) (X : Set (ℕ × List V))
    (RI RI' : Draft.Interpretation S.voc) (b : Bool) (d : engine.Def V) (t : Table V R) : Prop :=
  match d with
  | .Lagged _ cols _ _ c => rowsC RI' c cols.val = rowsC RI c cols.val
  | _ => RestFresh cells X RI' b d t

/-- The invariant while the first `n` definitions have been committed.  `RI` are the
    relations at the end of the time-point, and `fills` what lagged tables are filled with. -/
abbrev Kept (G : Setup R V) (τ : ℕ) (T : U32 → Set (ℕ × List V)) (RI : Draft.Interpretation G.S.voc)
    (E : U32 → Set (List V)) (fills : List (Option (alloc.vec.Vec R))) (n : ℕ)
    (rels : List (Relation V R)) (dirty active : List Bool) (filled : List (Option U64)) : Prop :=
  Inv G (fun j d t => if j < n then
      Rested G.cells (G.win (defName d)) τ (filled[j]?.getD none) (keptTable RI τ (T (defName d)) d) d t
      else Pending G.cells (G.win (defName d)) τ (T (defName d)) RI fills[j]? d t)
    (fun RI' b j d t => if j < n then RestFresh G.cells (keptTable RI τ (T (defName d)) d) RI' b d t
      else KeptFresh G.cells (keptTable RI τ (T (defName d)) d) RI RI' b d t) E rels dirty active

theorem kept_isLocal (G : Setup R V) (τ : ℕ) (T : U32 → Set (ℕ × List V))
    (RI : Draft.Interpretation G.S.voc) (n : ℕ) :
    IsLocal (S := G.S) (fun RI' b j d (t : Table V R) =>
      if j < n then RestFresh G.cells (keptTable RI τ (T (defName d)) d) RI' b d t
      else KeptFresh G.cells (keptTable RI τ (T (defName d)) d) RI RI' b d t) := by
  intro RI₁ RI₂ b j d t h hF
  have hl := restFresh_isLocal' G (fun d => keptTable RI τ (T (defName d)) d) RI₁ RI₂ b j d t h
  split_ifs at hF ⊢ with hj
  · exact hl hF
  · cases d with
    | Lagged p cols a b' c =>
      show rowsC RI₂ c cols.val = _
      rw [← rowsC_local _ h]; exact hF
    | Table => exact hl hF
    | Let => exact hl hF
    | Agg => exact hl hF

/-- What the first loop of `commit` fills a table with. -/
def FillOk {S : Sem V} (cells : R → List V) (RI : Draft.Interpretation S.voc) (d : engine.Def V)
    (rows : alloc.vec.Vec R) : Prop :=
  match d with
  | .Lagged _ cols _ _ c => rowSet cells rows.val = rowsC RI c cols.val
  | _ => False

theorem getElem?_push {α : Type} {l : List α} {x y : α} {j : ℕ} (h : (l ++ [x])[j]? = some y) :
    (j < l.length ∧ l[j]? = some y) ∨ (j = l.length ∧ y = x) := by
  rcases Nat.lt_or_ge j l.length with hj | hj
  · exact Or.inl ⟨hj, by rw [List.getElem?_append_left hj] at h; exact h⟩
  · right
    rw [List.getElem?_append_right hj] at h
    have hlt := (List.getElem?_eq_some_iff.1 h).1
    simp only [List.length_singleton] at hlt
    have h0 : j - l.length = 0 := by omega
    rw [h0] at h
    simp at h
    exact ⟨by omega, h.symm⟩

section
variable (K : coll.Key V) (I : coll.Tuple R V) {G : Setup R V}
  (hR : Rowlike I G.cells) (hG : Good G)
include hR hG

theorem commit_one_spec {T : U32 → Set (ℕ × List V)} {RI : Draft.Interpretation G.S.voc}
    {E : U32 → Set (List V)} {now : U64} {e : engine.Engine V R} (i : Usize) (hi : i.val < G.prog.defs.val.length)
    (hflen : e.filled.val.length = G.prog.defs.val.length)
    {fills : List (Option (alloc.vec.Vec R))}
    (M : Kept G now.val T RI E fills i.val e.rels.val e.dirty.val e.active.val e.filled.val)
    (hL : LiveAll G e.live.val e.rels.val)
    (rows : Option (alloc.vec.Vec R)) (hrow : fills[i.val]? = some rows)
    (hF : ∀ d r, G.prog.defs.val[i.val]? = some d → rows = some r → FillOk G.cells RI d r) :
    Ret (engine.Engine.commit_one K I e G.prog now i rows) fun e' =>
      (∃ v w f, e' = { e with rels := v, dirty := w, filled := f }) ∧
      e'.filled.val.length = e.filled.val.length ∧
      Kept G now.val T RI E fills (i.val + 1) e'.rels.val e'.dirty.val e'.active.val e'.filled.val ∧
      LiveAll G e'.live.val e'.rels.val := by
  unfold engine.Engine.commit_one
  refine (index_ret G.prog.defs i hi).bind fun d hd => ?_
  have hmem := List.mem_of_getElem? hd
  have hstay : (∀ t, Pending G.cells (G.win (defName d)) now.val (T (defName d)) RI (some rows) d t →
        Rested G.cells (G.win (defName d)) now.val (e.filled.val[i.val]?.getD none)
          (keptTable RI now.val (T (defName d)) d) d t) →
      (∀ t b, KeptFresh G.cells (keptTable RI now.val (T (defName d)) d) RI (interp G e.rels.val) b d t →
        RestFresh G.cells (keptTable RI now.val (T (defName d)) d) (interp G e.rels.val) b d t) →
      (∃ v w f, e = { e with rels := v, dirty := w, filled := f }) ∧
      e.filled.val.length = e.filled.val.length ∧
      Kept G now.val T RI E fills (i.val + 1) e.rels.val e.dirty.val e.active.val e.filled.val ∧
      LiveAll G e.live.val e.rels.val := by
    intro hd' hfr
    refine ⟨⟨_, _, _, rfl⟩, rfl, M.mono rfl fun j d' t hj h => ?_, hL⟩
    by_cases hji : j = i.val
    · subst hji
      rw [hd] at hj; cases hj
      rw [if_neg (by omega), hrow] at h
      refine ⟨by rw [if_pos (by omega)]; exact hd' t h, fun b hb _ => ⟨hb, fun hF' => ?_⟩⟩
      rw [if_neg (by omega)] at hF'
      rw [if_pos (by omega)]; exact hfr t b hF'
    · exact ⟨by rw [ite_succ hji]; exact h, fun b hb _ => ⟨hb, fun hF' => by rw [ite_succ hji]; exact hF'⟩⟩
  cases d with
  | Let p xs c =>
    exact ret_ok.2 (hstay (fun t h => by obtain ⟨_, h⟩ := h; exact ⟨_, h⟩) (fun _ _ h => h))
  | Agg p f a g v c =>
    exact ret_ok.2 (hstay (fun t h => by obtain ⟨_, h⟩ := h; exact ⟨_, h⟩) (fun _ _ h => h))
  | Table p xs a r =>
    refine (table_mut_ret e.rels p (M.table hG hmem)).bind ?_
    rintro ⟨t, back⟩ ⟨ht, hback⟩
    dsimp only at ht hback
    obtain ⟨h₁, h₂⟩ := M.defs i.val _ t hd ht
    rw [if_neg (by omega)] at h₁
    obtain ⟨_, _, hb, ⟨s₀, s, hT, _, hM⟩, _⟩ := h₁
    obtain ⟨rs, hrs⟩ := M.hasReaders hG ht
    refine (tab_disarm K I hR hT).bind ?_
    rintro t₁ ⟨hT₁, hw₁, hwd₁, hj₁, hr₁, hc₁⟩
    refine ret_ok.2 ⟨⟨_, _, _, rfl⟩, rfl, ?_, ?_⟩
    · dsimp only
      rw [hback]
      refine M.step hG (kept_isLocal G now.val T RI (i.val + 1)) ht hwd₁
        (fun hp => hc₁.trans (M.quiet p t hp ht)) rfl rfl hrs (fun _ _ => Or.inl hr₁) (tab_hasRows hT₁)
        ?_ ?_ (fun h => absurd rfl (h _ hmem)) (fun _ _ => rfl)
      · intro j d' t' hd' hne _
        have hji : j ≠ i.val := by rintro rfl; rw [hd] at hd'; cases hd'; exact hne rfl
        exact ⟨fun h => by rw [ite_succ hji]; exact h,
          fun h => ⟨h, rfl, fun b _ h => by rw [ite_succ hji]; exact h⟩⟩
      · intro j d' hd' he
        have : j = i.val := hG.nodup _ _ _ _ hd' hd he
        subst this
        rw [hd] at hd'; cases hd'
        refine ⟨?_, fun b hb hb' => ?_⟩
        · rw [if_pos (by omega)]
          refine ⟨hj₁, by rw [hw₁]; exact hb, s, hT₁, ?_⟩
          rw [hw₁]; exact hM
        · have := h₂ b hb hb'
          rw [if_neg (by omega)] at this
          rw [if_pos (by omega)]; exact this
    · show LiveAll G e.live.val (back t₁).val
      rw [hback]; exact liveAll_step hG hL hd (by intros; simp) ht t₁
  | Lagged p xs a b c =>
    refine (index_mut_ret e.filled i (by rw [hflen]; exact hi)).bind ?_
    rintro ⟨_, b₂⟩ ⟨hfi, h₂⟩
    dsimp only at h₂ hfi
    have hlt := (List.getElem?_eq_some_iff.1 hfi).1
    have hfill' : ∀ j, j ≠ i.val → (b₂ (some now)).val[j]? = e.filled.val[j]? := by
      intro j hj; rw [h₂, List.getElem?_set_ne (Ne.symm hj)]
    have hfill : (b₂ (some now)).val[i.val]?.getD none = some now := by
      rw [h₂, List.getElem?_set_self hlt]; rfl
    have hother : ∀ (j : ℕ) d' t', j ≠ i.val → G.prog.defs.val[j]? = some d' →
        ((if j < i.val then Rested G.cells (G.win (defName d')) now.val (e.filled.val[j]?.getD none)
            (keptTable RI now.val (T (defName d')) d') d' t'
          else Pending G.cells (G.win (defName d')) now.val (T (defName d')) RI fills[j]? d' t') →
         (if j < i.val + 1 then Rested G.cells (G.win (defName d')) now.val
            ((b₂ (some now)).val[j]?.getD none) (keptTable RI now.val (T (defName d')) d') d' t'
          else Pending G.cells (G.win (defName d')) now.val (T (defName d')) RI fills[j]? d' t')) ∧
        ∀ RI' b, (if j < i.val then RestFresh G.cells (keptTable RI now.val (T (defName d')) d') RI' b d' t'
            else KeptFresh G.cells (keptTable RI now.val (T (defName d')) d') RI RI' b d' t') →
          (if j < i.val + 1 then RestFresh G.cells (keptTable RI now.val (T (defName d')) d') RI' b d' t'
            else KeptFresh G.cells (keptTable RI now.val (T (defName d')) d') RI RI' b d' t') := by
      intro j d' t' hji _
      refine ⟨fun h => ?_, fun _ _ h => by rw [ite_succ hji]; exact h⟩
      rw [ite_succ hji, hfill' j hji]; exact h
    cases rows with
    | none =>
      refine ret_ok.2 ⟨⟨_, _, _, rfl⟩, by dsimp only; rw [h₂, List.length_set], ?_, hL⟩
      dsimp only
      refine M.mono rfl fun j d' t hj h => ?_
      by_cases hji : j = i.val
      · subst hji
        rw [hd] at hj; cases hj
        rw [if_neg (by omega), hrow] at h
        have hP : Plain G.cells t (rowsC RI c xs.val) := h.2 rfl
        refine ⟨?_, fun b' hb _ => ⟨hb, fun hF' => ?_⟩⟩
        · rw [if_pos (by omega), hfill]
          exact ⟨_, hP, le_refl _, rfl⟩
        · rw [if_neg (by omega)] at hF'
          rw [if_pos (by omega)]
          have hF' : rowsC (interp G e.rels.val) c xs.val = rowsC RI c xs.val := hF'
          show Plain G.cells t (rowsC (interp G e.rels.val) c xs.val)
          rw [hF']; exact hP
      · obtain ⟨g₁, g₂⟩ := hother j d' t hji hj
        exact ⟨g₁ h, fun b hb _ => ⟨hb, g₂ _ b⟩⟩
    | some rows =>
      refine (table_mut_ret e.rels p (M.table hG hmem)).bind ?_
      rintro ⟨t, back⟩ ⟨ht, hback⟩
      dsimp only at ht hback
      obtain ⟨h₁, h₃⟩ := M.defs i.val _ t hd ht
      have hfillok : rowSet G.cells rows.val = rowsC RI c xs.val := hF _ rows hd rfl
      rw [if_neg (by omega), hrow] at h₁
      obtain ⟨⟨A, hA⟩, _⟩ := h₁
      have hwd : ∀ r ∈ rows.val, (G.cells r).length = t.width.val := by
        intro r hr
        have : G.cells r ∈ rowsC RI c xs.val := by rw [← hfillok]; exact ⟨r, hr, rfl⟩
        rw [rowsC_length I hR this, M.width p t ht]
        exact (hG.defOk _ hmem).1
      refine (plain_set K I hR hA rows hwd).bind ?_
      rintro t₂ ⟨hP₂, hS⟩
      rw [hfillok] at hP₂
      have hP₃ : Plain G.cells { t₂ with changed := false } (rowsC RI c xs.val) :=
        hP₂.take (fun _ _ h => tab_unchanged h) rfl rfl
      refine (replace_spec K I hR hG (kept_isLocal G now.val T RI (i.val + 1)) M hd ht hback hS.width
        hS.quiet ?_ ?_ hP₃.rows.1 ?_
        (fun v w => { e with rels := v, dirty := w, filled := b₂ (some now) })
        (fun _ _ => ⟨rfl, rfl, rfl⟩) (H' := fun j d t => if j < i.val + 1 then
          Rested G.cells (G.win (defName d)) now.val ((b₂ (some now)).val[j]?.getD none)
            (keptTable RI now.val (T (defName d)) d) d t
          else Pending G.cells (G.win (defName d)) now.val (T (defName d)) RI fills[j]? d t)).mono ?_
      · rw [if_pos (by omega), hfill]
        exact ⟨_, hP₃, le_refl _, rfl⟩
      · intro b' hb hb'
        have := h₃ b' hb hb'
        rw [if_neg (by omega)] at this
        rw [if_pos (by omega)]
        have this : rowsC (interp G e.rels.val) c xs.val = rowsC RI c xs.val := this
        show Plain G.cells _ (rowsC (interp G e.rels.val) c xs.val)
        rw [this]; exact hP₃
      · intro j d' t' hji hd'
        exact ⟨(hother j d' t' hji hd').1, fun b => (hother j d' t' hji hd').2 _ b⟩
      · rintro e' ⟨⟨v, w, rfl⟩, ⟨t₃, hr⟩, hM₂⟩
        have hr : v.val = e.rels.val.set p.val (.Rows t₃) := hr
        refine ⟨⟨_, _, _, rfl⟩, by dsimp only; rw [h₂, List.length_set], hM₂, ?_⟩
        show LiveAll G e.live.val v.val
        rw [hr]; exact liveAll_step hG hL hd (by intros; simp) ht t₃

variable (J : coll.Functions F V) {funs : F} (hf : Lawful J funs G.S)
include hf

/-- `commit` keeps the tables as they are now, and fills the lagged ones. -/
theorem commit_engine_spec {T : U32 → Set (ℕ × List V)} {E : U32 → Set (List V)} {now : U64}
    {e : engine.Engine V R} (M : Mid G now.val T E e.live.val e.rels.val e.dirty.val e.active.val)
    (hc : Clean G e) (hflen : e.filled.val.length = G.prog.defs.val.length) :
    Ret (engine.Engine.commit K I J e G.prog funs now) fun e' =>
      (∃ v w f, e' = { e with rels := v, dirty := w, filled := f }) ∧
      e'.filled.val.length = e.filled.val.length ∧ LiveAll G e'.live.val e'.rels.val ∧
      ∀ T' : U32 → Set (ℕ × List V), (∀ d ∈ G.prog.defs.val,
        T' (defName d) = keptTable (interp G e.rels.val) now.val (T (defName d)) d) →
      Rest G (fun _ => now.val) T' E e'.rels.val e'.dirty.val e'.active.val e'.filled.val := by
  have hrels := M.relsOk hG
  have hL : LiveAll G e.live.val e.rels.val := fun i d t hd ht => (M.defs i d t hd ht).1.2
  set RI := interp G e.rels.val with hRI
  have hclean : ∀ (j : ℕ) d, G.prog.defs.val[j]? = some d → ¬ isLagged d → e.dirty.val[j]? = some false := by
    intro j d hd hnl
    have := hc j d hd hnl
    have hlt : j < e.dirty.val.length := by rw [M.dirtyLen]; exact (List.getElem?_eq_some_iff.1 hd).1
    rw [List.getElem?_eq_getElem hlt] at this ⊢
    cases h : e.dirty.val[j] with
    | false => rfl
    | true => rw [h] at this; exact absurd rfl this
  unfold engine.Engine.commit
  -- what to fill the lagged tables with
  refine Ret.bind (p := fun x : _ × _ × _ × _ × _ × alloc.vec.Vec (Option (alloc.vec.Vec R)) =>
    ∃ w fills, x = ({ e with dirty := w }, G.prog.defs, G.prog.sections, G.prog.readers,
        G.prog.excuses, fills) ∧
      Kept G now.val T RI E fills.val 0 e.rels.val w.val e.active.val e.filled.val ∧
      (∀ (i : ℕ) d rows, G.prog.defs.val[i]? = some d → fills.val[i]? = some (some rows) →
        FillOk G.cells RI d rows) ∧ fills.val.length = G.prog.defs.val.length) ?_ ?_
  · unfold engine.Engine.commit_loop0
    refine Ret.loop (fun y : engine.Engine V R × alloc.vec.Vec (Option (alloc.vec.Vec R)) × Usize =>
      ∃ w, y.1 = { e with dirty := w } ∧ y.2.1.val.length = y.2.2.val ∧
        y.2.2.val ≤ G.prog.defs.val.length ∧ w.val.length = e.dirty.val.length ∧
        (∀ j, y.2.2.val ≤ j → w.val[j]? = e.dirty.val[j]?) ∧
        (∀ j < y.2.2.val, w.val[j]? = some false) ∧
        (∀ (j : ℕ) d rows, G.prog.defs.val[j]? = some d → y.2.1.val[j]? = some (some rows) →
          FillOk G.cells RI d rows) ∧
        (∀ (j : ℕ) d, G.prog.defs.val[j]? = some d → y.2.1.val[j]? = some none → isLagged d →
          e.dirty.val[j]? = some false)) (fun y => G.prog.defs.val.length - y.2.2.val) _ ?_
      ⟨e.dirty, rfl, by simp [alloc.vec.Vec.new], by simp, rfl, fun _ _ => rfl, fun _ h => by simp at h,
        fun _ _ _ _ h => by simp [alloc.vec.Vec.new] at h, fun _ _ _ h => by simp [alloc.vec.Vec.new] at h⟩
    rintro ⟨e₁, fills, i⟩ ⟨w, he₁, hfl, hle, hwl, hrest, hdone, hF, hN⟩
    dsimp only at he₁ hfl hle hrest hdone hF hN
    subst he₁
    unfold engine.Engine.commit_loop0.body
    by_cases hi : i.val < G.prog.defs.val.length
    · simp only [(lt_len _ i).2 hi, if_true]
      have hwi : i.val < w.val.length := by rw [hwl, M.dirtyLen]; exact hi
      have hdi : G.prog.defs.val[i.val]? = some G.prog.defs.val[i.val] := List.getElem?_eq_getElem hi
      refine (index_ret w i hwi).bind fun bd hbd => ?_
      have hbe : e.dirty.val[i.val]? = some bd := by rw [← hrest i.val le_rfl]; exact hbd
      -- the facts about the fills, after a push
      have hpush : ∀ (o : Option (alloc.vec.Vec R)) (fills' : alloc.vec.Vec (Option (alloc.vec.Vec R))),
          fills'.val = fills.val ++ [o] →
          (∀ rows, o = some rows → FillOk G.cells RI G.prog.defs.val[i.val] rows) →
          (o = none → isLagged G.prog.defs.val[i.val] → e.dirty.val[i.val]? = some false) →
          (∀ (j : ℕ) d rows, G.prog.defs.val[j]? = some d → fills'.val[j]? = some (some rows) →
            FillOk G.cells RI d rows) ∧
          (∀ (j : ℕ) d, G.prog.defs.val[j]? = some d → fills'.val[j]? = some none → isLagged d →
            e.dirty.val[j]? = some false) := by
        intro o fills' hf' ho hn
        refine ⟨fun j d rows hd hj => ?_, fun j d hd hj hl => ?_⟩
        · rw [hf'] at hj
          rcases getElem?_push hj with ⟨_, hj⟩ | ⟨hj, ho'⟩
          · exact hF j d rows hd hj
          · rw [hfl] at hj; subst hj
            rw [hdi] at hd; cases hd
            exact ho rows ho'.symm
        · rw [hf'] at hj
          rcases getElem?_push hj with ⟨_, hj⟩ | ⟨hj, ho'⟩
          · exact hN j d hd hj hl
          · rw [hfl] at hj; subst hj
            rw [hdi] at hd; cases hd
            exact hn ho'.symm hl
      refine rgo_if (fun hbt => ?_) (fun hbf => ?_)
      · refine rgo (index_eq _ i hi) ?_
        unfold engine.is_lagged
        cases hdc : G.prog.defs.val[i.val] with
        | Lagged p xs a b' c =>
          refine rgo (x := true) rfl ?_
          simp only [if_true]
          refine (index_mut_ret w i hwi).bind ?_
          rintro ⟨_, back⟩ ⟨_, hback⟩
          dsimp only at hback
          refine Ret.bind (p := fun rows => FillOk G.cells RI (.Lagged p xs a b' c) rows) ?_ ?_
          · have hok := hG.defOk _ (List.getElem_mem hi)
            rw [hdc] at hok
            unfold engine.fill
            exact rows_of_spec K I J hR hf hrels c hok.2
              (hG.reads M.kinds (List.getElem_mem hi) c (by rw [hdc]; simp [defClauses])) xs
          intro rows hrows
          refine (ret_push fills (some rows)).bind fun fills' hf' => ?_
          refine (ret_succ i).bind fun j hj => ret_ok.2 ?_
          dsimp only
          obtain ⟨h₁, h₂⟩ := hpush (some rows) fills' hf' (fun r hr => by
            cases hr; rw [hdc]; exact hrows) (fun h => by cases h)
          refine ⟨⟨back false, rfl, by rw [hf', hj]; simp [hfl], by omega, by rw [hback, List.length_set, hwl],
            fun k hk => ?_, fun k hk => ?_, h₁, h₂⟩, by omega⟩
          · rw [hback, List.getElem?_set_ne (by omega)]; exact hrest k (by omega)
          · rw [hback]
            by_cases hki : k = i.val
            · subst hki; rw [List.getElem?_set_self hwi]
            · rw [List.getElem?_set_ne (Ne.symm hki)]; exact hdone k (by omega)
        | _ =>
          refine rgo (x := false) rfl ?_
          simp only [Bool.false_eq_true, if_false]
          exfalso
          have hbt : bd = true := by simpa using hbt
          subst hbt
          exact hc i.val _ hdi (by rw [hdc]; exact id) hbe
      · have hbf : bd = false := by simpa using hbf
        subst hbf
        refine (ret_push fills none).bind fun fills' hf' => ?_
        refine (ret_succ i).bind fun j hj => ret_ok.2 ?_
        dsimp only
        obtain ⟨h₁, h₂⟩ := hpush none fills' hf' (fun r hr => by cases hr) (fun _ _ => hbe)
        refine ⟨⟨w, rfl, by rw [hf', hj]; simp [hfl], by omega, hwl, fun k hk => hrest k (by omega),
          fun k hk => ?_, h₁, h₂⟩, by omega⟩
        by_cases hki : k = i.val
        · subst hki; exact hbd
        · exact hdone k (by omega)
    · simp only [(lt_len _ i).not.2 hi, if_false]
      have hin : i.val = G.prog.defs.val.length := by omega
      refine ret_ok.2 ⟨w, fills, rfl, ?_, hF, by omega⟩
      refine M.monoW (by rw [hwl]) fun j d t hd ht h hFr => ?_
      have hj := (List.getElem?_eq_some_iff.1 hd).1
      have hja : j < e.active.val.length := by rw [M.activeLen]; exact hj
      refine ⟨?_, fun b hb hb' => ?_⟩
      · rw [if_neg (by omega)]
        by_cases hl : isLagged d
        · cases d with
          | Lagged p xs a b' c =>
            refine ⟨⟨_, h.1⟩, fun hn => ?_⟩
            exact (hFr _ (hN j _ hd hn hl) (List.getElem?_eq_getElem hja)).2
          | _ => exact hl.elim
        · have hF' := hFr _ (hclean j d hd hl) (List.getElem?_eq_getElem hja)
          cases d with
          | Lagged => exact absurd trivial hl
          | Table => exact ⟨_, hF'⟩
          | Let => exact ⟨_, hF'⟩
          | Agg => exact ⟨_, hF'⟩
      · rw [if_neg (by omega)]
        by_cases hl : isLagged d
        · cases d with
          | Lagged p xs a b' c => rfl
          | _ => exact hl.elim
        · have hF' := hFr _ (hclean j d hd hl) hb'
          cases d with
          | Lagged => exact absurd trivial hl
          | Table p xs a r => exact ⟨hF'.2.2.2, stable_updated _ _ _ _⟩
          | Let => exact hF'
          | Agg => exact hF'
  rintro _ ⟨w, fills, rfl, hK, hF, hfills⟩
  unfold engine.Engine.commit_loop1
  refine Ret.vec_loop G.prog.defs (fun n (e' : engine.Engine V R) =>
    (∃ v w f, e' = { e with rels := v, dirty := w, filled := f }) ∧
    e'.filled.val.length = e.filled.val.length ∧
    Kept G now.val T RI E fills.val n e'.rels.val e'.dirty.val e'.active.val e'.filled.val ∧
    LiveAll G e'.live.val e'.rels.val) _ ?_ ?_ ⟨⟨_, _, _, rfl⟩, rfl, hK, hL⟩
  · rintro e₁ i hi ⟨⟨v, w, f, rfl⟩, hl, hM, hL₁⟩
    unfold engine.Engine.commit_loop1.body
    simp only [(lt_len _ i).2 hi, if_true]
    refine (index_ret fills i (by rw [hfills]; exact hi)).bind fun rows hrows => ?_
    refine (commit_one_spec K I hR hG i hi (hl.trans hflen) hM hL₁ rows hrows
      fun d r hd hr => hF _ d r hd (by rw [hrows, hr])).bind ?_
    rintro e₂ ⟨⟨v', w', f', rfl⟩, hl₂, hM₂, hL₂⟩
    exact (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, ⟨_, _, _, rfl⟩, hl₂.trans hl, hM₂, hL₂⟩
  · rintro e₁ i ⟨hS, hl, hM, hL₁⟩ hi
    unfold engine.Engine.commit_loop1.body
    simp only [(lt_len _ i).not.2 hi, if_false]
    refine ret_ok.2 ⟨hS, hl, hL₁, fun T' hT' => hM.mono rfl fun j d t hd h => ⟨?_, fun b hb _ => ⟨hb, ?_⟩⟩⟩
    · rw [if_pos (List.getElem?_eq_some_iff.1 hd).1] at h
      rw [hT' d (List.mem_of_getElem? hd)]; exact h
    · intro h
      rw [if_pos (List.getElem?_eq_some_iff.1 hd).1] at h
      rw [hT' d (List.mem_of_getElem? hd)]; exact h

end

end EnfflashCore
