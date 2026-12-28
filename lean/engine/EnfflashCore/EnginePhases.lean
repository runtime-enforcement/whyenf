/-
  Between time-points: moving the tables to a later time, forgetting the events, and
  preparing the definitions (`enfflash/core/src/engine.rs`).
-/
import EnfflashCore.EngineRules

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.eval enfflash_core.table enfflash_core.engine
open Classical

variable {R V F : Type}

/-! ### Between time-points -/

/-- Between time-points, at `τ`, `t` belongs to the definition `d`, whose table in the
    semantics is `X`.  If `d` is lagged, it was filled at `fl`. -/
def Rested (cells : R → List V) (win : Option (ℕ × Option ℕ)) (τ : ℕ) (fl : Option U64) (X : Set (ℕ × List V))
    (d : engine.Def V) (t : Table V R) : Prop :=
  match d with
  | .Table _ _ _ _ => t.journal = none ∧ bounds t.window = win ∧
      ∃ s, Tab cells t s s ∧ Means cells t.window τ s X
  | .Lagged _ _ _ _ _ => ∃ A, Plain cells t A ∧ (match fl with
      | none => X = ∅ ∧ A = ∅
      | some f => f.val ≤ τ ∧ X = {x | x.1 = f.val ∧ x.2 ∈ A})
  | _ => ∃ A, Plain cells t A

/-- The changes `rm` and `ad` to a table are in `X` already. -/
def Stable (X : Set (ℕ × List V)) (rm ad : Set (List V)) : Prop :=
  ad ⊆ {l | ∃ k, (k, l) ∈ X} ∧ ∀ l ∈ rm, (∃ k, (k, l) ∈ X) → l ∈ ad

theorem stable_updated (X : Set (ℕ × List V)) (τ : ℕ) (rm ad : Set (List V)) :
    Stable (updated X τ rm ad) rm ad := by
  refine ⟨fun l hl => ⟨τ, Or.inr ⟨rfl, hl⟩⟩, fun l hl ⟨k, hk⟩ => ?_⟩
  rcases hk with ⟨_, hk⟩ | ⟨_, hk⟩
  · exact absurd hl hk
  · exact hk

/-- And `d` need not be evaluated again: `X` is its table in the semantics. -/
def RestFresh {S : Sem V} (cells : R → List V) (X : Set (ℕ × List V)) (RI : Draft.Interpretation S.voc)
    (b : Bool) (d : engine.Def V) (t : Table V R) : Prop :=
  match d with
  | .Table _ _ _ _ => (b = false → removals RI d = ∅ ∧ additions RI d = ∅) ∧
      Stable X (removals RI d) (additions RI d)
  | .Lagged _ cols _ _ c => Plain cells t (rowsC RI c cols.val)
  | _ => Plain cells t (letValue RI d)

/-- The invariant between time-points.  The time may depend on the definition. -/
abbrev Rest (G : Setup R V) (τ : ℕ → ℕ) (T : U32 → Set (ℕ × List V)) (E : U32 → Set (List V))
    (rels : List (Relation V R)) (dirty active : List Bool) (filled : List (Option U64)) : Prop :=
  Inv G (fun i d t => Rested G.cells (G.win (defName d)) (τ i) (filled[i]?.getD none) (T (defName d)) d t)
    (fun RI b _ d t => RestFresh G.cells (T (defName d)) RI b d t) E rels dirty active

theorem restFresh_isLocal (G : Setup R V) (T : U32 → Set (ℕ × List V)) :
    IsLocal (S := G.S) (fun RI b _ d (t : Table V R) => RestFresh G.cells (T (defName d)) RI b d t) := by
  intro RI RI' b i d t h hF
  cases d with
  | Table =>
    unfold RestFresh at hF ⊢
    rw [← removals_local _ h, ← additions_local _ h]; exact hF
  | Lagged p cols a b c =>
    show Plain G.cells t (rowsC RI' c cols.val)
    rw [← rowsC_local _ h]; exact hF
  | Let => unfold RestFresh at hF ⊢; rw [← letValue_local _ h]; exact hF
  | Agg => unfold RestFresh at hF ⊢; rw [← letValue_local _ h]; exact hF

theorem restFresh_isLocal' (G : Setup R V) (X : engine.Def V → Set (ℕ × List V)) :
    IsLocal (S := G.S) (fun RI b _ d (t : Table V R) => RestFresh G.cells (X d) RI b d t) := by
  intro RI RI' b i d t h hF
  cases d with
  | Table =>
    unfold RestFresh at hF ⊢
    rw [← removals_local _ h, ← additions_local _ h]; exact hF
  | Lagged p cols a b c =>
    show Plain G.cells t (rowsC RI' c cols.val)
    rw [← rowsC_local _ h]; exact hF
  | Let => unfold RestFresh at hF ⊢; rw [← letValue_local _ h]; exact hF
  | Agg => unfold RestFresh at hF ⊢; rw [← letValue_local _ h]; exact hF

/-- `Inv.mono`, for definitions that need not be evaluated again from now on. -/
theorem Inv.monoW {G : Setup R V} {H H' : ℕ → engine.Def V → Table V R → Prop}
    {Fr Fr' : Draft.Interpretation G.S.voc → Bool → ℕ → engine.Def V → Table V R → Prop}
    {E : U32 → Set (List V)} {rels : List (Relation V R)} {dirty active dirty' : List Bool}
    (M : Inv G H Fr E rels dirty active) (hl : dirty'.length = dirty.length)
    (h : ∀ (i : ℕ) d t, G.prog.defs.val[i]? = some d → rels[(defName d).val]? = some (.Rows t) →
      H i d t → (∀ b, dirty[i]? = some false → active[i]? = some b → Fr (interp G rels) b i d t) →
      H' i d t ∧ ∀ b, dirty'[i]? = some false → active[i]? = some b → Fr' (interp G rels) b i d t) :
    Inv G H' Fr' E rels dirty' active :=
  ⟨M.kinds, M.width, M.quiet, hl.trans M.dirtyLen, M.activeLen, M.tabs, M.events,
    fun i d t hd ht => h i d t hd ht (M.defs i d t hd ht).1 (M.defs i d t hd ht).2⟩

theorem Inv.mono {G : Setup R V} {H H' : ℕ → engine.Def V → Table V R → Prop}
    {Fr Fr' : Draft.Interpretation G.S.voc → Bool → ℕ → engine.Def V → Table V R → Prop}
    {E : U32 → Set (List V)} {rels : List (Relation V R)} {dirty active dirty' : List Bool}
    (M : Inv G H Fr E rels dirty active) (hl : dirty'.length = dirty.length)
    (h : ∀ (i : ℕ) d t, G.prog.defs.val[i]? = some d → H i d t → H' i d t ∧
      ∀ b, dirty'[i]? = some false → active[i]? = some b → dirty[i]? = some false ∧
        (Fr (interp G rels) b i d t → Fr' (interp G rels) b i d t)) :
    Inv G H' Fr' E rels dirty' active :=
  ⟨M.kinds, M.width, M.quiet, hl.trans M.dirtyLen, M.activeLen, M.tabs, M.events,
    fun i d t hd ht => by
      obtain ⟨h₁, h₂⟩ := M.defs i d t hd ht
      obtain ⟨g₁, g₂⟩ := h i d t hd h₁
      exact ⟨g₁, fun b hb hb' => (g₂ b hb hb').2 (h₂ b (g₂ b hb hb').1 hb')⟩⟩

/-- `Inv.mono`, knowing the table. -/
theorem Inv.monoT {G : Setup R V} {H H' : ℕ → engine.Def V → Table V R → Prop}
    {Fr Fr' : Draft.Interpretation G.S.voc → Bool → ℕ → engine.Def V → Table V R → Prop}
    {E : U32 → Set (List V)} {rels : List (Relation V R)} {dirty active dirty' : List Bool}
    (M : Inv G H Fr E rels dirty active) (hl : dirty'.length = dirty.length)
    (h : ∀ (i : ℕ) d t, G.prog.defs.val[i]? = some d → rels[(defName d).val]? = some (.Rows t) →
      H i d t → H' i d t ∧
      ∀ b, dirty'[i]? = some false → active[i]? = some b → dirty[i]? = some false ∧
        (Fr (interp G rels) b i d t → Fr' (interp G rels) b i d t)) :
    Inv G H' Fr' E rels dirty' active :=
  ⟨M.kinds, M.width, M.quiet, hl.trans M.dirtyLen, M.activeLen, M.tabs, M.events,
    fun i d t hd ht => by
      obtain ⟨h₁, h₂⟩ := M.defs i d t hd ht
      obtain ⟨g₁, g₂⟩ := h i d t hd ht h₁
      exact ⟨g₁, fun b hb hb' => (g₂ b hb hb').2 (h₂ b (g₂ b hb hb').1 hb')⟩⟩

theorem mark_false {dirty dirty' : List Bool} {rs : alloc.vec.Vec Usize}
    (hl : dirty'.length = dirty.length)
    (h : ∀ i : ℕ, dirty'[i]? = some true ↔ dirty[i]? = some true ∨ ∃ j ∈ rs.val, j.val = i ∧ i < dirty.length)
    {j : ℕ} (hj : dirty'[j]? = some false) :
    dirty[j]? = some false ∧ ¬ ∃ r ∈ rs.val, r.val = j := by
  have hlt : j < dirty.length := by rw [← hl]; exact (List.getElem?_eq_some_iff.1 hj).1
  constructor
  · have h₁ : dirty[j]? ≠ some true := fun h' => by
      have := (h j).2 (Or.inl h'); rw [hj] at this; cases this
    rw [List.getElem?_eq_getElem hlt] at h₁ ⊢
    cases h₂ : dirty[j] with
    | false => rfl
    | true => rw [h₂] at h₁; exact absurd rfl h₁
  · rintro ⟨r, hr, he⟩
    have := (h j).2 (Or.inr ⟨r, hr, he, hlt⟩)
    rw [hj] at this; cases this

section
variable (K : coll.Key V) (I : coll.Tuple R V) {G : Setup R V}
  (hR : Rowlike I G.cells) (hG : Good G)
include hR hG

/-- Replace the table of a definition, then schedule its readers if it has changed. -/
theorem replace_spec {H H' : ℕ → engine.Def V → Table V R → Prop}
    {Fr Fr' : Draft.Interpretation G.S.voc → Bool → ℕ → engine.Def V → Table V R → Prop}
    (hloc : IsLocal Fr') {E : U32 → Set (List V)} {e : engine.Engine V R}
    (M : Inv G H Fr E e.rels.val e.dirty.val e.active.val) {i : ℕ} {d : engine.Def V}
    (hd : G.prog.defs.val[i]? = some d) {t t₁ : Table V R}
    (ht : e.rels.val[(defName d).val]? = some (.Rows t))
    {back : Table V R → alloc.vec.Vec (Relation V R)}
    (hback : ∀ t, (back t).val = e.rels.val.set (defName d).val (.Rows t))
    (hw : t₁.width = t.width) (hq : Quiet t t₁)
    (hH : H' i d { t₁ with changed := false })
    (hFr : ∀ b, e.dirty.val[i]? = some false → e.active.val[i]? = some b →
      Fr' (interp G e.rels.val) b i d { t₁ with changed := false })
    (htab : HasRows G.cells { t₁ with changed := false } (G.cells '' ↑t₁.rows))
    (hother : ∀ (j : ℕ) d' t', j ≠ i → G.prog.defs.val[j]? = some d' → (H j d' t' → H' j d' t') ∧
      ∀ b, Fr (interp G e.rels.val) b j d' t' → Fr' (interp G e.rels.val) b j d' t')
    (e₀ : alloc.vec.Vec (Relation V R) → alloc.vec.Vec Bool → engine.Engine V R)
    (he₀ : ∀ v w, (e₀ v w).rels = v ∧ (e₀ v w).dirty = w ∧ (e₀ v w).active = e.active) :
    Ret (do
      let (b, t2) ← Table.take_changed K I t₁
      if b
      then
        let i1 ← lift (UScalar.cast .Usize (defName d))
        let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Usize)) G.prog.readers i1
        let v1 ← engine.mark e.dirty v
        ok (e₀ (back t2) v1)
      else ok (e₀ (back t2) e.dirty)) fun e' =>
      (∃ v w, e' = e₀ v w) ∧ (∃ t₂, e'.rels.val = e.rels.val.set (defName d).val (.Rows t₂)) ∧
      Inv G H' Fr' E e'.rels.val e'.dirty.val e'.active.val := by
  have hmem := List.mem_of_getElem? hd
  have hj : ∀ {j : ℕ} {d'}, G.prog.defs.val[j]? = some d' → defName d' ≠ defName d → j ≠ i := by
    rintro j d' hd' hne rfl; rw [hd] at hd'; cases hd'; exact hne rfl
  have hown : ∀ {j : ℕ} {d'}, G.prog.defs.val[j]? = some d' → defName d' = defName d → j = i ∧ d' = d := by
    intro j d' hd' he
    have : j = i := hG.nodup _ _ _ _ hd' hd he
    subst this; rw [hd] at hd'; cases hd'; exact ⟨rfl, rfl⟩
  unfold Table.take_changed
  refine rgo rfl ?_
  refine rgo_if (fun hch => ?_) (fun hch => ?_)
  · refine rgo (x := UScalar.cast .Usize (defName d)) rfl ?_
    refine (index_ret G.prog.readers _ (by
      rw [cast_val, hG.readersLen, M.kinds.1]; exact (List.getElem?_eq_some_iff.1 ht).1)).bind fun rs hrs => ?_
    rw [cast_val] at hrs
    refine (mark_spec e.dirty rs (by rw [M.dirtyLen]; exact hG.readersOk rs (List.mem_of_getElem? hrs))).bind ?_
    rintro dirty' ⟨hl, hm⟩
    obtain ⟨h₁, h₂, h₃⟩ := he₀ (back { t₁ with changed := false }) dirty'
    refine ret_ok.2 ⟨⟨_, _, rfl⟩, ⟨{ t₁ with changed := false }, by rw [h₁, hback]⟩, ?_⟩
    rw [h₁, h₂, h₃, hback]
    refine M.step hG hloc ht hw (fun _ => rfl) hl rfl hrs (fun j hj' => Or.inr (mark_false hl hm hj').2)
      htab ?_ ?_ (fun h => absurd rfl (h d hmem)) (fun _ _ => rfl)
    · intro j d' t' hd' hne _
      obtain ⟨g₁, g₂⟩ := hother j d' t' (hj hd' hne) hd'
      exact ⟨g₁, fun h => ⟨(mark_false hl hm h).1, rfl, fun b _ => g₂ b⟩⟩
    · intro j d' hd' he
      obtain ⟨rfl, rfl⟩ := hown hd' he
      exact ⟨hH, fun b hb hb' => hFr b (mark_false hl hm hb).1 hb'⟩
  · have hch : t₁.changed = false := by
      have hch : ¬ t₁.changed = true := hch
      simpa using hch
    obtain ⟨h₁, h₂, h₃⟩ := he₀ (back { t₁ with changed := false }) e.dirty
    refine ret_ok.2 ⟨⟨_, _, rfl⟩, ⟨{ t₁ with changed := false }, by rw [h₁, hback]⟩, ?_⟩
    rw [h₁, h₂, h₃, hback]
    obtain ⟨rs, hrs⟩ := M.hasReaders hG ht
    refine M.step hG hloc ht hw (fun _ => rfl) rfl rfl hrs (fun j _ => Or.inl (hq hch).2)
      htab ?_ ?_ (fun h => absurd rfl (h d hmem)) (fun _ _ => rfl)
    · intro j d' t' hd' hne _
      obtain ⟨g₁, g₂⟩ := hother j d' t' (hj hd' hne) hd'
      exact ⟨g₁, fun h => ⟨h, rfl, fun b _ => g₂ b⟩⟩
    · intro j d' hd' he
      obtain ⟨rfl, rfl⟩ := hown hd' he
      exact ⟨hH, fun b hb hb' => hFr b hb hb'⟩

omit hR hG in
theorem tab_unchanged {cells : R → List V} {t : Table V R} {s₀ s : State R} (hT : Tab cells t s₀ s) :
    Tab cells { t with changed := false } s₀ s := by
  obtain ⟨seen, hok⟩ := hT.ok
  exact ⟨⟨seen, ⟨⟨hok.rows, hok.width, hok.index, hok.feeds, hok.small⟩, hok.window⟩⟩,
    hT.check, hT.rows, hT.obs, hT.rows₀, hT.obs₀⟩

omit hR hG in
theorem tab_hasRows {cells : R → List V} {t : Table V R} {s₀ s : State R} (hT : Tab cells t s₀ s) :
    HasRows cells t (cells '' ↑t.rows) := by
  obtain ⟨seen, hok⟩ := hT.ok
  exact ⟨s.rows, seen, hok.toRowsOk, by rw [hok.rows]⟩

omit hR in
/-- Changing the table of a definition that is not an aggregation. -/
theorem liveAll_step {live : List (Option (engine.Live R))} {rels : List (Relation V R)}
    (h : LiveAll G live rels) {i : ℕ} {d : engine.Def V} (hd : G.prog.defs.val[i]? = some d)
    (hna : ∀ p f a g v c, d ≠ .Agg p f a g v c) {t : Table V R}
    (ht : rels[(defName d).val]? = some (.Rows t)) (t' : Table V R) :
    LiveAll G live (rels.set (defName d).val (.Rows t')) := by
  refine h.set t' (fun j d' hd' he f a g v c q => ?_) (fun _ _ _ _ => ⟨t, ht⟩)
  have := hG.nodup _ _ _ _ hd' hd he
  subst this; rw [hd] at hd'; cases hd'; exact hna q f a g v c

/-! ### Moving to a later time -/

theorem advance_one_spec {T : U32 → Set (ℕ × List V)} {E : U32 → Set (List V)} {τ : ℕ} {now : U64}
    (hτ : τ ≤ now.val) {e : engine.Engine V R} (i : Usize) (hi : i.val < G.prog.defs.val.length)
    (M : Rest G (fun j => if j < i.val then now.val else τ) T E e.rels.val e.dirty.val e.active.val e.filled.val)
    (hL : LiveAll G e.live.val e.rels.val) :
    Ret (engine.Engine.advance_one K I e G.prog now i) fun e' =>
      (∃ v w, e' = { e with rels := v, dirty := w }) ∧
      Rest G (fun j => if j < i.val + 1 then now.val else τ) T E e'.rels.val e'.dirty.val e'.active.val
        e'.filled.val ∧ LiveAll G e'.live.val e'.rels.val := by
  have hσ : ∀ j, j ≠ i.val → (if j < i.val then now.val else τ) = if j < i.val + 1 then now.val else τ := by
    intro j hj
    by_cases h : j < i.val
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  unfold engine.Engine.advance_one
  refine (index_ret G.prog.defs i hi).bind fun d hd => ?_
  -- a definition without window
  have hstay : (∀ p xs a r, d ≠ .Table p xs a r) →
      (∃ v w, e = { e with rels := v, dirty := w }) ∧
      Rest G (fun j => if j < i.val + 1 then now.val else τ) T E e.rels.val e.dirty.val e.active.val
        e.filled.val ∧ LiveAll G e.live.val e.rels.val := by
    intro hnt
    refine ⟨⟨_, _, rfl⟩, ?_, hL⟩
    refine M.mono rfl fun j d' t hd' h => ⟨?_, fun b hb _ => ⟨hb, id⟩⟩
    by_cases hj : j = i.val
    · subst hj
      rw [hd] at hd'; cases hd'
      cases d with
      | Table p xs a r => exact absurd rfl (hnt p xs a r)
      | Lagged p xs a b c =>
        obtain ⟨A, hA, hf⟩ := h
        refine ⟨A, hA, ?_⟩
        cases hfl : (e.filled.val[i.val]?.getD none) with
        | none => rw [hfl] at hf; exact hf
        | some f =>
          rw [hfl] at hf
          refine ⟨?_, hf.2⟩
          have h₃ : f.val ≤ if i.val < i.val then now.val else τ := hf.1
          rw [if_neg (by omega)] at h₃
          show f.val ≤ if i.val < i.val + 1 then now.val else τ
          rw [if_pos (by omega)]; omega
      | Let => exact h
      | Agg => exact h
    · show Rested _ _ (if j < i.val + 1 then _ else _) _ _ _ _
      rw [← hσ j hj]; exact h
  cases d with
  | Lagged p xs a b c => exact ret_ok.2 (hstay (by intros; simp))
  | Let p xs c => exact ret_ok.2 (hstay (by intros; simp))
  | Agg p f a g v c => exact ret_ok.2 (hstay (by intros; simp))
  | Table p xs a r =>
    refine (table_mut_ret e.rels p (M.table hG (List.mem_of_getElem? hd))).bind ?_
    rintro ⟨t, back⟩ ⟨ht, hback⟩
    dsimp only at ht hback
    obtain ⟨h₁, h₂⟩ := M.defs i.val _ t hd ht
    obtain ⟨hj, hb, s, hT, hM⟩ := h₁
    have hM : Means G.cells t.window (if i.val < i.val then now.val else τ) s (T p) := hM
    rw [if_neg (by omega)] at hM
    refine (tab_advance K I hR hT hj hM now hτ).bind ?_
    rintro t₁ ⟨s', hT', hw', hj', hq', hb', hM'⟩
    refine (replace_spec K I hR hG (restFresh_isLocal G T) M hd ht hback hw' hq' ?_ ?_
      (tab_hasRows (tab_unchanged hT')) ?_ (fun v w => { e with rels := v, dirty := w })
      (fun _ _ => ⟨rfl, rfl, rfl⟩) (H' := fun j d t => Rested G.cells (G.win (defName d))
        (if j < i.val + 1 then now.val else τ) (e.filled.val[j]?.getD none) (T (defName d)) d t)).mono ?_
    · refine ⟨hj', hb'.trans hb, s', tab_unchanged hT', ?_⟩
      show Means G.cells _ (if i.val < i.val + 1 then now.val else τ) s' (T p)
      rw [if_pos (by omega)]; exact hM'
    · intro b hb hb'; exact h₂ b hb hb'
    · intro j d' t' hji _
      refine ⟨fun h => ?_, fun _ => id⟩
      show Rested _ _ (if j < i.val + 1 then _ else _) _ _ _ _
      rw [← hσ j hji]; exact h
    · rintro e' ⟨⟨v, w, rfl⟩, ⟨t₂, hr⟩, hM₂⟩
      refine ⟨⟨_, _, rfl⟩, hM₂, ?_⟩
      show LiveAll G e.live.val _
      rw [hr]; exact liveAll_step hG hL hd (by intros; simp) ht t₂

theorem advance_all_spec {T : U32 → Set (ℕ × List V)} {E : U32 → Set (List V)} {τ : ℕ} {now : U64}
    (hτ : τ ≤ now.val) {e : engine.Engine V R}
    (M : Rest G (fun _ => τ) T E e.rels.val e.dirty.val e.active.val e.filled.val)
    (hL : LiveAll G e.live.val e.rels.val) :
    Ret (engine.Engine.advance K I e G.prog now) fun e' =>
      (∃ v w, e' = { e with rels := v, dirty := w }) ∧
      Rest G (fun _ => now.val) T E e'.rels.val e'.dirty.val e'.active.val e'.filled.val ∧
      LiveAll G e'.live.val e'.rels.val := by
  unfold engine.Engine.advance engine.Engine.advance_loop
  refine Ret.vec_loop G.prog.defs (fun n (e' : engine.Engine V R) =>
    (∃ v w, e' = { e with rels := v, dirty := w }) ∧
    Rest G (fun j => if j < n then now.val else τ) T E e'.rels.val e'.dirty.val e'.active.val
      e'.filled.val ∧ LiveAll G e'.live.val e'.rels.val) _ ?_ ?_ ⟨⟨_, _, rfl⟩, by simpa using M, hL⟩
  · rintro e₁ i h ⟨⟨v, w, rfl⟩, hM, hL₁⟩
    unfold engine.Engine.advance_loop.body
    simp only [(lt_len _ i).2 h, if_true]
    refine (advance_one_spec K I hR hG hτ i h hM hL₁).bind ?_
    rintro e₂ ⟨⟨v', w', rfl⟩, hM₂, hL₂⟩
    exact (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, ⟨_, _, rfl⟩, hM₂, hL₂⟩
  · rintro e₁ i ⟨hS, hM, hL₁⟩ h
    unfold engine.Engine.advance_loop.body
    simp only [(lt_len _ i).not.2 h, if_false]
    refine ret_ok.2 ⟨hS, ?_, hL₁⟩
    refine hM.mono rfl fun j d t hd h => ⟨?_, fun b hb _ => ⟨hb, id⟩⟩
    have hj := (List.getElem?_eq_some_iff.1 hd).1
    have h : Rested G.cells (G.win (defName d)) (if j < G.prog.defs.val.length then now.val else τ)
      (e₁.filled.val[j]?.getD none) (T (defName d)) d t := h
    rw [if_pos hj] at h; exact h

end

end EnfflashCore
