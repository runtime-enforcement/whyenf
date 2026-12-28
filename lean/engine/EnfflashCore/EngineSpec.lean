/-
  The program of the semantics that a program of the engine stands for, and that the
  relations of the engine are those of `Interp` once all definitions are evaluated.
-/
import EnfflashCore.EngineState
import EnfflashCore.Ext

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.eval enfflash_core.table enfflash_core.engine
open Classical

variable {R V : Type}

/-- `c'` is the clause `c` in the semantics; see `clauseSem_guarded`, `clauseSem_filter`. -/
def ClauseIs (S : Sem V) (c : eval.Clause V) (c' : Draft.Clause S.voc.toNames) : Prop :=
  ∀ RI : Draft.Interpretation S.voc, c'.sem (V := S.voc) RI ∅ = clauseSem RI c

/-- `c'` holds for an extension of a valuation of the variables `xs` if and only if `c` does. -/
def SatIs (S : Sem V) (xs : List U32) (c : eval.Clause V) (c' : Draft.Clause S.voc.toNames) : Prop :=
  ∀ (RI : Draft.Interpretation S.voc) (E : Val V), (∀ x, E x ≠ none ↔ x ∈ xs) → (satFrom (Voc := S.voc) RI E c' ↔ Sat RI E c)

/-- The columns `cols'` have the names `cols`. -/
def ColsAre (S : Sem V) (cols : List U32) (cols' : List (Draft.Col S.voc.toNames)) : Prop :=
  cols'.map Draft.Col.var = cols

/-- `it` is the definition `d` in the semantics, where `win` is the window of its table. -/
def ItemIs (S : Sem V) (win : Option (ℕ × Option ℕ)) : engine.Def V → Draft.Item S.voc.toNames → Prop
  | .Table p cols a r, .table _ false p' cols' w a' r' => p' = p ∧ ColsAre S cols.val cols' ∧
      ClauseIs S a a' ∧ w = win ∧ (match r, r' with
        | none, none => True
        | some c, some c' => ClauseIs S c c'
        | _, _ => False)
  | .Lagged p cols a b c, .table _ true p' cols' w c' _ => p' = p ∧ ColsAre S cols.val cols' ∧
      ClauseIs S c c' ∧ w = some (a.val, b.map fun x : U64 => x.val)
  | .Let p cols c, .let_ _ false p' cols' c' => p' = p ∧ ColsAre S cols.val cols' ∧ ClauseIs S c c'
  | .Agg p f args groups _ c, .agg _ p' cols' f' ss gs ys c' => p' = p ∧ f' = f ∧
      ss = Terms.abs S args ∧ gs = groups.val ∧ ClauseIs S c c' ∧
      -- the groups first, then one column for each result
      ColsAre S (gs ++ ys) cols' ∧ ys.Nodup ∧ (∀ x ∈ ys, x ∉ gs) ∧ ys.length = (S.ι' f).2 ∧
      ∀ M, ∀ w ∈ S.ωhat f (S.ι' f).2 M, w.length = (S.ι' f).2
  | _, _ => False

/-- `it` is the filter let `t` in the semantics. -/
def TestIs (S : Sem V) (t : TestDef V) : Draft.Item S.voc.toNames → Prop
  | .let_ _ true p' cols' c' => p' = t.1 ∧ t.2.1 = cols'.map (fun c => eval.Arg.Var c.var) ∧
      SatIs S (cols'.map Draft.Col.var) t.2.2 c'
  | _ => False

/-- `P` has the definitions of `G`. -/
structure DefsAre (G : Setup R V) (P : Draft.Program G.S.voc.toNames) : Prop where
  sound : ∀ x ∈ (defsOf P), (∃ d ∈ G.prog.defs.val, defName d = x.1 ∧ ItemIs G.S (G.win (defName d)) d x.2) ∨
    ∃ t ∈ G.ts, t.1 = x.1 ∧ TestIs G.S t x.2
  defs : ∀ d ∈ G.prog.defs.val, ∃ it, (defName d, it) ∈ (defsOf P) ∧ ItemIs G.S (G.win (defName d)) d it
  tests : ∀ t ∈ G.ts, ∃ it, (t.1, it) ∈ (defsOf P) ∧ TestIs G.S t it
  /-- Definitions read only earlier ones, apart from lagged tables. -/
  ordered : ∀ T τ, Ordered ((defsOf P).map fun d => itemDefn T τ d.1 d.2)

/-! ### Values -/

theorem rowsC_rows {S : Sem V} {RI : Draft.Interpretation S.voc} {c : eval.Clause V}
    {c' : Draft.Clause S.voc.toNames} (h : ClauseIs S c c') {xs : List U32} {cols : List (Draft.Col S.voc.toNames)}
    (hc : ColsAre S xs cols) : rowsC RI c xs = Draft.rows (V := S.voc) RI c' (cols.map Draft.Col.var) := by
  unfold rowsC Draft.rows
  rw [h RI, hc]

theorem lookup_zip [BEq U32] [LawfulBEq U32] {ys : List U32} (hn : ys.Nodup) : ∀ {w : List V}, w.length = ys.length →
    ys.map (fun x => (ys.zip w).lookup x) = w.map some := by
  induction ys with
  | nil => intro w h; rw [List.length_eq_zero_iff.1 h]; rfl
  | cons y ys ih =>
    intro w h
    cases w with
    | nil => simp at h
    | cons d w =>
      have hy := List.nodup_cons.1 hn
      rw [List.map_cons, List.map_cons, ← ih hy.2 (by simpa using h)]
      congr 1
      · simp [List.lookup]
      · refine List.map_congr_left fun x hx => ?_
        have : (x == y) = false := beq_eq_false_iff_ne.2 fun e => hy.1 (e ▸ hx)
        simp [List.lookup, this]

/-- The rows of OneEF, whose columns are named, are the groups followed by the results. -/
theorem agg_row (bi : BEq U32) [LawfulBEq U32] {gs ys : List U32} (di : ∀ x, Decidable (x ∈ gs)) (hn : ys.Nodup) (hd : ∀ x ∈ ys, x ∉ gs) {u : Val V} {w row : List V}
    (hl : w.length = ys.length) :
    (gs ++ ys).mapM (m := Option) (fun x => if x ∈ gs then u x else (ys.zip w).lookup x) = some row ↔
      ∃ gv, gs.mapM (m := Option) u = some gv ∧ row = gv ++ w := by
  have h₁ : gs.map (fun x => if x ∈ gs then u x else (ys.zip w).lookup x) = gs.map u :=
    List.map_congr_left fun x hx => if_pos hx
  have h₂ : ys.map (fun x => if x ∈ gs then u x else (ys.zip w).lookup x) = w.map some := by
    rw [← lookup_zip hn hl]; exact List.map_congr_left fun x hx => if_neg (hd x hx)
  rw [mapM_some, List.map_append, h₁, h₂]
  constructor
  · intro h
    obtain ⟨gv, w', rfl, h, h'⟩ := List.map_eq_append_iff.1 h.symm
    rw [List.map_injective_iff.2 (Option.some_injective V) h']
    exact ⟨gv, (mapM_some _ _ _).2 h.symm, rfl⟩
  · rintro ⟨gv, h, rfl⟩
    rw [(mapM_some _ _ _).1 h, List.map_append]

theorem eval_letValue {S : Sem V} {RI : Draft.Interpretation S.voc} {win : Option (ℕ × Option ℕ)}
    {d : engine.Def V} {it : Draft.Item S.voc.toNames} (h : ItemIs S win d it)
    (T : Draft.Tables S.voc) (τ : ℕ) (hd : (∃ p xs c, d = .Let p xs c) ∨ ∃ p f a g v c, d = .Agg p f a g v c) :
    letValue RI d = Draft.Eval (V := S.voc) it RI T τ := by
  rcases hd with ⟨p, xs, c, rfl⟩ | ⟨p, f, a, g, v, c, rfl⟩
  · cases it with
    | let_ ℓ fl p' cols' c' =>
      cases fl with
      | true => exact h.elim
      | false =>
        obtain ⟨_, hc, hcl⟩ := h
        exact rowsC_rows hcl hc
    | _ => exact h.elim
  · cases it with
    | agg ℓ p' cols' f' ss gs ys c' =>
      obtain ⟨_, rfl, rfl, rfl, hcl, hco, hn, hdj, hl, hw⟩ := h
      show aggC RI _ _ _ _ = _
      unfold aggC
      simp only [Draft.Eval]
      rw [hcl RI, show cols'.map Draft.Col.var = _ from hco]
      ext row
      constructor
      · rintro ⟨vb, hvb, gv, hg, hfin, M, hM, w, hwm, rfl⟩
        exact ⟨vb, hvb, hfin, M, hM, w, by rw [hl]; exact hwm, (agg_row instBEqOfDecidableEq (fun _ => _) hn hdj ((hw M w hwm).trans hl.symm)).2 ⟨gv, hg, rfl⟩⟩
      · rintro ⟨vb, hvb, hfin, M, hM, w, hwm, hr⟩
        rw [hl] at hwm
        obtain ⟨gv, hg, rfl⟩ := (agg_row instBEqOfDecidableEq (fun _ => _) hn hdj ((hw M w hwm).trans hl.symm)).1 hr
        exact ⟨vb, hvb, gv, hg, hfin, M, hM, w, hwm, rfl⟩
    | _ => exact h.elim

/-- The rows that a table of the engine has are the value of its definition. -/
theorem fresh_rows {S : Sem V} {cells : R → List V} {RI : Draft.Interpretation S.voc} {win : Option (ℕ × Option ℕ)}
    {d : engine.Def V} {it : Draft.Item S.voc.toNames} (h : ItemIs S win d it)
    (T : Draft.Tables S.voc) (τ : ℕ) {b : Bool} {t : Table V R}
    (hH : Held cells win τ (T (defName d)) d t)
    (hF : ¬ isLagged d → Fresh cells win τ (T (defName d)) RI b d t) :
    cells '' ↑t.rows = Draft.Eval (V := S.voc) it RI T τ := by
  cases d with
  | Table p cols a r =>
    cases it with
    | table ℓ lag p' cols' w a' r' =>
      cases lag with
      | true => exact h.elim
      | false =>
        obtain ⟨rfl, hc, ha, hw, hr⟩ := h
        obtain ⟨_, hb, ⟨s₀, s, hT, _, hM⟩, _⟩ := hF id
        obtain ⟨seen, hok⟩ := hT.ok
        rw [hok.rows, means_rows (Voc := S.voc) hok hM, window_updated, hb]
        have had : additions RI (.Table p' cols a r) = Draft.rows (V := S.voc) RI a' (cols'.map Draft.Col.var) :=
          rowsC_rows ha hc
        rw [had, ← hw]
        cases r with
        | none =>
          cases r' with
          | none =>
            have : removals RI (.Table p' cols a none) = {x | ∃ c ∈ (none : Option (Draft.Clause S.voc.toNames)),
                x ∈ Draft.rows (V := S.voc) RI c (cols'.map Draft.Col.var)} := by
              ext x; simp [removals]
            rw [this]; rfl
          | some => exact hr.elim
        | some c =>
          cases r' with
          | none => exact hr.elim
          | some c' =>
            have : removals RI (.Table p' cols a (some c)) = {x | ∃ d ∈ some c',
                x ∈ Draft.rows (V := S.voc) RI d (cols'.map Draft.Col.var)} :=
              (rowsC_rows hr hc).trans (by ext x; simp)
            rw [this]; rfl
    | _ => exact h.elim
  | Lagged p cols a b' c =>
    cases it with
    | table ℓ lag p' cols' w a' r' =>
      cases lag with
      | false => exact h.elim
      | true =>
        obtain ⟨rfl, hc, ha, hw⟩ := h
        rw [← (Plain.rows hH).2]
        show _ = Draft.window (V := S.voc) (T p') τ w
        rw [hw]
        ext l
        constructor
        · rintro ⟨k, hk, h₁, h₂, h₃⟩
          refine ⟨k, h₁, hk, ?_⟩
          rintro nb hnb
          cases hnb
          refine ⟨h₂, fun b hb => ?_⟩
          obtain ⟨b₀, hb₀, rfl⟩ := Option.mem_map.1 hb
          exact h₃ b₀ hb₀
        · rintro ⟨k, h₁, hk, h⟩
          obtain ⟨h₂, h₃⟩ := h _ rfl
          exact ⟨k, hk, h₁, h₂, fun b hb => h₃ _ (Option.mem_map_of_mem _ hb)⟩
    | _ => exact h.elim
  | Let p xs c =>
    rw [← (Plain.rows (hF id)).2]; exact eval_letValue h T τ (Or.inl ⟨_, _, _, rfl⟩)
  | Agg p f a g v c =>
    rw [← (Plain.rows (hF id)).2]; exact eval_letValue h T τ (Or.inr ⟨_, _, _, _, _, _, rfl⟩)

theorem binds_gives {S : Sem V} {xs : List U32} {row : List V} {E : Val V} :
    Binds (fun _ => none) (xs.map eval.Arg.Var) row E ↔ Gives (Voc := S.voc) xs row E := by
  constructor
  · rintro ⟨hv, -, hd⟩
    refine ⟨by simpa [List.map_map, Function.comp_def, argVal] using hv, fun x hx => ?_⟩
    rcases hd x hx with h | h
    · exact absurd rfl h
    · simpa using h
  · rintro ⟨hv, hd⟩
    exact ⟨by simpa [List.map_map, Function.comp_def, argVal] using hv, (fun x v h => by cases h),
      (fun x hx => Or.inr (by simpa using hd x hx))⟩

theorem test_rows {S : Sem V} {RI : Draft.Interpretation S.voc} {t : TestDef V}
    {it : Draft.Item S.voc.toNames} (h : TestIs S t it) (T : Draft.Tables S.voc) (τ : ℕ) :
    testRows RI t.2.1 t.2.2 = Draft.Eval (V := S.voc) it RI T τ := by
  cases it with
  | let_ ℓ fl p' cols' c' =>
    cases fl with
    | false => exact h.elim
    | true =>
      obtain ⟨_, hp, hc⟩ := h
      rw [eval_filter_let (Voc := S.voc)]
      ext row
      unfold testRows
      simp only [Set.mem_setOf_eq]
      rw [hp]
      have e : cols'.map (fun c => eval.Arg.Var (V := V) c.var) =
          (cols'.map Draft.Col.var).map (eval.Arg.Var (V := V)) := by
        simp [List.map_map, Function.comp_def]
      rw [e]
      refine exists_congr fun E => ?_
      rw [binds_gives (S := S)]
      refine and_congr_right fun hg => (hc RI E fun x => ⟨hg.2 x, fun hx => ?_⟩).symm
      have hm : E x ∈ (cols'.map Draft.Col.var).map E := List.mem_map_of_mem hx
      rw [hg.1] at hm
      obtain ⟨d, _, hd⟩ := List.mem_map.1 hm
      rw [← hd]; exact Option.some_ne_none d
  | _ => exact h.elim

/-! ### The interpretation -/

/-- The events `E` of the engine are those of the semantics: `A` are the latter, which
    include the rows that satisfy tests. -/
def EventsAre (G : Setup R V) (E : U32 → Set (List V)) (A : U32 → Set (List V)) : Prop :=
  ∀ p : U32, (∀ d ∈ G.prog.defs.val, defName d ≠ p) → match G.kinds[p.val]? with
    | some (.Rows _) => A p = E p
    | some (.Check f) => A p = G.S.test f
    | some (.Test _ _) => True
    | none => A p = ∅

theorem interp_eq {G : Setup R V} (hG : Good G) {P : Draft.Program G.S.voc.toNames} (hP : DefsAre G P)
    {τ : ℕ} {T : Draft.Tables G.S.voc} {E : U32 → Set (List V)} {rels : List (Relation V R)}
    {live : List (Option (engine.Live R))} {dirty active : List Bool}
    (M : Mid G τ T E live rels dirty active)
    (hclean : ∀ (j : ℕ) d, G.prog.defs.val[j]? = some d → ¬ isLagged d → dirty[j]? ≠ some true) {D C N : Set (Draft.REv G.S.voc)}
    (hE : EventsAre G E fun p => {r | (p, r) ∈ (D \ N) ∪ C}) :
    interp G rels = Draft.Interp (V := G.S.voc) P ⟨T, τ, D, C, N⟩ := by
  rw [interp_evalDefs]
  have htests : ∀ {p : U32} {t}, rels[p.val]? = some (Relation.Rows t) → ∀ x ∈ G.ts, x.1 ≠ p := by
    rintro p t ht ⟨q, a, c⟩ hx rfl
    obtain ⟨a', _, hk⟩ := (hG.tests q a c).1 hx
    exact (M.kinds.2 _ _ _ hk ht).elim
  refine evalDefs_unique _ _ _ (hP.ordered T τ) ?_ ?_
  · intro p hp
    have hd : ∀ d ∈ G.prog.defs.val, defName d ≠ p := by
      rintro d hd rfl
      obtain ⟨it, hit, _⟩ := hP.defs d hd
      exact hp _ (List.mem_map_of_mem hit) rfl
    have ht : ∀ t ∈ G.ts, t.1 ≠ p := by
      rintro t ht rfl
      obtain ⟨it, hit, _⟩ := hP.tests t ht
      exact hp _ (List.mem_map_of_mem hit) rfl
    have hA := hE p hd
    show denote G.S G.ts _ p = _
    rw [denote_other hG.ordered _ ht]
    unfold nowRows
    cases hk : G.kinds[p.val]? with
    | none =>
      rw [hk] at hA
      have : rels[p.val]? = none := by
        rw [List.getElem?_eq_none_iff] at hk ⊢; rw [← M.kinds.1]; exact hk
      rw [this]; exact hA.symm
    | some r =>
      rw [hk] at hA
      have hlt : p.val < rels.length := by
        rw [← M.kinds.1]; exact (List.getElem?_eq_some_iff.1 hk).1
      have hsame := M.kinds.2 _ _ _ hk (List.getElem?_eq_getElem hlt)
      rw [List.getElem?_eq_getElem hlt]
      cases hr : rels[p.val] with
      | Rows t =>
        rw [hr] at hsame
        cases r with
        | Rows t' =>
          have := M.events p t hd (by rw [List.getElem?_eq_getElem hlt, hr])
          exact (Plain.rows this).2.symm.trans hA.symm
        | Test => exact hsame.elim
        | Check => exact hsame.elim
      | Test a c =>
        rw [hr] at hsame
        cases r with
        | Rows t' => exact hsame.elim
        | Test a' c' =>
          exact absurd rfl (ht (p, a'.val, c') ((hG.tests p a'.val c').2 ⟨a', rfl, hk⟩))
        | Check => exact hsame.elim
      | Check f =>
        rw [hr] at hsame
        cases r with
        | Rows t' => exact hsame.elim
        | Test => exact hsame.elim
        | Check f' => have : f' = f := hsame; subst this; exact hA.symm
  · intro x hx
    obtain ⟨⟨q, it⟩, hmem, rfl⟩ := List.mem_map.1 hx
    rcases hP.sound _ hmem with ⟨d, hd, he, hi⟩ | ⟨t, ht, he, hi⟩
    · have he : defName d = q := he
      subst he
      obtain ⟨t, ht⟩ := M.table hG hd
      obtain ⟨i, hi'⟩ := List.getElem?_of_mem hd
      have hlt := (List.getElem?_eq_some_iff.1 hi').1
      have hda : i < dirty.length := by rw [M.dirtyLen]; exact hlt
      have haa : i < active.length := by rw [M.activeLen]; exact hlt
      have hdf : ¬ isLagged d → dirty[i]? = some false := by
        intro hnl
        have := hclean i d hi' hnl
        rw [List.getElem?_eq_getElem hda] at this ⊢
        cases h : dirty[i] with
        | false => rfl
        | true => rw [h] at this; exact absurd rfl this
      have hF := fun hnl => (M.defs i d t hi' ht).2 _ (hdf hnl) (List.getElem?_eq_getElem haa)
      show denote G.S G.ts _ (defName d) = Draft.Eval (V := G.S.voc) it _ T τ
      rw [denote_other hG.ordered _ (htests ht), ← fresh_rows hi T τ (M.defs i d t hi' ht).1.1 hF]
      unfold nowRows; rw [ht]
    · have he : t.1 = q := he
      subst he
      show denote G.S G.ts _ t.1 = Draft.Eval (V := G.S.voc) it _ T τ
      rw [denote_test hG.ordered _ ht]
      exact test_rows hi T τ

end EnfflashCore
