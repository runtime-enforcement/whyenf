/-
  **The interpretation of a time-point by names and by numbers** (`interp_rel`): each definition of the file has the rows
  that its number has in the engine's program, if this holds of the events. By induction on the definitions in the order of
  the file: each reads only what stands before it.
-/
import Proof.Named.EfItems
import Proof.ReadProgram

namespace EnfflashVerified.Gen.Ef.EfProof
open Named Efc.EF.Src Efc.EfLoad EfRead Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore LoadProof
open Efc (Load.St Core.Arg Core.Atom Core.Filter Core.Clause)

variable {V : Type} [Vals V]

variable {M : Meaning V} [NamesOf M] {S : Sem V} {A : EFNames V} {sf : Load.St}
variable {R R' : Rels V}

theorem mem_reads_guard {c : EClause} {κ : List GP} (hκ : κ ∈ c.patterns) {p : String} {zs : List PA} (h : GP.event p zs ∈ κ) :
    p ∈ reads c :=
  List.mem_append_left _ (List.mem_filterMap.2 ⟨_, List.mem_flatten.2 ⟨κ, hκ, h⟩, rfl⟩)

/-! ### The program by names -/

/-- The program by names of the items of a file. -/
abbrev prg (M : Meaning V) [NamesOf M] (items : List SrcItem) : Draft.Program (VE M).toNames := ⟨[], none, [], [], items.map di⟩

variable (M) in
theorem defName_di (d : SrcItem) : Draft.Item.defName? (V := VE M) (di d) = nameOf d := by cases d <;> rfl

variable (M) in
theorem filterReads_df : ∀ φ : FE, ∀ n ∈ filterReads (Voc := VE M) (df φ), n ∈ reads.go φ
  | .bool b, n, h => by cases b <;> exact h.elim
  | .lookup p ts, n, h => by
    have h : n = p := h
    simp [reads.go, h]
  | .cmp .., n, h => h.elim
  | .and a b, n, h | .or a b, n, h => List.mem_append.2 (h.imp (filterReads_df a n) (filterReads_df b n))
  | .not a, n, h => filterReads_df a n h

variable (M) in
theorem clauseReads_dc {c : EClause} (hF : Full c) : ∀ n ∈ clauseReads (Voc := VE M) (dc c), n ∈ reads c := by
  obtain ⟨ks, φ⟩ := c
  intro n h
  cases ks with
  | nil => exact List.mem_append_right _ (filterReads_df M φ n h)
  | cons κ κs =>
    rcases h with ⟨k, hk, g, hg, hn⟩ | ⟨f, hf, hn⟩
    · have hk : k ∈ (κ :: κs).map dk := hk
      obtain ⟨κ', hκ', rfl⟩ := List.mem_map.1 hk
      rw [dk_list (hF κ' hκ')] at hg
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hg
      cases γ with
      | event p zs =>
        have hn : n = p := hn
        rw [hn]; exact mem_reads_guard hκ' hγ
      | eqConst => exact hn.elim
    · have hf : f = df φ := (Option.some.inj hf).symm
      rw [hf] at hn
      exact List.mem_append_right _ (filterReads_df M φ n hn)

variable (M) in
theorem itemReads_di {d : SrcItem} (hF : ∀ c ∈ clausesOf d, Full c) :
    ∀ n ∈ itemReads (Voc := VE M) (di d), n ∈ (clausesOf d).flatMap reads := by
  intro n h
  cases d with
  | table l p cols w a r =>
    cases l with
    | true => exact h.elim
    | false =>
      rcases h with h | ⟨c, hc, h⟩
      · exact List.mem_flatMap.2 ⟨a, .head _, clauseReads_dc M (hF a (.head _)) n h⟩
      · obtain ⟨c0, hc0, rfl⟩ := Option.map_eq_some_iff.1 hc
        have hm : c0 ∈ clausesOf (.table false p cols w a r) := .tail _ (Option.mem_toList.2 hc0)
        exact List.mem_flatMap.2 ⟨c0, hm, clauseReads_dc M (hF c0 hm) n h⟩
  | let_ f p cols c => exact List.mem_flatMap.2 ⟨c, .head _, clauseReads_dc M (hF c (.head _)) n h⟩
  | agg p cols op ts gs rs c => exact List.mem_flatMap.2 ⟨c, .head _, clauseReads_dc M (hF c (.head _)) n h⟩
  | rule => exact h.elim
  | sec => exact h.elim

theorem inOrder_cons {d : SrcItem} {ds : List SrcItem} (h : inOrder ((d :: ds).filterMap nameOf) (d :: ds) = true) :
    (∀ p, nameOf d = some p → ∀ n ∈ (clausesOf d).flatMap reads, n ≠ p ∧ n ∉ ds.filterMap nameOf) ∧
      inOrder (ds.filterMap nameOf) ds = true := by
  cases hd : nameOf d with
  | none =>
    rw [List.filterMap_cons_none hd] at h
    simp only [inOrder, hd] at h
    exact ⟨by simp, h⟩
  | some p =>
    rw [List.filterMap_cons_some hd] at h
    simp only [inOrder, hd, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.erase_cons_head] at h
    refine ⟨fun q hq n hn => ?_, h.2⟩
    cases hq
    have := h.1 n hn
    have : n ∉ p :: ds.filterMap nameOf := by simpa using this
    exact ⟨fun h1 => this (h1 ▸ .head _), fun h1 => this (.tail _ h1)⟩

/-- The program by names defines each name once, before it is read. -/
theorem prg_ordered (Ts : Draft.Tables (VE M)) (τ : ℕ) : ∀ ds : List SrcItem, (∀ d ∈ ds, ∀ c ∈ clausesOf d, Full c) →
    inOrder (ds.filterMap nameOf) ds = true → (ds.filterMap nameOf).Nodup →
    Ordered ((defsOf (prg M ds)).map fun d => itemDefn Ts τ d.1 d.2)
  | [], _, _, _ => trivial
  | d :: ds, hF, ho, hn => by
    obtain ⟨h1, h2⟩ := inOrder_cons ho
    have hn2 : (ds.filterMap nameOf).Nodup := by
      cases hd : nameOf d with
      | none => rwa [List.filterMap_cons_none hd] at hn
      | some q => rw [List.filterMap_cons_some hd] at hn; exact (List.nodup_cons.1 hn).2
    have ih := prg_ordered Ts τ ds (fun e he => hF e (.tail _ he)) h2 hn2
    cases hd : nameOf d with
    | none =>
      have : defsOf (prg M (d :: ds)) = defsOf (prg M ds) := by
        show ((d :: ds).map di).filterMap _ = _
        rw [List.map_cons, List.filterMap_cons_none (by rw [defName_di M, hd]; rfl)]; rfl
      rw [this]; exact ih
    | some p =>
      have : defsOf (prg M (d :: ds)) = (p, di d) :: defsOf (prg M ds) := by
        show ((d :: ds).map di).filterMap _ = _
        rw [List.map_cons, List.filterMap_cons_some (by rw [defName_di M, hd]; rfl)]; rfl
      rw [this]
      refine ⟨fun h => (h1 p hd p (itemReads_di M (hF d (.head _)) p h)).1 rfl, fun e he => ?_, ih⟩
      obtain ⟨⟨q, it⟩, hq, rfl⟩ := List.mem_map.1 he
      obtain ⟨it', hit, h3⟩ := List.mem_filterMap.1 hq
      obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hit
      rw [defName_di M] at h3
      obtain ⟨q', hq', h4⟩ := Option.map_eq_some_iff.1 h3
      cases h4
      have hm : q ∈ ds.filterMap nameOf := List.mem_filterMap.2 ⟨d', hd', hq'⟩
      rw [List.filterMap_cons_some hd] at hn
      refine ⟨fun h => (List.nodup_cons.1 hn).1 ((show q = p from h) ▸ hm), fun h => ?_⟩
      exact (h1 p hd q (itemReads_di M (hF d (.head _)) q h)).2 hm

/-- A definition has its value in the interpretation. -/
theorem interp_def {Voc : Draft.Vocabulary} {P : Draft.Program Voc.toNames}
    (ho : ∀ T τ, Ordered ((defsOf P).map fun d => itemDefn T τ d.1 d.2)) (𝒮 : Draft.WorkingSet Voc) {q : Voc.ℰ}
    {it : Draft.Item Voc.toNames} (hx : (q, it) ∈ defsOf P) :
    Draft.Interp P 𝒮 q = Draft.Eval it (Draft.Interp P 𝒮) 𝒮.T 𝒮.τ := by
  rw [interp_evalDefs]
  exact evalDefs_eq _ _ (ho 𝒮.T 𝒮.τ) (itemDefn 𝒮.T 𝒮.τ q it) (List.mem_map.2 ⟨(q, it), hx, rfl⟩)

/-- What is no definition has the rows of the events. -/
theorem interp_base {Voc : Draft.Vocabulary} {P : Draft.Program Voc.toNames} (𝒮 : Draft.WorkingSet Voc) {q : Voc.ℰ}
    (h : ∀ x ∈ defsOf P, x.1 ≠ q) : Draft.Interp P 𝒮 q = {r | (q, r) ∈ (𝒮.D \ 𝒮.S) ∪ 𝒮.C} := by
  rw [interp_evalDefs]
  refine evalDefs_other _ _ q fun d hd => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
  exact h x hx

theorem defsOf_prg {items : List SrcItem} {q : String} {it : Draft.Item (VE M).toNames} :
    (q, it) ∈ defsOf (prg M items) ↔ ∃ d ∈ items, nameOf d = some q ∧ it = di d := by
  constructor
  · intro h
    obtain ⟨it', hit, h3⟩ := List.mem_filterMap.1 h
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hit
    rw [defName_di M] at h3
    obtain ⟨q', hq', h4⟩ := Option.map_eq_some_iff.1 h3
    cases h4; exact ⟨d', hd', hq', rfl⟩
  · rintro ⟨d, hd, hq, rfl⟩
    exact List.mem_filterMap.2 ⟨di d, List.mem_map.2 ⟨d, hd, rfl⟩, by rw [defName_di M, hq]; rfl⟩

/-! ### Windows -/

/-- A window without its default bounds. -/
def winE : Option (ℕ × Option ℕ) → ℕ × ℕ∞
  | none => (0, ⊤)
  | some (a, b) => (a, match b with | none => ⊤ | some b => (b : ℕ∞))

theorem window_winE {Voc : Draft.Vocabulary} (s : Set (ℕ × List Voc.𝔻)) (τ : ℕ) (w : Option (ℕ × Option ℕ)) :
    Draft.window s τ w = {r | ∃ t ≤ τ, (t, r) ∈ s ∧ (winE w).1 ≤ τ - t ∧ ((τ - t : ℕ) : ℕ∞) ≤ (winE w).2} := by
  ext r
  simp only [Draft.window, Set.mem_setOf_eq]
  refine exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => ?_
  rcases w with _ | ⟨a, _ | b⟩
  · simp [winE]
  · simp [winE]
  · simp only [winE, Nat.cast_le, Option.mem_def, Option.some.injEq, forall_eq']

theorem winE_zero (w : Option (ℕ × Option ℕ)) : (∀ y ∈ w, y.1 = 0) ↔ (winE w).1 = 0 := by
  rcases w with _ | ⟨a, b⟩ <;> simp [winE]

/-! ### The program as it is loaded -/

/-- The filter lets after the item `d`. -/
def nextLets (lets : List (String × FLet)) (d : SrcItem) : List (String × FLet) :=
  match expandItem lets d with
  | .let_ true p cols c => (p, ⟨cols.map (·.1), c.patterns⟩) :: lets
  | _ => lets

/-- Each item with the filter lets that stand before it. -/
def withLets (lets : List (String × FLet)) : List SrcItem → List (List (String × FLet) × SrcItem)
  | [] => []
  | d :: ds => (lets, d) :: withLets (nextLets lets d) ds

theorem expandItems_eq : ∀ (lets : List (String × FLet)) (ds : List SrcItem),
    expandItems lets ds = (withLets lets ds).map fun x => expandItem x.1 x.2
  | _, [] => rfl
  | lets, d :: ds => by
    simp only [expandItems, withLets, List.map_cons, ← expandItems_eq _ ds]
    congr 2

theorem withLets_items : ∀ (lets : List (String × FLet)) (ds : List SrcItem), (withLets lets ds).map (·.2) = ds
  | _, [] => rfl
  | lets, d :: ds => by simp only [withLets, List.map_cons, withLets_items _ ds]

/-- What the loader makes of the items `items` of the file, for the names `Ev` of events and built-in relations. -/
structure Made {T : Type} (M : Meaning V) [NamesOf M] (S : Sem V) (A : EFNames V) (Ev : String → Prop) (items : List SrcItem) (s0 sf : Load.St)
    (l : Efc.Core.Loaded) (table : ℕ → table.Table V T) (prog : engine.Program V) (kinds : List (eval.Relation V T))
    (ws : List (U32 × U64 × Option U64)) : Prop where
  nums : Nums M S A sf
  ok0 : Ok s0
  hok : Efc.Check.ok l = true
  arity : AggArity S l
  prog : liftProgram l.prog = some prog
  kinds : liftRels table l.rels = some kinds
  rels : l.rels = sf.rels.toList
  /-- No conjunction of guards of the file is empty. -/
  full : ∀ d ∈ items, ∀ c ∈ clausesOf d, Full c
  nodup : (items.filterMap nameOf).Nodup
  order : inOrder (items.filterMap nameOf) items = true
  evs : ∀ n, Ev n → n ∉ items.filterMap nameOf
  decl : ∀ d ∈ items, ∀ n ∈ (clausesOf d).flatMap reads, Ev n ∨ n ∈ items.filterMap nameOf
  load : ∀ d ∈ expandItems [] items, ∀ it, defOf d = .ok (some it) → (∃ df ∈ l.prog.defs, DefOf s0 sf it df) ∨ FilterOf s0 sf it
  agg : ∀ d ∈ expandItems [] items, ∀ a, defOf d = .ok (some (.agg a)) → ∃ df ∈ l.prog.defs, AggOf s0 sf l.operators a df
  top : ∀ d ∈ expandItems [] items, ∀ a, defOf d = .ok (some (.top a)) → ∃ df ∈ l.prog.defs, TopOf s0 sf l.operators a df
  defs : ∀ d ∈ expandItems [] items, ∃ x, defOf d = .ok x
  orders : ∀ n o, sf.orders.find n = some o → ∃ cols op ts gs rs c, SrcItem.agg n cols op ts gs rs c ∈ items
  ops : ∀ f g op, l.operators[f]? = some op → u32 f = some g → 
    ∀ X w, w ∈ S.ωhat g (S.ι' g).2 X ↔ w ∈ M.agg op (S.ι' g).1 (S.ι' g).2 X ∧ w.length = (S.ι' g).2
  wins : ∀ p cols w a r, SrcItem.table false p cols w a r ∈ items → winE (winOf ws (A.rel p)) = winE w
  back : ∀ df ∈ l.prog.defs, ∃ n ∈ items.filterMap nameOf, sf.numbers.find n = some (Efc.Check.defName df)
  evRows : ∀ n p, Ev n → sf.numbers.find n = some p → ∃ w b, l.rels[p]? = some (.rows w b)
  cmps : ∀ op p, CmpIs sf op p → ∃ f, l.rels[p]? = some (.check f)
  tests : ∀ op p f g, CmpIs sf op p → l.rels[p]? = some (.check f) → u32 f = some g →
    ∀ a b, [a, b] ∈ S.test g ↔ M.fn (opFn op) [a, b] = Vals.of (.int 1)
  tabs : ∀ p cols a r, Efc.Core.Def.table p cols a r ∈ l.prog.defs → ∃ n cols' w a' r',
    SrcItem.table false n cols' w a' r' ∈ items ∧ sf.numbers.find n = some p

section
variable {T : Type} {Ev : String → Prop} {items : List SrcItem} {s0 : Load.St} {l : Efc.Core.Loaded}
  {table : ℕ → table.Table V T} {prog : engine.Program V} {kinds : List (eval.Relation V T)}
  {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}
variable (H : Made M S A Ev items s0 sf l table prog kinds ws)

/-- The names that clauses may read. -/
def Known (Ev : String → Prop) (items : List SrcItem) (n : String) : Prop := Ev n ∨ n ∈ items.filterMap nameOf

include H

theorem Made.defsAre : DefsAre (setupOf S (fun _ => []) l prog kinds ws) (readback S l prog kinds ws tpv).prog :=
  EnfflashVerified.defsAre S (fun _ => []) table H.hok H.arity H.prog H.kinds

theorem Made.ordered (Te : Draft.Tables S.voc) (τ : ℕ) :
    Ordered ((defsOf (readback S l prog kinds ws tpv).prog).map fun d => itemDefn Te τ d.1 d.2) := H.defsAre.ordered Te τ

theorem Made.orderedN (Ts : Draft.Tables (VE M)) (τ : ℕ) : Ordered ((defsOf (prg M items)).map fun d => itemDefn Ts τ d.1 d.2) :=
  prg_ordered Ts τ items H.full H.order H.nodup

theorem Made.def_mem {df : Efc.Core.Def} (h : df ∈ l.prog.defs) :
    ∃ dd, liftDef df = some dd ∧ (defName dd, defBack S (winOf ws) dd) ∈ defsOf (readback S l prog kinds ws tpv).prog := by
  obtain ⟨dd, h1, -, h3⟩ := def_in_readback S table H.hok H.arity H.prog H.kinds (ws := ws) (tpv := tpv) h
  exact ⟨dd, h1, List.mem_filterMap.2 ⟨_, h3, by rw [defName_back]; rfl⟩⟩

theorem Made.def_eqn (𝒮 : Draft.WorkingSet S.voc) {df : Efc.Core.Def} (h : df ∈ l.prog.defs) :
    ∃ dd, liftDef df = some dd ∧ Draft.Interp (V := S.voc) (readback S l prog kinds ws tpv).prog 𝒮 (defName dd) =
      Draft.Eval (V := S.voc) (defBack S (winOf ws) dd) (Draft.Interp (V := S.voc) (readback S l prog kinds ws tpv).prog 𝒮) 𝒮.T 𝒮.τ := by
  obtain ⟨dd, h1, h2⟩ := H.def_mem (tpv := tpv) h
  exact ⟨dd, h1, interp_def (Voc := S.voc) H.ordered 𝒮 h2⟩

theorem Made.test_eqn (𝒮 : Draft.WorkingSet S.voc) {t : TestDef V} (h : t ∈ testsOf kinds) :
    Draft.Interp (V := S.voc) (readback S l prog kinds ws tpv).prog 𝒮 t.1 =
      Draft.Eval (V := S.voc) (testBack S t) (Draft.Interp (V := S.voc) (readback S l prog kinds ws tpv).prog 𝒮) 𝒮.T 𝒮.τ := by
  obtain ⟨args, c₀, a', h1, -, -, -⟩ := test_core H.kinds h
  have hi : testBack S t ∈ (readback S l prog kinds ws tpv).prog.items := by
    show _ ∈ (Efc.Check.evalOrder l).filterMap (itemOf S prog kinds (winOf ws)) ++ secItems S 0 prog.sections.val
    exact List.mem_append_left _ (List.mem_filterMap.2 ⟨t.1.val, (orderOk_of (passes H.hok).order).all _ (items_test h1),
      itemOf_test S table H.hok H.arity H.prog H.kinds _ h⟩)
  exact interp_def (Voc := S.voc) H.ordered 𝒮 (List.mem_filterMap.2 ⟨_, hi, by rw [testName_back]; rfl⟩)

/-- What `Made.defsAre` says of an aggregation: the columns are the groups and new variables for the results. -/
theorem Made.agg_cols {p f : U32} {ets : eval.Terms V} {us vs : alloc.vec.Vec U32} {cl : eval.Clause V}
    (h : (p, defBack S (winOf ws) (.Agg p f ets us vs cl)) ∈ defsOf (readback S l prog kinds ws tpv).prog) :
    (colsBack S (us.val ++ freshVars us.val (S.ι' f).2)).map Draft.Col.var = us.val ++ freshVars us.val (S.ι' f).2 ∧
      (freshVars us.val (S.ι' f).2).Nodup ∧ (∀ x ∈ freshVars us.val (S.ι' f).2, x ∉ us.val) ∧
      (freshVars us.val (S.ι' f).2).length = (S.ι' f).2 := by
  rcases H.defsAre.sound _ h with ⟨d, -, -, h1⟩ | ⟨t, -, -, h1⟩
  · cases d with
    | Agg p' f' args groups vars c =>
      obtain ⟨-, rfl, -, -, -, h2, h3, h4, h5, -⟩ := h1
      exact ⟨h2, h3, h4, h5⟩
    | _ => exact h1.elim
  · exact h1.elim

/-- A relation that is no definition has the rows of the events. -/
theorem Made.base_eqn (𝒮 : Draft.WorkingSet S.voc) {p : ℕ} {q : U32} (hq : u32 p = some q)
    (h1 : ∀ df ∈ l.prog.defs, Efc.Check.defName df ≠ p) (h2 : ∀ a c, l.rels[p]? ≠ some (.test a c)) :
    Draft.Interp (V := S.voc) (readback S l prog kinds ws tpv).prog 𝒮 q = {r | (q, r) ∈ (𝒮.D \ 𝒮.S) ∪ 𝒮.C} := by
  refine interp_base (Voc := S.voc) 𝒮 ?_
  rintro ⟨q', it⟩ he rfl
  rcases H.defsAre.sound _ he with ⟨d, hd, hn, -⟩ | ⟨t, ht, hn, -⟩
  · obtain ⟨d₀, hd₀, hl⟩ := forall₂_mem_right (liftProgram_some H.prog).1 hd
    have h3 := (defLift hl).name
    have hn : defName d = q' := hn
    rw [hn] at h3
    exact h1 d₀ hd₀ ((u32_some h3).1.symm.trans (u32_some hq).1)
  · obtain ⟨args, c₀, a', h3, -, -, -⟩ := test_core H.kinds ht
    have hn : t.1 = q' := hn
    rw [hn, (u32_some hq).1] at h3
    exact h2 _ _ h3

theorem Made.num_inj {n n' : String} {p : ℕ} (h : sf.numbers.find n = some p) (h' : sf.numbers.find n' = some p) : n = n' := by
  have a := H.nums.ok.numName n p h
  have b := H.nums.ok.numName n' p h'
  rw [a] at b; exact Option.some.inj b

theorem Made.ev_eqn (𝒮 : Draft.WorkingSet S.voc) {n : String} {p : ℕ} (he : Ev n)
    (hn : sf.numbers.find n = some p) :
    Draft.Interp (V := S.voc) (readback S l prog kinds ws tpv).prog 𝒮 (A.rel n) = {r | (A.rel n, r) ∈ (𝒮.D \ 𝒮.S) ∪ 𝒮.C} := by
  refine H.base_eqn 𝒮 (H.nums.agree.rel n p hn) (fun df hdf hp => ?_) (fun a c h => ?_)
  · obtain ⟨n', hn', hf⟩ := H.back df hdf
    rw [hp] at hf
    exact H.evs n he (H.num_inj hn hf ▸ hn')
  · obtain ⟨w, b, h'⟩ := H.evRows n p he hn
    rw [h'] at h; cases h

theorem Made.cmp_eqn (𝒮 : Draft.WorkingSet S.voc) {op : Efc.EF.Cmp} {p : ℕ}
    (h : CmpIs sf op p) : Draft.Interp (V := S.voc) (readback S l prog kinds ws tpv).prog 𝒮 (A.cmp op) =
      {r | (A.cmp op, r) ∈ (𝒮.D \ 𝒮.S) ∪ 𝒮.C} := by
  obtain ⟨f, hf⟩ := H.cmps op p h
  refine H.base_eqn 𝒮 (H.nums.agree.cmp op p h) (fun df hdf hp => ?_) (fun a c h => ?_)
  · have := (passes H.hok).names df hdf
    rw [hp] at this; unfold Efc.Check.width at this; rw [hf] at this; cases this
  · rw [hf] at h; cases h

end

/-! ### What the expanded clauses read -/

/-- The guards of the filter lets read only `Rd`. -/
def LetsRd (Rd : String → Prop) (lets : List (String × FLet)) : Prop :=
  ∀ q d, lets.lookup q = some d → ∀ κ ∈ d.guards, ∀ γ ∈ κ, GpRd Rd γ

theorem steps_reads {Rd : String → Prop} {lets : List (String × FLet)} (hL : LetsRd Rd lets) {given avoid : List String} :
    ∀ (parts : List (FE × Nat)) (ks : List (List GP)), (∀ κ ∈ ks, ∀ γ ∈ κ, GpRd Rd γ) →
    ∀ κ ∈ parts.foldl (expandStep lets given avoid) ks, ∀ γ ∈ κ, GpRd Rd γ
  | [], _, h => h
  | f :: parts, ks, h => by
    rw [List.foldl_cons]
    refine steps_reads hL parts _ ?_
    rcases expandStep_cases lets given avoid ks f with h1 | ⟨bound, pre, new, h1, h2⟩
    · rw [h1]; exact h
    · rw [h2]
      obtain ⟨q, ts, d, zs, -, h3, -, -, -, rfl⟩ := needed_some h1
      intro κ hκ γ hγ
      obtain ⟨κ1, hκ1, hκ⟩ := List.mem_flatMap.1 hκ
      obtain ⟨κ2, hκ2, rfl⟩ := List.mem_map.1 hκ
      rcases List.mem_append.1 hγ with hγ | hγ
      · exact h κ1 hκ1 γ hγ
      · obtain ⟨κ3, hκ3, rfl⟩ := List.mem_map.1 hκ2
        obtain ⟨γ', hγ', hi⟩ := List.mem_filterMap.1 hγ
        have := hL q d h3 κ3 hκ3 γ' hγ'
        cases γ' with
        | event p zs => simp only [instGP, Option.some.injEq] at hi; subst hi; exact this
        | eqConst x v =>
          simp only [instGP] at hi
          split at hi
          · cases hi; trivial
          · cases hi

theorem mem_ite_nil {α : Type} {P : Prop} [Decidable P] {l : List α} {x : α} (h : x ∈ (if P then [] else l)) : x ∈ l := by
  split at h
  · cases h
  · exact h

theorem expand_reads {Rd : String → Prop} {lets : List (String × FLet)} (hL : LetsRd Rd lets) {params others : List String}
    {c : EClause} (h : ∀ n ∈ reads c, Rd n) : (∀ κ ∈ (expand lets params others c).patterns, ∀ γ ∈ κ, GpRd Rd γ) ∧
      ∀ n ∈ reads (expand lets params others c), Rd n := by
  have h1 : ∀ κ ∈ (expand lets params others c).patterns, ∀ γ ∈ κ, GpRd Rd γ := by
    intro κ hκ
    unfold expand at hκ
    dsimp only at hκ
    refine steps_reads hL _ _ ?_ κ (mem_ite_nil hκ)
    intro κ hκ γ hγ
    split at hκ
    · rw [List.mem_singleton.1 hκ] at hγ; cases hγ
    · cases γ with
      | eqConst => trivial
      | event p zs => exact h p (mem_reads_guard hκ hγ)
  refine ⟨h1, fun n hn => ?_⟩
  rcases List.mem_append.1 hn with hn | hn
  · obtain ⟨γ, hγ, hn⟩ := List.mem_filterMap.1 hn
    obtain ⟨κ, hκ, hγ⟩ := List.mem_flatten.1 hγ
    have := h1 κ hκ γ hγ
    cases γ with
    | event p zs => simp only [Option.some.injEq] at hn; subst hn; exact this
    | eqConst => cases hn
  · exact h n (List.mem_append_right _ hn)

theorem LetsRd.mono {Rd Rd' : String → Prop} {lets : List (String × FLet)} (h : LetsRd Rd lets) (h' : ∀ n, Rd n → Rd' n) :
    LetsRd Rd' lets := fun q d hq κ hκ γ hγ => by
  have := h q d hq κ hκ γ hγ
  cases γ with
  | event p => exact h' p this
  | eqConst => trivial

end EnfflashVerified.Gen.Ef.EfProof
