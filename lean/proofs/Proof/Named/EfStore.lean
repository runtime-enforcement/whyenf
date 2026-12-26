/-
  **The tables after a time-point, by names and by numbers** (`Made.store_rel`). The enforcer updates the tables one after the
  other; the interpretation does not change meanwhile (`interp_good`), so the order does not matter.
-/
import Proof.Named.EfRules
import Proof.Order

namespace EnfflashVerified.Named.EfProof
open Paper Efc.EF.Src Efc.EfLoad Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore LoadProof
open Efc (Load.St Core.Arg Core.Atom Core.Filter Core.Clause)

variable {M : Meaning} {S : Sem V} {A : EFNames V} {sf : Load.St}
variable {T : Type} {Ev : String → Prop} {items : List SrcItem} {s0 : Load.St} {l : Efc.Core.Loaded}
  {table : ℕ → table.Table V T} {prog : engine.Program V} {kinds : List (eval.Relation V T)}
  {ws : List (U32 × U64 × Option U64)} {tpv : Ext.Place → V}

/-! ### The interpretation is the only solution of its equations -/

theorem foldS_unique (Ts : Named.Tables) (τ : ℕ) : ∀ (ds : List SrcItem) (R0 R : Rels),
    inOrder (ds.filterMap nameOf) ds = true →
    (∀ n, n ∉ ds.filterMap nameOf → R n = R0 n) → (∀ d ∈ ds, ∀ p X, eval M R Ts τ d = some (p, X) → R p = X) →
    R = ds.foldl (stepS M Ts τ) R0
  | [], R0, R, _, h0, _ => funext fun n => h0 n (by simp)
  | d :: ds, R0, R, ho, h0, he => by
    obtain ⟨h1, h2⟩ := inOrder_cons ho
    rw [List.foldl_cons]
    refine foldS_unique Ts τ ds _ R h2 (fun n hn => ?_) fun e h => he e (.tail _ h)
    cases hq : nameOf d with
    | none =>
      have : stepS M Ts τ R0 d = R0 := by
        unfold stepS
        cases hev : eval M R0 Ts τ d with
        | none => rfl
        | some x => have := eval_name (p := x.1) (X := x.2) hev; rw [hq] at this; cases this
      rw [this]
      exact h0 n (by rwa [List.filterMap_cons_none hq])
    | some p =>
      obtain ⟨X, hX⟩ := name_eval (M := M) R0 Ts τ hq
      have hs : stepS M Ts τ R0 d = Function.update R0 p X := by unfold stepS; rw [hX]
      rw [hs]
      by_cases hnp : n = p
      · subst hnp
        rw [Function.update_self]
        refine he d (.head _) n X ?_
        rw [← hX]
        refine eval_local Ts τ d fun m hm => h0 m ?_
        obtain ⟨a, b⟩ := h1 n hq m hm
        rw [List.filterMap_cons_some hq]
        exact fun h => (List.mem_cons.1 h).elim a b
      · rw [Function.update_of_ne hnp]
        refine h0 n ?_
        rw [List.filterMap_cons_some hq]
        exact fun h => (List.mem_cons.1 h).elim hnp hn

/-! ### The tables of the file -/

/-- The table `p` after the update, with the interpretation `R`. -/
def bodyS (M : Meaning) (R : Rels) (Ts : Named.Tables) (τ : ℕ) (p : String) (cols : List (String × Efc.Ty)) (a : EClause)
    (r : Option EClause) : Set (ℕ × List V) :=
  {e ∈ Ts p | ¬ ∃ c ∈ r, e.2 ∈ Named.rows M R cols c} ∪ {e | e.1 = τ ∧ e.2 ∈ Named.rows M R cols a}

theorem active_upd (s : Set (ℕ × List V)) (τ : ℕ) (w : Option (ℕ × Option ℕ)) (Rm X : Set (List V)) :
    (active ({e ∈ s | ¬ e.2 ∈ Rm} ∪ {e | e.1 = τ ∧ e.2 ∈ X}) τ w \ Rm) ∪ {x | (∀ y ∈ w, y.1 = 0) ∧ x ∈ X} =
      (active s τ w \ Rm) ∪ {x | (∀ y ∈ w, y.1 = 0) ∧ x ∈ X} := by
  ext x
  constructor
  · rintro (⟨⟨t, ht, (⟨hs, -⟩ | ⟨h1, hx⟩), hw⟩, hr⟩ | h)
    · exact .inl ⟨⟨t, ht, hs, hw⟩, hr⟩
    · simp only at h1; subst h1
      exact .inr ⟨fun y hy => by have := (hw y hy).1; omega, hx⟩
    · exact .inr h
  · rintro (⟨⟨t, ht, hs, hw⟩, hr⟩ | h)
    · exact .inl ⟨⟨t, ht, .inl ⟨hs, hr⟩, hw⟩, hr⟩
    · exact .inr h

/-- `T'` is `Ts`, with some tables updated. -/
def GoodS (M : Meaning) (items : List SrcItem) (R : Rels) (Ts : Named.Tables) (τ : ℕ) (T' : Named.Tables) : Prop :=
  ∀ lag p cols w a r, SrcItem.table lag p cols w a r ∈ items → T' p = Ts p ∨ (lag = false ∧ T' p = bodyS M R Ts τ p cols a r)

theorem interp_good (ho : inOrder (items.filterMap nameOf) items = true) (hn : (items.filterMap nameOf).Nodup)
    {Ts T' : Named.Tables} {τ : ℕ} {D : Set Fact} {x : Named.Acts M} (h : GoodS M items (Named.interp M items Ts τ D x) Ts τ T') :
    Named.interp M items T' τ D x = Named.interp M items Ts τ D x := by
  symm
  refine foldS_unique T' τ items _ _ ho (fun n hn => foldS_outside Ts τ items _ n hn) fun d hd p X hX => ?_
  refine foldS_eqns Ts τ items _ ho hn d hd p X ?_
  change eval M (Named.interp M items Ts τ D x) T' τ d = _ at hX
  show eval M (Named.interp M items Ts τ D x) Ts τ d = _
  rw [← hX]
  cases d with
  | table lag q cols w a r =>
    rcases h _ _ _ _ _ _ hd with h1 | ⟨rfl, h1⟩
    · cases lag <;> simp only [eval, h1]
    · simp only [eval, h1, bodyS]
      congr 2
      exact (active_upd (Ts q) τ w {x' | ∃ c ∈ r, x' ∈ Named.rows M (Named.interp M items Ts τ D x) cols c} _).symm
  | _ => rfl

def upS (M : Meaning) (items : List SrcItem) (τ : ℕ) (D : Set Fact) (x : Named.Acts M) (T' : Named.Tables) (d : SrcItem) : Named.Tables :=
  match d with
  | .table false p cols _ a r =>
    let R := Named.interp M items T' τ D x
    Function.update T' p ({e ∈ T' p | ¬ ∃ c ∈ r, e.2 ∈ Named.rows M R cols c} ∪ {e | e.1 = τ ∧ e.2 ∈ Named.rows M R cols a})
  | _ => T'

def lagS (M : Meaning) (items : List SrcItem) (τ : ℕ) (D : Set Fact) (x : Named.Acts M) (T1 : Named.Tables) (T' : Named.Tables)
    (d : SrcItem) : Named.Tables :=
  match d with
  | .table true p cols _ c _ => Function.update T' p {e | e.1 = τ ∧ e.2 ∈ Named.rows M (Named.interp M items T1 τ D x) cols c}
  | _ => T'

theorem foldl_two {α β : Type} {F F' : α → β → α} {G G' : α → α → β → α} {ds : List β} {a : α} (h : ∀ T d, F T d = F' T d)
    (h' : ∀ T1 T d, G T1 T d = G' T1 T d) :
    (let T' := ds.foldl F a; ds.foldl (G T') T') = ds.foldl (G' (ds.foldl F' a)) (ds.foldl F' a) := by
  obtain rfl : F = F' := funext fun T => funext fun d => h T d
  obtain rfl : G = G' := funext fun T1 => funext fun T => funext fun d => h' T1 T d
  rfl

theorem store_fold (Ts : Named.Tables) (τ : ℕ) (D : Set Fact) (x : Named.Acts M) :
    Named.store M items Ts τ D x = items.foldl (lagS M items τ D x (items.foldl (upS M items τ D x) Ts)) (items.foldl (upS M items τ D x) Ts) := by
  unfold Named.store
  have key : ∀ {F F' : Named.Tables → SrcItem → Named.Tables} {G G' : Named.Tables → Named.Tables → SrcItem → Named.Tables} (b : Named.Tables),
      F = F' → (∀ T1, G T1 = G' T1) → items.foldl (G (items.foldl F b)) (items.foldl F b) =
        items.foldl (G' (items.foldl F' b)) (items.foldl F' b) := fun b h h' => by subst h; rw [h']
  refine Eq.trans ?_ (key (F := fun T d => upS M items τ D x T d) Ts rfl fun _ => rfl)
  dsimp only
  have hu : ∀ T d, upS M items τ D x T d = _ := fun T d => by unfold upS; rfl
  have hl : ∀ T1 T d, lagS M items τ D x T1 T d = _ := fun T1 T d => by unfold lagS; rfl
  simp only [hu]
  congr 1

theorem nodup_tail {d : SrcItem} {ds : List SrcItem} (hn : ((d :: ds).filterMap nameOf).Nodup) : (ds.filterMap nameOf).Nodup ∧
    ∀ p, nameOf d = some p → p ∉ ds.filterMap nameOf := by
  cases hd : nameOf d with
  | none => rw [List.filterMap_cons_none hd] at hn; exact ⟨hn, fun p h => by cases h⟩
  | some q =>
    rw [List.filterMap_cons_some hd] at hn
    exact ⟨(List.nodup_cons.1 hn).2, fun p h => by cases h; exact (List.nodup_cons.1 hn).1⟩

theorem mem_name {d : SrcItem} {ds : List SrcItem} (h : d ∈ ds) {p : String} (hp : nameOf d = some p) : p ∈ ds.filterMap nameOf :=
  List.mem_filterMap.2 ⟨_, h, hp⟩

theorem upS_fold (ho : inOrder (items.filterMap nameOf) items = true) (hn : (items.filterMap nameOf).Nodup)
    (Ts : Named.Tables) (τ : ℕ) (D : Set Fact) (x : Named.Acts M) : ∀ (ds : List SrcItem) (T' : Named.Tables),
    (∀ d ∈ ds, d ∈ items) → (ds.filterMap nameOf).Nodup → GoodS M items (Named.interp M items Ts τ D x) Ts τ T' →
    (∀ p ∈ ds.filterMap nameOf, T' p = Ts p) →
    let T'' := ds.foldl (upS M items τ D x) T'
    GoodS M items (Named.interp M items Ts τ D x) Ts τ T'' ∧
      (∀ p cols w a r, SrcItem.table false p cols w a r ∈ ds → T'' p = bodyS M (Named.interp M items Ts τ D x) Ts τ p cols a r) ∧
      ∀ q, (∀ cols w a r, SrcItem.table false q cols w a r ∉ ds) → T'' q = T' q
  | [], T', _, _, hG, _ => ⟨hG, by simp, fun _ _ => rfl⟩
  | d :: ds, T', hds, hnd, hG, hT => by
    obtain ⟨hn1, hn2⟩ := nodup_tail hnd
    have hsub : ∀ p ∈ ds.filterMap nameOf, p ∈ (d :: ds).filterMap nameOf := fun p hp => by
      obtain ⟨e, he, hp⟩ := List.mem_filterMap.1 hp; exact mem_name (.tail _ he) hp
    by_cases hd : ∃ p cols w a r, d = .table false p cols w a r
    · obtain ⟨p, cols, w, a, r, rfl⟩ := hd
      have hTp : T' p = Ts p := hT p (mem_name (.head _) rfl)
      have hs : upS M items τ D x T' (.table false p cols w a r) =
          Function.update T' p (bodyS M (Named.interp M items Ts τ D x) Ts τ p cols a r) := by
        simp only [upS, interp_good ho hn hG, hTp]; rfl
      have hG1 : GoodS M items (Named.interp M items Ts τ D x) Ts τ (upS M items τ D x T' (.table false p cols w a r)) := by
        intro lag q cols' w' a' r' hq
        rw [hs]
        by_cases hqp : q = p
        · subst hqp
          have := names_inj hn hq (hds _ (.head _)) (p := q) rfl rfl
          cases this
          exact .inr ⟨rfl, by rw [Function.update_self]⟩
        · rw [Function.update_of_ne hqp]; exact hG _ _ _ _ _ _ hq
      obtain ⟨i1, i2, i3⟩ := upS_fold ho hn Ts τ D x ds _ (fun e he => hds e (.tail _ he)) hn1 hG1 fun q hq => by
        rw [hs, Function.update_of_ne fun h => by subst h; exact hn2 _ rfl hq]; exact hT q (hsub q hq)
      refine ⟨i1, fun q cols' w' a' r' hq => ?_, fun q hq => ?_⟩
      · rcases List.mem_cons.1 hq with h | h
        · cases h
          rw [List.foldl_cons, i3 p fun _ _ _ _ h => hn2 p rfl (mem_name h rfl), hs, Function.update_self]
        · exact i2 _ _ _ _ _ h
      · rw [List.foldl_cons, i3 q fun _ _ _ _ h => hq _ _ _ _ (.tail _ h), hs, Function.update_of_ne]
        rintro rfl; exact hq _ _ _ _ (.head _)
    · have hs : upS M items τ D x T' d = T' := by
        unfold upS
        split
        · exact absurd ⟨_, _, _, _, _, rfl⟩ hd
        · rfl
      obtain ⟨i1, i2, i3⟩ := upS_fold ho hn Ts τ D x ds T' (fun e he => hds e (.tail _ he)) hn1 hG fun q hq => hT q (hsub q hq)
      rw [List.foldl_cons, hs]
      refine ⟨i1, fun q cols' w' a' r' hq => ?_, fun q hq => i3 q fun _ _ _ _ h => hq _ _ _ _ (.tail _ h)⟩
      rcases List.mem_cons.1 hq with h | h
      · exact absurd ⟨_, _, _, _, _, h.symm⟩ hd
      · exact i2 _ _ _ _ _ h

theorem lagS_fold (τ : ℕ) (D : Set Fact) (x : Named.Acts M) (T1 : Named.Tables) : ∀ (ds : List SrcItem) (T' : Named.Tables),
    (ds.filterMap nameOf).Nodup →
    let T'' := ds.foldl (lagS M items τ D x T1) T'
    (∀ p cols w c r, SrcItem.table true p cols w c r ∈ ds → T'' p =
        {e | e.1 = τ ∧ e.2 ∈ Named.rows M (Named.interp M items T1 τ D x) cols c}) ∧
      ∀ q, (∀ cols w a r, SrcItem.table true q cols w a r ∉ ds) → T'' q = T' q
  | [], T', _ => ⟨by simp, fun _ _ => rfl⟩
  | d :: ds, T', hnd => by
    obtain ⟨hn1, hn2⟩ := nodup_tail hnd
    obtain ⟨i2, i3⟩ := lagS_fold τ D x T1 ds (lagS M items τ D x T1 T' d) hn1
    rw [List.foldl_cons]
    refine ⟨fun q cols' w' a' r' hq => ?_, fun q hq => ?_⟩
    · rcases List.mem_cons.1 hq with h | h
      · subst h
        rw [i3 q fun _ _ _ _ h => hn2 q rfl (mem_name h rfl)]
        simp only [lagS, Function.update_self]
      · exact i2 _ _ _ _ _ h
    · rw [i3 q fun _ _ _ _ h => hq _ _ _ _ (.tail _ h)]
      unfold lagS
      split
      · rw [Function.update_of_ne]
        rintro rfl; exact hq _ _ _ _ (.head _)
      · rfl

/-- **The tables after the rules**: each is updated with the interpretation of the time-point. -/
theorem store_eq (ho : inOrder (items.filterMap nameOf) items = true) (hn : (items.filterMap nameOf).Nodup)
    (Ts : Named.Tables) (τ : ℕ) (D : Set Fact) (x : Named.Acts M) :
    (∀ p cols w a r, SrcItem.table false p cols w a r ∈ items → Named.store M items Ts τ D x p =
        bodyS M (Named.interp M items Ts τ D x) Ts τ p cols a r) ∧
      ∀ p cols w c r, SrcItem.table true p cols w c r ∈ items → Named.store M items Ts τ D x p =
        {e | e.1 = τ ∧ e.2 ∈ Named.rows M (Named.interp M items Ts τ D x) cols c} := by
  obtain ⟨g, u1, -⟩ := upS_fold ho hn Ts τ D x items Ts (fun _ h => h) hn (fun _ _ _ _ _ _ _ => .inl rfl) fun _ _ => rfl
  obtain ⟨l1, l2⟩ := lagS_fold (items := items) τ D x (items.foldl (upS M items τ D x) Ts) items (items.foldl (upS M items τ D x) Ts) hn
  rw [store_fold]
  refine ⟨fun p cols w a r h => ?_, fun p cols w c r h => ?_⟩
  · rw [l2 p fun cols' w' a' r' h' => by have := names_inj hn h h' (p := p) rfl rfl; cases this]
    exact u1 _ _ _ _ _ h
  · rw [l1 _ _ _ _ _ h, interp_good ho hn g]

/-! ### Those of the engine -/

/-- The tables by names and by numbers. -/
def TablesIs (S : Sem V) (A : EFNames V) (items : List SrcItem) (Ts : Named.Tables) (Te : Paper.Tables S.voc) : Prop :=
  ∀ lag p cols w a r, SrcItem.table lag p cols w a r ∈ items → Te (A.rel p) = Ts p

section
variable (H : Made M S A Ev items s0 sf l table prog kinds ws)
include H

omit H in
theorem in_withLets {d : SrcItem} (hd : d ∈ items) : ∃ lets, (lets, d) ∈ withLets [] items := by
  rw [← withLets_items [] items] at hd
  obtain ⟨⟨lets, d'⟩, h, rfl⟩ := List.mem_map.1 hd
  exact ⟨lets, h⟩

omit H in
theorem in_expandItems {d : SrcItem} {lets : List (String × FLet)} (h : (lets, d) ∈ withLets [] items) :
    expandItem lets d ∈ expandItems [] items := by
  rw [expandItems_eq]; exact List.mem_map.2 ⟨_, h, rfl⟩

/-- The table of the engine for a table of the file. -/
theorem Made.table_in {X : Ext.XProgram S.voc} (hX : X = readback S l prog kinds ws tpv) {lag : Bool} {p : String}
    {cols : List (String × Efc.Ty)} {w : Option (ℕ × Option ℕ)} {a : EClause} {r : Option EClause}
    (hd : SrcItem.table lag p cols w a r ∈ items) :
    ∃ cols' w' cl rm, Item.table none lag (A.rel p) cols' w' cl rm ∈ X.prog.items ∧ (lag = false → w' = some (winE w)) ∧
      ∀ {R : Rels} {Re : Interpretation S.voc}, RelsN M S A sf sf.orders (Known Ev items) R Re →
        (∀ y ∈ withLets [] items, LetsOk M R y.1 ∧ LetsRd (Known Ev items) y.1) →
        Paper.rows Re cl (cols'.map Paper.Col.name) = Named.rows M R cols a ∧
        (lag = false → {x | ∃ c ∈ rm, x ∈ Paper.rows Re c (cols'.map Paper.Col.name)} = {x | ∃ c ∈ r, x ∈ Named.rows M R cols c}) := by
  subst hX
  obtain ⟨lets, hl⟩ := in_withLets hd
  have he := in_expandItems hl
  have hrc : ∀ c ∈ clausesOf (.table lag p cols w a r), ∀ n ∈ reads c, Known Ev items n := fun c hc n hn =>
    H.decl _ hd n (List.mem_flatMap.2 ⟨c, hc, hn⟩)
  rcases H.load _ he _ rfl with ⟨df, hdf, hof⟩ | h
  swap; · exact h.elim
  obtain ⟨dd, hld, -, hin⟩ := def_in_readback S table H.hok H.arity H.prog H.kinds (ws := ws) (tpv := tpv) hdf
  cases df with
  | let_ => exact hof.elim
  | agg => exact hof.elim
  | lagged q' ks x y cc =>
    obtain ⟨rfl, hn, hcs, hcc, -, -, -⟩ := hof
    cases defLift hld with
    | lagged h1 h2 h3 h4 h5 =>
      rename_i q1 us x1 y1 cl
      rw [H.nums.agree.rel _ _ hn] at h1; cases h1
      rw [lagged_back] at hin
      exact ⟨_, _, _, _, hin, by simp, fun hR hLs => ⟨H.rows_eq (hLs _ hl).1 (hLs _ hl).2 hR (hrc a (.head _)) hcc h5 hcs h2, by simp⟩⟩
  | table q' ks cc rr =>
    obtain ⟨rfl, hn, hcs, hcc, -, hrm⟩ := hof
    cases defLift hld with
    | table h1 h2 h3 h4 =>
      rename_i q1 us cl r2
      rw [H.nums.agree.rel _ _ hn] at h1; cases h1
      simp only [defBack] at hin
      refine ⟨_, _, _, _, hin, fun _ => by rw [H.wins _ _ _ _ _ hd], fun hR hLs => ?_⟩
      obtain ⟨hL, hLr⟩ := hLs _ hl
      refine ⟨H.rows_eq hL hLr hR (hrc a (.head _)) hcc h3 hcs h2, fun _ => ?_⟩
      cases r with
      | none =>
        cases rr with
        | some _ => exact hrm.elim
        | none =>
          simp only [liftOpt, Option.some.injEq] at h4; subst h4
          simp
      | some rc =>
        cases rr with
        | none => exact hrm.elim
        | some rr =>
          simp only [liftOpt, Option.map_eq_map, Option.map_eq_some_iff] at h4
          obtain ⟨rl, h5, rfl⟩ := h4
          have := H.rows_eq hL hLr hR (hrc rc (.tail _ (Option.mem_toList.2 rfl))) hrm h5 hcs h2
          simp only [Option.map_some, this, Option.mem_def, Option.some.injEq, exists_eq_left']

/-- **The tables after a time-point are the same.** -/
theorem Made.store_rel {Ts : Named.Tables} {Te : Paper.Tables S.voc} {τ : ℕ} {D : Set Fact} {De : Set (REv S.voc)}
    {X : Ext.XProgram S.voc} (hX : X = readback S l prog kinds ws tpv) {x : Named.Acts M} {y : Ext.Acts S.voc}
    (hT : TablesIs S A items Ts Te) (hD : EventsIs M S A Ev sf D De)
    (h1 : FactsIs S A Ev sf x.2.1 y.2.1) (h2 : FactsIs S A Ev sf x.2.2 y.2.2) :
    TablesIs S A items (Named.store M items Ts τ D x) (Ext.commit X Te τ De y.2.1 y.2.2) := by
  obtain ⟨hR, hLs⟩ := H.interp_same (τ := τ) hX hT hD h1 h2
  have hO : Ord.Ordered X.prog.defs := by subst hX; exact H.ordered
  obtain ⟨c1, c2, -⟩ := Ord.commit_eq X hO Te τ De y.2.1 y.2.2
  obtain ⟨s1, s2⟩ := store_eq (M := M) H.order H.nodup Ts τ D x
  intro lag p cols w a r hd
  obtain ⟨cols', w', cl, rm, hin, -, hrows⟩ := H.table_in hX hd
  obtain ⟨r1, r2⟩ := hrows hR hLs
  cases lag with
  | true =>
    rw [c2 _ hin _ rfl, s2 _ _ _ _ _ hd]
    simp only [Ord.lagOf, r1]
  | false =>
    rw [c1 _ hin _ rfl, s1 _ _ _ _ _ hd]
    simp only [Ord.bodyOf, r1, hT _ _ _ _ _ _ hd, bodyS]
    have r2 := r2 rfl
    congr 1
    ext e
    have := Set.ext_iff.1 r2 e.2
    simp only [Set.mem_setOf_eq] at this
    simp only [Set.mem_diff, Set.mem_setOf_eq, ← this]
    refine and_congr_right fun _ => not_congr ?_
    cases rm with
    | none => simp
    | some c => simp

end

end EnfflashVerified.Named.EfProof
