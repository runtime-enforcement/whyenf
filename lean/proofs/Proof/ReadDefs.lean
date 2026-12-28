/-
  The definitions and filter lets of the EF program that the engine runs (`readback`) are
  those of the engine, in an order in which each reads only earlier ones (`DefsAre`).
-/
import Proof.Clauses

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open Efc.Core (Loaded)

variable {V : Type} [Vals V]

/-! ### Lists -/

theorem filterMap_getElem? {α β : Type} (f : α → Option β) : ∀ (l : List α), (∀ x ∈ l, (f x).isSome) →
    ∀ i : ℕ, (l.filterMap f)[i]? = (l[i]?).bind f
  | [], _, i => by simp
  | x :: l, h, i => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h x (List.mem_cons_self ..))
    rw [List.filterMap_cons, hy]
    cases i with
    | zero => simp [hy]
    | succ i => simpa using filterMap_getElem? f l (fun x hx => h x (List.mem_cons_of_mem _ hx)) i

/-- Definitions with distinct names, each reading no name at its place or later. -/
theorem ordered_getElem {Voc : Draft.Vocabulary} : ∀ (ds : List (Defn Voc)),
    (∀ (i j : ℕ) (d d' : Defn Voc), i < j → ds[i]? = some d → ds[j]? = some d' → d.name ≠ d'.name) →
    (∀ (i j : ℕ) (d d' : Defn Voc), i ≤ j → ds[i]? = some d → ds[j]? = some d' → d'.name ∉ d.reads) →
    Ordered ds
  | [], _, _ => trivial
  | d :: ds, hn, hr => by
    refine ⟨hr 0 0 d d le_rfl rfl rfl, fun d' hd' => ?_, ordered_getElem ds
      (fun i j a b hij ha hb => hn (i + 1) (j + 1) a b (by omega) ha hb)
      (fun i j a b hij ha hb => hr (i + 1) (j + 1) a b (by omega) ha hb)⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hd'
    exact ⟨fun he => hn 0 (j + 1) d d' (by omega) rfl hj he.symm,
      hr 0 (j + 1) d d' (by omega) rfl hj⟩

/-! ### The order of evaluation -/

variable {l : Loaded}

structure OrderOk (l : Loaded) (o : List ℕ) : Prop where
  nodup : o.Nodup
  all : ∀ it ∈ Efc.Check.items l, it.1 ∈ o
  items : ∀ p ∈ o, ∃ it ∈ Efc.Check.items l, it.1 = p
  before : ∀ (i : ℕ) p, o[i]? = some p → ∀ it ∈ Efc.Check.items l, it.1 = p → ∀ r ∈ it.2,
    ∀ j, i ≤ j → o[j]? ≠ some r

theorem orderOk_of {o : List ℕ} (h : Efc.Check.orderOk l o = true) : OrderOk l o := by
  simp only [Efc.Check.orderOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem, List.any_eq_true, beq_iff_eq, List.mem_range] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, fun i p hp it hit hn r hr j hij hj => ?_⟩
  have hi := (List.getElem?_eq_some_iff.1 hp).1
  have := h4 i hi
  rw [hp] at this
  simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at this
  rcases this it hit with h | h
  · exact h hn
  · have := h r hr
    rw [List.contains_eq_any_beq] at this
    simp only [List.any_eq_false, beq_iff_eq] at this
    refine this r ?_ rfl
    rw [List.mem_iff_getElem?]
    exact ⟨j - i, by rw [List.getElem?_drop]; rw [show i + (j - i) = j by omega]; exact hj⟩

theorem items_def {d : Efc.Core.Def} (hd : d ∈ l.prog.defs) :
    (Efc.Check.defName d, if Efc.Check.isLagged d then [] else Efc.Check.defReads d) ∈ Efc.Check.items l := by
  unfold Efc.Check.items
  exact List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)

theorem items_test {q : ℕ} {a : List Efc.Core.Arg} {c : Efc.Core.Clause}
    (h : l.rels[q]? = some (.test a c)) : (q, Efc.Check.clauseReads c) ∈ Efc.Check.items l := by
  unfold Efc.Check.items
  refine List.mem_append_right _ (List.mem_filterMap.2 ⟨q, List.mem_range.2 (List.getElem?_eq_some_iff.1 h).1, ?_⟩)
  rw [h]

theorem items_cases {it : ℕ × List ℕ} (h : it ∈ Efc.Check.items l) :
    (∃ d ∈ l.prog.defs, it = (Efc.Check.defName d, if Efc.Check.isLagged d then [] else Efc.Check.defReads d)) ∨
    ∃ q a c, l.rels[q]? = some (.test a c) ∧ it = (q, Efc.Check.clauseReads c) := by
  unfold Efc.Check.items at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h; exact .inl ⟨d, hd, rfl⟩
  · obtain ⟨q, _, hq⟩ := List.mem_filterMap.1 h
    split at hq
    · rename_i a c hr; cases hq; exact .inr ⟨q, a, c, hr, rfl⟩
    · cases hq

/-! ### Items -/

/-- There are enough variables: `k` new ones, if there are at most `2 ^ 32` together with `gs`. -/
theorem freshVars_ok (gs : List U32) (k : ℕ) (h : gs.length + k ≤ 2 ^ 32) :
    (freshVars gs k).Nodup ∧ (∀ x ∈ freshVars gs k, x ∉ gs) ∧ (freshVars gs k).length = k := by
  unfold freshVars
  generalize hL : ((List.finRange (2 ^ 32)).map fun i => (UScalar.ofNatCore i.val i.isLt : U32)) = L
  have hn : L.Nodup := by
    rw [← hL]
    refine (List.nodup_finRange _).map fun i j hij => Fin.ext ?_
    have := congrArg UScalar.val hij
    simpa using this
  have hl : L.length = 2 ^ 32 := by rw [← hL, List.length_map, List.length_finRange]
  clear hL
  obtain ⟨p, hpe⟩ : ∃ p : U32 → Bool, p = fun x => decide (x ∉ gs) := ⟨_, rfl⟩
  have hp : ∀ x, p x = true ↔ x ∉ gs := fun x => by rw [hpe]; exact decide_eq_true_iff
  rw [← hpe]
  have hd := hn.filter p
  refine ⟨hd.sublist (List.take_sublist _ _), fun x hx => ?_, ?_⟩
  · exact (hp x).1 (List.mem_filter.1 (List.mem_of_mem_take hx)).2
  · rw [List.length_take, min_eq_left]
    have h1 : L.length = (L.filter p).length + (L.filter fun x => !p x).length :=
      List.length_eq_length_filter_add (l := L) p
    have h2 : (L.filter fun x => !p x).length ≤ gs.length := by
      refine (List.subperm_of_subset (hn.filter _) fun x hx => ?_).length_le
      by_contra hg
      have := (List.mem_filter.1 hx).2
      simp [(hp x).2 hg] at this
    rw [hl] at h1
    generalize (L.filter fun x => !p x).length = c at h1 h2
    omega

variable {R : Type} (S : Sem V) {table : ℕ → table.Table V R}
  {prog : engine.Program V} {kinds : List (eval.Relation V R)}

theorem liftRel_test' {i : ℕ} {r : Efc.Core.Rel} {a : alloc.vec.Vec (eval.Arg V)} {c : eval.Clause V}
    (h : liftRel table i r = some (.Test a c)) :
    ∃ args c₀, r = .test args c₀ ∧ liftClause c₀ = some c ∧ liftList liftArg args = some a := by
  cases r with
  | rows => simp [liftRel] at h
  | test args c₀ =>
    simp only [liftRel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, ha, _, hc, he⟩ := h
    cases he; exact ⟨args, c₀, rfl, hc, ha⟩
  | check f =>
    simp only [liftRel, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨_, _, he⟩ := h; cases he

/-- A filter let of the engine comes from one of the compiler. -/
theorem test_core (hk : liftRels table l.rels = some kinds) {t : TestDef V} (ht : t ∈ testsOf kinds) :
    ∃ args c₀, ∃ a' : alloc.vec.Vec (eval.Arg V), l.rels[t.1.val]? = some (.test args c₀) ∧
      liftClause c₀ = some t.2.2 ∧ liftList liftArg args = some a' ∧ t.2.1 = a'.val := by
  obtain ⟨a', ha, hka⟩ := testsOf_name ht
  rcases liftRels_get hk t.1.val with ⟨_, h2⟩ | ⟨r, k, h1, h2, h3⟩
  · rw [h2] at hka; cases hka
  · rw [h2] at hka; cases hka
    obtain ⟨args, c₀, rfl, hc, ha'⟩ := liftRel_test' h3
    exact ⟨args, c₀, a', h1, hc, ha', ha⟩

theorem defName_back (win : U32 → Option (ℕ × Option ℕ)) (d : engine.Def V) :
    (defBack S win d).defName? = some (defName d) := by
  cases d <;> rfl

theorem testName_back (t : TestDef V) : (testBack S t).defName? = some t.1 := rfl

theorem colsAre_back (xs : List U32) : ColsAre S xs (colsBack S xs) := by
  simp [ColsAre, colsBack, List.map_map, Function.comp_def]

theorem conj_lift_def {d₀ : Efc.Core.Def} {d : engine.Def V} (hl : DefLift d₀ d)
    (hc : ∀ c ∈ Efc.Check.defClauses d₀, Efc.Check.conjOk c = true) :
    ∀ c, (match d with
      | .Table _ _ a r => c = a ∨ c ∈ r
      | .Lagged _ _ _ _ a | .Let _ _ a | .Agg _ _ _ _ _ a => c = a) → ConjOk c := by
  intro c hcd
  cases hl with
  | @table p cols a r p' cols' a' r' _ _ ha hr =>
    rcases hcd with rfl | hcr
    · exact conjOk_lift ha (hc a (by cases r <;> simp [Efc.Check.defClauses]))
    · cases r with
      | none => simp [liftOpt] at hr; subst hr; cases hcr
      | some r =>
        simp only [liftOpt, Option.map_eq_map, Option.map_eq_some_iff] at hr
        obtain ⟨c'', hc'', rfl⟩ := hr
        cases hcr
        exact conjOk_lift hc'' (hc r (by simp [Efc.Check.defClauses]))
  | lagged _ _ _ _ ha => subst hcd; exact conjOk_lift ha (hc _ (by simp [Efc.Check.defClauses]))
  | let_ _ _ ha => subst hcd; exact conjOk_lift ha (hc _ (by simp [Efc.Check.defClauses]))
  | agg _ _ _ _ _ ha => subst hcd; exact conjOk_lift ha (hc _ (by simp [Efc.Check.defClauses]))

theorem itemIs_back (win : U32 → Option (ℕ × Option ℕ)) {d₀ : Efc.Core.Def} {d : engine.Def V} (hl : DefLift d₀ d)
    (hc : ∀ c ∈ Efc.Check.defClauses d₀, Efc.Check.conjOk c = true) (hb : ∀ c ∈ Efc.Check.defClauses d₀, Efc.Check.bindsFilter [] c = true)
    (hw : ∀ p f args groups vars c, d = .Agg p f args groups vars c → groups.val.length + (S.ι' f).2 ≤ 2 ^ 32 ∧
      ∀ M, ∀ w ∈ S.ωhat f (S.ι' f).2 M, w.length = (S.ι' f).2) :
    ItemIs S (win (defName d)) d (defBack S win d) := by
  have hcj := conj_lift_def hl hc
  cases hl with
  | @table p cols a r p' cols' a' r' _ _ ha hr =>
    have hba := hb a (by cases r <;> simp [Efc.Check.defClauses])
    cases r with
    | none =>
      simp only [liftOpt, Option.some.injEq] at hr; subst hr
      exact ⟨rfl, colsAre_back S _, clauseIs_back S (hcj a' (.inl rfl)) (bound_filter S ha hba), rfl, trivial⟩
    | some r =>
      simp only [liftOpt, Option.map_eq_map, Option.map_eq_some_iff] at hr
      obtain ⟨c, hcl, rfl⟩ := hr
      exact ⟨rfl, colsAre_back S _, clauseIs_back S (hcj a' (.inl rfl)) (bound_filter S ha hba), rfl,
        clauseIs_back S (hcj c (.inr rfl)) (bound_filter S hcl (hb r (by simp [Efc.Check.defClauses])))⟩
  | lagged _ _ _ _ ha =>
    exact ⟨rfl, colsAre_back S _, clauseIs_back S (hcj _ rfl) (bound_filter S ha (hb _ (by simp [Efc.Check.defClauses]))), rfl⟩
  | let_ _ _ ha =>
    exact ⟨rfl, colsAre_back S _, clauseIs_back S (hcj _ rfl) (bound_filter S ha (hb _ (by simp [Efc.Check.defClauses])))⟩
  | agg _ _ _ _ _ ha =>
    obtain ⟨h1, h2⟩ := hw _ _ _ _ _ _ rfl
    obtain ⟨f1, f2, f3⟩ := freshVars_ok _ _ h1
    exact ⟨rfl, rfl, rfl, rfl, clauseIs_back S (hcj _ rfl) (bound_filter S ha (hb _ (by simp [Efc.Check.defClauses]))), colsAre_back S _, f1, f2, f3, h2⟩

theorem itemReads_back (win : U32 → Option (ℕ × Option ℕ)) {d₀ : Efc.Core.Def} {d : engine.Def V} (hl : DefLift d₀ d)
    (hc : ∀ c ∈ Efc.Check.defClauses d₀, Efc.Check.conjOk c = true) :
    ∀ q ∈ itemReads (defBack S win d),
      ∃ n ∈ (if Efc.Check.isLagged d₀ then [] else Efc.Check.defReads d₀), u32 n = some q := by
  have hcj := conj_lift_def hl hc
  have hr := hl.reads
  intro q hq
  cases hl with
  | @table p cols a r p' cols' a' r' h1 h2 h3 h4 =>
    simp only [defBack, itemReads, Set.mem_union, Set.mem_setOf_eq] at hq
    simp only [Efc.Check.isLagged, Bool.false_eq_true, if_false]
    refine hr q ?_
    rcases hq with hq | ⟨c, hc', hq⟩
    · exact .inl (clauseReads_back S (hcj a' (.inl rfl)) hq)
    · cases r' with
      | none => cases hc'
      | some c' =>
        cases hc'
        exact .inr ⟨c', rfl, clauseReads_back S (hcj c' (.inr rfl)) hq⟩
  | lagged => simp [defBack, itemReads] at hq
  | let_ =>
    simp only [Efc.Check.isLagged, Bool.false_eq_true, if_false]
    exact hr q (clauseReads_back S (hcj _ rfl) hq)
  | agg =>
    simp only [Efc.Check.isLagged, Bool.false_eq_true, if_false]
    exact hr q (clauseReads_back S (hcj _ rfl) hq)

theorem testIs_back {t : TestDef V} (hv : ∀ a ∈ t.2.1, ∃ x, a = .Var x) (hc : ConjOk t.2.2)
    (hb : Bound S {x | eval.Arg.Var x ∈ t.2.1} t.2.2) : TestIs S t (testBack S t) := by
  have he : t.2.1 = (t.2.1.map (argCol S)).map (fun c => eval.Arg.Var c.var) := by
    rw [List.map_map]
    conv_lhs => rw [← List.map_id t.2.1]
    refine List.map_congr_left fun a ha => ?_
    obtain ⟨x, rfl⟩ := hv a ha
    rfl
  refine ⟨rfl, he, satIs_back S hc ?_⟩
  have hs : {x | eval.Arg.Var x ∈ t.2.1} = {x | x ∈ (t.2.1.map (argCol S)).map Draft.Col.var} := by
    ext x
    constructor
    · intro hx
      exact List.mem_map.2 ⟨_, List.mem_map_of_mem hx, rfl⟩
    · intro hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
      obtain ⟨y, rfl⟩ := hv a ha
      exact ha
  rw [← hs]; exact hb

end EnfflashVerified
