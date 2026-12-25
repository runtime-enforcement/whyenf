/-
  Live aggregations (`update_live` in `enfflash/core/src/engine.rs`): an aggregation over a
  single table, `p(x̄)` with distinct variables `x̄`, keeps the rows of the table it last saw
  by group, and the results of each group; when the table changes, only the groups whose
  rows changed are computed again.
-/
import EnfflashCore.EngineEval

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.eval enfflash_core.table enfflash_core.engine
open Classical

variable {R V F : Type} {S : Sem V}

/-- The rows of the result of the group `k`, whose rows are `rs`. -/
def groupAgg (S : Sem V) (cells : R → List V) (cols : List U32) (f : U32) (args : eval.Terms V)
    (k : R) (rs : Finset R) : Set (List V) :=
  {row | ∃ M : Multiset (Fin (S.ι' f).1 → V),
    M.map some = rs.val.map (fun r => (argsOf S cells cols args r).bind (Paper.toVec (S.ι' f).1)) ∧
    ∃ w ∈ S.ωhat f M, row = cells k ++ List.ofFn w}

/-! ### The valuations of a live aggregation -/

theorem rowVal_map {cols : List U32} (hn : cols.Nodup) {ds : List V} (hl : ds.length = cols.length) :
    cols.map (rowVal cols ds) = ds.map some := by
  refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, rowVal]
  rw [if_pos (List.getElem_mem _), hn.idxOf_getElem i (by simpa using h₁)]
  simp

theorem rowVal_inj {cols : List U32} (hn : cols.Nodup) {ds ds' : List V} (hl : ds.length = cols.length)
    (hl' : ds'.length = cols.length) (h : rowVal cols ds = rowVal cols ds') : ds = ds' := by
  have := (rowVal_map hn hl).symm.trans ((congrArg (cols.map ·) h).trans (rowVal_map hn hl'))
  exact List.map_injective_iff.2 (Option.some_injective _) this

/-- `p(x̄)` with distinct variables `x̄` binds `x̄` to the rows of `p`. -/
theorem binds_vars {cols : List U32} (hn : cols.Nodup) (ds : List V) (E : Val V) :
    Binds (fun _ => none) (cols.map eval.Arg.Var) ds E ↔ ds.length = cols.length ∧ E = rowVal cols ds := by
  constructor
  · rintro ⟨hv, _, hd⟩
    have hm : cols.map E = ds.map some := by
      rw [← hv, List.map_map]; rfl
    have hl : ds.length = cols.length := by
      have := congrArg List.length hm; simpa using this.symm
    refine ⟨hl, (rowVal_proj (fun x hx => ?_) ((mapM_some E cols ds).2 hm)).symm⟩
    rcases hd x hx with h | h
    · exact absurd rfl h
    · obtain ⟨y, hy, e⟩ := List.mem_map.1 h
      cases e; exact hy
  · rintro ⟨hl, rfl⟩
    refine ⟨?_, (fun _ _ h => by cases h), fun x hx => Or.inr ?_⟩
    · rw [← rowVal_map hn hl, List.map_map]; rfl
    · have : x ∈ cols := by
        by_contra hn'; apply hx; simp [rowVal, hn']
      exact List.mem_map.2 ⟨x, this, rfl⟩

/-- The clause of a live aggregation, `p(x̄)`. -/
structure LiveClause (c : eval.Clause V) (q : U32) (cols : List U32) : Prop where
  guards : ∃ κ a, c.guards.val = [κ] ∧ κ.val = [.Pred q a] ∧ a.val = cols.map .Var
  filter : c.filter = .True
  nodup : cols.Nodup

theorem live_clauseSem (RI : Paper.Interpretation S.voc) {c : eval.Clause V} {q : U32}
    {cols : List U32} (h : LiveClause c q cols) :
    clauseSem RI c = {v | ∃ ds ∈ RI q, ds.length = cols.length ∧ v = rowVal cols ds} := by
  obtain ⟨⟨κ, a, hg, hκ, ha⟩, hf, hn⟩ := h
  unfold clauseSem
  rw [if_neg (by rw [hg]; simp)]
  ext v
  simp only [Set.mem_setOf_eq, hg, List.mem_singleton, exists_eq_left, hf, Filter.abs,
    Paper.Filter.holds, and_true]
  rw [hκ, show [eval.Atom.Pred q a] = [] ++ [eval.Atom.Pred q a] from rfl, joinAll_snoc]
  simp only [Set.mem_setOf_eq, joinAll, List.foldl_nil, Set.mem_singleton_iff, exists_eq_left]
  rw [Atom.abs, ha, extensions_pred]
  simp only [binds_vars hn]

/-- The rows of an aggregation over `p(x̄)`, group by group, if `Sf` are the rows of `p`. -/
theorem live_aggC (RI : Paper.Interpretation S.voc) {cells : R → List V} (hi : Function.Injective cells)
    {c : eval.Clause V} {q : U32} {cols : List U32} (h : LiveClause c q cols) {Sf : Finset R}
    (hS : RI q = cells '' ↑Sf) (hw : ∀ r ∈ Sf, (cells r).length = cols.length)
    (f : U32) (args : eval.Terms V) (groups : List U32) :
    aggC RI f args groups c = {row | ∃ r ∈ Sf, ∃ gv, keyOf cells cols groups r = some gv ∧
      ∃ M : Multiset (Fin (S.ι' f).1 → V),
        M.map some = (Sf.filter fun r' => keyOf cells cols groups r' = some gv).val.map
          (fun r' => (argsOf S cells cols args r').bind (Paper.toVec (S.ι' f).1)) ∧
        ∃ w ∈ S.ωhat f M, row = gv ++ List.ofFn w} := by
  have hc := live_clauseSem RI h
  have hrv : ∀ r ∈ Sf, rowVal cols (cells r) ∈ clauseSem RI c := by
    intro r hr; rw [hc, hS]; exact ⟨cells r, ⟨r, hr, rfl⟩, hw r hr, rfl⟩
  have hinj : ∀ r ∈ Sf, ∀ r' ∈ Sf, rowVal cols (cells r) = rowVal cols (cells r') → r = r' :=
    fun r hr r' hr' e => hi (rowVal_inj h.nodup (hw r hr) (hw r' hr') e)
  -- the group of `gv` is the image of the rows with key `gv`
  have hgrp : ∀ gv (vb : Val V), Paper.Val.proj (Voc := S.voc) vb groups = some gv →
      ∀ hfin : {v | v ∈ clauseSem RI c ∧ groups.map v = groups.map vb}.Finite,
      hfin.toFinset = (Sf.filter fun r' => keyOf cells cols groups r' = some gv).image
        (fun r => rowVal cols (cells r)) := by
    intro gv vb hvb hfin
    ext v
    rw [Set.Finite.mem_toFinset, Finset.mem_image]
    have hm : groups.map vb = gv.map some := (mapM_some vb groups gv).1 hvb
    simp only [Set.mem_setOf_eq, Finset.mem_filter]
    constructor
    · rintro ⟨hv, he⟩
      rw [hc, hS] at hv
      obtain ⟨ds, ⟨r, hr, rfl⟩, _, rfl⟩ := hv
      refine ⟨r, ⟨hr, ?_⟩, rfl⟩
      unfold keyOf; rw [mapM_some, he, hm]
    · rintro ⟨r, ⟨hr, hk⟩, rfl⟩
      refine ⟨hrv r hr, ?_⟩
      unfold keyOf at hk; rw [mapM_some] at hk; rw [hk, hm]
  have hval : ∀ gv vb (hvb : Paper.Val.proj (Voc := S.voc) vb groups = some gv)
      (hfin : {v | v ∈ clauseSem RI c ∧ groups.map v = groups.map vb}.Finite),
      hfin.toFinset.val.map (fun v =>
        (Paper.Term.evalList (Voc := S.voc) v (Terms.abs S args)).bind (Paper.toVec (S.ι' f).1)) =
      (Sf.filter fun r' => keyOf cells cols groups r' = some gv).val.map
        (fun r' => (argsOf S cells cols args r').bind (Paper.toVec (S.ι' f).1)) := by
    intro gv vb hvb hfin
    rw [hgrp gv vb hvb hfin, Finset.image_val_of_injOn, Multiset.map_map]
    · rfl
    · intro r hr r' hr' e
      exact hinj r (Finset.mem_filter.1 hr).1 r' (Finset.mem_filter.1 hr').1 e
  ext row
  constructor
  · rintro ⟨vb, hvb, gv, hp, hfin, M, hM, w, hw', rfl⟩
    have hvb' := hvb
    rw [hc, hS] at hvb'
    obtain ⟨ds, ⟨r, hr, rfl⟩, _, rfl⟩ := hvb'
    exact ⟨r, hr, gv, hp, M, by rw [hM, hval gv _ hp hfin], w, hw', rfl⟩
  · rintro ⟨r, hr, gv, hk, M, hM, w, hw', rfl⟩
    have hp : Paper.Val.proj (Voc := S.voc) (rowVal cols (cells r)) groups = some gv := hk
    have hfin : {v | v ∈ clauseSem RI c ∧ groups.map v = groups.map (rowVal cols (cells r))}.Finite := by
      refine Set.Finite.subset ((Sf.image fun r => rowVal cols (cells r)).finite_toSet) ?_
      rintro v ⟨hv, _⟩
      rw [hc, hS] at hv
      obtain ⟨ds, ⟨r', hr', rfl⟩, _, rfl⟩ := hv
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hr')
    exact ⟨_, hrv r hr, gv, hp, hfin, M, by rw [hM, hval gv _ hp hfin], w, hw', rfl⟩

/-- What the variables of the body have, the columns have. -/
theorem AggOk.live {c : eval.Clause V} {q : U32} {cols vars groups : List U32} {args : eval.Terms V}
    (hc : LiveClause c q cols) (hb : BodyOk S vars c) (h : AggOk S vars groups args) :
    AggOk S cols groups args := by
  intro v hv
  obtain ⟨ds, hds⟩ := Option.ne_none_iff_exists'.1 (mapM_ne_none v cols hv)
  have hl : ds.length = cols.length := by
    have := congrArg List.length ((mapM_some _ _ _).1 hds); simpa using this.symm
  refine h v fun x hx => ?_
  have hm : rowVal cols ds ∈ clauseSem (S := S) (fun _ => {ds}) c := by
    rw [live_clauseSem _ hc]; exact ⟨ds, rfl, hl, rfl⟩
  have hne := (hb.2 _ _ hm x).2 hx
  by_cases hx' : x ∈ cols
  · exact hv x hx'
  · exact absurd (by unfold rowVal; rw [if_neg hx']) hne

/-! ### Maps -/

section
variable {Kk T : Type}

theorem keys_unique {m : List (Kk × T)} (h : (m.map Prod.fst).Nodup) {k : Kk} {a b : T}
    (ha : (k, a) ∈ m) (hb : (k, b) ∈ m) : a = b := by
  induction m with
  | nil => cases ha
  | cons x m ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with ea | ha <;> rcases List.mem_cons.1 hb with eb | hb
    · rw [← ea] at eb; exact (Prod.mk.inj eb).2.symm
    · exact absurd (List.mem_map.2 ⟨_, hb, by rw [← ea]⟩) h.1
    · exact absurd (List.mem_map.2 ⟨_, ha, by rw [← eb]⟩) h.1
    · exact ih h.2 ha hb

theorem lookup_iff {m : List (Kk × T)} (h : (m.map Prod.fst).Nodup) (k : Kk) (x : T) :
    m.lookup k = some x ↔ (k, x) ∈ m := by
  induction m with
  | nil => simp
  | cons y m ih =>
    obtain ⟨k', x'⟩ := y
    rw [List.map_cons, List.nodup_cons] at h
    by_cases e : k = k'
    · subst e
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq, List.mem_cons, Prod.mk.injEq,
        true_and]
      constructor
      · intro h'; exact Or.inl h'.symm
      · rintro (h' | h')
        · exact h'.symm
        · exact absurd (List.mem_map.2 ⟨_, h', rfl⟩) h.1
    · have : (k == k') = false := by simpa using e
      simp only [List.lookup_cons, this, List.mem_cons, Prod.mk.injEq, e, false_and, false_or]
      exact ih h.2

theorem lookup_none {m : List (Kk × T)} (k : Kk) : m.lookup k = none ↔ ∀ x, (k, x) ∉ m := by
  induction m with
  | nil => simp
  | cons y m ih =>
    obtain ⟨k', x'⟩ := y
    by_cases e : k = k'
    · subst e
      simp only [List.lookup_cons, beq_self_eq_true, reduceCtorEq, false_iff, not_forall, not_not]
      exact ⟨x', List.mem_cons_self⟩
    · have : (k == k') = false := by simpa using e
      simp only [List.lookup_cons, this, List.mem_cons, Prod.mk.injEq, e, false_and, false_or]
      exact ih

theorem mem_drop_key {m : List (Kk × T)} {k : Kk} {y : Kk × T} :
    y ∈ m.filter (·.1 ≠ k) ↔ y ∈ m ∧ y.1 ≠ k := by
  simp [List.mem_filter]

theorem nodup_drop_key {m : List (Kk × T)} (h : (m.map Prod.fst).Nodup) (k : Kk) :
    ((m.filter (·.1 ≠ k)).map Prod.fst).Nodup :=
  (List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) h)

theorem nodup_put {m : List (Kk × T)} (h : (m.map Prod.fst).Nodup) (k : Kk) (x : T) :
    ((m.filter (·.1 ≠ k) ++ [(k, x)]).map Prod.fst).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨nodup_drop_key h k, by simp, ?_⟩
  intro a ha b hb e
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
  exact (mem_drop_key.1 hy).2 (e.trans hb)

theorem mem_put {m : List (Kk × T)} {k : Kk} {x : T} {y : Kk × T} :
    y ∈ m.filter (·.1 ≠ k) ++ [(k, x)] ↔ (y ∈ m ∧ y.1 ≠ k) ∨ y = (k, x) := by
  rw [List.mem_append, mem_drop_key, List.mem_singleton]

end

/-! ### The state of a live aggregation -/

/-- `members` are the rows of `snap` by group. -/
structure MembersOk (cells : R → List V) (cols groups : List U32) (snap : Finset R)
    (members : List (R × Finset R)) : Prop where
  nodup : (members.map Prod.fst).Nodup
  sub : ∀ k rs, (k, rs) ∈ members → rs.Nonempty ∧
    ∀ r ∈ rs, r ∈ snap ∧ keyOf cells cols groups r = some (cells k)
  all : ∀ r ∈ snap, ∃ k rs, (k, rs) ∈ members ∧ r ∈ rs

/-- The rows of the results. -/
def resRows (cells : R → List V) (results : List (R × alloc.vec.Vec R)) : Set (List V) :=
  {x | ∃ k out, (k, out) ∈ results ∧ x ∈ rowSet cells out.val}

/-- `results` are the results of the groups `members`, except perhaps those of `stale`. -/
structure ResultsOk (S : Sem V) (cells : R → List V) (cols : List U32) (f : U32) (args : eval.Terms V)
    (groups : List U32) (members : List (R × Finset R)) (results : List (R × alloc.vec.Vec R))
    (stale : Finset R) : Prop where
  nodup : (results.map Prod.fst).Nodup
  pre : ∀ k out, (k, out) ∈ results → ∀ x ∈ rowSet cells out.val, ∃ y, x = cells k ++ y
  keyLen : ∀ k out, (k, out) ∈ results → (cells k).length = groups.length
  fresh : ∀ k, k ∉ stale →
    (∀ out, (k, out) ∈ results → ∃ rs, (k, rs) ∈ members ∧
      rowSet cells out.val = groupAgg S cells cols f args k rs) ∧
    (∀ rs, (k, rs) ∈ members → ∃ out, (k, out) ∈ results)

/-- The state `l` of a live aggregation, whose table is `t`, over `p(x̄)`.  `kinds` are the
    relations, and `ar` their number of columns. -/
structure LiveAgg (S : Sem V) (cells : R → List V) (ar : U32 → ℕ) (kinds : List (Relation V R))
    (f : U32) (args : eval.Terms V) (groups : List U32) (c : eval.Clause V)
    (l : engine.Live R) (t : Table V R) : Prop where
  clause : LiveClause c l.source l.cols.val
  width : ar l.source = l.cols.val.length
  source : ∃ t, kinds[l.source.val]? = some (.Rows t)
  snap : ∀ r ∈ l.snap, (cells r).length = l.cols.val.length
  members : MembersOk cells l.cols.val groups l.snap l.members
  results : ResultsOk S cells l.cols.val f args groups l.members l.results ∅
  table : Plain cells t (resRows cells l.results)

/-- The state `l` of the definition `d`, if it is a live aggregation. -/
def LiveOk (S : Sem V) (cells : R → List V) (ar : U32 → ℕ) (kinds : List (Relation V R))
    (d : engine.Def V) (l : engine.Live R) (t : Table V R) : Prop :=
  match d with
  | .Agg _ f args groups _ c => LiveAgg S cells ar kinds f args groups.val c l t
  | _ => False

theorem keyOf_length {cells : R → List V} {cols groups : List U32} {r : R} {k : List V}
    (h : keyOf cells cols groups r = some k) : k.length = groups.length := by
  unfold keyOf at h
  have := congrArg List.length ((mapM_some _ _ _).1 h)
  simpa using this.symm

theorem MembersOk.keyLen {cells : R → List V} {cols groups : List U32} {snap : Finset R}
    {members : List (R × Finset R)} (h : MembersOk cells cols groups snap members) {k : R}
    {rs : Finset R} (hk : (k, rs) ∈ members) : (cells k).length = groups.length := by
  obtain ⟨⟨r, hr⟩, h₂⟩ := h.sub k rs hk
  exact keyOf_length (h₂ r hr).2

/-- A group has the rows of `snap` with its key. -/
theorem MembersOk.group {cells : R → List V} (hi : Function.Injective cells) {cols groups : List U32}
    {snap : Finset R} {members : List (R × Finset R)} (h : MembersOk cells cols groups snap members)
    {k : R} {rs : Finset R} (hk : (k, rs) ∈ members) :
    rs = snap.filter fun r => keyOf cells cols groups r = some (cells k) := by
  ext r
  rw [Finset.mem_filter]
  constructor
  · intro hr; exact (h.sub k rs hk).2 r hr
  · rintro ⟨hr, hkr⟩
    obtain ⟨k', rs', hk', hr'⟩ := h.all r hr
    have := ((h.sub k' rs' hk').2 r hr').2
    rw [hkr] at this
    have e : k = k' := hi (Option.some.inj this)
    subst e
    rw [keys_unique h.nodup hk hk']; exact hr'

/-- With all results fresh, they are the aggregation. -/
theorem resRows_eq (RI : Paper.Interpretation S.voc) {cells : R → List V} (hi : Function.Injective cells)
    {c : eval.Clause V} {q : U32} {cols : List U32} (hc : LiveClause c q cols) {Sf : Finset R}
    (hS : RI q = cells '' ↑Sf) (hw : ∀ r ∈ Sf, (cells r).length = cols.length)
    {f : U32} {args : eval.Terms V} {groups : List U32} {members : List (R × Finset R)}
    {results : List (R × alloc.vec.Vec R)} (hm : MembersOk cells cols groups Sf members)
    (hr : ResultsOk S cells cols f args groups members results ∅) :
    resRows cells results = aggC RI f args groups c := by
  rw [live_aggC RI hi hc hS hw]
  ext row
  constructor
  · rintro ⟨k, out, hko, hx⟩
    obtain ⟨rs, hk, he⟩ := (hr.fresh k (Finset.notMem_empty k)).1 out hko
    rw [he] at hx
    obtain ⟨M, hM, w, hw', rfl⟩ := hx
    obtain ⟨⟨r, hrs⟩, hsub⟩ := hm.sub k rs hk
    obtain ⟨hrS, hkr⟩ := hsub r hrs
    refine ⟨r, hrS, cells k, hkr, M, ?_, w, hw', rfl⟩
    rw [hM, hm.group hi hk]
  · rintro ⟨r, hrS, gv, hkr, M, hM, w, hw', rfl⟩
    obtain ⟨k, rs, hk, hrs⟩ := hm.all r hrS
    have hk' := ((hm.sub k rs hk).2 r hrs).2
    rw [hkr] at hk'
    cases hk'
    obtain ⟨out, hko⟩ := (hr.fresh k (Finset.notMem_empty k)).2 rs hk
    obtain ⟨rs', hk₂, he⟩ := (hr.fresh k (Finset.notMem_empty k)).1 out hko
    rw [keys_unique hm.nodup hk₂ hk] at he
    refine ⟨k, out, hko, ?_⟩
    rw [he]
    refine ⟨M, ?_, w, hw', rfl⟩
    rw [hM, hm.group hi hk]

/-- The rows of the group `k` after adding or removing `r`. -/
noncomputable def moved (active : Bool) (r : R) (old : Finset R) : Finset R :=
  if active then insert r old else old.erase r

/-- Moving `r` into or out of its group `k` keeps the groups right. -/
theorem MembersOk.move {cells : R → List V} (hi : Function.Injective cells) {cols groups : List U32}
    {snap : Finset R} {members members' : List (R × Finset R)}
    (h : MembersOk cells cols groups snap members) {active : Bool} {r k : R}
    (hk : keyOf cells cols groups r = some (cells k)) (hin : active = false → r ∈ snap)
    (hnd : (members'.map Prod.fst).Nodup)
    (hother : ∀ k' rs, k' ≠ k → ((k', rs) ∈ members' ↔ (k', rs) ∈ members))
    (hself : ∀ rs, (k, rs) ∈ members' ↔
      rs.Nonempty ∧ rs = moved active r ((members.lookup k).getD ∅)) :
    MembersOk cells cols groups (moved active r snap) members' := by
  have hold : ∀ r' ∈ (members.lookup k).getD ∅, r' ∈ snap ∧
      keyOf cells cols groups r' = some (cells k) := by
    intro r' hr'
    cases hl : members.lookup k with
    | none => rw [hl] at hr'; simp at hr'
    | some old =>
      rw [hl] at hr'
      exact (h.sub k old ((lookup_iff h.nodup k old).1 hl)).2 r' hr'
  -- the group of a row of `snap` with the key `k`
  have hgrp : ∀ r' ∈ snap, keyOf cells cols groups r' = some (cells k) →
      r' ∈ (members.lookup k).getD ∅ := by
    intro r' hr' hk'
    obtain ⟨k'', rs'', hm, hr''⟩ := h.all r' hr'
    have := ((h.sub k'' rs'' hm).2 r' hr'').2
    rw [hk'] at this
    have e : k = k'' := hi (Option.some.inj this)
    subst e
    rw [(lookup_iff h.nodup k rs'').2 hm]; exact hr''
  refine ⟨hnd, fun k' rs hm => ?_, fun r' hr' => ?_⟩
  · by_cases e : k' = k
    · subst e
      obtain ⟨hne, rfl⟩ := (hself rs).1 hm
      refine ⟨hne, fun r' hr' => ?_⟩
      unfold moved at hr' ⊢
      cases active with
      | true =>
        simp only [if_true] at hr' ⊢
        rcases Finset.mem_insert.1 hr' with rfl | hr'
        · exact ⟨Finset.mem_insert_self _ _, hk⟩
        · exact ⟨Finset.mem_insert_of_mem (hold r' hr').1, (hold r' hr').2⟩
      | false =>
        simp only [Bool.false_eq_true, if_false] at hr' ⊢
        obtain ⟨hne', hr'⟩ := Finset.mem_erase.1 hr'
        exact ⟨Finset.mem_erase.2 ⟨hne', (hold r' hr').1⟩, (hold r' hr').2⟩
    · have hm' := (hother k' rs e).1 hm
      obtain ⟨hne, hsub⟩ := h.sub k' rs hm'
      refine ⟨hne, fun r' hr' => ⟨?_, (hsub r' hr').2⟩⟩
      unfold moved
      cases active with
      | true => exact Finset.mem_insert_of_mem (hsub r' hr').1
      | false =>
        refine Finset.mem_erase.2 ⟨?_, (hsub r' hr').1⟩
        intro e'
        rw [e'] at hr'
        have := (hsub r hr').2
        rw [hk] at this
        exact e (hi (Option.some.inj this)).symm
  · -- the group of `r'`
    have hnew : ∀ r'', r'' ∈ moved active r ((members.lookup k).getD ∅) →
        ∃ k' rs, (k', rs) ∈ members' ∧ r'' ∈ rs :=
      fun r'' h' => ⟨k, _, (hself _).2 ⟨⟨r'', h'⟩, rfl⟩, h'⟩
    have hkeep : r' ∈ snap → r' ≠ r → ∃ k' rs, (k', rs) ∈ members' ∧ r' ∈ rs := by
      intro hs hne
      obtain ⟨k'', rs'', hm, hr''⟩ := h.all r' hs
      by_cases e : k'' = k
      · subst e
        refine hnew r' ?_
        rw [(lookup_iff h.nodup k'' rs'').2 hm]
        unfold moved
        cases active with
        | true => exact Finset.mem_insert_of_mem hr''
        | false => exact Finset.mem_erase.2 ⟨hne, hr''⟩
      · exact ⟨k'', rs'', (hother k'' rs'' e).2 hm, hr''⟩
    unfold moved at hr'
    cases active with
    | true =>
      simp only [if_true] at hr'
      by_cases e : r' = r
      · subst e; exact hnew r' (by unfold moved; simp)
      · exact hkeep ((Finset.mem_insert.1 hr').resolve_left e) e
    | false =>
      simp only [Bool.false_eq_true, if_false] at hr'
      obtain ⟨hne, hs⟩ := Finset.mem_erase.1 hr'
      exact hkeep hs hne

/-- Changing the group `k` makes its result stale. -/
theorem ResultsOk.move {cells : R → List V} {cols : List U32} {f : U32} {args : eval.Terms V}
    {groups : List U32} {members members' : List (R × Finset R)} {results : List (R × alloc.vec.Vec R)}
    {stale : Finset R} (h : ResultsOk S cells cols f args groups members results stale) {k : R}
    (hother : ∀ k' rs, k' ≠ k → ((k', rs) ∈ members' ↔ (k', rs) ∈ members)) :
    ResultsOk S cells cols f args groups members' results (insert k stale) := by
  refine ⟨h.nodup, h.pre, h.keyLen, fun k' hk' => ?_⟩
  rw [Finset.mem_insert, not_or] at hk'
  obtain ⟨h₁, h₂⟩ := h.fresh k' hk'.2
  refine ⟨fun out ho => ?_, fun rs hm => h₂ rs ((hother k' rs hk'.1).1 hm)⟩
  obtain ⟨rs, hm, he⟩ := h₁ out ho
  exact ⟨rs, (hother k' rs hk'.1).2 hm, he⟩

/-- Rows of two groups differ. -/
theorem ResultsOk.disjoint {cells : R → List V} (hi : Function.Injective cells) {cols : List U32}
    {f : U32} {args : eval.Terms V} {groups : List U32} {members : List (R × Finset R)}
    {results : List (R × alloc.vec.Vec R)} {stale : Finset R}
    (h : ResultsOk S cells cols f args groups members results stale) {k k' : R}
    {out out' : alloc.vec.Vec R} (ho : (k, out) ∈ results) (ho' : (k', out') ∈ results) {x : List V}
    (hx : x ∈ rowSet cells out.val) (hx' : x ∈ rowSet cells out'.val) : k = k' := by
  obtain ⟨y, rfl⟩ := h.pre k out ho x hx
  obtain ⟨y', e⟩ := h.pre k' out' ho' _ hx'
  have hl : (cells k).length = (cells k').length := by
    rw [h.keyLen k out ho, h.keyLen k' out' ho']
  exact hi (List.append_inj e hl).1

theorem resRows_drop {cells : R → List V} (hi : Function.Injective cells) {cols : List U32}
    {f : U32} {args : eval.Terms V} {groups : List U32} {members : List (R × Finset R)}
    {results : List (R × alloc.vec.Vec R)} {stale : Finset R}
    (h : ResultsOk S cells cols f args groups members results stale) (k : R) :
    resRows cells (results.filter (·.1 ≠ k)) =
      resRows cells results \ rowSet cells ((results.lookup k).getD (alloc.vec.Vec.new R)).val := by
  ext x
  simp only [resRows, Set.mem_setOf_eq, Set.mem_diff, mem_drop_key]
  constructor
  · rintro ⟨k', out, ⟨ho, hne⟩, hx⟩
    refine ⟨⟨k', out, ho, hx⟩, fun hx' => ?_⟩
    cases hl : results.lookup k with
    | none => rw [hl] at hx'; obtain ⟨r, hr, _⟩ := hx'; simp [alloc.vec.Vec.new] at hr
    | some old =>
      rw [hl] at hx'
      exact hne (h.disjoint hi ho ((lookup_iff h.nodup k old).1 hl) hx hx')
  · rintro ⟨⟨k', out, ho, hx⟩, hn⟩
    refine ⟨k', out, ⟨ho, fun e => hn ?_⟩, hx⟩
    subst e
    rw [(lookup_iff h.nodup k' out).2 ho]; exact hx

theorem resRows_put (cells : R → List V) (m : List (R × alloc.vec.Vec R)) (k : R) (out : alloc.vec.Vec R) :
    resRows cells (m ++ [(k, out)]) = resRows cells m ∪ rowSet cells out.val := by
  ext x
  simp only [resRows, Set.mem_setOf_eq, Set.mem_union, List.mem_append, List.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨k', out', ho | ⟨rfl, rfl⟩, hx⟩
    · exact Or.inl ⟨k', out', ho, hx⟩
    · exact Or.inr hx
  · rintro (⟨k', out', ho, hx⟩ | hx)
    · exact ⟨k', out', Or.inl ho, hx⟩
    · exact ⟨k, out, Or.inr ⟨rfl, rfl⟩, hx⟩

theorem ResultsOk.mono {cells : R → List V} {cols : List U32} {f : U32} {args : eval.Terms V}
    {groups : List U32} {members : List (R × Finset R)} {results : List (R × alloc.vec.Vec R)}
    {stale stale' : Finset R} (h : ResultsOk S cells cols f args groups members results stale)
    (hs : stale ⊆ stale') : ResultsOk S cells cols f args groups members results stale' :=
  ⟨h.nodup, h.pre, h.keyLen, fun k hk => h.fresh k fun h' => hk (hs h')⟩

theorem MembersOk.congr {cells : R → List V} {cols groups : List U32} {snap : Finset R}
    {members members' : List (R × Finset R)} (h : MembersOk cells cols groups snap members)
    (hnd : (members'.map Prod.fst).Nodup) (he : ∀ x, x ∈ members' ↔ x ∈ members) :
    MembersOk cells cols groups snap members' :=
  ⟨hnd, fun k rs hk => h.sub k rs ((he _).1 hk), fun r hr => by
    obtain ⟨k, rs, hk, hr'⟩ := h.all r hr; exact ⟨k, rs, (he _).2 hk, hr'⟩⟩

section
variable (K : coll.Key V) (I : coll.Tuple R V) (J : coll.Functions F V) {cells : R → List V}
  (hR : Rowlike I cells) {funs : F}
include hR

theorem member_spec (l : engine.Live R) (groups : alloc.vec.Vec U32) (active : Bool) (r : R)
    (touched : coll.Rows R) (hn : l.cols.val.Nodup) (hnd : (l.members.map Prod.fst).Nodup)
    (hl : l.cols.val.length ≤ (cells r).length) (hgr : keyOf cells l.cols.val groups.val r ≠ none) :
    Ret (engine.member K I l groups active r touched) fun x =>
      ∃ k, keyOf cells l.cols.val groups.val r = some (cells k) ∧ x.2 = insert k touched ∧
        x.1 = { l with members := x.1.members } ∧ (x.1.members.map Prod.fst).Nodup ∧
        (∀ k' rs, k' ≠ k → ((k', rs) ∈ x.1.members ↔ (k', rs) ∈ l.members)) ∧
        ∀ rs, (k, rs) ∈ x.1.members ↔
          rs.Nonempty ∧ rs = moved active r ((l.members.lookup k).getD ∅) := by
  unfold engine.member
  obtain ⟨cs, hcs, hcv⟩ := hR.rows r
  refine rgo hcs ?_
  refine (valuation_spec K l.cols hn cs (by rw [hcv]; exact hl)).bind fun e he => ?_
  refine (project_spec K e groups).bind fun o ho => ?_
  cases o with
  | none => exact absurd (by unfold keyOf; rw [← hcv, ← he, ← ho]; rfl) hgr
  | some kv =>
    obtain ⟨k, hk, hkv⟩ := hR.make kv
    refine rgo hk ?_
    have hkey : keyOf cells l.cols.val groups.val r = some (cells k) := by
      unfold keyOf; rw [← hcv, ← he, hkv]; exact ho.symm
    refine rgo (x := (l.members.lookup k, l.members.filter (·.1 ≠ k))) rfl ?_
    refine rgo (x := (l.members.lookup k).getD ∅) (by cases l.members.lookup k <;> rfl) ?_
    refine rgo (x := moved active r ((l.members.lookup k).getD ∅)) (by
      cases active <;> simp [moved, coll.dup, coll.Rows.insert, coll.Rows.remove]) ?_
    refine rgo rfl ?_
    have hdrop := nodup_drop_key hnd k
    refine Ret.bind (p := fun m1 : List (R × Finset R) => (m1.map Prod.fst).Nodup ∧
        (∀ k' rs, k' ≠ k → ((k', rs) ∈ m1 ↔ (k', rs) ∈ l.members)) ∧
        ∀ rs, (k, rs) ∈ m1 ↔ rs.Nonempty ∧ rs = moved active r ((l.members.lookup k).getD ∅)) ?_ ?_
    · refine rgo_if (fun hb => ?_) (fun hb => ?_)
      · refine rgo rfl ?_
        refine rgo rfl (ret_ok.2 ⟨nodup_put hdrop k _, fun k' rs hne => ?_, fun rs => ?_⟩)
        · rw [mem_put, mem_drop_key]; simp [hne]
        · rw [mem_put, mem_drop_key]
          have : (moved active r ((l.members.lookup k).getD ∅)).Nonempty := by
            rw [← Finset.card_pos]; simpa using hb
          simp only [ne_eq, not_true_eq_false, and_false, false_or, Prod.mk.injEq, true_and]
          exact ⟨fun h => ⟨h ▸ this, h⟩, fun h => h.2⟩
      · refine ret_ok.2 ⟨hdrop, fun k' rs hne => ?_, fun rs => ?_⟩
        · rw [mem_drop_key]; simp [hne]
        · rw [mem_drop_key]
          have : ¬ (moved active r ((l.members.lookup k).getD ∅)).Nonempty := by
            rw [← Finset.card_pos]; simpa using hb
          simp only [ne_eq, not_true_eq_false, and_false, false_iff, not_and]
          rintro hne rfl; exact this hne
    · rintro m1 ⟨h₁, h₂, h₃⟩
      refine rgo rfl (ret_ok.2 ⟨k, hkey, rfl, rfl, h₁, h₂, h₃⟩)

theorem group_results_spec (hf : Lawful J funs S) (f : U32) (args : eval.Terms V)
    (hargs : (Terms.abs S args).length = (S.ι' f).1) (cols : alloc.vec.Vec U32)
    (hn : cols.val.Nodup) {groups : List U32} (ha : AggOk S cols.val groups args) (key : R) (rows : coll.Rows R)
    (hw : ∀ r ∈ rows, (cells r).length = cols.val.length) :
    Ret (engine.group_results K I J funs f args cols key rows) fun out =>
      rowSet cells out.val = groupAgg S cells cols.val f args key rows := by
  unfold engine.group_results
  unfold coll.Rows.to_vec
  split_ifs with hl
  swap
  · exact (ret_fail (p := fun _ => False)).bind fun _ h => h.elim
  refine rgo rfl ?_
  set ms := (alloc.vec.Vec.from rows.toList hl : alloc.vec.Vec R) with hms
  have hmv : ms.val = rows.toList := by simp [hms]
  -- the values of the arguments for each row
  refine Ret.bind (p := fun vals : alloc.vec.Vec (alloc.vec.Vec V) =>
    vals.val.map (fun x => some x.val) = ms.val.map (argsOf S cells cols.val args)) ?_ ?_
  · unfold engine.group_results_loop
    refine Ret.vec_loop ms (fun n (vals : alloc.vec.Vec (alloc.vec.Vec V)) =>
      vals.val.map (fun x => some x.val) = (ms.val.take n).map (argsOf S cells cols.val args))
      _ ?_ ?_ (by simp)
    · intro vals i h hI
      unfold engine.group_results_loop.body
      simp only [(lt_len _ i).2 h, if_true]
      refine rgo (index_eq _ i h) ?_
      obtain ⟨cs, hcs, hcv⟩ := hR.rows ms.val[i.val]
      refine rgo hcs ?_
      have hl' : cols.val.length ≤ (cells ms.val[i.val]).length :=
        (hw _ (by rw [← Finset.mem_toList, ← hmv]; exact List.getElem_mem h)).ge
      refine (valuation_spec K cols hn cs (by rw [hcv]; exact hl')).bind fun e he => ?_
      refine (terms_spec K hf e args _).bind ?_
      rintro ⟨b, v⟩ hb
      cases b with
      | false =>
        exact absurd (by unfold argsOf; rw [← hcv, ← he]; exact hb) (ha.args hl')
      | true =>
        obtain ⟨l, hl', hv⟩ := hb
        refine rgo (x := ()) (by simp [massert]) ?_
        refine (ret_push vals v).bind fun vals' hv' => ?_
        refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, ?_⟩
        rw [hv', List.map_append, hI, ← List.take_append_getElem h, List.map_append]
        congr 1
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        rw [hv]
        unfold argsOf
        rw [← hcv, ← he, hl']
        simp
    · intro vals i hI h
      unfold engine.group_results_loop.body
      simp only [(lt_len _ i).not.2 h, if_false]
      rw [List.take_length] at hI
      exact ret_ok.2 hI
  · intro vals hvals
    -- the arguments as vectors
    have hlen : ∀ x ∈ vals.val, x.val.length = (S.ι' f).1 := by
      intro x hx
      have : some x.val ∈ vals.val.map (fun x => some x.val) := List.mem_map.2 ⟨x, hx, rfl⟩
      rw [hvals] at this
      obtain ⟨r, _, e⟩ := List.mem_map.1 this
      exact (evalList_length _ _ _ e).trans hargs
    obtain ⟨M, hM⟩ : ∃ M : Multiset (Fin (S.ι' f).1 → V),
        M.map some = ((vals.val.map fun r => Paper.toVec (S.ι' f).1 r.val : List _) : Multiset _) := by
      refine ⟨((vals.val.attach.map fun x => fun i : Fin (S.ι' f).1 =>
        x.1.val[i.1]'(by rw [hlen x.1 x.2]; exact i.2) : List _) : Multiset _), ?_⟩
      rw [Multiset.map_coe, List.map_map]
      congr 1
      conv_rhs => rw [← List.attach_map_subtype_val vals.val]
      rw [List.map_map]
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp, Paper.toVec]
      rw [dif_pos (hlen x.1 x.2)]
    have hM' : M.map some = rows.val.map
        (fun r => (argsOf S cells cols.val args r).bind (Paper.toVec (S.ι' f).1)) := by
      rw [hM]
      have := congrArg (List.map fun o : Option (List V) => o.bind (Paper.toVec (S.ι' f).1)) hvals
      rw [List.map_map, List.map_map, hmv] at this
      rw [← Finset.coe_toList rows, Multiset.map_coe]
      congr 1
    refine (hf.aggregate f vals M hM).bind fun res hres => ?_
    refine (append_results_spec K I hR _ key res).mono fun out ho => ?_
    have hnew : ∀ x, x ∉ rowSet cells (alloc.vec.Vec.new R).val := by
      rintro x ⟨r, hr, _⟩; simp [alloc.vec.Vec.new] at hr
    ext row
    rw [ho]
    constructor
    · rintro (h | ⟨r, hr, rfl⟩)
      · exact absurd h (hnew _)
      obtain ⟨w, hw, hrw⟩ := (hres r.val).1 ⟨r, hr, rfl⟩
      exact ⟨M, hM', w, hw, by rw [hrw]⟩
    · rintro ⟨M', hM'', w, hw, rfl⟩
      have : M' = M := map_some_inj (hM''.trans hM'.symm)
      subst this
      obtain ⟨r, hr, hrv⟩ := (hres (List.ofFn w)).2 ⟨w, hw, rfl⟩
      exact Or.inr ⟨r, hr, by rw [hrv]⟩


theorem regroup_spec (hf : Lawful J funs S) {rels : alloc.vec.Vec (Relation V R)} {p : U32}
    {t : Table V R} (ht : rels.val[p.val]? = some (.Rows t)) (f : U32) (args : eval.Terms V)
    (hargs : (Terms.abs S args).length = (S.ι' f).1) {groups : List U32}
    (hwd : groups.length + (S.ι' f).2 = t.width.val)
    (l : engine.Live R) (hn : l.cols.val.Nodup) {snap stale : Finset R}
    (hm : MembersOk cells l.cols.val groups snap l.members)
    (hr : ResultsOk S cells l.cols.val f args groups l.members l.results stale)
    (hP : Plain cells t (resRows cells l.results)) (ha : AggOk S l.cols.val groups args)
    (hsw : ∀ r ∈ snap, (cells r).length = l.cols.val.length) (key : R) :
    Ret (engine.regroup K I J rels funs p f args l key) fun x =>
      ∃ t', x.1.val = rels.val.set p.val (.Rows t') ∧ Same t t' ∧
        x.2 = { l with members := x.2.members, results := x.2.results } ∧
        MembersOk cells l.cols.val groups snap x.2.members ∧
        ResultsOk S cells l.cols.val f args groups x.2.members x.2.results (stale.erase key) ∧
        Plain cells t' (resRows cells x.2.results) := by
  unfold engine.regroup
  refine (table_mut_ret rels p ⟨t, ht⟩).bind ?_
  rintro ⟨t₀, back⟩ ⟨ht₀, hback⟩
  rw [ht] at ht₀
  have e : t = t₀ := by simpa using ht₀
  subst e
  refine rgo (x := (l.results.lookup key, l.results.filter (·.1 ≠ key))) rfl ?_
  refine rgo (x := (l.results.lookup key).getD (alloc.vec.Vec.new R))
    (by cases l.results.lookup key <;> rfl) ?_
  refine (plain_remove_all K I hR hP _).bind ?_
  rintro t₁ ⟨hP₁, hS₁⟩
  rw [← resRows_drop hR.inj hr key] at hP₁
  refine rgo (x := (l.members.lookup key, l.members.filter (·.1 ≠ key))) rfl ?_
  have hdropM := nodup_drop_key hm.nodup key
  have hdropR := nodup_drop_key hr.nodup key
  -- the other groups are as they were
  have hfresh : ∀ (m' : List (R × Finset R)) (r' : List (R × alloc.vec.Vec R)),
      (∀ k rs, k ≠ key → ((k, rs) ∈ m' ↔ (k, rs) ∈ l.members)) →
      (∀ k out, k ≠ key → ((k, out) ∈ r' ↔ (k, out) ∈ l.results)) →
      ∀ k, k ∉ stale.erase key → k ≠ key →
        (∀ out, (k, out) ∈ r' → ∃ rs, (k, rs) ∈ m' ∧
          rowSet cells out.val = groupAgg S cells l.cols.val f args k rs) ∧
        (∀ rs, (k, rs) ∈ m' → ∃ out, (k, out) ∈ r') := by
    intro m' r' hm' hr' k hk hne
    have hk' : k ∉ stale := fun h => hk (Finset.mem_erase.2 ⟨hne, h⟩)
    obtain ⟨h₁, h₂⟩ := hr.fresh k hk'
    refine ⟨fun out ho => ?_, fun rs hrs => ?_⟩
    · obtain ⟨rs, hrs, he⟩ := h₁ out ((hr' k out hne).1 ho)
      exact ⟨rs, (hm' k rs hne).2 hrs, he⟩
    · obtain ⟨out, ho⟩ := h₂ rs ((hm' k rs hne).1 hrs)
      exact ⟨out, (hr' k out hne).2 ho⟩
  cases hlk : l.members.lookup key with
  | none =>
    have hnone := (lookup_none key).1 hlk
    refine ret_ok.2 ⟨t₁, hback t₁, hS₁, rfl, hm.congr hdropM fun x => ?_, ?_, hP₁⟩
    · rw [mem_drop_key]
      refine ⟨fun h => h.1, fun h => ⟨h, fun e => ?_⟩⟩
      obtain ⟨k, rs⟩ := x
      dsimp only at e; subst e; exact hnone rs h
    · refine ⟨hdropR, fun k out ho x hx => hr.pre k out (mem_drop_key.1 ho).1 x hx,
        fun k out ho => hr.keyLen k out (mem_drop_key.1 ho).1, fun k hk => ?_⟩
      by_cases e : k = key
      · subst e
        refine ⟨fun out ho => absurd rfl (mem_drop_key.1 ho).2, fun rs hrs => ?_⟩
        exact absurd rfl (mem_drop_key.1 hrs).2
      · refine hfresh _ _ (fun k' rs hne => ?_) (fun k' out hne => ?_) k hk e
        · rw [mem_drop_key]; simp [hne]
        · rw [mem_drop_key]; simp [hne]
  | some rows =>
    have hkr : (key, rows) ∈ l.members := (lookup_iff hm.nodup key rows).1 hlk
    have hkl := hm.keyLen hkr
    dsimp only
    refine (group_results_spec K I J hR hf f args hargs l.cols hn ha key rows
      fun r hr' => hsw r ((hm.sub key rows hkr).2 r hr').1).bind fun out hout => ?_
    have hwo : ∀ r ∈ out.val, (cells r).length = t.width.val := by
      intro r hr'
      have : cells r ∈ groupAgg S cells l.cols.val f args key rows := by
        rw [← hout]; exact ⟨r, hr', rfl⟩
      obtain ⟨M, _, w, _, e⟩ := this
      rw [e, List.length_append, hkl, List.length_ofFn, hwd]
    refine (plain_fill K I hR hP₁ out (fun r hr' => (hwo r hr').trans (by rw [hS₁.width]))).bind ?_
    rintro t₂ ⟨hP₂, hS₂⟩
    refine rgo (x := key) rfl ?_
    refine rgo rfl ?_
    refine rgo rfl ?_
    refine ret_ok.2 ⟨t₂, hback t₂, hS₁.trans hS₂, rfl, hm.congr (nodup_put hdropM key rows) fun x => ?_,
      ⟨nodup_put hdropR key out, fun k out' ho x hx => ?_, fun k out' ho => ?_, fun k hk => ?_⟩, ?_⟩
    · rw [mem_put, mem_drop_key]
      constructor
      · rintro (⟨⟨h, _⟩, _⟩ | rfl)
        · exact h
        · exact hkr
      · intro h
        by_cases e : x.1 = key
        · right
          obtain ⟨k, rs⟩ := x
          dsimp only at e; subst e
          rw [keys_unique hm.nodup h hkr]
        · exact Or.inl ⟨⟨h, e⟩, e⟩
    · rcases mem_put.1 ho with ⟨ho, _⟩ | e
      · exact hr.pre k out' (mem_drop_key.1 ho).1 x hx
      · cases e
        rw [hout] at hx
        obtain ⟨M, _, w, _, rfl⟩ := hx
        exact ⟨_, rfl⟩
    · rcases mem_put.1 ho with ⟨ho, _⟩ | e
      · exact hr.keyLen k out' (mem_drop_key.1 ho).1
      · cases e; exact hkl
    · by_cases e : k = key
      · subst e
        refine ⟨fun out' ho => ?_, fun rs _ => ⟨out, mem_put.2 (Or.inr rfl)⟩⟩
        rcases mem_put.1 ho with ⟨_, h⟩ | e
        · exact absurd rfl h
        · cases e
          exact ⟨rows, mem_put.2 (Or.inr rfl), hout⟩
      · refine hfresh _ _ (fun k' rs hne => ?_) (fun k' out' hne => ?_) k hk e
        · rw [mem_put, mem_drop_key]; simp [hne]
        · rw [mem_put, mem_drop_key]; simp [hne]
    · have : (l.results.filter (·.1 ≠ key)).filter (·.1 ≠ key) = l.results.filter (·.1 ≠ key) := by
        rw [List.filter_filter]; simp
      rw [resRows_put, this]; exact hP₂

omit hR in
theorem diff_spec (t : Table V R) (o : coll.Rows R) :
    Ret (table.Table.diff K I t o) fun x => x.1.val = (t.rows \ o).toList ∧ x.2.val = (o \ t.rows).toList := by
  unfold table.Table.diff coll.Rows.minus
  split_ifs with h₁ h₂
  · exact rgo rfl (rgo rfl (ret_ok.2 ⟨by simp, by simp⟩))
  · exact rgo rfl ((ret_fail (p := fun _ => False)).bind fun _ h => h.elim)
  · exact (ret_fail (p := fun _ => False)).bind fun _ h => h.elim
  · exact (ret_fail (p := fun _ => False)).bind fun _ h => h.elim

omit hR in
theorem rows_to_vec (s : coll.Rows R) :
    Ret (coll.Rows.to_vec I.KeyInst s) fun v => v.val = s.toList := by
  unfold coll.Rows.to_vec
  split_ifs with h
  · exact ret_ok.2 (by simp)
  · exact ret_fail

omit hR in
theorem set_self {α : Type} {l : List α} {i : ℕ} {x : α} (h : l[i]? = some x) : l.set i x = l := by
  obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 h
  rw [← e, List.set_getElem_self]

omit hR in
theorem getElem_not_mem_take {α : Type} {l : List α} (hn : l.Nodup) {i : ℕ} (h : i < l.length) :
    l[i] ∉ l.take i := by
  intro hm
  have h2 : (l.take i ++ [l[i]]).Nodup := by
    rw [List.take_append_getElem h]; exact hn.sublist (List.take_sublist _ _)
  exact (List.nodup_append.1 h2).2.2 _ hm _ (List.mem_singleton_self _) rfl

theorem update_live_spec (hf : Lawful J funs S) {rels : alloc.vec.Vec (Relation V R)}
    {ar : U32 → ℕ} {kinds : List (Relation V R)}
    {p f : U32} {args : eval.Terms V} {groups vars : alloc.vec.Vec U32} {c : eval.Clause V}
    (hargs : (Terms.abs S args).length = (S.ι' f).1)
    {t : Table V R} (ht : rels.val[p.val]? = some (.Rows t))
    (hwd : groups.val.length + (S.ι' f).2 = t.width.val)
    {l : engine.Live R} (hL : LiveAgg S cells ar kinds f args groups.val c l t)
    {tq : Table V R} (hq : rels.val[l.source.val]? = some (.Rows tq))
    (hqw : ∀ r ∈ tq.rows, (cells r).length = l.cols.val.length) (ha : AggOk S l.cols.val groups.val args) :
    Ret (engine.update_live K I J rels funs (.Agg p f args groups vars c) l) fun x =>
      ∃ t', x.1.val = rels.val.set p.val (.Rows t') ∧ Same t t' ∧ x.2.source = l.source ∧
        x.2.cols = l.cols ∧ x.2.snap = tq.rows ∧ LiveAgg S cells ar kinds f args groups.val c x.2 t' := by
  have hn := hL.clause.nodup
  unfold engine.update_live
  dsimp only
  refine rgo (x := (∅ : coll.Rows R)) rfl ?_
  refine (table_mut_ret rels l.source ⟨tq, hq⟩).bind ?_
  rintro ⟨t₀, back⟩ ⟨ht₀, hback⟩
  rw [hq] at ht₀
  have e : tq = t₀ := by simpa using ht₀
  subst e
  refine (diff_spec K I tq l.snap).bind ?_
  rintro ⟨added, removed⟩ ⟨hav, hrv⟩
  dsimp only at hav hrv
  have hval : (back tq).val = rels.val := by rw [hback, set_self hq]
  -- the rows that were added
  refine Ret.bind (p := fun x : engine.Live R × coll.Rows R =>
    x.1.source = l.source ∧ x.1.cols = l.cols ∧ x.1.results = l.results ∧
    x.1.snap = l.snap ∪ (tq.rows \ l.snap) ∧ (∀ r ∈ x.1.snap, (cells r).length = l.cols.val.length) ∧
    MembersOk cells l.cols.val groups.val x.1.snap x.1.members ∧
    ResultsOk S cells l.cols.val f args groups.val x.1.members l.results x.2) ?_ ?_
  · unfold engine.update_live_loop0
    refine Ret.loop (fun x : engine.Live R × coll.Rows R × Usize =>
      x.2.2.val ≤ added.val.length ∧
      x.1.source = l.source ∧ x.1.cols = l.cols ∧ x.1.results = l.results ∧
      x.1.snap = l.snap ∪ (added.val.take x.2.2.val).toFinset ∧
      (∀ r ∈ x.1.snap, (cells r).length = l.cols.val.length) ∧
      MembersOk cells l.cols.val groups.val x.1.snap x.1.members ∧
      ResultsOk S cells l.cols.val f args groups.val x.1.members l.results x.2.1)
      (fun x => added.val.length - x.2.2.val) _ ?_
      ⟨by simp, rfl, rfl, rfl, by simp, hL.snap, hL.members, hL.results.mono (by simp)⟩
    rintro ⟨l₁, touched, j⟩ ⟨hj, hs, hc, hres, hsnap, hsw, hm, hr⟩
    dsimp only at hj hs hc hres hsnap hsw hm hr
    unfold engine.update_live_loop0.body
    by_cases h : j.val < added.val.length
    · simp only [(lt_len _ j).2 h, if_true]
      refine rgo (index_eq _ j h) ?_
      refine rgo (x := added.val[j.val]) rfl ?_
      refine rgo (x := (decide (added.val[j.val] ∉ l₁.snap), insert added.val[j.val] l₁.snap)) rfl ?_
      have hra : added.val[j.val] ∈ tq.rows \ l.snap := by
        rw [← Finset.mem_toList, ← hav]; exact List.getElem_mem h
      have hnin : added.val[j.val] ∉ l₁.snap := by
        rw [hsnap, Finset.mem_union, not_or]
        refine ⟨(Finset.mem_sdiff.1 hra).2, fun h' => ?_⟩
        rw [List.mem_toFinset] at h'
        have hnd : added.val.Nodup := by rw [hav]; exact Finset.nodup_toList _
        exact getElem_not_mem_take hnd h h'
      refine (member_spec K I hR { l₁ with snap := insert added.val[j.val] l₁.snap } groups true
        added.val[j.val] touched (by rw [hc]; exact hn) hm.nodup
        (by rw [hc]; exact (hqw _ (Finset.mem_sdiff.1 hra).1).ge)
        (by rw [hc]; exact ha.key (hqw _ (Finset.mem_sdiff.1 hra).1).ge)).bind ?_
      rintro ⟨l₂, touched₂⟩ ⟨k, hk, ht₂, hl₂, hnd₂, hother, hself⟩
      dsimp only at hk ht₂ hl₂ hnd₂ hother hself
      refine (ret_succ j).bind fun j' hj' => ret_ok.2 ?_
      dsimp only
      rw [hl₂]
      dsimp only
      refine ⟨⟨by omega, hs, hc, hres, ?_, ?_, ?_, ?_⟩, by omega⟩
      · rw [hj', hsnap, ← List.take_append_getElem h, List.toFinset_append]
        simp [Finset.union_insert, Finset.insert_union]
      · intro r hr'
        rcases Finset.mem_insert.1 hr' with rfl | hr'
        · exact hqw _ (Finset.mem_sdiff.1 hra).1
        · exact hsw r hr'
      · rw [hc] at hk
        have := hm.move hR.inj (active := true) hk (fun h => by cases h) hnd₂ hother hself
        simpa [moved] using this
      · rw [ht₂]; exact hr.move hother
    · simp only [(lt_len _ j).not.2 h, if_false]
      refine ret_ok.2 ⟨hs, hc, hres, ?_, hsw, hm, hr⟩
      rw [hsnap, List.take_of_length_le (by omega), hav]
      simp
  rintro ⟨l₁, touched₁⟩ ⟨hs₁, hc₁, hres₁, hsnap₁, hsw₁, hm₁, hr₁⟩
  dsimp only at hs₁ hc₁ hres₁ hsnap₁ hsw₁ hm₁ hr₁
  -- the rows that were removed
  refine Ret.bind (p := fun x : engine.Live R × coll.Rows R =>
    x.1.source = l.source ∧ x.1.cols = l.cols ∧ x.1.results = l.results ∧
    x.1.snap = tq.rows ∧ MembersOk cells l.cols.val groups.val x.1.snap x.1.members ∧
    ResultsOk S cells l.cols.val f args groups.val x.1.members l.results x.2) ?_ ?_
  · unfold engine.update_live_loop1
    refine Ret.loop (fun x : engine.Live R × coll.Rows R × Usize =>
      x.2.2.val ≤ removed.val.length ∧
      x.1.source = l.source ∧ x.1.cols = l.cols ∧ x.1.results = l.results ∧
      x.1.snap = (l.snap ∪ (tq.rows \ l.snap)) \ (removed.val.take x.2.2.val).toFinset ∧
      MembersOk cells l.cols.val groups.val x.1.snap x.1.members ∧
      ResultsOk S cells l.cols.val f args groups.val x.1.members l.results x.2.1)
      (fun x => removed.val.length - x.2.2.val) _ ?_
      ⟨by simp, hs₁, hc₁, hres₁, by simp [hsnap₁], hm₁, hr₁⟩
    rintro ⟨l₂, touched, j⟩ ⟨hj, hs, hc, hres, hsnap, hm, hr⟩
    dsimp only at hj hs hc hres hsnap hm hr
    unfold engine.update_live_loop1.body
    by_cases h : j.val < removed.val.length
    · simp only [(lt_len _ j).2 h, if_true]
      refine rgo (index_eq _ j h) ?_
      refine rgo (x := (decide (removed.val[j.val] ∈ l₂.snap), l₂.snap.erase removed.val[j.val])) rfl ?_
      have hrr : removed.val[j.val] ∈ l.snap \ tq.rows := by
        rw [← Finset.mem_toList, ← hrv]; exact List.getElem_mem h
      have hin : removed.val[j.val] ∈ l₂.snap := by
        rw [hsnap, Finset.mem_sdiff]
        refine ⟨Finset.mem_union_left _ (Finset.mem_sdiff.1 hrr).1, fun h' => ?_⟩
        rw [List.mem_toFinset] at h'
        have hnd : removed.val.Nodup := by rw [hrv]; exact Finset.nodup_toList _
        exact getElem_not_mem_take hnd h h'
      refine (member_spec K I hR { l₂ with snap := l₂.snap.erase removed.val[j.val] } groups false
        removed.val[j.val] touched (by rw [hc]; exact hn) hm.nodup
        (by rw [hc]; exact (hL.snap _ (Finset.mem_sdiff.1 hrr).1).ge)
        (by rw [hc]; exact ha.key (hL.snap _ (Finset.mem_sdiff.1 hrr).1).ge)).bind ?_
      rintro ⟨l₃, touched₃⟩ ⟨k, hk, ht₃, hl₃, hnd₃, hother, hself⟩
      dsimp only at hk ht₃ hl₃ hnd₃ hother hself
      refine (ret_succ j).bind fun j' hj' => ret_ok.2 ?_
      dsimp only
      rw [hl₃]
      dsimp only
      refine ⟨⟨by omega, hs, hc, hres, ?_, ?_, ?_⟩, by omega⟩
      · rw [hj', hsnap, ← List.take_append_getElem h, List.toFinset_append]
        ext r
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_union, List.toFinset_cons,
          List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false, not_or]
        tauto
      · rw [hc] at hk
        have := hm.move hR.inj (active := false) hk (fun _ => hin) hnd₃ hother hself
        simpa [moved] using this
      · rw [ht₃]; exact hr.move hother
    · simp only [(lt_len _ j).not.2 h, if_false]
      refine ret_ok.2 ⟨hs, hc, hres, ?_, hm, hr⟩
      rw [hsnap, List.take_of_length_le (by omega), hrv]
      ext r
      simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, Finset.mem_toList]
      tauto
  rintro ⟨l₂, touched₂⟩ ⟨hs₂, hc₂, hres₂, hsnap₂, hm₂, hr₂⟩
  dsimp only at hs₂ hc₂ hres₂ hsnap₂ hm₂ hr₂
  -- the groups that changed are computed again
  refine (rows_to_vec I touched₂).bind fun keys hkv => ?_
  unfold engine.update_live_loop2
  refine Ret.loop (fun x : alloc.vec.Vec (Relation V R) × engine.Live R × Usize =>
    x.2.2.val ≤ keys.val.length ∧ ∃ t', x.1.val = rels.val.set p.val (.Rows t') ∧ Same t t' ∧
      x.2.1.source = l.source ∧ x.2.1.cols = l.cols ∧ x.2.1.snap = tq.rows ∧
      MembersOk cells l.cols.val groups.val tq.rows x.2.1.members ∧
      ResultsOk S cells l.cols.val f args groups.val x.2.1.members x.2.1.results
        (keys.val.drop x.2.2.val).toFinset ∧
      Plain cells t' (resRows cells x.2.1.results)) (fun x => keys.val.length - x.2.2.val) _ ?_ ⟨by simp, t, by rw [hval, set_self ht],
        Same.refl t, hs₂, hc₂, hsnap₂, by rw [← hsnap₂]; exact hm₂,
        by rw [hres₂, hkv]; simpa using hr₂, by rw [hres₂]; exact hL.table⟩
  rintro ⟨rels₃, l₃, k⟩ ⟨hk, t₃, hrels₃, hS₃, hs₃, hc₃, hsnap₃, hm₃, hr₃, hP₃⟩
  dsimp only at hk hrels₃ hS₃ hs₃ hc₃ hsnap₃ hm₃ hr₃ hP₃
  unfold engine.update_live_loop2.body
  by_cases h : k.val < keys.val.length
  · simp only [(lt_len _ k).2 h, if_true]
    refine rgo (index_eq _ k h) ?_
    have ht₃ : rels₃.val[p.val]? = some (.Rows t₃) := by
      rw [hrels₃, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ht).1]
    refine (regroup_spec K I J hR hf ht₃ f args hargs (groups := groups.val) (by rw [hS₃.width]; exact hwd) l₃
      (by rw [hc₃]; exact hn) (by rw [hc₃]; exact hm₃) (by rw [hc₃]; exact hr₃) hP₃
      (by rw [hc₃]; exact ha) (by rw [hc₃]; exact hqw) keys.val[k.val]).bind ?_
    rintro ⟨rels₄, l₄⟩ ⟨t₄, hrels₄, hS₄, hl₄, hm₄, hr₄, hP₄⟩
    dsimp only at hrels₄ hS₄ hl₄ hm₄ hr₄ hP₄
    refine (ret_succ k).bind fun k' hk' => ret_ok.2 ?_
    dsimp only
    refine ⟨⟨by omega, t₄, by rw [hrels₄, hrels₃, List.set_set], hS₃.trans hS₄, ?_, ?_, ?_, ?_, ?_, hP₄⟩, by omega⟩
    · rw [hl₄]; exact hs₃
    · rw [hl₄]; exact hc₃
    · rw [hl₄]; exact hsnap₃
    · rw [← hc₃]; exact hm₄
    · rw [← hc₃]
      refine hr₄.mono ?_
      intro x hx
      rw [hk', List.mem_toFinset]
      rw [Finset.mem_erase, List.mem_toFinset, List.drop_eq_getElem_cons h, List.mem_cons] at hx
      exact hx.2.resolve_left hx.1
  · simp only [(lt_len _ k).not.2 h, if_false]
    refine ret_ok.2 ⟨t₃, hrels₃, hS₃, hs₃, hc₃, hsnap₃, ?_⟩
    rw [List.drop_of_length_le (by omega)] at hr₃
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hP₃⟩
    · rw [hs₃, hc₃]; exact hL.clause
    · rw [hs₃, hc₃]; exact hL.width
    · rw [hs₃]; exact hL.source
    · rw [hsnap₃, hc₃]; exact hqw
    · rw [hsnap₃, hc₃]; exact hm₃
    · rw [hc₃]; simpa using hr₃
end

end EnfflashCore
