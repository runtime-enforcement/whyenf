/-
  Aggregations (`aggregate` in `enfflash/core/src/engine.rs`).
-/
import EnfflashCore.EngineParts

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.eval enfflash_core.table enfflash_core.engine
open Classical

variable {R V F : Type} {S : Sem V}

theorem mapM_some {α β : Type} (f : α → Option β) : ∀ (l : List α) (m : List β),
    l.mapM f = some m ↔ l.map f = m.map some
  | [], m => by cases m <;> simp
  | a :: l, m => by
    rw [List.mapM_cons]
    cases ha : f a with
    | none => cases m <;> simp [ha]
    | some b =>
      cases m with
      | nil => cases h : l.mapM f <;> simp [h]
      | cons c m =>
        have := mapM_some f l m
        cases h : l.mapM f with
        | none => rw [h] at this; simp [ha, h]; intro _ e; exact absurd (this.2 e) (by simp)
        | some m' => rw [h] at this; simp [ha, h, ← this]

theorem mapM_ne_none {α β : Type} (f : α → Option β) : ∀ (l : List α), (∀ x ∈ l, f x ≠ none) → l.mapM f ≠ none
  | [], _, h => by simp at h
  | x :: l, hl, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => exact hl x (by simp) hx
    | some c =>
      cases h' : l.mapM f with
      | none => exact mapM_ne_none f l (fun y hy => hl y (by simp [hy])) h'
      | some m => rw [hx, h'] at h; simp at h

/-! ### Valuations as rows -/

/-- The valuation of `vars` that has the values `cs`. -/
noncomputable def rowVal (vars : List U32) (cs : List V) : Val V :=
  fun x => if x ∈ vars then cs[vars.idxOf x]? else none

theorem rowVal_proj {vars : List U32} {cs : List V} {v : Val V}
    (hd : ∀ x, v x ≠ none → x ∈ vars) (h : vars.mapM (m := Option) v = some cs) :
    rowVal vars cs = v := by
  rw [mapM_some] at h
  funext x
  unfold rowVal
  split_ifs with hx
  · have hi := List.idxOf_lt_length_iff.2 hx
    have := congrArg (·[vars.idxOf x]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem_idxOf hi,
      Option.map_some] at this
    cases hc : cs[vars.idxOf x]? with
    | none => rw [hc] at this; simp at this
    | some c => rw [hc] at this; simp at this; exact this.symm
  · by_contra hne
    exact hx (hd x (fun h => hne h.symm))

theorem slice_index_ret {α : Type} (v : Slice α) (i : Usize) (h : i.val < v.val.length) :
    Ret (Slice.index_usize v i) fun x => v.val[i.val]? = some x := by
  rw [slice_index_eq v i h]; exact ret_ok.2 (List.getElem?_eq_getElem h)

theorem mem_take_succ {α : Type} {l : List α} {i : ℕ} (h : i < l.length) (x : α) :
    x ∈ l.take (i + 1) ↔ x ∈ l.take i ∨ x = l[i] := by
  rw [← List.take_append_getElem h, List.mem_append, List.mem_singleton]

theorem not_mem_take {α : Type} {l : List α} (hn : l.Nodup) {i : ℕ} (h : i < l.length) :
    l[i] ∉ l.take i := by
  intro hm
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hm
  rw [List.getElem_take] at e
  have : j < i := by rw [List.length_take] at hj; omega
  have := (List.Nodup.getElem_inj_iff hn).1 e
  omega

theorem valuation_spec (K : coll.Key V) (vars : alloc.vec.Vec U32) (hn : vars.val.Nodup)
    (cs : Slice V) (hl : vars.val.length ≤ cs.val.length) : Ret (engine.valuation K vars cs) fun e => envVal e = rowVal vars.val cs.val := by
  unfold engine.valuation engine.valuation_loop
  obtain ⟨e₀, he₀, hv₀⟩ := env_new K
  refine rgo he₀ ?_
  refine Ret.vec_loop vars (fun n (e : Env V) => envVal e =
    fun x => if x ∈ vars.val.take n then cs.val[vars.val.idxOf x]? else none) _ ?_ ?_ ?_
  · intro e i h hI
    unfold engine.valuation_loop.body
    simp only [(lt_len _ i).2 h, if_true]
    refine rgo (index_eq _ i h) ?_
    refine (slice_index_ret cs i (h.trans_le hl)).bind fun c hc => ?_
    refine rgo (x := c) rfl ?_
    have hnot := not_mem_take hn h
    refine (env_bind_spec K e _ c (by rw [hI]; simp [hnot])).bind fun e' he' => ?_
    refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, ?_⟩
    rw [he', hI]
    funext x
    by_cases hx : x = vars.val[i.val]
    · subst hx
      rw [Function.update_self, if_pos ((mem_take_succ h _).2 (Or.inr rfl)), hn.idxOf_getElem, hc]
    · rw [Function.update_of_ne hx]
      have := mem_take_succ h x
      by_cases hm : x ∈ vars.val.take i.val
      · rw [if_pos hm, if_pos (this.2 (Or.inl hm))]
      · rw [if_neg hm, if_neg (fun h => (this.1 h).elim hm hx)]
  · intro e i hI h
    unfold engine.valuation_loop.body
    simp only [(lt_len _ i).not.2 h, if_false]
    refine ret_ok.2 ?_
    show envVal e = _
    rw [hI, List.take_of_length_le le_rfl]; rfl
  · rw [hv₀]; funext x; simp

/-! ### Groups -/

/-- The key and the arguments of a row of valuations. -/
noncomputable def keyOf (cells : R → List V) (vars groups : List U32) (r : R) : Option (List V) :=
  groups.mapM (m := Option) (rowVal vars (cells r))
noncomputable def argsOf (S : Sem V) (cells : R → List V) (vars : List U32) (args : eval.Terms V)
    (r : R) : Option (List V) :=
  Paper.Term.evalList (Voc := S.voc) (rowVal vars (cells r)) (Terms.abs S args)

/-- Where the variables of the body have values, the groups and the arguments of the aggregation have. -/
def AggOk (S : Sem V) (vars groups : List U32) (args : eval.Terms V) : Prop :=
  (∀ v : Val V, (∀ x ∈ vars, v x ≠ none) → (∀ x ∈ groups, v x ≠ none) ∧
    Paper.Term.evalList (Voc := S.voc) v (Terms.abs S args) ≠ none) ∧ TermsOk S args

/-- The operator takes as many values as there are arguments, and the program may use it. -/
def OpOk (S : Sem V) (f : U32) (args : eval.Terms V) : Prop :=
  (Terms.abs S args).length = (S.ι' f).1 ∧ S.odom f

theorem rowVal_dom {vars : List U32} {cs : List V} (hl : vars.length ≤ cs.length) :
    ∀ x ∈ vars, rowVal vars cs x ≠ none := by
  intro x hx
  have := (List.idxOf_lt_length_iff.2 hx).trans_le hl
  unfold rowVal
  rw [if_pos hx, List.getElem?_eq_getElem this]; simp

theorem AggOk.args {cells : R → List V} {vars groups : List U32} {args : eval.Terms V} (h : AggOk S vars groups args)
    {r : R} (hl : vars.length ≤ (cells r).length) : argsOf S cells vars args r ≠ none :=
  (h.1 _ (rowVal_dom hl)).2

theorem AggOk.key {cells : R → List V} {vars groups : List U32} {args : eval.Terms V} (h : AggOk S vars groups args)
    {r : R} (hl : vars.length ≤ (cells r).length) : keyOf cells vars groups r ≠ none :=
  mapM_ne_none _ _ (h.1 _ (rowVal_dom hl)).1

/-- `g` groups the arguments of the rows `L` by their keys. -/
structure Grouped (cells : R → List V) (key args : R → Option (List V)) (L : List R)
    (g : List (R × List (alloc.vec.Vec V))) : Prop where
  nodup : (g.map Prod.fst).Nodup
  from_ : ∀ p ∈ g, ∃ r ∈ L, key r = some (cells p.1)
  all : ∀ r ∈ L, ∃ p ∈ g, key r = some (cells p.1)
  vals : ∀ p ∈ g, p.2.map (fun x => some x.val) =
    (L.filter fun r => decide (key r = some (cells p.1))).map args

theorem Grouped.push {cells : R → List V} (hi : Function.Injective cells)
    {key args : R → Option (List V)} {L : List R} {g : List (R × List (alloc.vec.Vec V))}
    (h : Grouped cells key args L g) {r k : R} {x : alloc.vec.Vec V}
    (hk : key r = some (cells k)) (hx : args r = some x.val) :
    Grouped cells key args (L ++ [r]) (if k ∈ g.map Prod.fst then
      g.map fun p => if p.1 = k then (p.1, p.2 ++ [x]) else p else g ++ [(k, [x])]) := by
  have hne : ∀ k', k' ≠ k → key r ≠ some (cells k') := by
    intro k' hne e; rw [hk] at e; exact hne (hi (Option.some.inj e)).symm
  split_ifs with hm
  · have hfst : (g.map fun p => if p.1 = k then (p.1, p.2 ++ [x]) else p).map Prod.fst = g.map Prod.fst := by
      rw [List.map_map]; apply List.map_congr_left; intro p _
      show (if p.1 = k then (p.1, p.2 ++ [x]) else p).1 = p.1
      split_ifs <;> rfl
    have hmem : ∀ p ∈ g, ∃ p' ∈ (g.map fun p => if p.1 = k then (p.1, p.2 ++ [x]) else p), p'.1 = p.1 := by
      intro p hp
      refine ⟨_, List.mem_map_of_mem hp, ?_⟩
      split_ifs <;> rfl
    refine ⟨by rw [hfst]; exact h.nodup, ?_, ?_, ?_⟩
    · intro p' hp'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
      obtain ⟨r', hr', e⟩ := h.from_ p hp
      refine ⟨r', by simp [hr'], ?_⟩
      split_ifs <;> exact e
    · intro r' hr'
      rcases List.mem_append.1 hr' with hr' | hr'
      · obtain ⟨p, hp, e⟩ := h.all r' hr'
        obtain ⟨p', hp', e'⟩ := hmem p hp
        exact ⟨p', hp', by rw [e']; exact e⟩
      · cases List.mem_singleton.1 hr'
        obtain ⟨p, hp, e⟩ := List.mem_map.1 hm
        obtain ⟨p', hp', e'⟩ := hmem p hp
        exact ⟨p', hp', by rw [e', e]; exact hk⟩
    · intro p' hp'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
      by_cases e : p.1 = k
      · rw [if_pos e]
        dsimp only
        rw [List.map_append, h.vals p hp, List.filter_append, List.map_append, e]
        simp [hk, hx]
      · rw [if_neg e, h.vals p hp, List.filter_append, List.map_append]
        simp [hne _ e]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨h.nodup, by simp, ?_⟩
      intro a ha b hb e
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      exact hm (by rw [← hb, ← e]; exact ha)
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨r', hr', e⟩ := h.from_ p hp; exact ⟨r', by simp [hr'], e⟩
      · cases List.mem_singleton.1 hp; exact ⟨r, by simp, hk⟩
    · intro r' hr'
      rcases List.mem_append.1 hr' with hr' | hr'
      · obtain ⟨p, hp, e⟩ := h.all r' hr'; exact ⟨p, by simp [hp], e⟩
      · cases List.mem_singleton.1 hr'; exact ⟨(k, [x]), by simp, hk⟩
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · have : p.1 ≠ k := fun e => hm (e ▸ List.mem_map_of_mem hp)
        rw [h.vals p hp, List.filter_append, List.map_append]
        simp [hne _ this]
      · cases List.mem_singleton.1 hp
        have : L.filter (fun r => decide (key r = some (cells k))) = [] := by
          rw [List.filter_eq_nil_iff]
          intro r' hr' e
          obtain ⟨p, hp, e'⟩ := h.all r' hr'
          rw [of_decide_eq_true e] at e'
          have := hi (Option.some.inj e')
          exact hm (this ▸ List.mem_map_of_mem hp)
        rw [List.filter_append, List.map_append, this]
        simp [hk, hx]

section
variable (K : coll.Key V) (I : coll.Tuple R V) (J : coll.Functions F V) {cells : R → List V}
  (hR : Rowlike I cells) {funs : F} (hf : Lawful J funs S)
include hR

theorem group_spec (hf : Lawful J funs S) (g : coll.Groups R (alloc.vec.Vec V)) (row : R)
    (args : eval.Terms V) (groups vars : alloc.vec.Vec U32) (hn : vars.val.Nodup) {L : List R}
    (h : Grouped cells (keyOf cells vars.val groups.val) (argsOf S cells vars.val args) L g)
    (hlen : vars.val.length ≤ (cells row).length) (ha : AggOk S vars.val groups.val args) :
    Ret (engine.group K I J g funs row args groups vars) fun g' =>
      Grouped cells (keyOf cells vars.val groups.val) (argsOf S cells vars.val args) (L ++ [row]) g' := by
  obtain ⟨cs, hcs, hcv⟩ := hR.rows row
  unfold engine.group
  refine rgo hcs ?_
  refine (valuation_spec K vars hn cs (by rw [hcv]; exact hlen)).bind fun e he => ?_
  rw [hcv] at he
  refine (terms_spec K hf e args ha.2 _).bind ?_
  rintro ⟨b, vals⟩ hb
  cases b with
  | false => exact absurd (by unfold argsOf; rw [← he]; exact hb) (ha.args hlen)
  | true =>
    obtain ⟨l, hl, hv⟩ := hb
    refine rgo (x := ()) (by simp [massert]) ?_
    refine (project_spec K e groups).bind fun o ho => ?_
    cases o with
    | none => exact absurd (by unfold keyOf; rw [← he, ← ho]; rfl) (ha.key hlen)
    | some key =>
      obtain ⟨k, hk, hkc⟩ := hR.make key
      refine rgo hk ?_
      refine ret_ok.2 (h.push hR.inj ?_ ?_)
      · unfold keyOf; rw [← he, ← ho, hkc]; rfl
      · unfold argsOf; rw [← he, hl]; simp at hv; rw [hv]

theorem concat_spec (a : Slice V) (b : alloc.vec.Vec V) :
    Ret (engine.concat K a b) fun out => out.val = a.val ++ b.val := by
  unfold engine.concat
  refine Ret.bind (p := fun o : alloc.vec.Vec V => o.val = a.val) ?_ fun o ho => ?_
  · unfold engine.concat_loop0
    refine Ret.loop (fun x : alloc.vec.Vec V × Usize => x.2.val ≤ a.val.length ∧ x.1.val = a.val.take x.2.val)
      (fun x => a.val.length - x.2.val) _ ?_ (by simp)
    rintro ⟨o, i⟩ ⟨hi, hI⟩
    dsimp only at hi hI
    unfold engine.concat_loop0.body
    by_cases h : i.val < a.val.length
    · simp only [(slice_lt _ i).2 h, if_true]
      refine rgo (slice_index_eq a i h) ?_
      refine rgo (x := a.val[i.val]) rfl ?_
      refine (ret_push _ _).bind fun o' ho' => ?_
      refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
      dsimp only
      rw [ho', hI, hj, List.take_append_getElem h]
    · simp only [(slice_lt _ i).not.2 h, if_false]
      refine ret_ok.2 ?_
      show o.val = _
      rw [hI, List.take_of_length_le (by omega)]
  · unfold engine.concat_loop1
    refine Ret.vec_loop b (fun n (o' : alloc.vec.Vec V) => o'.val = a.val ++ b.val.take n) _ ?_ ?_ ?_
    · intro o' i h hI
      unfold engine.concat_loop1.body
      simp only [(lt_len _ i).2 h, if_true]
      refine rgo (index_eq _ i h) ?_
      refine rgo (x := b.val[i.val]) rfl ?_
      refine (ret_push _ _).bind fun o'' ho' => ?_
      refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, ?_⟩
      rw [ho', hI, ← List.take_append_getElem h, List.append_assoc]
    · intro o' i hI h
      unfold engine.concat_loop1.body
      simp only [(lt_len _ i).not.2 h, if_false]
      refine ret_ok.2 ?_
      show o'.val = _
      rw [hI, List.take_of_length_le le_rfl]
    · rw [ho]; simp

theorem append_results_spec (out : alloc.vec.Vec R) (key : R)
    (results : alloc.vec.Vec (alloc.vec.Vec V)) :
    Ret (engine.append_results K I out key results) fun out' => ∀ x, x ∈ rowSet cells out'.val ↔
      x ∈ rowSet cells out.val ∨ ∃ r ∈ results.val, x = cells key ++ r.val := by
  unfold engine.append_results engine.append_results_loop
  refine Ret.vec_loop results (fun n (out' : alloc.vec.Vec R) => ∀ x, x ∈ rowSet cells out'.val ↔
      x ∈ rowSet cells out.val ∨ ∃ r ∈ results.val.take n, x = cells key ++ r.val) _ ?_ ?_ ?_
  · intro o i h hI
    unfold engine.append_results_loop.body
    simp only [(lt_len _ i).2 h, if_true]
    obtain ⟨cs, hcs, hcv⟩ := hR.rows key
    refine rgo hcs ?_
    refine rgo (index_eq _ i h) ?_
    refine (concat_spec K I hR cs _).bind fun v hv => ?_
    obtain ⟨r, hr, hrc⟩ := hR.make v
    refine rgo hr ?_
    refine (ret_push _ _).bind fun o' ho' => ?_
    refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, fun x => ?_⟩
    have : x ∈ rowSet cells o'.val ↔ x ∈ rowSet cells o.val ∨ x = cells key ++ results.val[i.val].val := by
      unfold rowSet
      rw [ho']
      simp only [List.mem_append, List.mem_singleton, Set.mem_setOf_eq, or_and_right, exists_or,
        exists_eq_left, hrc, hv, hcv]
      exact or_congr_right eq_comm
    rw [this, hI, or_assoc]
    refine or_congr_right ?_
    constructor
    · rintro (⟨r, hr, e⟩ | e)
      · exact ⟨r, (mem_take_succ h _).2 (Or.inl hr), e⟩
      · exact ⟨_, (mem_take_succ h _).2 (Or.inr rfl), e⟩
    · rintro ⟨r, hr, e⟩
      rcases (mem_take_succ h _).1 hr with hr | rfl
      · exact Or.inl ⟨r, hr, e⟩
      · exact Or.inr e
  · intro o i hI h
    unfold engine.append_results_loop.body
    simp only [(lt_len _ i).not.2 h, if_false]
    refine ret_ok.2 ?_
    rw [List.take_of_length_le le_rfl] at hI
    exact hI
  · intro x; simp

end

/-! ### The value of an aggregation -/

/-- The rows of an aggregation (as in `Paper.Eval`). -/
def aggC (RI : Paper.Interpretation S.voc) (f : U32) (args : eval.Terms V) (groups : List U32)
    (body : eval.Clause V) : Set (List V) :=
  {row | ∃ vb ∈ clauseSem RI body, ∃ gv, Paper.Val.proj (Voc := S.voc) vb groups = some gv ∧
    let grp := {v | v ∈ clauseSem RI body ∧ groups.map v = groups.map vb}
    ∃ hfin : grp.Finite, ∃ M : Multiset (Fin (S.ι' f).1 → V),
      M.map some = hfin.toFinset.val.map (fun v =>
        (Paper.Term.evalList (Voc := S.voc) v (Terms.abs S args)).bind (Paper.toVec _)) ∧
      ∃ w ∈ S.ωhat f M, row = gv ++ List.ofFn w}

/-- The variables of the body of an aggregation are `vars`. -/
def BodyOk (S : Sem V) (vars : List U32) (body : eval.Clause V) : Prop :=
  vars.Nodup ∧ ∀ (RI : Paper.Interpretation S.voc), ∀ v ∈ clauseSem RI body, ∀ x,
    (v x ≠ none ↔ x ∈ vars)

theorem map_some_inj {α : Type} {M M' : Multiset α} (h : M.map some = M'.map some) : M = M' :=
  Multiset.map_injective (Option.some_injective α) h

/-- The groups of the valuations are the groups of their rows. -/
theorem group_vals {cells : R → List V} {RI : Paper.Interpretation S.voc} {vars groups : List U32}
    {body : eval.Clause V} (hi : Function.Injective cells) (hb : BodyOk S vars body)
    {L : List R} (hL : L.Nodup) (hrows : rowSet cells L = rowsC RI body vars)
    {vb : Val V} {gv : List V}
    (hg : Paper.Val.proj (Voc := S.voc) vb groups = some gv) :
    ∃ hfin : {v | v ∈ clauseSem RI body ∧ groups.map v = groups.map vb}.Finite,
      hfin.toFinset.val = ↑((L.filter fun r => decide (keyOf cells vars groups r = some gv)).map
        fun r => rowVal vars (cells r)) := by
  have hgm : groups.map vb = gv.map some := (mapM_some _ _ _).1 hg
  have hmem : ∀ r ∈ L, rowVal vars (cells r) ∈ clauseSem RI body ∧
      vars.mapM (m := Option) (rowVal vars (cells r)) = some (cells r) := by
    intro r hr
    have : cells r ∈ rowsC RI body vars := by rw [← hrows]; exact ⟨r, hr, rfl⟩
    obtain ⟨v, hv, hp⟩ := this
    rw [rowVal_proj (fun x => (hb.2 RI v hv x).1) hp]; exact ⟨hv, hp⟩
  have hset : ∀ v, v ∈ ((L.filter fun r => decide (keyOf cells vars groups r = some gv)).map
      fun r => rowVal vars (cells r)) ↔ v ∈ clauseSem RI body ∧ groups.map v = groups.map vb := by
    intro v
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨r, ⟨hr, hk⟩, rfl⟩
      exact ⟨(hmem r hr).1, ((mapM_some _ _ _).1 hk).trans hgm.symm⟩
    · rintro ⟨hv, hk⟩
      have : ∃ cs, vars.mapM (m := Option) v = some cs := by
        cases h : vars.mapM (m := Option) v with
        | some cs => exact ⟨cs, rfl⟩
        | none => exact absurd h (mapM_ne_none v vars fun x => (hb.2 RI v hv x).2)
      obtain ⟨cs, hcs⟩ := this
      have : cs ∈ rowSet cells L := by rw [hrows]; exact ⟨v, hv, hcs⟩
      obtain ⟨r, hr, rfl⟩ := this
      have he := rowVal_proj (fun x => (hb.2 RI v hv x).1) hcs
      refine ⟨r, ⟨hr, ?_⟩, he⟩
      unfold keyOf; rw [he, mapM_some, hk, hgm]
  have hfin : {v | v ∈ clauseSem RI body ∧ groups.map v = groups.map vb}.Finite :=
    ((List.finite_toSet _).subset fun v hv => (hset v).2 hv)
  refine ⟨hfin, ?_⟩
  refine (Multiset.Nodup.ext hfin.toFinset.nodup ?_).2 fun v => ?_
  · refine Multiset.coe_nodup.2 ?_
    refine List.Nodup.map_on ?_ (hL.filter _)
    intro r hr r' hr' e
    have h₁ := (hmem r (List.mem_filter.1 hr).1).2
    have h₂ := (hmem r' (List.mem_filter.1 hr').1).2
    rw [e, h₂] at h₁
    exact (hi (Option.some.inj h₁)).symm
  · rw [Finset.mem_val, Set.Finite.mem_toFinset, Multiset.mem_coe, hset]; rfl

theorem evalList_length (v : Paper.Val S.voc) : ∀ (ts : List (Paper.Term S.voc)) (l : List V),
    Paper.Term.evalList (Voc := S.voc) v ts = some l → l.length = ts.length
  | [], l, h => by cases h; rfl
  | t :: ts, l, h => by
    rw [Paper.Term.evalList] at h
    cases ht : Paper.Term.eval (Voc := S.voc) v t with
    | none => rw [ht] at h; cases h
    | some d =>
      cases hl : Paper.Term.evalList (Voc := S.voc) v ts with
      | none => rw [ht, hl] at h; cases h
      | some m =>
        rw [ht, hl] at h
        cases h
        rw [List.length_cons, List.length_cons, evalList_length v ts m hl]

section
variable (K : coll.Key V) (I : coll.Tuple R V) (J : coll.Functions F V) {cells : R → List V}
  (hR : Rowlike I cells) {funs : F}
include hR

theorem aggregate_spec (hf : Lawful J funs S) {rels : alloc.vec.Vec (Relation V R)}
    {RI : Paper.Interpretation S.voc} (hrels : RelsOk cells rels.val RI) (f : U32)
    (args : eval.Terms V) (hargs : OpOk S f args)
    (groups vars : alloc.vec.Vec U32) (body : eval.Clause V)
    (hc : body.guards.val = [] → (Filter.abs S body.filter).fv = ∅)
    (hb : BodyOk S vars.val body) (hr : ReadsOk S rels.val rels.val.length body)
    (ha : AggOk S vars.val groups.val args) :
    Ret (engine.aggregate K I J rels funs f args groups vars body) fun out =>
      rowSet cells out.val = aggC RI f args groups.val body := by
  unfold engine.aggregate
  refine (rows_of_spec K I J hR hf hrels body hc hr vars).bind fun all hall => ?_
  refine rgo (x := ∅) rfl ?_
  refine rgo (x := []) rfl ?_
  set key := keyOf cells vars.val groups.val with hkey
  set ar := argsOf S cells vars.val args with har
  -- grouping
  refine Ret.bind (p := fun g : coll.Groups R (alloc.vec.Vec V) => ∃ L : List R, L.Nodup ∧
    rowSet cells L = rowSet cells all.val ∧ Grouped cells key ar L g) ?_ ?_
  · unfold engine.aggregate_loop0
    refine Ret.loop (fun x : coll.Rows R × coll.Groups R (alloc.vec.Vec V) × Usize =>
      x.2.2.val ≤ all.val.length ∧ ∃ L : List R, L.Nodup ∧ (∀ r, r ∈ L ↔ r ∈ all.val.take x.2.2.val) ∧
        (∀ r, r ∈ x.1 ↔ r ∈ L) ∧ Grouped cells key ar L x.2.1) (fun x => all.val.length - x.2.2.val) _ ?_ ?_
    · rintro ⟨seen, g, i⟩ ⟨hi, L, hn, hL, hs, hg⟩
      dsimp only at hi hL hs hg
      unfold engine.aggregate_loop0.body
      by_cases h : i.val < all.val.length
      · simp only [(lt_len _ i).2 h, if_true]
        refine rgo (index_eq _ i h) ?_
        refine rgo (x := all.val[i.val]) rfl ?_
        refine rgo (x := (decide (all.val[i.val] ∉ seen), Insert.insert all.val[i.val] seen)) rfl ?_
        by_cases hm : all.val[i.val] ∈ seen
        · refine rgo (x := g) (by simp [hm]) ?_
          refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨⟨by dsimp only; omega, L, hn, ?_, ?_, hg⟩,
            by dsimp only; omega⟩
          · intro r
            dsimp only
            rw [hj, mem_take_succ h, hL]
            constructor
            · exact Or.inl
            · rintro (h' | rfl)
              · exact h'
              · exact (hL _).1 ((hs _).1 hm)
          · intro r
            dsimp only
            rw [Finset.insert_eq_of_mem hm]; exact hs r
        · refine Ret.bind (p := fun g' => Grouped cells key ar (L ++ [all.val[i.val]]) g') ?_ ?_
          · refine rgo_if (fun _ => ?_) (fun hn => absurd (by simpa using hm) hn)
            have hin : cells all.val[i.val] ∈ rowsC RI body vars.val := by
              rw [← hall]; exact ⟨_, List.getElem_mem h, rfl⟩
            obtain ⟨v, hv, hp⟩ := hin
            have := congrArg List.length ((mapM_some _ _ _).1 hp)
            simp only [List.length_map] at this
            exact group_spec K I J hR hf g _ args groups vars hb.1 hg this.le ha
          · intro g' hg'
            refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨⟨by dsimp only; omega, L ++ [all.val[i.val]],
              ?_, ?_, ?_, hg'⟩, by dsimp only; omega⟩
            · rw [List.nodup_append]
              refine ⟨hn, by simp, ?_⟩
              rintro a ha b hb' rfl
              exact hm ((hs _).2 (List.mem_singleton.1 hb' ▸ ha))
            · intro r
              dsimp only
              rw [hj, mem_take_succ h, List.mem_append, List.mem_singleton, hL]
            · intro r
              dsimp only
              rw [Finset.mem_insert, List.mem_append, List.mem_singleton, hs, or_comm]
      · simp only [(lt_len _ i).not.2 h, if_false]
        refine ret_ok.2 ⟨L, hn, ?_, hg⟩
        ext x
        unfold rowSet
        simp only [Set.mem_setOf_eq, hL]
        rw [List.take_of_length_le (by omega)]
    · exact ⟨by simp, [], by simp, by simp, by simp, ⟨by simp, by simp, by simp, by simp⟩⟩
  · rintro g ⟨L, hn, hL, hg⟩
    have hrows : rowSet cells L = rowsC RI body vars.val := hL.trans hall
    -- the results of a group
    have hgroup : ∀ p ∈ g, ∃ vb ∈ clauseSem RI body,
        Paper.Val.proj (Voc := S.voc) vb groups.val = some (cells p.1) := by
      intro p hp
      obtain ⟨r, hr, hk⟩ := hg.from_ p hp
      have : cells r ∈ rowsC RI body vars.val := by rw [← hrows]; exact ⟨r, hr, rfl⟩
      obtain ⟨v, hv, hp'⟩ := this
      refine ⟨v, hv, ?_⟩
      rw [hkey] at hk
      unfold keyOf at hk
      rw [rowVal_proj (fun x => (hb.2 RI v hv x).1) hp'] at hk
      exact hk
    have hvals : ∀ p ∈ g, ∃ M : Multiset (Fin (S.ι' f).1 → V),
        M.map some = ((p.2.map fun x => Paper.toVec (S.ι' f).1 x.val : List _) : Multiset _) := by
      intro p hp
      have hlen : ∀ x ∈ p.2, x.val.length = (S.ι' f).1 := by
        intro x hx
        have : some x.val ∈ p.2.map (fun x => some x.val) := List.mem_map.2 ⟨x, hx, rfl⟩
        rw [hg.vals p hp] at this
        obtain ⟨r, _, e⟩ := List.mem_map.1 this
        exact (evalList_length _ _ _ e).trans hargs.1
      refine ⟨((p.2.attach.map fun x => fun i : Fin (S.ι' f).1 =>
        x.1.val[i.1]'(by rw [hlen x.1 x.2]; exact i.2) : List _) : Multiset _), ?_⟩
      rw [Multiset.map_coe, List.map_map]
      congr 1
      conv_rhs => rw [← List.attach_map_subtype_val p.2]
      rw [List.map_map]
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp, Paper.toVec]
      rw [dif_pos (hlen x.1 x.2)]
    have hspec : ∀ p ∈ g, ∀ M : Multiset (Fin (S.ι' f).1 → V),
        M.map some = ((p.2.map fun x => Paper.toVec (S.ι' f).1 x.val : List _) : Multiset _) →
        ∀ vb, Paper.Val.proj (Voc := S.voc) vb groups.val = some (cells p.1) →
        ∃ hfin : {v | v ∈ clauseSem RI body ∧ groups.val.map v = groups.val.map vb}.Finite,
          M.map some = hfin.toFinset.val.map (fun v =>
            (Paper.Term.evalList (Voc := S.voc) v (Terms.abs S args)).bind (Paper.toVec _)) := by
      intro p hp M hM vb hvb
      obtain ⟨hfin, he⟩ := group_vals hR.inj hb hn hrows hvb
      refine ⟨hfin, ?_⟩
      rw [he, hM, Multiset.map_coe, List.map_map]
      congr 1
      have := congrArg (List.map fun o : Option (List V) => o.bind (Paper.toVec (S.ι' f).1)) (hg.vals p hp)
      rw [List.map_map, List.map_map] at this
      exact this
    unfold engine.aggregate_loop1
    refine Ret.loop (fun x : coll.Groups R (alloc.vec.Vec V) × alloc.vec.Vec R =>
      (∀ p ∈ x.1, p ∈ g) ∧ ∀ row, row ∈ aggC RI f args groups.val body ↔
        row ∈ rowSet cells x.2.val ∨ ∃ p ∈ x.1, ∃ M : Multiset (Fin (S.ι' f).1 → V),
          M.map some = ((p.2.map fun x => Paper.toVec (S.ι' f).1 x.val : List _) : Multiset _) ∧
          ∃ w ∈ S.ωhat f M, row = cells p.1 ++ List.ofFn w) (fun x => x.1.length) _ ?_ ?_
    · rintro ⟨g', out⟩ ⟨hsub, hI⟩
      dsimp only at hsub hI
      unfold engine.aggregate_loop1.body
      cases g' with
      | nil =>
        refine rgo (x := (none, [])) rfl (ret_ok.2 ?_)
        ext row
        rw [hI]; simp
      | cons p g' =>
        obtain ⟨k, xs⟩ := p
        by_cases hlen : xs.length ≤ Usize.max
        · refine rgo (x := (some (k, alloc.vec.Vec.from xs hlen), g')) (by
            unfold coll.Groups.next; exact dif_pos hlen) ?_
          obtain ⟨M, hM⟩ := hvals (k, xs) (hsub _ List.mem_cons_self)
          have hval : (alloc.vec.Vec.from xs hlen).val = xs := by simp
          refine (hf.aggregate f _ M hargs.2 (by rw [hval]; exact hM)).bind fun res hres => ?_
          refine (append_results_spec K I hR out k res).bind fun out' ho' => ret_ok.2
            ⟨⟨fun p hp => hsub p (by simp [hp]), fun row => ?_⟩, by simp⟩
          rw [hI, ho', or_assoc]
          refine or_congr_right ?_
          constructor
          · rintro ⟨p, hp, M', hM', w, hw, e⟩
            rcases List.mem_cons.1 hp with rfl | hp
            · have : M' = M := map_some_inj (hM'.trans hM.symm)
              subst this
              obtain ⟨r, hr, hrv⟩ := (hres (List.ofFn w)).2 ⟨w, hw, rfl⟩
              exact Or.inl ⟨r, hr, by rw [hrv]; exact e⟩
            · exact Or.inr ⟨p, hp, M', hM', w, hw, e⟩
          · rintro (⟨r, hr, e⟩ | ⟨p, hp, h⟩)
            · obtain ⟨w, hw, hrw⟩ := (hres r.val).1 ⟨r, hr, rfl⟩
              exact ⟨_, List.mem_cons_self, M, hM, w, hw, by rw [← hrw]; exact e⟩
            · exact ⟨p, List.mem_cons_of_mem _ hp, h⟩
        · have : coll.Groups.next I.KeyInst ((k, xs) :: g') = fail .maximumSizeExceeded := by
            unfold coll.Groups.next; exact dif_neg hlen
          exact (show Ret (coll.Groups.next I.KeyInst ((k, xs) :: g')) fun _ => False by
            rw [this]; exact ret_fail).bind fun _ h => h.elim
    · refine ⟨fun _ h => h, fun row => ?_⟩
      dsimp only
      constructor
      · rintro ⟨vb, hvb, gv, hgv, hfin, M, hM, w, hw, e⟩
        right
        -- the group of `vb`
        have hfin' := hfin
        obtain ⟨_, he⟩ := group_vals hR.inj hb hn hrows hgv
        have hmem : vb ∈ hfin.toFinset.val := by
          rw [Finset.mem_val, Set.Finite.mem_toFinset]; exact ⟨hvb, rfl⟩
        rw [he] at hmem
        obtain ⟨r, hr, _⟩ := List.mem_map.1 (Multiset.mem_coe.1 hmem)
        obtain ⟨hr, hk⟩ := List.mem_filter.1 hr
        obtain ⟨p, hp, hk'⟩ := hg.all r hr
        have hgp : gv = cells p.1 := by
          have := of_decide_eq_true hk
          exact (Option.some.inj (hk'.symm.trans this)).symm
        subst hgp
        obtain ⟨M', hM'⟩ := hvals p hp
        obtain ⟨_, h₂⟩ := hspec p hp M' hM' vb hgv
        have : M = M' := map_some_inj (hM.trans h₂.symm)
        subst this
        exact ⟨p, hp, M, hM', w, hw, e⟩
      · rintro (⟨r, hr, _⟩ | ⟨p, hp, M, hM, w, hw, e⟩)
        · simp at hr
        · obtain ⟨vb, hvb, hgv⟩ := hgroup p hp
          obtain ⟨hfin, h₂⟩ := hspec p hp M hM vb hgv
          exact ⟨vb, hvb, _, hgv, hfin, M, h₂, w, hw, e⟩

end

end EnfflashCore
