/-
  The functions of the engine (`enfflash/core/src/engine.rs`) that work on single tables
  and rows.
-/
import EnfflashCore.TableMeans
import EnfflashCore.World

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.eval enfflash_core.table enfflash_core.engine
open Classical

variable {R V F : Type} {S : Sem V}

theorem index_mut_ret {α : Type} (v : alloc.vec.Vec α) (i : Usize) :
    Ret (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i) fun x =>
      v.val[i.val]? = some x.1 ∧ ∀ y, (x.2 y).val = v.val.set i.val y := by
  by_cases h : i.val < v.val.length
  · rw [index_mut_eq v i h]
    exact ret_ok.2 ⟨List.getElem?_eq_getElem h, fun y => by simp [alloc.vec.Vec.set]⟩
  · rw [alloc.vec.Vec.index_mut_slice_index]
    unfold alloc.vec.Vec.index_mut_usize alloc.vec.Vec.index_usize
    have : v[i.val]? = none := by simpa using h
    rw [this]
    exact (ret_fail (p := fun _ => False)).bind fun _ h => h.elim

theorem table_mut_ret (rels : alloc.vec.Vec (Relation V R)) (p : U32) :
    Ret (engine.table_mut rels p) fun x => rels.val[p.val]? = some (.Rows x.1) ∧
      ∀ t, (x.2 t).val = rels.val.set p.val (.Rows t) := by
  unfold engine.table_mut
  refine rgo (x := UScalar.cast .Usize p) rfl ?_
  refine (index_mut_ret rels _).bind fun x hx => ?_
  obtain ⟨r, back⟩ := x
  rw [cast_val] at hx
  cases r with
  | Rows t => exact ret_ok.2 ⟨hx.1, fun t' => hx.2 _⟩
  | Test a c => exact ret_fail
  | Check f => exact ret_fail

/-! ### Rows -/

/-- The values of the rows. -/
def rowSet (cells : R → List V) (l : List R) : Set (List V) := {x | ∃ r ∈ l, cells r = x}

/-- The values of `xs` in the valuations that satisfy `c`. -/
def rowsC (RI : Paper.Interpretation S.voc) (c : eval.Clause V) (xs : List U32) : Set (List V) :=
  {r | ∃ v ∈ clauseSem RI c, Paper.Val.proj (Voc := S.voc) v xs = some r}

theorem project_spec (K : coll.Key V) (e : Env V) (xs : alloc.vec.Vec U32) :
    Ret (engine.project K e xs) fun o =>
      o.map (·.val) = xs.val.mapM (m := Option) (envVal e) := by
  unfold engine.project engine.project_loop
  refine Ret.vec_loop xs (fun n (out : alloc.vec.Vec V) => xs.val.mapM (m := Option) (envVal e) =
    ((xs.val.drop n).mapM (m := Option) (envVal e)).map (out.val ++ ·)) _ ?_ ?_ ?_
  · intro out i h hI
    unfold engine.project_loop.body
    simp only [(lt_len _ i).2 h, if_true]
    refine rgo (index_eq _ i h) ?_
    refine (env_get_spec K e _).bind ?_
    rintro o rfl
    rw [List.drop_eq_getElem_cons h, List.mapM_cons] at hI
    cases ho : envVal e xs.val[i.val] with
    | none =>
      rw [ho] at hI
      exact ret_ok.2 hI.symm
    | some v =>
      rw [ho] at hI
      refine rgo (x := v) rfl ?_
      refine (ret_push _ _).bind fun out' ho' => ?_
      refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, ?_⟩
      rw [hI, ho']
      cases (xs.val.drop (i.val + 1)).mapM (m := Option) (envVal e) <;> simp
  · intro out i hI h
    unfold engine.project_loop.body
    simp only [(lt_len _ i).not.2 h, if_false]
    refine ret_ok.2 ?_
    show some out.val = _
    rw [hI]; simp
  · simp

section
variable (K : coll.Key V) (I : coll.Tuple R V) (J : coll.Functions F V) {cells : R → List V}
  (hR : Rowlike I cells) {funs : F}
include hR

theorem push_row_spec (out : alloc.vec.Vec R) (o : Option (alloc.vec.Vec V)) :
    Ret (engine.push_row K I out o) fun out' => ∀ x, x ∈ rowSet cells out'.val ↔
      x ∈ rowSet cells out.val ∨ o.map (·.val) = some x := by
  unfold engine.push_row
  cases o with
  | none => exact ret_ok.2 fun x => by simp
  | some row =>
    obtain ⟨r, hr, hc⟩ := hR.make row
    refine rgo hr ?_
    refine (ret_push _ _).mono fun out' h x => ?_
    unfold rowSet
    rw [h]
    simp only [List.mem_append, List.mem_singleton, Set.mem_setOf_eq, or_and_right, exists_or,
      exists_eq_left, hc, Option.map_some, Option.some.injEq]

theorem rows_of_spec (hf : Lawful J funs S) {rels : alloc.vec.Vec (Relation V R)}
    {RI : Paper.Interpretation S.voc} (hrels : RelsOk cells rels.val RI) (c : eval.Clause V)
    (hc : c.guards.val = [] → (Filter.abs S c.filter).fv = ∅) (xs : alloc.vec.Vec U32) :
    Ret (engine.rows_of K I J rels funs c xs) fun out =>
      rowSet cells out.val = rowsC RI c xs.val := by
  unfold engine.rows_of
  refine (clause_spec K I hR hf hrels c hc).bind fun envs he => ?_
  unfold engine.rows_of_loop
  refine Ret.vec_loop envs (fun n (out : alloc.vec.Vec R) => ∀ x, x ∈ rowSet cells out.val ↔
    ∃ e ∈ envs.val.take n, xs.val.mapM (m := Option) (envVal e) = some x) _ ?_ ?_ ?_
  · intro out i h hI
    unfold engine.rows_of_loop.body
    simp only [(lt_len _ i).2 h, if_true]
    refine rgo (index_eq _ i h) ?_
    refine (project_spec K _ xs).bind fun o ho => ?_
    refine (push_row_spec K I hR out o).bind fun out' ho' => ?_
    refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, fun x => ?_⟩
    rw [ho', hI, ho, ← List.take_append_getElem h]
    simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
  · intro out i hI h
    unfold engine.rows_of_loop.body
    simp only [(lt_len _ i).not.2 h, if_false]
    refine ret_ok.2 ?_
    ext x
    rw [hI, List.take_of_length_le le_rfl]
    constructor
    · rintro ⟨e, h, hx⟩; exact ⟨envVal e, (he _).1 ⟨e, h, rfl⟩, hx⟩
    · rintro ⟨v, hv, hx⟩
      obtain ⟨e, h, rfl⟩ := (he v).2 hv
      exact ⟨e, h, hx⟩
  · intro x; simp [rowSet]

theorem remove_all_spec {t : Table V R} {s₀ s : State R} (h : Tab cells t s₀ s)
    (rows : alloc.vec.Vec R) {τ : ℕ} {X : Set (ℕ × List V)} (hm : Means cells t.window τ s X) :
    Ret (engine.remove_all K I t rows) fun t' => ∃ s', Tab cells t' s₀ s' ∧ Same t t' ∧
      Means cells t'.window τ s' (X \ {x | x.2 ∈ rowSet cells rows.val}) := by
  unfold engine.remove_all engine.remove_all_loop
  refine Ret.vec_loop rows (fun n (t' : Table V R) => ∃ s', Tab cells t' s₀ s' ∧ Same t t' ∧
      Means cells t'.window τ s' (X \ {x | x.2 ∈ rowSet cells (rows.val.take n)})) _ ?_ ?_ ?_
  · rintro t₁ i h₁ ⟨s₁, hT, hS, hM⟩
    unfold engine.remove_all_loop.body
    simp only [(lt_len _ i).2 h₁, if_true]
    refine rgo (index_eq _ i h₁) ?_
    refine (tab_remove K I hR hT _ hM).bind ?_
    rintro ⟨b, t₂⟩ ⟨s₂, hT₂, hS₂, hM₂, _⟩
    refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, s₂, hT₂, hS.trans hS₂, ?_⟩
    convert hM₂ using 1
    ext x
    rw [← List.take_append_getElem h₁]
    simp only [rowSet, Set.mem_sdiff, Set.mem_setOf_eq, List.mem_append, List.mem_singleton,
      or_and_right, exists_or, exists_eq_left, not_or, and_assoc, eq_comm]
  · rintro t₁ i ⟨s₁, hI⟩ h₁
    unfold engine.remove_all_loop.body
    simp only [(lt_len _ i).not.2 h₁, if_false]
    rw [List.take_of_length_le le_rfl] at hI
    exact ret_ok.2 ⟨s₁, hI⟩
  · exact ⟨s, h, Same.refl t, by simpa [rowSet] using hm⟩

theorem add_all_spec {t : Table V R} {s₀ s : State R} (h : Tab cells t s₀ s)
    (rows : alloc.vec.Vec R) (hw : ∀ r ∈ rows.val, (cells r).length = t.width.val)
    {τ : ℕ} {X : Set (ℕ × List V)} (hm : Means cells t.window τ s X) :
    Ret (engine.add_all K I t rows) fun t' => ∃ s', Tab cells t' s₀ s' ∧ Same t t' ∧
      Means cells t'.window τ s' (X ∪ {x | x.1 = τ ∧ x.2 ∈ rowSet cells rows.val}) := by
  unfold engine.add_all engine.add_all_loop
  refine Ret.vec_loop rows (fun n (t' : Table V R) => ∃ s', Tab cells t' s₀ s' ∧ Same t t' ∧
      Means cells t'.window τ s' (X ∪ {x | x.1 = τ ∧ x.2 ∈ rowSet cells (rows.val.take n)})) _ ?_ ?_ ?_
  · rintro t₁ i h₁ ⟨s₁, hT, hS, hM⟩
    unfold engine.add_all_loop.body
    simp only [(lt_len _ i).2 h₁, if_true]
    refine rgo (index_eq _ i h₁) ?_
    refine (tab_add K I hR hT _ ((hw _ (List.getElem_mem h₁)).trans (by rw [hS.width])) hM).bind ?_
    rintro ⟨b, t₂⟩ ⟨s₂, hT₂, hS₂, hM₂, _⟩
    refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, s₂, hT₂, hS.trans hS₂, ?_⟩
    convert hM₂ using 1
    ext ⟨k, l⟩
    rw [← List.take_append_getElem h₁]
    simp only [rowSet, Set.mem_union, Set.mem_setOf_eq, List.mem_append, List.mem_singleton,
      or_and_right, exists_or, exists_eq_left, and_or_left, or_assoc, Set.mem_singleton_iff,
      Prod.mk.injEq, eq_comm]
  · rintro t₁ i ⟨s₁, hI⟩ h₁
    unfold engine.add_all_loop.body
    simp only [(lt_len _ i).not.2 h₁, if_false]
    rw [List.take_of_length_le le_rfl] at hI
    exact ret_ok.2 ⟨s₁, hI⟩
  · exact ⟨s, h, Same.refl t, by simpa [rowSet] using hm⟩

end

/-! ### Scheduling definitions -/

theorem mark_spec (dirty : alloc.vec.Vec Bool) (readers : alloc.vec.Vec Usize) :
    Ret (engine.mark dirty readers) fun d => d.val.length = dirty.val.length ∧
      ∀ i : ℕ, d.val[i]? = some true ↔
        dirty.val[i]? = some true ∨ ∃ j ∈ readers.val, j.val = i ∧ i < dirty.val.length := by
  unfold engine.mark engine.mark_loop
  refine Ret.vec_loop readers (fun n (d : alloc.vec.Vec Bool) => d.val.length = dirty.val.length ∧
      ∀ i : ℕ, d.val[i]? = some true ↔
        dirty.val[i]? = some true ∨ ∃ j ∈ readers.val.take n, j.val = i ∧ i < dirty.val.length)
    _ ?_ ?_ ?_
  · rintro d i h ⟨hl, hI⟩
    unfold engine.mark_loop.body
    simp only [(lt_len _ i).2 h, if_true]
    refine rgo (index_eq _ i h) ?_
    refine (index_mut_ret d _).bind ?_
    rintro ⟨b, back⟩ ⟨hb, hback⟩
    dsimp only at hb hback
    refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, ?_, fun k => ?_⟩
    · rw [hback, List.length_set, hl]
    · have hlt := (List.getElem?_eq_some_iff.1 hb).1
      rw [hback, List.getElem?_set, ← List.take_append_getElem h]
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
      rw [← or_assoc, ← hI k]
      by_cases h₁ : readers.val[i.val].val = k
      · rw [if_pos h₁, if_pos hlt]
        subst h₁
        simp [← hl, hlt]
      · rw [if_neg h₁]; simp [h₁]
  · rintro d i hI h
    unfold engine.mark_loop.body
    simp only [(lt_len _ i).not.2 h, if_false]
    rw [List.take_of_length_le le_rfl] at hI
    exact ret_ok.2 hI
  · simp

end EnfflashCore
