/-
  **The order of the columns of an aggregation** (`aggOrder`, which the loader checks): column `k`
  is the group or result at place `o[k]`, and `o` is a permutation (`aggOrder_valid`). So a row
  in the order of the columns is one in the engine's order, `groups ++ results`, permuted by
  `ordFn` (`agg_cols`).
-/
import Proof.Compiler.Order

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof

theorem nodup_eraseDups : ∀ l : List ℕ, l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: rest => by
    rw [List.eraseDups_cons]
    refine List.nodup_cons.2 ⟨fun h => ?_, nodup_eraseDups _⟩
    have := (List.mem_filter.1 (List.mem_eraseDups.1 h)).2
    simp at this
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- A list without duplicates of `m` numbers below `m` has all of them. -/
theorem all_of_nodup {l : List ℕ} {m : ℕ} (hn : l.Nodup) (hlt : ∀ x ∈ l, x < m) (hlen : l.length = m) :
    ∀ j < m, j ∈ l := by
  have hsub : l.toFinset ⊆ Finset.range m := fun x hx => Finset.mem_range.2 (hlt x (List.mem_toFinset.1 hx))
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [List.toFinset_card_of_nodup hn, hlen, Finset.card_range])
  intro j hj
  have : j ∈ l.toFinset := by rw [heq]; exact Finset.mem_range.2 hj
  exact List.mem_toFinset.1 this

/-- **What `aggOrder` gives**: one place per column, that of its name among the groups and the
    results, and all the places. -/
theorem aggOrder_spec {nm : String} {columns : List (String × Efc.Ty)} {groups : List String}
    {results : List (String × Efc.Ty)} {o : List ℕ}
    (h : Load.aggOrder nm columns groups results = .ok o) :
    List.Forall₂ (fun (c : String × Efc.Ty) k => (groups ++ results.map (·.1))[k]? = some c.1) columns o ∧
      o.eraseDups.length = groups.length + results.length := by
  unfold Load.aggOrder at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i order hord
  split at h
  · cases h
  rename_i hlen
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  refine ⟨?_, by simpa using hlen⟩
  refine (mapM_forall2 _ hord).imp fun c k hk => ?_
  obtain ⟨cn, ct⟩ := c
  simp only at hk
  split at hk
  · rename_i i hi
    simp only [pure, Except.pure, Except.ok.injEq] at hk
    subst hk
    obtain ⟨hlt, heq, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
    rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
    simpa using heq
  · split at hk
    · rename_i i hi
      simp only [pure, Except.pure, Except.ok.injEq] at hk
      subst hk
      obtain ⟨hlt, heq, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map,
        List.getElem?_eq_getElem hlt]
      simpa using heq
    · cases hk

/-- **The order is a permutation** of the places of the groups and results, when there are as
    many columns. -/
theorem aggOrder_valid {nm : String} {columns : List (String × Efc.Ty)} {groups : List String}
    {results : List (String × Efc.Ty)} {o : List ℕ}
    (h : Load.aggOrder nm columns groups results = .ok o)
    (hlen : columns.length = groups.length + results.length) :
    ValidOrd o (groups.length + results.length) := by
  obtain ⟨hf, hd⟩ := aggOrder_spec h
  have hol : o.length = groups.length + results.length := by rw [← hf.length_eq, hlen]
  refine ⟨hol, fun j hj => ?_⟩
  have hlt : ∀ x ∈ o.eraseDups, x < groups.length + results.length := by
    intro x hx
    obtain ⟨c, -, hc⟩ := forall₂_mem_right hf (List.mem_eraseDups.1 hx)
    have := (List.getElem?_eq_some_iff.1 hc).1
    simpa using this
  exact List.mem_eraseDups.1 (all_of_nodup (nodup_eraseDups o) hlt hd j hj)

/-- **A row in the order of the columns is one in the order `groups ++ results`, permuted.** -/
theorem agg_cols {α : Type} [Inhabited α] {nm : String} {columns : List (String × Efc.Ty)}
    {groups : List String} {results : List (String × Efc.Ty)} {o : List ℕ}
    (h : Load.aggOrder nm columns groups results = .ok o)
    (hlen : columns.length = groups.length + results.length)
    (w : String → Option α) (ds : List α) (hds : ds.length = columns.length) :
    columns.map (fun c => w c.1) = ds.map some ↔
      (groups ++ results.map (·.1)).map w = (ordFn (some o) ds).map some := by
  obtain ⟨hf, -⟩ := aggOrder_spec h
  have hv := aggOrder_valid h hlen
  have hnd := hv.nodup
  set G := groups ++ results.map (·.1) with hG
  have hGl : G.length = groups.length + results.length := by simp [hG]
  have hol : o.length = columns.length := hf.length_eq.symm
  -- column `k` is the group or result at place `o[k]`
  have hplace : ∀ k (hk : k < columns.length), ∃ hk' : o[k]'(by omega) < G.length,
      G[o[k]'(by omega)] = columns[k].1 := by
    intro k hk
    have := (List.forall₂_iff_get.1 hf).2 k hk (by omega)
    simp only [List.get_eq_getElem] at this
    obtain ⟨hk', he⟩ := List.getElem?_eq_some_iff.1 this
    exact ⟨hk', he⟩
  have hordFn : (ordFn (some o) ds).length = G.length := by rw [ordFn_length, hds, ← hol, hv.1, hGl]
  constructor
  · intro hc
    refine List.ext_getElem (by simp [hordFn]) fun j hj1 hj2 => ?_
    simp only [List.getElem_map] at hj1 ⊢
    have hjm : j < groups.length + results.length := by
      have := hj1; simp only [List.length_map, hGl] at this; omega
    have hk : o.idxOf j < columns.length := by rw [← hol]; exact List.idxOf_lt_length_of_mem (hv.2 j hjm)
    obtain ⟨hk', he⟩ := hplace _ hk
    have hoj : o[o.idxOf j]'(by omega) = j := List.getElem_idxOf _
    simp only [hoj] at he
    rw [he]
    have hcj := congrArg (·[o.idxOf j]?) hc
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some] at hcj
    rw [List.getElem?_eq_getElem (by omega : o.idxOf j < ds.length), Option.map_some] at hcj
    simp only [Option.some.injEq] at hcj
    rw [hcj]
    simp only [ordFn, List.getElem_map, List.getElem_range]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : o.idxOf j < ds.length)]
    rfl
  · intro hc
    refine List.ext_getElem (by simp [hds]) fun k hk1 hk2 => ?_
    simp only [List.length_map] at hk1
    simp only [List.getElem_map]
    obtain ⟨hk', he⟩ := hplace k hk1
    rw [← he]
    have hcj := congrArg (·[o[k]'(by omega)]?) hc
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk', Option.map_some] at hcj
    rw [List.getElem?_eq_getElem (by omega : o[k]'(by omega) < (ordFn (some o) ds).length), Option.map_some] at hcj
    simp only [Option.some.injEq] at hcj
    rw [hcj]
    simp only [ordFn, List.getElem_map, List.getElem_range]
    have hidx : o.idxOf (o[k]'(by omega)) = k := List.Nodup.idxOf_getElem hnd k (by omega)
    rw [List.getElem!_eq_getElem?_getD, hidx, List.getElem?_eq_getElem (by omega : k < ds.length)]
    rfl

end EnfflashVerified
