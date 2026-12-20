/-
  Tables (`enfflash/core/src/table.rs`): finding the rows with given values.
-/
import EnfflashCore.TableOps

set_option linter.unusedSimpArgs false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow Model
open enfflash_core enfflash_core.table
open Classical

variable {R V : Type}

/-- The row `row` satisfies each constraint `(i, v)`: its value in column `i` is `v`. -/
def Matches (row : List V) (constraints : List (Usize × V)) : Prop :=
  ∀ c ∈ constraints, row[c.1.val]? = some c.2

theorem slice_index_eq {α : Type} (s : Slice α) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  unfold Slice.index_usize; simp [h]

theorem slice_lt {α : Type} (s : Slice α) (i : Usize) : i < Slice.len s ↔ i.val < s.val.length := by
  constructor <;> intro h <;> scalar_tac

section
variable (K : coll.Key V) (I : coll.Tuple R V) {cells : R → List V} (hC : Cells I cells)
include hC

/-- `matches` tells whether a row satisfies the constraints. -/
theorem matches_spec (r : R) (cs : Slice (Usize × V)) :
    Table.matches K I r cs ⦃ b => b = true ↔ Matches (cells r) cs.val ⦄ := by
  obtain ⟨c, hc, hcv⟩ := hC r
  unfold Table.matches
  refine go hc ?_
  rw [← hcv]
  unfold Table.matches_loop
  refine loop.spec_decr_nat (fun i : Usize => cs.val.length - i.val)
    (fun i : Usize => Matches c.val (cs.val.take i.val)) _ _ _ ?_ ?_
  · intro i hi
    unfold Table.matches_loop.body
    by_cases h : i.val < cs.val.length
    · refine go_if ((slice_lt cs i).2 h) ?_
      refine go (slice_index_eq cs i h) ?_
      have hmem : cs.val[i.val] ∈ cs.val := List.getElem_mem h
      generalize hx : cs.val[i.val] = x at hmem ⊢
      obtain ⟨col, v⟩ := x
      by_cases hcol : col.val < c.val.length
      · refine go_else (by scalar_tac) ?_
        refine go (slice_index_eq c col hcol) ?_
        refine go (x := decide (c.val[col.val] = v)) rfl ?_
        by_cases hv : c.val[col.val] = v
        · refine go_if (by simpa using hv) ?_
          refine WP.spec_bind (succ_spec i h cs.property) ?_
          intro j hj
          refine (WP.spec_ok _).2 ⟨?_, by omega⟩
          rw [hj, ← List.take_append_getElem h, hx]
          intro c' hc'
          rcases List.mem_append.1 hc' with h' | h'
          · exact hi c' h'
          · rw [List.mem_singleton] at h'; subst h'
            dsimp only
            rw [List.getElem?_eq_getElem hcol, hv]
        · refine go_else (by simpa using hv) ?_
          refine (WP.spec_ok _).2 ?_
          simp only [Bool.false_eq_true, false_iff]
          intro hm
          have := hm _ hmem
          dsimp only at this
          rw [List.getElem?_eq_getElem hcol] at this
          exact hv (Option.some.inj this)
      · refine go_if (by scalar_tac) ?_
        refine (WP.spec_ok _).2 ?_
        simp only [Bool.false_eq_true, false_iff]
        intro hm
        have := hm _ hmem
        dsimp only at this
        rw [List.getElem?_eq_none (by omega)] at this
        cases this
    · refine go_else ((slice_lt cs i).not.2 h) ?_
      refine (WP.spec_ok _).2 ?_
      rw [List.take_of_length_le (by omega)] at hi
      simpa using hi
  · intro c' hc'; simp at hc'

omit hC in
theorem bucket_eq (t : Table V R) {S : Finset R} {seen : List (Set R)}
    (h : RowsOk cells t S seen) (hne : t.index.val ≠ []) (c : Usize × V) :
    Table.bucket K I t c = ok (if having cells ↑S c.1.val c.2 = ∅ then none
      else some (having cells ↑S c.1.val c.2)) := by
  obtain ⟨col, v⟩ := c
  have hix : Indexes cells ↑S t.width.val t.index.val := h.index.resolve_left hne
  unfold Table.bucket
  by_cases hc : col.val < t.index.val.length
  · have hb := hix.2 col.val _ (List.getElem?_eq_getElem hc) v
    have hg := index_eq t.index col hc
    rw [alloc.vec.Vec.index_slice_index] at hg
    simp [hc, hg, coll.Buckets.get, hb]
  · have : having cells ↑S col.val v = ∅ := by
      ext r
      simp only [having, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hr
      rw [List.getElem?_eq_none (by rw [h.width r (by simpa using hr), ← hix.1]; omega)]
      simp
    have hc' : ¬ col.val < t.index.val.length := hc
    simp [this]
    exact fun h => absurd h hc'

omit hC in
theorem no_match {S : Finset R} {cs : List (Usize × V)} {c : Usize × V} (hc : c ∈ cs)
    (h : having cells ↑S c.1.val c.2 = ∅) : ∀ r ∈ S, ¬ Matches (cells r) cs := by
  intro r hr hm
  have : r ∈ having cells ↑S c.1.val c.2 := ⟨by simpa using hr, hm c hc⟩
  rw [h] at this; exact this

omit hC in
theorem most_selective_spec (t : Table V R) {S : Finset R} {seen : List (Set R)}
    (h : RowsOk cells t S seen) (hne : t.index.val ≠ []) (cs : Slice (Usize × V))
    (hcs : 0 < cs.val.length) :
    Table.most_selective K I t cs ⦃ o => match o with
      | none => ∀ r ∈ S, ¬ Matches (cells r) cs.val
      | some i => i.val < cs.val.length ⦄ := by
  unfold Table.most_selective Table.most_selective_loop
  refine loop.spec_decr_nat (fun x => cs.val.length - x.2.val)
    (fun x => x.1.val < cs.val.length) _ _ _ ?_ ?_
  · rintro ⟨best, i⟩ hb
    dsimp only at hb ⊢
    unfold Table.most_selective_loop.body
    by_cases hi : i.val < cs.val.length
    · refine go_if ((slice_lt cs i).2 hi) ?_
      have hf : ∃ o, Table.fewer K I t cs i best = ok o ∧
          (o = none → having cells ↑S cs.val[i.val].1.val cs.val[i.val].2 = ∅) := by
        unfold Table.fewer
        rw [slice_index_eq cs i hi, slice_index_eq cs best hb]
        simp only [bind_tc_ok, bucket_eq K I t h hne]
        by_cases h1 : having cells ↑S cs.val[i.val].1.val cs.val[i.val].2 = ∅
        · exact ⟨none, by simp [h1], fun _ => h1⟩
        · by_cases h2 : having cells ↑S cs.val[best.val].1.val cs.val[best.val].2 = ∅
          · exact ⟨some false, by simp [h1, h2], by simp⟩
          · exact ⟨some (decide _), by simp [h1, h2, coll.Set.smaller]; rfl, by simp⟩
      obtain ⟨o, ho, hn⟩ := hf
      refine go ho ?_
      cases o with
      | none => exact (WP.spec_ok _).2 (no_match (List.getElem_mem hi) (hn rfl))
      | some b =>
        refine WP.spec_bind (Pₘ := fun x : Usize => x.val < cs.val.length) ?_ ?_
        · cases b
          · exact (WP.spec_ok _).2 hb
          · exact (WP.spec_ok _).2 hi
        · intro best' hb'
          refine WP.spec_bind (succ_spec i hi cs.property) ?_
          intro j hj
          exact (WP.spec_ok _).2 ⟨hb', by dsimp only; omega⟩
    · refine go_else ((slice_lt cs i).not.2 hi) ?_
      exact (WP.spec_ok _).2 hb
  · simpa using hcs

omit hC in
/-- `scan` tells where to look for the rows that satisfy the constraints: they all are
    there, and are rows of the table. -/
theorem scan_spec (t : Table V R) {S : Finset R} {seen : List (Set R)}
    (h : RowsOk cells t S seen) (cs : Slice (Usize × V)) :
    Table.scan K I t cs ⦃ x => match x with
      | .Nothing => ∀ r ∈ S, ¬ Matches (cells r) cs.val
      | .Bucket b => b ⊆ ↑S ∧ ∀ r ∈ S, Matches (cells r) cs.val → r ∈ b
      | .All => True ⦄ := by
  unfold Table.scan
  by_cases h0 : t.index.val = []
  · refine go_if (by
      have : t.index.val.length = 0 := by rw [h0]; rfl
      scalar_tac) ?_
    exact (WP.spec_ok _).2 trivial
  refine go_else (by
    have : t.index.val.length ≠ 0 := fun e => h0 (List.length_eq_zero_iff.1 e)
    scalar_tac) ?_
  by_cases h1 : cs.val.length = 0
  · refine go_if (by scalar_tac) ?_
    exact (WP.spec_ok _).2 trivial
  refine go_else (by scalar_tac) ?_
  refine WP.spec_bind (Pₘ := fun o : Option Usize => match o with
      | none => ∀ r ∈ S, ¬ Matches (cells r) cs.val
      | some i => i.val < cs.val.length) ?_ ?_
  · by_cases h2 : Slice.len cs = 1#usize
    · refine go_if h2 ?_
      exact (WP.spec_ok _).2 (by simp; omega)
    · refine go_else h2 ?_
      exact most_selective_spec K I t h h0 cs (by omega)
  · rintro (_ | i) hi
    · exact (WP.spec_ok _).2 hi
    · dsimp only at hi ⊢
      refine go (slice_index_eq cs i hi) ?_
      refine go (bucket_eq K I t h h0 _) ?_
      by_cases h3 : having cells ↑S cs.val[i.val].1.val cs.val[i.val].2 = ∅
      · rw [if_pos h3]
        exact (WP.spec_ok _).2 (no_match (List.getElem_mem hi) h3)
      · rw [if_neg h3]
        refine (WP.spec_ok _).2 ⟨fun r hr => hr.1, fun r hr hm => ?_⟩
        exact ⟨by simpa using hr, hm _ (List.getElem_mem hi)⟩

end

end EnfflashCore
