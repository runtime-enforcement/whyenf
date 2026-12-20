/-
  The rows of a table, with their indexes and readers.
-/
import EnfflashCore.TableParts

set_option linter.unusedSimpArgs false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow Model
open enfflash_core enfflash_core.table
open Classical

variable {R V : Type}

/-- The rows of `t` are `S`, they are indexed, and its readers have seen `seen`. -/
structure RowsOk (cells : R → List V) (t : Table V R) (S : Finset R) (seen : List (Set R)) :
    Prop where
  rows : t.rows = S
  width : ∀ r ∈ S, (cells r).length = t.width.val
  index : IndexOk cells ↑S t.width.val t.index.val
  feeds : FeedsOk ↑S seen t.feeds.val
  small : S.card ≤ Usize.max

/-- `t'` differs from `t` in its rows, indexes, version and readers at most. -/
def SameRest (t t' : Table V R) : Prop :=
  t'.width = t.width ∧ t'.window = t.window ∧ t'.journal = t.journal

theorem SameRest.trans {t₁ t₂ t₃ : Table V R} (h : SameRest t₁ t₂) (h' : SameRest t₂ t₃) :
    SameRest t₁ t₃ :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

theorem table_publish_spec (K : coll.Key V) (I : coll.Tuple R V) (t : Table V R) (active : Bool)
    (r : R) {S : Set R} {seen : List (Set R)} (h : FeedsOk S seen t.feeds.val) :
    Table.publish K I t active r ⦃ x => ∃ v f, x = { t with version := v, feeds := f } ∧
      FeedsOk (change S active r) seen f.val ⦄ := by
  unfold Table.publish
  refine go (x := core.num.U64.wrapping_add t.version 1#u64) rfl ?_
  refine WP.spec_bind (publish_spec I.KeyInst t.feeds _ active r h) ?_
  intro f hf
  exact (WP.spec_ok _).2 ⟨_, f, rfl, hf⟩

section
variable (K : coll.Key V) (I : coll.Tuple R V) {cells : R → List V} (hC : Cells I cells)
include hC

theorem build_index_spec (t : Table V R) {S : Finset R} {seen : List (Set R)}
    (h : RowsOk cells t S seen) :
    Table.build_index K I t ⦃ x => RowsOk cells x S seen ∧ SameRest t x ∧
      x.version = t.version ⦄ := by
  unfold Table.build_index
  by_cases h0 : alloc.vec.Vec.len t.index > 0#usize
  · simp only [h0, if_true]
    exact (WP.spec_ok _).2 ⟨h, ⟨rfl, rfl, rfl⟩, rfl⟩
  · simp only [h0, if_false]
    refine go (x := decide (SCAN_MAX.val < t.rows.card)) rfl ?_
    by_cases h1 : SCAN_MAX.val < t.rows.card
    · simp only [h1, decide_true, if_true]
      refine WP.spec_bind (empty_index_spec K I cells t.width) ?_
      intro ix hix
      have hl : t.rows.toList.length ≤ Usize.max := by
        rw [Finset.length_toList, h.rows]; exact h.small
      refine go (x := .from t.rows.toList hl) (by simp [coll.Rows.to_vec, h.rows, h.small]) ?_
      refine WP.spec_bind (fill_index_spec K I hC ix _ hix ?_) ?_
      · intro r hr
        refine h.width r ?_
        rw [← h.rows]; simpa using hr
      · intro ix' hix'
        refine (WP.spec_ok _).2 ⟨⟨h.rows, h.width, Or.inr ?_, h.feeds, h.small⟩,
          ⟨rfl, rfl, rfl⟩, rfl⟩
        have : {r | r ∈ (alloc.vec.Vec.from t.rows.toList hl).val} = (↑S : Set R) := by
          ext r; simp [h.rows]
        rwa [this] at hix'
    · simp only [h1, decide_false, Bool.false_eq_true, if_false]
      exact (WP.spec_ok _).2 ⟨h, ⟨rfl, rfl, rfl⟩, rfl⟩

theorem insert_row_spec (t : Table V R) (r : R) {S : Finset R} {seen : List (Set R)}
    (h : RowsOk cells t S seen) (hr : (cells r).length = t.width.val)
    (hs : (insert r S).card ≤ Usize.max) :
    Table.insert_row K I t r ⦃ x => x.1 = decide (r ∉ S) ∧
      RowsOk cells x.2 (insert r S) seen ∧ SameRest t x.2 ⦄ := by
  unfold Table.insert_row
  refine go (x := r) rfl ?_
  refine go (x := (decide (r ∉ t.rows), insert r t.rows)) rfl ?_
  rw [h.rows]
  by_cases hm : r ∈ S
  · simp only [hm, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
    refine (WP.spec_ok _).2 ⟨rfl, ?_, ⟨rfl, rfl, rfl⟩⟩
    rw [Finset.insert_eq_of_mem hm]
    exact ⟨rfl, h.width, h.index, h.feeds, h.small⟩
  · refine go_if (by simpa using hm) ?_
    have hcoe : (↑(insert r S) : Set R) = change ↑S true r := by simp [change]
    have hw : ∀ r' ∈ insert r S, (cells r').length = t.width.val := by
      intro r' hr'
      rcases Finset.mem_insert.1 hr' with rfl | hr'
      · exact hr
      · exact h.width r' hr'
    refine WP.spec_bind (table_publish_spec K I _ true r h.feeds) ?_
    rintro _ ⟨v, f, rfl, hf⟩
    by_cases h0 : alloc.vec.Vec.len t.index > 0#usize
    · refine go_if h0 ?_
      have hix : Indexes cells ↑S t.width.val t.index.val := by
        rcases h.index with he | hx
        · exfalso; have : t.index.val.length = 0 := by rw [he]; rfl
          scalar_tac
        · exact hx
      refine WP.spec_bind (index_row_spec K I hC t.index r hix hr) ?_
      intro ix hx
      refine (WP.spec_ok _).2 ⟨by simp [hm], ⟨rfl, hw, Or.inr ?_, ?_, hs⟩, ⟨rfl, rfl, rfl⟩⟩
      · rw [Finset.coe_insert]; exact hx
      · rw [hcoe]; exact hf
    · refine go_else h0 ?_
      have he : t.index.val = [] := by
        have : t.index.val.length = 0 := by scalar_tac
        exact List.length_eq_zero_iff.1 this
      refine WP.spec_bind (build_index_spec K I hC _ (S := insert r S) (seen := seen)
        ⟨rfl, hw, Or.inl he, by rw [hcoe]; exact hf, hs⟩) ?_
      rintro x ⟨hx, hx', _⟩
      exact (WP.spec_ok _).2 ⟨by simp [hm], hx, SameRest.trans ⟨rfl, rfl, rfl⟩ hx'⟩

theorem remove_row_spec (t : Table V R) (r : R) {S : Finset R} {seen : List (Set R)}
    (h : RowsOk cells t S seen) :
    Table.remove_row K I t r ⦃ x => x.1 = decide (r ∈ S) ∧
      RowsOk cells x.2 (S.erase r) seen ∧ SameRest t x.2 ⦄ := by
  unfold Table.remove_row
  refine go (x := (decide (r ∈ t.rows), t.rows.erase r)) rfl ?_
  rw [h.rows]
  by_cases hm : r ∈ S
  · refine go_if (by simpa using hm) ?_
    have hcoe : (↑(S.erase r) : Set R) = change ↑S false r := by simp [change]
    have hw : ∀ r' ∈ S.erase r, (cells r').length = t.width.val :=
      fun r' hr' => h.width r' (Finset.mem_of_mem_erase hr')
    have hs : (S.erase r).card ≤ Usize.max := (Finset.card_erase_le).trans h.small
    refine WP.spec_bind (table_publish_spec K I _ false r h.feeds) ?_
    rintro _ ⟨v, f, rfl, hf⟩
    rcases h.index with he | hix
    · have hun : Table.unindex_row K I t.index r ⦃ x => x.val = [] ⦄ := by
        unfold Table.unindex_row Table.unindex_row_loop
        refine WP.spec_mono (map_loop (fun _ b => b) t.index _ ?_ ?_) ?_
        · intro v i hl hi; rw [he] at hl; simp at hl; rw [hl] at hi; simp at hi
        · intro v i hi
          unfold Table.unindex_row_loop.body
          simp [(lt_len v i).not.2 hi]
        · intro x hx; rw [hx, he]; rfl
      refine WP.spec_bind hun ?_
      intro ix hx
      exact (WP.spec_ok _).2 ⟨by simp [hm], ⟨rfl, hw, Or.inl hx, by rw [hcoe]; exact hf, hs⟩,
        ⟨rfl, rfl, rfl⟩⟩
    · refine WP.spec_bind (unindex_row_spec K I hC t.index r hix (h.width r hm).ge) ?_
      intro ix hx
      refine (WP.spec_ok _).2 ⟨by simp [hm], ⟨rfl, hw, Or.inr ?_, by rw [hcoe]; exact hf, hs⟩,
        ⟨rfl, rfl, rfl⟩⟩
      rw [Finset.coe_erase]; exact hx
  · simp only [hm, decide_false, Bool.false_eq_true, if_false]
    refine (WP.spec_ok _).2 ⟨rfl, ?_, ⟨rfl, rfl, rfl⟩⟩
    rw [Finset.erase_eq_of_notMem hm]
    exact ⟨rfl, h.width, h.index, h.feeds, h.small⟩

end

end EnfflashCore
