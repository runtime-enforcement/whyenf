/-
  Tables count how often a row was added (`Table.added`).  Only `add` changes the count.
-/
import EnfflashCore.EvalBasics

set_option linter.unusedSimpArgs false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow Model
open enfflash_core enfflash_core.table
open Classical

variable {R V : Type} (K : coll.Key V) (I : coll.Tuple R V)

theorem publish_count (t : Table V R) (a : Bool) (r : R) :
    May (Table.publish K I t a r) fun x => x.added = t.added := by
  unfold Table.publish
  exact (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => may_ok.2 rfl

theorem build_index_count (t : Table V R) :
    May (Table.build_index K I t) fun x => x.added = t.added := by
  unfold Table.build_index
  refine may_if (fun _ => may_ok.2 rfl) (fun _ => (may_true _).bind fun _ _ => ?_)
  refine may_if (fun _ => ?_) (fun _ => may_ok.2 rfl)
  exact (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => (may_true _).bind fun _ _ =>
    may_ok.2 rfl

theorem insert_row_count (t : Table V R) (r : R) :
    May (Table.insert_row K I t r) fun x => x.2.added = t.added := by
  unfold Table.insert_row
  refine (may_true _).bind fun _ _ => (may_true _).bind fun x _ => ?_
  obtain ⟨b, rows⟩ := x
  refine may_if (fun _ => ?_) (fun _ => may_ok.2 rfl)
  refine (publish_count K I _ _ _).bind fun t₁ h₁ => ?_
  refine may_if (fun _ => (may_true _).bind fun _ _ => may_ok.2 h₁) (fun _ => ?_)
  exact (build_index_count K I _).bind fun t₂ h₂ => may_ok.2 (h₂.trans h₁)

theorem remove_row_count (t : Table V R) (r : R) :
    May (Table.remove_row K I t r) fun x => x.2.added = t.added := by
  unfold Table.remove_row
  refine (may_true _).bind fun x _ => ?_
  obtain ⟨b, rows⟩ := x
  refine may_if (fun _ => ?_) (fun _ => may_ok.2 rfl)
  refine (publish_count K I _ _ _).bind fun t₁ h₁ => ?_
  exact (may_true _).bind fun _ _ => may_ok.2 h₁

theorem undo_count (t : Table V R) (c : Change R) :
    May (Table.undo K I t c) fun x => x.added = t.added := by
  unfold Table.undo
  cases c with
  | Insert r => exact (remove_row_count K I _ _).bind fun x h => may_ok.2 h
  | Remove r => exact (insert_row_count K I _ _).bind fun x h => may_ok.2 h
  | Window op =>
    dsimp only
    split
    · exact may_ok.2 rfl
    · refine (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => ?_
      refine may_if (fun _ => ?_) (fun _ => ?_)
      · exact (insert_row_count K I _ _).bind fun x h => may_ok.2 h
      · exact (remove_row_count K I _ _).bind fun x h => may_ok.2 h

theorem restore_count (t : Table V R) :
    May (Table.restore K I t) fun x => x.added = t.added := by
  unfold Table.restore
  generalize core.option.Option.take t.journal = x
  obtain ⟨o, o₁⟩ := x
  cases o
  · exact may_ok.2 rfl
  · refine May.bind (p := fun x => x.1.added = t.added) ?_ fun x h => may_ok.2 h
    unfold Table.restore_loop
    refine May.loop (fun x => x.2.added = t.added) _ ?_ rfl
    rintro ⟨j, t₁⟩ h₁
    unfold Table.restore_loop.body
    refine (may_true _).bind fun x _ => ?_
    obtain ⟨o, j₁⟩ := x
    cases o with
    | none => exact may_ok.2 h₁
    | some c => exact (undo_count K I _ _).bind fun t₂ h₂ => may_ok.2 (h₂.trans h₁)

theorem clear_count (t : Table V R) :
    May (Table.clear K I t) fun x => x.added = t.added := by
  unfold Table.clear
  iterate 7 refine (may_true _).bind fun _ _ => ?_
  exact may_ok.2 rfl

theorem advance_count (t : Table V R) (now : U64) :
    May (Table.advance K I t now) fun x => x.added = t.added := by
  unfold Table.advance
  split
  · exact may_ok.2 rfl
  · refine (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => (may_true _).bind fun x _ => ?_
    unfold Table.advance_loop
    refine May.loop (fun x => x.2.added = t.added) _ ?_ rfl
    rintro ⟨j, t₁⟩ h₁
    unfold Table.advance_loop.body
    refine (may_true _).bind fun x _ => ?_
    obtain ⟨o, j₁⟩ := x
    cases o with
    | none => exact may_ok.2 h₁
    | some p =>
      refine may_if (fun _ => ?_) (fun _ => ?_)
      · exact (insert_row_count K I _ _).bind fun t₂ h₂ => may_ok.2 (h₂.trans h₁)
      · exact (remove_row_count K I _ _).bind fun t₂ h₂ => may_ok.2 (h₂.trans h₁)

theorem remove_count (t : Table V R) (r : R) :
    May (Table.remove K I t r) fun x => x.2.added = t.added := by
  unfold Table.remove
  split
  · refine (remove_row_count K I _ _).bind fun x h => ?_
    obtain ⟨b, t₁⟩ := x
    refine may_if (fun _ => ?_) (fun _ => may_ok.2 h)
    split
    · exact may_ok.2 h
    · exact (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => may_ok.2 h
  · refine (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => ?_
    exact remove_row_count K I _ _

/-- If one more row cannot be counted, adding one fails, because the count is beyond 64 bits. -/
theorem add_full (t : Table V R) (r : R) {cells : R → List V} (hC : Cells I cells)
    (hw : (cells r).length = t.width.val) (ha : ¬ t.added.val < Usize.max) (p : Bool × Table V R → Prop) :
    Ret (Table.add K I t r) p := by
  obtain ⟨c, hc, hcv⟩ := hC r
  unfold Table.add
  refine rgo hc ?_
  have hlen : (Slice.len c).val = (cells r).length := by rw [← hcv]; simp
  refine rgo_if (fun h => ?_) (fun _ => ?_)
  · exact absurd (UScalar.eq_of_val_eq (hlen.trans hw)) (by simpa using h)
  refine Ret.bind (p := fun _ => False) ?_ fun _ h => h.elim
  refine (ret_succ t.added).mono fun n hn => ha ?_
  have := n.hmax
  scalar_tac

/-- Adding a row of the right width is counted, and impossible if it cannot be. -/
theorem add_count (t : Table V R) (r : R) {cells : R → List V} (hC : Cells I cells)
    (hw : (cells r).length = t.width.val) :
    May (Table.add K I t r) fun x => t.added.val < Usize.max ∧ x.2.added.val = t.added.val + 1 := by
  obtain ⟨c, hc, hcv⟩ := hC r
  unfold Table.add
  refine mgo hc ?_
  have hlen : (Slice.len c).val = (cells r).length := by rw [← hcv]; simp
  refine may_if (fun h => ?_) (fun _ => ?_)
  · exact absurd (UScalar.eq_of_val_eq (hlen.trans hw)) (by simpa using h)
  refine May.bind (p := fun n : Usize => t.added.val < Usize.max ∧ n.val = t.added.val + 1) ?_ ?_
  · refine (ret_succ t.added).may.mono fun n hn => ⟨?_, hn⟩
    have := n.hmax
    scalar_tac
  rintro n ⟨ha, hn⟩
  have key : ∀ {t' : Table V R}, t'.added = n → t.added.val < Usize.max ∧ t'.added.val = t.added.val + 1 :=
    fun h => ⟨ha, by rw [h]; exact hn⟩
  split
  · refine (insert_row_count K I _ _).bind fun x h => ?_
    obtain ⟨b, t₁⟩ := x
    refine may_if (fun _ => ?_) (fun _ => may_ok.2 (key h))
    split
    · exact may_ok.2 (key h)
    · exact (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => may_ok.2 (key h)
  · refine (may_true _).bind fun x _ => ?_
    obtain ⟨o, w₁⟩ := x
    cases o with
    | none => exact may_ok.2 (key rfl)
    | some op =>
      refine (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => ?_
      refine may_if (fun _ => ?_) (fun _ => may_ok.2 (key rfl))
      exact (insert_row_count K I _ _).mono fun x h => key h

/-! ### Whether there is a checkpoint -/

theorem publish_journal (t : Table V R) (a : Bool) (r : R) :
    May (Table.publish K I t a r) fun x => x.journal = t.journal := by
  unfold Table.publish
  exact (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => may_ok.2 rfl

theorem build_index_journal (t : Table V R) :
    May (Table.build_index K I t) fun x => x.journal = t.journal := by
  unfold Table.build_index
  refine may_if (fun _ => may_ok.2 rfl) (fun _ => (may_true _).bind fun _ _ => ?_)
  refine may_if (fun _ => ?_) (fun _ => may_ok.2 rfl)
  exact (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => (may_true _).bind fun _ _ =>
    may_ok.2 rfl

theorem insert_row_journal (t : Table V R) (r : R) :
    May (Table.insert_row K I t r) fun x => x.2.journal = t.journal := by
  unfold Table.insert_row
  refine (may_true _).bind fun _ _ => (may_true _).bind fun x _ => ?_
  obtain ⟨b, rows⟩ := x
  refine may_if (fun _ => ?_) (fun _ => may_ok.2 rfl)
  refine (publish_journal K I _ _ _).bind fun t₁ h₁ => ?_
  refine may_if (fun _ => (may_true _).bind fun _ _ => may_ok.2 h₁) (fun _ => ?_)
  exact (build_index_journal K I _).bind fun t₂ h₂ => may_ok.2 (h₂.trans h₁)

theorem remove_row_journal (t : Table V R) (r : R) :
    May (Table.remove_row K I t r) fun x => x.2.journal = t.journal := by
  unfold Table.remove_row
  refine (may_true _).bind fun x _ => ?_
  obtain ⟨b, rows⟩ := x
  refine may_if (fun _ => ?_) (fun _ => may_ok.2 rfl)
  refine (publish_journal K I _ _ _).bind fun t₁ h₁ => ?_
  exact (may_true _).bind fun _ _ => may_ok.2 h₁

theorem remove_journal (t : Table V R) (r : R) :
    May (Table.remove K I t r) fun x => (x.2.journal = none ↔ t.journal = none) := by
  unfold Table.remove
  split
  · refine (remove_row_journal K I _ _).bind fun x h => ?_
    obtain ⟨b, t₁⟩ := x
    have h : t₁.journal = t.journal := h
    refine may_if (fun _ => ?_) (fun _ => may_ok.2 (by show t₁.journal = none ↔ _; rw [h]))
    split
    · exact may_ok.2 (by show t₁.journal = none ↔ _; rw [h])
    · rename_i j hj
      exact (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => may_ok.2
        (by rw [← h, hj]; simp)
  · refine (may_true _).bind fun _ _ => ?_
    refine May.bind (p := fun o => o = none ↔ t.journal = none) ?_ fun o ho => ?_
    · split
      · rename_i hj; exact may_ok.2 (by simp [hj])
      · rename_i j hj; exact (may_true _).bind fun _ _ => may_ok.2 (by simp [hj])
    · exact (remove_row_journal K I _ _).mono fun x h => by rw [h]; exact ho

theorem add_journal (t : Table V R) (r : R) :
    May (Table.add K I t r) fun x => (x.2.journal = none ↔ t.journal = none) := by
  unfold Table.add
  refine (may_true _).bind fun c _ => ?_
  refine may_if (fun _ => may_ok.2 Iff.rfl) (fun _ => ?_)
  refine (may_true _).bind fun n _ => ?_
  split
  · refine (insert_row_journal K I _ _).bind fun x h => ?_
    obtain ⟨b, t₁⟩ := x
    have h : t₁.journal = t.journal := h
    refine may_if (fun _ => ?_) (fun _ => may_ok.2 (by show t₁.journal = none ↔ _; rw [h]))
    split
    · exact may_ok.2 (by show t₁.journal = none ↔ _; rw [h])
    · rename_i j hj
      exact (may_true _).bind fun _ _ => (may_true _).bind fun _ _ => may_ok.2
        (by rw [← h, hj]; simp)
  · refine (may_true _).bind fun x _ => ?_
    obtain ⟨o, w₁⟩ := x
    cases o with
    | none => exact may_ok.2 Iff.rfl
    | some op =>
      refine (may_true _).bind fun _ _ => ?_
      refine May.bind (p := fun o => o = none ↔ t.journal = none) ?_ fun o ho => ?_
      · split
        · rename_i hj; exact may_ok.2 (by simp [hj])
        · rename_i j hj; exact (may_true _).bind fun _ _ => may_ok.2 (by simp [hj])
      · refine may_if (fun _ => ?_) (fun _ => may_ok.2 ho)
        exact (insert_row_journal K I _ _).mono fun x h => by rw [h]; exact ho

end EnfflashCore
