/-
  Tables (`enfflash/core/src/table.rs`): moving to a later time, emptying, readers,
  and lookups.
-/
import EnfflashCore.Table

set_option linter.unusedSimpArgs false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow Model
open enfflash_core enfflash_core.window enfflash_core.table
open Classical

variable {R V : Type}

theorem card_observed {T : Obs R} {S : Finset R} (h : ↑S ⊆ observed T) : S.card ≤ T.card := by
  have : S ⊆ (T.map Prod.snd).toFinset := by
    intro r hr
    obtain ⟨t, ht⟩ := h hr
    simp only [Multiset.mem_toFinset, Multiset.mem_map]
    exact ⟨(t, r), ht, rfl⟩
  calc S.card ≤ (T.map Prod.snd).toFinset.card := Finset.card_le_card this
    _ ≤ (T.map Prod.snd).card := Multiset.toFinset_card_le _
    _ = T.card := Multiset.card_map _ _

theorem active_observed {w : Window R} {T : Obs R} (h : Holds w T) : rowsOf w.active ⊆ observed T := by
  intro r hr
  obtain ⟨t, ht, _⟩ := num_pos.1 ((h.active r).1 hr)
  exact ⟨t, ht⟩

section
variable (K : coll.Key V) (I : coll.Tuple R V) {cells : R → List V} (hC : Cells I cells)

/-! ### Creating tables -/

theorem table_new_spec (width : Usize) (cells : R → List V) :
    Table.new K I width ⦃ x => Ok cells x ⟨∅, 0, ∅⟩ [] ∧ x.window = none ∧ x.journal = none ∧
      x.width = width ⦄ := by
  unfold Table.new
  refine go (x := ∅) rfl ?_
  refine (WP.spec_ok _).2 ⟨⟨⟨rfl, by simp, Or.inl (by simp), ?_, by simp⟩, by simp⟩, rfl, rfl, rfl⟩
  show List.Forall₂ _ [] _
  simp

theorem set_window_spec (t : Table V R) (a : U64) (b : Option U64)
    (hab : ∀ b' ∈ b, a.val ≤ b'.val) {seen : List (Set R)} (h : Ok cells t ⟨∅, 0, ∅⟩ seen) :
    Table.set_window K I t a b ⦃ x => Ok cells x ⟨∅, 0, ∅⟩ seen ∧ x.journal = t.journal ∧
      x.width = t.width ∧ ∃ w, x.window = some w ∧ w.a = a ∧ w.b = b ∧ w.now = 0#u64 ⦄ := by
  unfold Table.set_window
  have he : Window.new I.KeyInst a b =
      ok ⟨a, b, 0#u64, (fun _ => none), (fun _ => []), (fun _ => []), ∅⟩ := by
    unfold Window.new
    simp [coll.Counts.new, coll.Schedule.new, coll.Set.new]
  have hn := new_spec I.KeyInst a b hab
  rw [he, WP.spec_ok] at hn
  refine go he ?_
  refine (WP.spec_ok _).2 ⟨⟨⟨h.rows, h.width, h.index, h.feeds, h.small⟩, ?_⟩, rfl, rfl, _, rfl,
    rfl, rfl, rfl⟩
  intro w hw
  cases hw
  exact ⟨hn.1, rfl, by simp [rowsOf], by rintro r ⟨t, ht⟩; simp at ht⟩

/-! ### Moving to a later time -/

include hC in
/-- `advance` moves a windowed table to the time `now`, and leaves others alone. -/
theorem table_advance_spec (t : Table V R) (now : U64) {s : State R} {seen : List (Set R)}
    (h : Ok cells t s seen) (hj : t.window ≠ none → t.journal = none)
    (hn : ∀ w, t.window = some w → w.now.val ≤ now.val) (ho : s.obs.card ≤ Usize.max) :
    Table.advance K I t now ⦃ x => x.width = t.width ∧ x.journal = t.journal ∧ Quiet t x ∧
      match t.window with
      | none => x = t
      | some w => ∃ s' w', Ok cells x s' seen ∧ s'.obs = s.obs ∧ s'.latest = ∅ ∧
          x.window = some w' ∧ w'.a = w.a ∧ w'.b = w.b ∧ w'.now = now ⦄ := by
  unfold Table.advance
  cases hwin : t.window with
  | none => exact (WP.spec_ok _).2 ⟨rfl, rfl, Quiet.refl _, rfl⟩
  | some w =>
    have hW := h.window w hwin
    have hjn := hj (by rw [hwin]; simp)
    refine WP.spec_bind (massert_spec _ (by simp [hjn])) ?_
    rintro _ _
    refine go (x := []) rfl ?_
    refine WP.spec_bind (advance_spec I.KeyInst w s.obs now [] hW.holds (hn w hwin) ho) ?_
    rintro ⟨w₁, l⟩ ⟨hh, hnow, ha, hb, hl, l', hl', hrep, hD⟩
    dsimp only at hh hnow ha hb hl hl' hrep hD ⊢
    simp only [List.nil_append] at hl'
    subst hl'
    unfold Table.advance_loop
    refine loop.spec_decr_nat (fun x => x.1.length)
      (fun x => ∃ S : Finset R, RowsOk cells x.2 S seen ∧ ↑S ⊆ observed s.obs ∧
        replay ↑S x.1 = rowsOf w₁.active ∧ (∀ y ∈ x.1, y.2 ∈ observed s.obs) ∧
        x.2.window = some w₁ ∧ x.2.width = t.width ∧ x.2.journal = t.journal ∧ Quiet t x.2) _ _ _ ?_ ?_
    · rintro ⟨l, t₁⟩ ⟨S, hS, hSD, hr, hlD, hw₁, hwd, hjo, hq⟩
      dsimp only at hS hSD hr hlD hw₁ hwd hjo hq ⊢
      unfold Table.advance_loop.body
      cases l with
      | nil =>
        refine go (x := (none, [])) rfl ?_
        refine (WP.spec_ok _).2 ⟨hwd, hjo, hq, ⟨S, s.obs, ∅⟩, w₁, ⟨hS, ?_⟩, rfl, rfl, hw₁, ha, hb, hnow⟩
        intro w' hw'
        rw [hw₁] at hw'; cases hw'
        refine ⟨hh, hl, hr.symm, ?_⟩
        rw [hwd]; exact hW.width
      | cons y l =>
        obtain ⟨active, r⟩ := y
        have hrD : r ∈ observed s.obs := hlD (active, r) (by simp)
        have hlD' : ∀ y ∈ l, y.2 ∈ observed s.obs := fun y hy => hlD y (by simp [hy])
        have hr' : replay (change ↑S active r) l = rowsOf w₁.active := hr
        refine go (x := (some (active, r), l)) rfl ?_
        by_cases hact : active = true
        · refine go_if hact ?_
          have hsub : ↑(insert r S) ⊆ observed s.obs := by
            rw [Finset.coe_insert]; exact Set.insert_subset hrD hSD
          refine WP.spec_bind (insert_row_spec K I hC t₁ r hS (by rw [hwd]; exact hW.width r hrD)
            ((card_observed hsub).trans ho)) ?_
          rintro ⟨_, t₂⟩ ⟨_, h₂, h₃, h₄, h₅, h₆⟩
          dsimp only at h₂ h₃ h₄ h₅ h₆ ⊢
          refine (WP.spec_ok _).2 ⟨⟨_, h₂, hsub, ?_, hlD', h₄.trans hw₁, h₃.trans hwd,
            h₅.trans hjo, hq.trans h₆⟩, by simp⟩
          rw [← hr', hact]; simp [change]
        · refine go_else hact ?_
          have hsub : ↑(S.erase r) ⊆ observed s.obs :=
            (Finset.coe_subset.2 (Finset.erase_subset r S)).trans hSD
          refine WP.spec_bind (remove_row_spec K I hC t₁ r hS) ?_
          rintro ⟨_, t₂⟩ ⟨_, h₂, h₃, h₄, h₅, h₆⟩
          dsimp only at h₂ h₃ h₄ h₅ h₆ ⊢
          refine (WP.spec_ok _).2 ⟨⟨_, h₂, hsub, ?_, hlD', h₄.trans hw₁, h₃.trans hwd,
            h₅.trans hjo, hq.trans h₆⟩, by simp⟩
          rw [← hr']; simp [change, hact]
    · refine ⟨s.rows, ⟨h.rows, h.width, h.index, h.feeds, h.small⟩, ?_, ?_, hD, rfl, rfl, rfl, fun hc => ⟨hc, rfl⟩⟩
      · rw [← hW.active]; exact active_observed hW.holds
      · rw [← hW.active]; exact hrep

/-! ### Emptying a table -/

theorem path_removals {cells : R → List V} {n : ℕ} {s₀ : State R} (l : List R) :
    ∀ {s : State R} {j : List (Change R)}, Path cells n none j s₀ s → l.Nodup →
      (∀ r, r ∈ l ↔ r ∈ s.rows) → (∀ r ∈ s.rows, (cells r).length = n) →
      s.rows.card ≤ Usize.max →
      Path cells n none ((l.map Change.Remove).reverse ++ j) s₀ { s with rows := ∅ } := by
  induction l with
  | nil =>
    intro s j hp _ hm _ _
    have : s.rows = ∅ := by
      ext r; rw [← hm]; simp
    simpa [← this] using hp
  | cons r l ih =>
    intro s j hp hnd hm hw hs
    have hr : r ∈ s.rows := (hm r).1 (by simp)
    have hnd' := List.nodup_cons.1 hnd
    have := ih (s := { s with rows := s.rows.erase r }) (j := Change.Remove r :: j)
      (.cons hp ⟨hs, hr, hw r hr, rfl⟩) hnd'.2 (by
        intro r'
        rw [Finset.mem_erase, ← hm, List.mem_cons]
        constructor
        · intro h; exact ⟨fun e => hnd'.1 (e ▸ h), Or.inr h⟩
        · rintro ⟨h, h' | h'⟩
          · exact absurd h' h
          · exact h')
      (fun r' hr' => hw r' (Finset.mem_of_mem_erase hr'))
      ((Finset.card_erase_le).trans hs)
    simpa using this

/-- `clear` removes all rows, and forgets all observations. -/
theorem table_clear_spec (t : Table V R) {s s₀ : State R} {seen : List (Set R)}
    (h : Ok cells t s seen) (hj : Checkpoint cells t s₀ s)
    (hw : t.window ≠ none → t.journal = none) :
    Table.clear K I t ⦃ x => ∃ s', s'.rows = ∅ ∧ (t.window ≠ none → s'.obs = 0 ∧ s'.latest = ∅) ∧
      Ok cells x s' seen ∧ Checkpoint cells x s₀ s' ∧ SameWindow t.window x.window ∧
      x.width = t.width ∧ Quiet t x ∧ (t.journal = none → x.journal = none) ⦄ := by
  unfold Table.clear
  have hcl : ∀ w : Window R, Window.clear I.KeyInst w = ok
      ⟨w.a, w.b, w.now, (fun _ => none), (fun _ => []), (fun _ => []), ∅⟩ := by
    intro w
    unfold Window.clear
    simp [coll.Counts.clear, coll.Schedule.clear, coll.Set.clear]
  -- the window
  refine WP.spec_bind (Pₘ := fun o => o = t.window.map fun w =>
    ⟨w.a, w.b, w.now, (fun _ => none), (fun _ => []), (fun _ => []), ∅⟩) ?_ ?_
  · cases hwin : t.window with
    | none => exact (WP.spec_ok _).2 rfl
    | some w =>
      refine WP.spec_bind (massert_spec _ (by simp [hw (by rw [hwin]; simp)])) ?_
      rintro _ _
      exact go (hcl w) ((WP.spec_ok _).2 rfl)
  rintro _ rfl
  -- the journal
  refine WP.spec_bind (Pₘ := fun o => o = t.journal.map fun j =>
    (s.rows.toList.map Change.Remove).reverse ++ j) ?_ ?_
  · cases hjt : t.journal with
    | none => exact (WP.spec_ok _).2 rfl
    | some j =>
      have hl : t.rows.toList.length ≤ Usize.max := by
        rw [Finset.length_toList, h.rows]; exact h.small
      refine go (x := .from t.rows.toList hl) (by simp [coll.Rows.to_vec, h.rows, h.small]) ?_
      refine WP.spec_bind (record_removals_spec I.KeyInst j _) ?_
      rintro _ rfl
      refine (WP.spec_ok _).2 ?_
      simp [h.rows]
  rintro _ rfl
  refine go (x := decide (0 < t.rows.card)) rfl ?_
  refine WP.spec_bind (Pₘ := fun b => b = false → t.changed = false ∧ t.rows = ∅) ?_ ?_
  · by_cases hc : 0 < t.rows.card
    · refine go_if (by simpa using hc) ?_
      exact (WP.spec_ok _).2 (by simp)
    · refine go_else (by simpa using hc) ?_
      exact (WP.spec_ok _).2 fun h => ⟨h, Finset.card_eq_zero.1 (by omega)⟩
  intro changed hch
  refine go (x := ∅) rfl ?_
  refine go (x := core.num.U64.wrapping_add t.version 1#u64) rfl ?_
  refine WP.spec_bind (all_stale_spec I.KeyInst t.feeds (S' := (∅ : Set R)) h.feeds) ?_
  intro f hf
  have hR : ∀ s' : State R, s'.rows = ∅ → ∀ x : Table V R, x.rows = ∅ → x.width = t.width →
      x.index = alloc.vec.Vec.new (coll.Buckets V R) → x.feeds = f → RowsOk cells x s'.rows seen := by
    intro s' e x e₁ e₂ e₃ e₄
    rw [e]
    exact ⟨e₁, by simp, Or.inl (by rw [e₃]; simp), by rw [e₄]; simpa using hf, by simp⟩
  cases hwin : t.window with
  | none =>
    refine (WP.spec_ok _).2 ⟨⟨∅, s.obs, s.latest⟩, rfl, fun h => absurd rfl h,
      ⟨hR _ rfl _ rfl rfl rfl rfl, by intro w hw'; cases hw'⟩, ?_, trivial, rfl,
      fun hc => ⟨(hch hc).1, (hch hc).2.symm⟩, fun h => by simp [h]⟩
    intro j hj'
    obtain ⟨j₀, hj₀, rfl⟩ := Option.map_eq_some_iff.1 hj'
    have hp := hj j₀ hj₀
    rw [hwin] at hp
    exact path_removals s.rows.toList hp (Finset.nodup_toList _) (by simp) h.width h.small
  | some w =>
    have hW := h.window w hwin
    have hc := clear_spec I.KeyInst w s.obs hW.holds
    rw [hcl, WP.spec_ok] at hc
    refine (WP.spec_ok _).2 ⟨⟨∅, 0, ∅⟩, rfl, fun _ => ⟨rfl, rfl⟩,
      ⟨hR _ rfl _ rfl rfl rfl rfl, ?_⟩, ?_, hc.2.1, rfl,
      fun hc => ⟨(hch hc).1, (hch hc).2.symm⟩, fun h => by simp [h]⟩
    · intro w' hw'
      cases hw'
      exact ⟨hc.1, rfl, by simp [rowsOf], by rintro r ⟨t, ht⟩; simp at ht⟩
    · intro j hj'
      obtain ⟨j₀, hj₀, rfl⟩ := Option.map_eq_some_iff.1 hj'
      rw [hw (by rw [hwin]; simp)] at hj₀; cases hj₀

/-! ### Readers -/

/-- A new reader; what it has seen does not matter, since it will read the whole table. -/
theorem subscribe_spec (t : Table V R) {s : State R} {seen : List (Set R)}
    (h : Ok cells t s seen) (hl : seen.length < Usize.max) (S₀ : Set R) :
    Table.subscribe K I t ⦃ x => x.1.val = seen.length ∧ Ok cells x.2 s (seen ++ [S₀]) ∧
      x.2.window = t.window ∧ x.2.journal = t.journal ∧ x.2.width = t.width ⦄ := by
  have hf : seen.length = t.feeds.val.length := h.feeds.length_eq
  unfold Table.subscribe
  refine WP.spec_bind (alloc.vec.Vec.push_spec t.feeds _ (by omega)) ?_
  intro f hf'
  have hfl : (alloc.vec.Vec.len f).val = seen.length + 1 := by
    have : f.val.length = t.feeds.val.length + 1 := by rw [hf']; simp
    scalar_tac
  refine WP.spec_bind (Usize.sub_spec (x := alloc.vec.Vec.len f) (y := 1#usize) (by scalar_tac)) ?_
  rintro i ⟨hi, _⟩
  refine (WP.spec_ok _).2 ⟨by dsimp only; rw [hi, hfl]; simp,
    ⟨⟨h.rows, h.width, h.index, ?_, h.small⟩, h.window⟩, rfl, rfl, rfl⟩
  dsimp only
  rw [hf']
  exact List.rel_append h.feeds (.cons trivial .nil)

/-- A reader that applies what `take_feed` returns to the rows it has seen gets the rows
    of the table. -/
theorem take_feed_spec (t : Table V R) (i : Usize) {s : State R} {seen : List (Set R)}
    (h : Ok cells t s seen) (hi : i.val < seen.length) :
    Table.take_feed K I t i ⦃ x => FeedOk ↑s.rows seen[i.val] x.1 ∧
      Ok cells x.2 s (seen.set i.val ↑s.rows) ∧ x.2.window = t.window ∧
      x.2.journal = t.journal ∧ x.2.width = t.width ⦄ := by
  have hf : seen.length = t.feeds.val.length := h.feeds.length_eq
  unfold Table.take_feed
  refine go (index_mut_eq t.feeds i (by omega)) ?_
  refine go (x := []) rfl ?_
  refine (WP.spec_ok _).2 ⟨?_, ⟨⟨h.rows, h.width, h.index, ?_, h.small⟩, h.window⟩, rfl, rfl, rfl⟩
  · exact List.forall₂_iff_get.1 h.feeds |>.2 i.val hi (by omega)
  · show FeedsOk _ _ (t.feeds.set i (Feed.Changes [])).val
    rw [alloc.vec.Vec.set_val_eq]
    unfold FeedsOk
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hf], ?_⟩
    intro n h₁ h₂
    simp only [List.length_set] at h₁ h₂
    have := (List.forall₂_iff_get.1 h.feeds).2 n h₁ h₂
    simp only [List.get_eq_getElem, List.getElem_set] at this ⊢
    by_cases e : i.val = n
    · simp only [e, if_true]; rfl
    · simp only [e, if_false]; exact this

/-- `take_changed` tells whether the rows may have changed since it was last called. -/
theorem take_changed_spec (t : Table V R) {s : State R} {seen : List (Set R)}
    (h : Ok cells t s seen) :
    Table.take_changed K I t ⦃ x => x.1 = t.changed ∧ Ok cells x.2 s seen ∧
      x.2.changed = false ∧ x.2.window = t.window ∧ x.2.journal = t.journal ∧
      x.2.width = t.width ∧ x.2.rows = t.rows ⦄ := by
  unfold Table.take_changed
  exact (WP.spec_ok _).2 ⟨rfl, ⟨⟨h.rows, h.width, h.index, h.feeds, h.small⟩, h.window⟩,
    rfl, rfl, rfl, rfl, rfl⟩

end

end EnfflashCore
