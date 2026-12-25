/-
  The parts of a table: its indexes, the logs of its readers, and its journal
  (`enfflash/core/src/table.rs`).
-/
import EnfflashCore.Modify

set_option linter.unusedSimpArgs false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow Model
open enfflash_core enfflash_core.table
open Classical

variable {R V : Type}

/-- Go on with a known result. -/
theorem go {α β : Type} {m : Result α} {x : α} {k : α → Result β} {p : β → Prop} (hm : m = ok x)
    (h : k x ⦃ p ⦄) : (do let y ← m; k y) ⦃ p ⦄ := by
  subst hm
  exact WP.spec_bind ((WP.spec_ok x).2 (rfl : x = x)) fun y hy => hy ▸ h

theorem go_if {β : Type} {c : Prop} [Decidable c] {m m' : Result β} {p : β → Prop} (hc : c)
    (h : m ⦃ p ⦄) : (if c then m else m') ⦃ p ⦄ := by
  rwa [if_pos hc]

theorem go_else {β : Type} {c : Prop} [Decidable c] {m m' : Result β} {p : β → Prop} (hc : ¬ c)
    (h : m' ⦃ p ⦄) : (if c then m else m') ⦃ p ⦄ := by
  rwa [if_neg hc]

/-! ### Loops over vectors -/

theorem index_eq {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  simp [h]

theorem index_mut_usize_eq {α : Type} (v : alloc.vec.Vec α) (i : Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut_usize v i = ok (v.val[i.val], alloc.vec.Vec.set v i) := by
  unfold alloc.vec.Vec.index_mut_usize alloc.vec.Vec.index_usize
  simp [h]

theorem index_mut_eq {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
      ok (v.val[i.val], alloc.vec.Vec.set v i) := by
  rw [alloc.vec.Vec.index_mut_slice_index, index_mut_usize_eq v i h]

theorem set_set {α : Type} (v : alloc.vec.Vec α) (i : Usize) (x y : α) :
    (v.set i x).set i y = v.set i y := by
  unfold alloc.vec.Vec.set; simp

theorem lt_len {α : Type} (v : alloc.vec.Vec α) (i : Usize) :
    i < alloc.vec.Vec.len v ↔ i.val < v.val.length := by
  constructor <;> intro h <;> scalar_tac

theorem succ_spec (i : Usize) {n : ℕ} (h : i.val < n) (hn : n ≤ Usize.max) :
    i + 1#usize ⦃ j => j.val = i.val + 1 ⦄ := by
  refine WP.spec_mono (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)) ?_
  intro j hj; simpa using hj

theorem vec_le {α : Type} (v : alloc.vec.Vec α) : v.val.length ≤ Usize.max := v.property

/-- A loop that replaces every element of a vector. -/
theorem map_loop {α : Type} (f : ℕ → α → α) (v₀ : alloc.vec.Vec α)
    (body : alloc.vec.Vec α → Usize →
      Result (ControlFlow (alloc.vec.Vec α × Usize) (alloc.vec.Vec α)))
    (hb : ∀ v (i : Usize) (_ : v.val.length = v₀.val.length) (h : i.val < v.val.length),
      body v i = (do
        let j ← i + 1#usize
        ok (cont (v.set i (f i.val v.val[i.val]), j))))
    (he : ∀ v (i : Usize), ¬ i.val < v.val.length → body v i = ok (done v)) :
    loop (fun (v, i) => body v i) (v₀, 0#usize) ⦃ v => v.val = v₀.val.mapIdx f ⦄ := by
  refine loop.spec_decr_nat (fun x => v₀.val.length - x.2.val)
    (fun x => x.1.val.length = v₀.val.length ∧ x.2.val ≤ v₀.val.length ∧
      ∀ n, x.1.val[n]? = if n < x.2.val then (v₀.val[n]?).map (f n) else v₀.val[n]?) _ _ _ ?_ ?_
  · rintro ⟨v, i⟩ ⟨hl, hi, hn⟩
    dsimp only at hl hi hn ⊢
    by_cases h : i.val < v.val.length
    · rw [hb v i hl h]
      refine WP.spec_bind (succ_spec i h (vec_le v)) ?_
      intro j hj
      refine (WP.spec_ok _).2 ⟨⟨by simpa using hl, by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
      intro n
      dsimp only
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set, hj]
      by_cases e : i.val = n
      · subst e
        have h₁ := hn i.val
        rw [if_neg (lt_irrefl _), List.getElem?_eq_getElem h] at h₁
        rw [if_pos rfl, if_pos h, if_pos (by omega), ← h₁]; rfl
      · rw [if_neg e, hn]
        by_cases hlt : n < i.val
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
    · rw [he v i h]
      refine (WP.spec_ok _).2 ?_
      dsimp only
      apply List.ext_getElem?
      intro n
      rw [hn, List.getElem?_mapIdx]
      by_cases hlt : n < i.val
      · rw [if_pos hlt]
      · rw [if_neg hlt, List.getElem?_eq_none (by omega)]; rfl
  · exact ⟨rfl, by simp, fun n => by simp⟩

/-! ### Readers -/

/-- What a reader has yet to see leads from the rows `S₀` it has seen to the rows `S`. -/
def FeedOk (S : Set R) (S₀ : Set R) : Feed R → Prop
  | .Changes l => replay S₀ l = S
  | .Stale => True

/-- The readers of `feeds` have seen the rows `seen`. -/
def FeedsOk (S : Set R) (seen : List (Set R)) (feeds : List (Feed R)) : Prop :=
  List.Forall₂ (FeedOk S) seen feeds

/-- The rows after a change. -/
def change (S : Set R) (active : Bool) (r : R) : Set R := if active then insert r S else S \ {r}

theorem replay_append (S : Set R) (l : Changes R) (active : Bool) (r : R) :
    replay S (l ++ [(active, r)]) = change (replay S l) active r := by
  simp [replay, change]

noncomputable def newFeed (rows : Finset R) (active : Bool) (r : R) : Feed R → Feed R
  | .Changes l =>
    if 64 + rows.card ≤ l.length then .Stale else .Changes (l ++ [(active, r)])
  | .Stale => .Stale

theorem newFeed_ok {S S₀ : Set R} {f : Feed R} (rows : Finset R) (active : Bool) (r : R)
    (h : FeedOk S S₀ f) : FeedOk (change S active r) S₀ (newFeed rows active r f) := by
  cases f with
  | Stale => trivial
  | Changes l =>
    show FeedOk _ _ (if _ then _ else _)
    split_ifs
    · trivial
    · have h : replay S₀ l = S := h
      show replay S₀ (l ++ [(active, r)]) = _
      rw [replay_append, h]

theorem publish_spec (I : coll.Key R) (feeds : alloc.vec.Vec (Feed R)) (rows : coll.Rows R)
    (active : Bool) (r : R) {S : Set R} {seen : List (Set R)} (h : FeedsOk S seen feeds.val) :
    table.publish I feeds rows active r ⦃ f => FeedsOk (change S active r) seen f.val ⦄ := by
  unfold table.publish table.publish_loop
  refine WP.spec_mono (map_loop (fun _ => newFeed rows active r) feeds _ ?_ ?_) ?_
  · intro fs i _ hi
    have hi' : i < alloc.vec.Vec.len fs := (lt_len _ _).2 hi
    unfold table.publish_loop.body
    simp only [hi', if_true, index_mut_eq _ _ hi]
    cases hf : fs.val[i.val] with
    | Stale => simp [newFeed, index_mut_usize_eq, hi, set_set]
    | Changes l =>
      by_cases hc : 64 + rows.card ≤ l.length <;>
      simp [newFeed, index_mut_usize_eq, hi, set_set, coll.dup, coll.Changes.push,
        coll.Changes.too_many, hc]
  · intro fs i hi
    unfold table.publish_loop.body
    simp [(lt_len fs i).not.2 hi]
  · intro f hf
    rw [hf]
    have : feeds.val.mapIdx (fun _ => newFeed rows active r) = feeds.val.map (newFeed rows active r) := by
      rw [List.mapIdx_eq_iff]; intro i; simp
    rw [this]
    unfold FeedsOk at *
    rw [List.forall₂_map_right_iff]
    exact h.imp fun _ _ h => newFeed_ok rows active r h

theorem all_stale_spec (I : coll.Key R) (feeds : alloc.vec.Vec (Feed R)) {S S' : Set R}
    {seen : List (Set R)} (h : FeedsOk S seen feeds.val) :
    table.all_stale I feeds ⦃ f => FeedsOk S' seen f.val ⦄ := by
  unfold table.all_stale table.all_stale_loop
  refine WP.spec_mono (map_loop (fun _ _ => Feed.Stale) feeds _ ?_ ?_) ?_
  · intro fs i _ hi
    unfold table.all_stale_loop.body
    simp [(lt_len fs i).2 hi, index_mut_usize_eq, hi]
  · intro fs i hi
    unfold table.all_stale_loop.body
    simp [(lt_len fs i).not.2 hi]
  · intro f hf
    rw [hf]
    have : feeds.val.mapIdx (fun _ _ => Feed.Stale (R := R)) = feeds.val.map fun _ => Feed.Stale := by
      apply List.ext_getElem <;> simp
    rw [this]
    unfold FeedsOk at *
    rw [List.forall₂_map_right_iff]
    exact h.imp fun _ _ _ => trivial

/-! ### Indexes -/

/-- `cells` gives the values of the rows. -/
def Cells (I : coll.Tuple R V) (cells : R → List V) : Prop :=
  ∀ r, ∃ s : Slice V, I.cells r = ok s ∧ s.val = cells r

/-- The rows of `S` with the value `v` in column `i`. -/
def having (cells : R → List V) (S : Set R) (i : ℕ) (v : V) : Set R :=
  {r ∈ S | (cells r)[i]? = some v}

/-- `index` finds the rows of `S` by each of their `n` values. -/
def Indexes (cells : R → List V) (S : Set R) (n : ℕ) (index : List (coll.Buckets V R)) : Prop :=
  index.length = n ∧ ∀ i b, index[i]? = some b → ∀ v, b v = having cells S i v

theorem Indexes.change {cells : R → List V} {S S' : Set R} {n : ℕ}
    {index : List (coll.Buckets V R)} (h : Indexes cells S n index)
    (f : ℕ → coll.Buckets V R → coll.Buckets V R)
    (hf : ∀ i b, i < n → (∀ v, b v = having cells S i v) → ∀ v, f i b v = having cells S' i v) :
    Indexes cells S' n (index.mapIdx f) := by
  refine ⟨by simpa using h.1, ?_⟩
  intro i b hb
  rw [List.getElem?_mapIdx, Option.map_eq_some_iff] at hb
  obtain ⟨b₀, hb₀, rfl⟩ := hb
  have := (List.getElem?_eq_some_iff.1 hb₀).1
  exact hf i b₀ (by have := h.1; omega) (h.2 i b₀ hb₀)

theorem index_row_spec (K : coll.Key V) (I : coll.Tuple R V) {cells : R → List V}
    (hC : Cells I cells) (index : alloc.vec.Vec (coll.Buckets V R)) (r : R) {S : Set R} {n : ℕ}
    (h : Indexes cells S n index.val) (hr : (cells r).length = n) :
    Table.index_row K I index r ⦃ x => Indexes cells (insert r S) n x.val ⦄ := by
  unfold Table.index_row Table.index_row_loop
  obtain ⟨s, hs, hsv⟩ := hC r
  refine WP.spec_mono (map_loop (fun i b => match (cells r)[i]? with
    | some v => Function.update b v (insert r (b v))
    | none => b) index _ ?_ ?_) ?_
  · intro ix i hl hi
    have hi' : i.val < s.val.length := by rw [hsv, hr, ← h.1, ← hl]; exact hi
    have hg : Slice.index_usize s i = ok s.val[i.val] := by
      unfold Slice.index_usize; simp [hi']
    unfold Table.index_row_loop.body
    have hc : (cells r)[i.val]? = some s.val[i.val] := by
      rw [← hsv]; exact List.getElem?_eq_getElem hi'
    simp [(lt_len ix i).2 hi, hs, hg, index_mut_usize_eq, hi, coll.dup, coll.Buckets.add, hc]
  · intro ix i hi
    unfold Table.index_row_loop.body
    simp [(lt_len ix i).not.2 hi]
  · intro x hx
    rw [hx]
    refine h.change _ ?_
    intro i b hi hb v
    have hi' : i < (cells r).length := by omega
    rw [List.getElem?_eq_getElem hi']
    dsimp only
    by_cases e : v = (cells r)[i]
    · subst e
      rw [Function.update_self, hb]
      ext r'
      simp only [having, Set.mem_insert_iff, Set.mem_setOf_eq]
      constructor
      · rintro (rfl | ⟨h₁, h₂⟩)
        · exact ⟨Or.inl rfl, List.getElem?_eq_getElem hi'⟩
        · exact ⟨Or.inr h₁, h₂⟩
      · rintro ⟨rfl | h₁, h₂⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h₁, h₂⟩
    · rw [Function.update_of_ne e, hb]
      ext r'
      simp only [having, Set.mem_insert_iff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨h₁, h₂⟩; exact ⟨Or.inr h₁, h₂⟩
      · rintro ⟨rfl | h₁, h₂⟩
        · rw [List.getElem?_eq_getElem hi'] at h₂
          exact absurd (Option.some.inj h₂).symm e
        · exact ⟨h₁, h₂⟩

theorem unindex_row_spec (K : coll.Key V) (I : coll.Tuple R V) {cells : R → List V}
    (hC : Cells I cells) (index : alloc.vec.Vec (coll.Buckets V R)) (r : R) {S : Set R} {n : ℕ}
    (h : Indexes cells S n index.val) (hr : n ≤ (cells r).length) :
    Table.unindex_row K I index r ⦃ x => Indexes cells (S \ {r}) n x.val ⦄ := by
  unfold Table.unindex_row Table.unindex_row_loop
  obtain ⟨s, hs, hsv⟩ := hC r
  refine WP.spec_mono (map_loop (fun i b => match (cells r)[i]? with
    | some v => Function.update b v (b v \ {r})
    | none => b) index _ ?_ ?_) ?_
  · intro ix i hl hi
    have hi' : i.val < s.val.length := by rw [hsv]; have := h.1; omega
    have hg : Slice.index_usize s i = ok s.val[i.val] := by
      unfold Slice.index_usize; simp [hi']
    unfold Table.unindex_row_loop.body
    have hc : (cells r)[i.val]? = some s.val[i.val] := by
      rw [← hsv]; exact List.getElem?_eq_getElem hi'
    simp [(lt_len ix i).2 hi, hs, hg, index_mut_usize_eq, hi, coll.Buckets.remove, hc]
  · intro ix i hi
    unfold Table.unindex_row_loop.body
    simp [(lt_len ix i).not.2 hi]
  · intro x hx
    rw [hx]
    refine h.change _ ?_
    intro i b hi hb v
    have hi' : i < (cells r).length := by omega
    rw [List.getElem?_eq_getElem hi']
    dsimp only
    by_cases e : v = (cells r)[i]
    · subst e
      rw [Function.update_self, hb]
      ext r'
      simp only [having, Set.mem_sdiff, Set.mem_setOf_eq, Set.mem_singleton_iff]
      tauto
    · rw [Function.update_of_ne e, hb]
      ext r'
      simp only [having, Set.mem_sdiff, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h₁, h₂⟩
        refine ⟨⟨h₁, ?_⟩, h₂⟩
        rintro rfl
        rw [List.getElem?_eq_getElem hi'] at h₂
        exact e (Option.some.inj h₂).symm
      · rintro ⟨⟨h₁, _⟩, h₂⟩; exact ⟨h₁, h₂⟩

/-! ### Building indexes -/

/-- The indexes of the rows `S` of a table with `n` columns, if there are any. -/
def IndexOk (cells : R → List V) (S : Set R) (n : ℕ) (index : List (coll.Buckets V R)) : Prop :=
  index = [] ∨ Indexes cells S n index

theorem empty_index_spec (K : coll.Key V) (I : coll.Tuple R V) (cells : R → List V) (n : Usize) :
    Table.build_index_loop0 K I n (alloc.vec.Vec.new (coll.Buckets V R)) ⦃ x =>
      Indexes cells ∅ n.val x.val ⦄ := by
  unfold Table.build_index_loop0
  refine loop.spec_decr_nat (fun x => n.val - x.val.length)
    (fun x => x.val.length ≤ n.val ∧ ∀ b ∈ x.val, b = fun _ => ∅) _ _ _ ?_ ?_
  · rintro ix ⟨hl, hb⟩
    unfold Table.build_index_loop0.body
    by_cases h : ix.val.length < n.val
    · have h' : alloc.vec.Vec.len ix < n := by scalar_tac
      simp only [h', if_true]
      refine go (x := fun _ => ∅) rfl ?_
      refine WP.spec_bind (alloc.vec.Vec.push_spec ix _ (by scalar_tac)) ?_
      intro ix' hix
      refine (WP.spec_ok _).2 ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hix]; simp; omega
      · rw [hix]; intro b hb'
        rcases List.mem_append.1 hb' with h | h
        · exact hb b h
        · simpa using h
      · rw [hix]; simp; omega
    · have h' : ¬ alloc.vec.Vec.len ix < n := by scalar_tac
      simp only [h', if_false]
      refine (WP.spec_ok _).2 ⟨by omega, ?_⟩
      intro i b hib v
      rw [hb b (List.mem_of_getElem? hib)]
      simp [having]
  · simp

theorem fill_index_spec (K : coll.Key V) (I : coll.Tuple R V) {cells : R → List V}
    (hC : Cells I cells) (index : alloc.vec.Vec (coll.Buckets V R)) (rows : alloc.vec.Vec R)
    {n : ℕ} (h : Indexes cells ∅ n index.val) (hr : ∀ r ∈ rows.val, (cells r).length = n) :
    Table.build_index_loop1 K I index rows 0#usize ⦃ x =>
      Indexes cells {r | r ∈ rows.val} n x.val ⦄ := by
  unfold Table.build_index_loop1
  refine loop.spec_decr_nat (fun x => rows.val.length - x.2.val)
    (fun x => x.2.val ≤ rows.val.length ∧
      Indexes cells {r | r ∈ rows.val.take x.2.val} n x.1.val) _ _ _ ?_ ?_
  · rintro ⟨ix, i⟩ ⟨hi, hx⟩
    dsimp only at hi hx ⊢
    unfold Table.build_index_loop1.body
    by_cases h : i.val < rows.val.length
    · simp only [(lt_len rows i).2 h, if_true]
      refine go (index_eq rows i h) ?_
      refine WP.spec_bind (index_row_spec K I hC ix rows.val[i.val] hx
        (hr _ (List.getElem_mem h))) ?_
      intro ix' hix
      refine WP.spec_bind (succ_spec i h (vec_le rows)) ?_
      intro j hj
      refine (WP.spec_ok _).2 ⟨⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
      have : insert rows.val[i.val] {r | r ∈ rows.val.take i.val} =
          {r | r ∈ rows.val.take j.val} := by
        ext r
        rw [hj, ← List.take_append_getElem h]
        simp only [Set.mem_insert_iff, Set.mem_setOf_eq, List.mem_append, List.mem_singleton]
        exact or_comm
      rwa [this] at hix
    · simp only [(lt_len rows i).not.2 h, if_false]
      refine (WP.spec_ok _).2 ?_
      rwa [List.take_of_length_le (by omega)] at hx
  · refine ⟨by simp, ?_⟩
    simpa using h

/-! ### Journals -/

theorem record_removals_spec (I : coll.Key R) (j : coll.Stack (Change R)) (rows : alloc.vec.Vec R) :
    table.record_removals I j rows ⦃ x => x = (rows.val.map Change.Remove).reverse ++ j ⦄ := by
  unfold table.record_removals table.record_removals_loop
  refine loop.spec_decr_nat (fun x => rows.val.length - x.2.val)
    (fun x => x.2.val ≤ rows.val.length ∧
      x.1 = ((rows.val.take x.2.val).map Change.Remove).reverse ++ j) _ _ _ ?_ ?_
  · rintro ⟨j', i⟩ ⟨hi, hx⟩
    dsimp only at hi hx ⊢
    unfold table.record_removals_loop.body
    by_cases h : i.val < rows.val.length
    · simp only [(lt_len rows i).2 h, if_true]
      refine go (index_eq rows i h) ?_
      refine go (x := rows.val[i.val]) rfl ?_
      refine go (x := Change.Remove rows.val[i.val] :: j') rfl ?_
      refine WP.spec_bind (succ_spec i h (vec_le rows)) ?_
      intro k hk
      refine (WP.spec_ok _).2 ⟨⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
      dsimp only
      rw [hk, hx, ← List.take_append_getElem h, List.map_append, List.reverse_append]
      rfl
    · simp only [(lt_len rows i).not.2 h, if_false]
      refine (WP.spec_ok _).2 ?_
      rw [hx, List.take_of_length_le (by omega)]
  · simp

end EnfflashCore
