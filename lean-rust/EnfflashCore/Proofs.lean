/-
  The Rust functions of `enfflash/core/src/window.rs`, as translated by Aeneas in
  `Extracted/Funs.lean`, preserve the invariant.
-/
import EnfflashCore.Invariant
import EnfflashCore.Extracted.Funs

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow Model
open enfflash_core enfflash_core.window
open Classical WInv

variable {R : Type}

/-- The state `w` of a window is right after the observations `T`. -/
def Holds (w : Window R) (T : Obs R) : Prop :=
  WInv w.a.val (w.b.map fun x : U64 => x.val) w.now.val T w.active w.entering w.leaving w.latest

/-- The active rows of a window. -/
def rowsOf (act : Counts R) : Set R := {r | act r ≠ none}

/-! ### Changes -/

/-- Apply changes to a set of rows. -/
def replay (S : Set R) (l : Changes R) : Set R :=
  l.foldl (fun S x => if x.1 then insert x.2 S else S \ {x.2}) S

/-- `ch'` extends `ch` by changes that lead from the rows of `act` to those of `act'`, and
    concern only rows in `D`. -/
def Tracks (D : Set R) (act : Counts R) (ch : Changes R) (act' : Counts R) (ch' : Changes R) :
    Prop :=
  ∃ l, ch' = ch ++ l ∧ replay (rowsOf act) l = rowsOf act' ∧ ∀ x ∈ l, x.2 ∈ D

/-- The rows that have been observed. -/
def observed (T : Obs R) : Set R := {r | ∃ t, (t, r) ∈ T}

theorem mem_observed {T : Obs R} {p : ℕ → Prop} {r : R} (h : r ∈ rowsAt T p) : r ∈ observed T := by
  obtain ⟨⟨t, r'⟩, hx, rfl⟩ := Multiset.mem_map.1 h
  exact ⟨t, Multiset.mem_of_mem_filter hx⟩

theorem Tracks.refl (D : Set R) (act : Counts R) (ch : Changes R) : Tracks D act ch act ch :=
  ⟨[], by simp, rfl, by simp⟩

theorem Tracks.trans {a₁ a₂ a₃ : Counts R} {c₁ c₂ c₃ : Changes R} {D : Set R}
    (h : Tracks D a₁ c₁ a₂ c₂) (h' : Tracks D a₂ c₂ a₃ c₃) : Tracks D a₁ c₁ a₃ c₃ := by
  obtain ⟨l, rfl, hl, hd⟩ := h
  obtain ⟨l', rfl, hl', hd'⟩ := h'
  refine ⟨l ++ l', by simp, ?_, fun x hx => (List.mem_append.1 hx).elim (hd x) (hd' x)⟩
  rw [← hl', ← hl]; simp [replay, List.foldl_append]

theorem rowsOf_update_some (act : Counts R) (r : R) (n : U64) :
    rowsOf (Function.update act r (some n)) = insert r (rowsOf act) := by
  ext r'
  by_cases e : r' = r
  · subst e; simp [rowsOf]
  · simp [rowsOf, e]

theorem rowsOf_update_none (act : Counts R) (r : R) :
    rowsOf (Function.update act r none) = rowsOf act \ {r} := by
  ext r'
  by_cases e : r' = r
  · subst e; simp [rowsOf]
  · simp [rowsOf, e]

/-! ### One row enters or leaves -/

theorem enter_none (I : coll.Key R) (w : Window R) (r : R) (ch : Changes R)
    (h : w.active r = none) : Window.enter I w r ch =
      ok ({ w with active := Function.update w.active r (some 1#u64) }, ch ++ [(true, r)]) := by
  unfold Window.enter
  simp [coll.Counts.get, coll.dup, coll.Counts.set, coll.Changes.push, h]

theorem enter_some (I : coll.Key R) (w : Window R) (r : R) (ch : Changes R) {n : U64}
    (h : w.active r = some n) : Window.enter I w r ch = (do
      let m ← n + 1#u64
      ok ({ w with active := Function.update w.active r (some m) }, ch)) := by
  unfold Window.enter
  simp [coll.Counts.get, coll.dup, coll.Counts.set, coll.Changes.push, h]

theorem leave_gt (I : coll.Key R) (w : Window R) (r : R) (ch : Changes R) {n : U64}
    (h : w.active r = some n) (hn : n > 1#u64) : Window.leave I w r ch = (do
      let m ← n - 1#u64
      ok ({ w with active := Function.update w.active r (some m) }, ch)) := by
  unfold Window.leave
  have hn' : 1 < n.val := by simpa using hn
  simp [coll.Counts.get, coll.dup, coll.Counts.set, coll.Counts.remove, coll.Changes.push, h, hn']

theorem leave_le (I : coll.Key R) (w : Window R) (r : R) (ch : Changes R) {n : U64}
    (h : w.active r = some n) (hn : ¬ n > 1#u64) : Window.leave I w r ch =
      ok ({ w with active := Function.update w.active r none }, ch ++ [(false, r)]) := by
  unfold Window.leave
  have hn' : n.val ≤ 1 := by simpa using hn
  simp [coll.Counts.get, coll.dup, coll.Counts.set, coll.Counts.remove, coll.Changes.push, h, hn']

theorem enter_spec (I : coll.Key R) (w : Window R) (r : R) (ch : Changes R) {D : Set R}
    (hD : r ∈ D)
    (nz : ∀ r n, w.active r = some n → n.val ≠ 0) (hmax : cnt (w.active r) + 1 ≤ U64.max) :
    Window.enter I w r ch ⦃ x => ∃ act', x.1 = { w with active := act' } ∧
      (∀ r', cnt (act' r') = cnt (w.active r') + if r = r' then 1 else 0) ∧
      (∀ r n, act' r = some n → n.val ≠ 0) ∧ Tracks D w.active ch act' x.2 ⦄ := by
  have aux : ∀ n : U64, n.val = cnt (w.active r) + 1 →
      (∀ r', cnt (Function.update w.active r (some n) r') =
        cnt (w.active r') + if r = r' then 1 else 0) ∧
      (∀ r' m, Function.update w.active r (some n) r' = some m → m.val ≠ 0) := by
    intro n hn
    constructor <;> intro r'
    · by_cases e : r' = r
      · subst e; simp [hn]
      · rw [Function.update_of_ne e, if_neg (fun h => e h.symm), add_zero]
    · intro m
      by_cases e : r' = r
      · subst e; simp only [Function.update_self, Option.some.injEq]; rintro rfl; omega
      · rw [Function.update_of_ne e]; exact nz r' m
  cases h : w.active r with
  | none =>
    rw [enter_none I w r ch h, WP.spec_ok]
    obtain ⟨h₁, h₂⟩ := aux 1#u64 (by simp [h])
    refine ⟨_, rfl, h₁, h₂, [(true, r)], rfl, ?_, by simpa using hD⟩
    rw [rowsOf_update_some]; simp [replay]
  | some n =>
    simp only [h, cnt_some] at hmax aux
    rw [enter_some I w r ch h]
    refine WP.spec_bind (U64.add_spec (x := n) (y := 1#u64) (by simpa using hmax)) ?_
    intro m hm
    rw [WP.spec_ok]
    obtain ⟨h₁, h₂⟩ := aux m (by simpa using hm)
    refine ⟨_, rfl, h₁, h₂, [], by simp, ?_, by simp⟩
    rw [rowsOf_update_some, Set.insert_eq_of_mem (by simp [rowsOf, h])]; rfl

theorem leave_spec (I : coll.Key R) (w : Window R) (r : R) (ch : Changes R) {D : Set R}
    (hD : r ∈ D)
    (nz : ∀ r n, w.active r = some n → n.val ≠ 0) (hpos : 1 ≤ cnt (w.active r)) :
    Window.leave I w r ch ⦃ x => ∃ act', x.1 = { w with active := act' } ∧
      (∀ r', cnt (act' r') + (if r = r' then 1 else 0) = cnt (w.active r')) ∧
      (∀ r n, act' r = some n → n.val ≠ 0) ∧ Tracks D w.active ch act' x.2 ⦄ := by
  cases h : w.active r with
  | none => simp [h] at hpos
  | some n =>
    simp only [h, cnt_some] at hpos
    by_cases hn : n > 1#u64
    · rw [leave_gt I w r ch h hn]
      have hn' : 1 < n.val := by simpa using hn
      refine WP.spec_bind (U64.sub_spec (x := n) (y := 1#u64) (by simpa using hpos)) ?_
      rintro m ⟨hm, _⟩
      have hm : m.val = n.val - 1 := by simpa using hm
      rw [WP.spec_ok]
      refine ⟨_, rfl, ?_, ?_, [], by simp, ?_, by simp⟩
      · intro r'
        by_cases e : r' = r
        · subst e; simp [h, hm]; omega
        · rw [Function.update_of_ne e, if_neg (fun h => e h.symm), add_zero]
      · intro r' m'
        by_cases e : r' = r
        · subst e; simp only [Function.update_self, Option.some.injEq]; rintro rfl; omega
        · rw [Function.update_of_ne e]; exact nz r' m'
      · rw [rowsOf_update_some, Set.insert_eq_of_mem (by simp [rowsOf, h])]; rfl
    · rw [leave_le I w r ch h hn, WP.spec_ok]
      have hn' : n.val = 1 := by
        have : ¬ 1 < n.val := by simpa using hn
        omega
      refine ⟨_, rfl, ?_, ?_, [(false, r)], rfl, ?_, by simpa using hD⟩
      · intro r'
        by_cases e : r' = r
        · subst e; simp [h, hn']
        · rw [Function.update_of_ne e, if_neg (fun h => e h.symm), add_zero]
      · intro r' m'
        by_cases e : r' = r
        · subst e; simp
        · rw [Function.update_of_ne e]; exact nz r' m'
      · rw [rowsOf_update_none]; simp [replay]

/-! ### All rows of a time enter or leave -/

theorem count_take_succ (l : List R) (i : ℕ) (hi : i < l.length) (r : R) :
    (l.take (i + 1)).count r = (l.take i).count r + if l[i] = r then 1 else 0 := by
  rw [← List.take_append_getElem hi, List.count_append]
  congr 1
  simp [List.count_singleton]

theorem count_take_le (l : List R) (i : ℕ) (r : R) : (l.take i).count r ≤ l.count r :=
  (List.take_sublist i l).count_le r

theorem enterAll_spec (I : coll.Key R) (w : Window R) (ch : Changes R) (rows : alloc.vec.Vec R)
    {D : Set R} (hD : ∀ r ∈ rows.val, r ∈ D)
    (nz : ∀ r n, w.active r = some n → n.val ≠ 0)
    (hmax : ∀ r, cnt (w.active r) + rows.val.count r ≤ U64.max) :
    Window.advance_loop0_loop0 I w ch rows 0#usize ⦃ x =>
      ∃ act', x.1 = { w with active := act' } ∧
        (∀ r, cnt (act' r) = cnt (w.active r) + rows.val.count r) ∧
        (∀ r n, act' r = some n → n.val ≠ 0) ∧ Tracks D w.active ch act' x.2 ⦄ := by
  unfold Window.advance_loop0_loop0
  refine loop.spec_decr_nat (fun x => rows.val.length - x.2.2.val)
    (fun x => x.2.2.val ≤ rows.val.length ∧ ∃ act', x.1 = { w with active := act' } ∧
        (∀ r, cnt (act' r) = cnt (w.active r) + (rows.val.take x.2.2.val).count r) ∧
        (∀ r n, act' r = some n → n.val ≠ 0) ∧ Tracks D w.active ch act' x.2.1) _ _ _ ?_ ?_
  · rintro ⟨w₁, ch₁, i⟩ ⟨hi, act₁, hw, hc, hnz, ht⟩
    dsimp only at hi hw hc hnz ht ⊢
    subst hw
    unfold Window.advance_loop0_loop0.body
    by_cases hlt : i.val < rows.val.length
    · have hlt' : i < alloc.vec.Vec.len rows := by scalar_tac
      simp only [hlt', if_true, alloc.vec.Vec.index_slice_index]
      refine WP.spec_bind (alloc.vec.Vec.index_usize_spec rows i (by scalar_tac)) ?_
      rintro r hr
      have hcr := count_take_succ rows.val i.val hlt
      have hb := count_take_le rows.val (i.val + 1) r
      have hm := hmax r
      rw [hcr, if_pos hr.symm] at hb
      refine WP.spec_bind (enter_spec I _ r ch₁ (hD r (by rw [hr]; exact List.getElem_mem _)) hnz (by dsimp only; rw [hc]; omega)) ?_
      rintro ⟨w₂, ch₂⟩ ⟨act₂, hw₂, hc₂, hnz₂, ht₂⟩
      dsimp only at hw₂ hc₂ hnz₂ ht₂ ⊢
      refine WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)) ?_
      intro j hj
      have hj : j.val = i.val + 1 := by simpa using hj
      rw [WP.spec_ok]
      refine ⟨⟨by dsimp only; omega, act₂, hw₂, ?_, hnz₂, ht.trans ht₂⟩, by dsimp only; omega⟩
      intro r'
      dsimp only
      rw [hc₂, hc, hj, hcr, ← hr, add_assoc]
    · have hlt' : ¬ i < alloc.vec.Vec.len rows := by scalar_tac
      simp only [hlt', if_false, WP.spec_ok]
      refine ⟨act₁, rfl, ?_, hnz, ht⟩
      intro r
      rw [hc, List.take_of_length_le (by omega)]
  · exact ⟨by simp, w.active, rfl, by simp, nz, Tracks.refl _ _ _⟩

theorem leaveAll_spec (I : coll.Key R) (w : Window R) (ch : Changes R) (rows : alloc.vec.Vec R)
    {D : Set R} (hD : ∀ r ∈ rows.val, r ∈ D)
    (nz : ∀ r n, w.active r = some n → n.val ≠ 0)
    (hle : ∀ r, rows.val.count r ≤ cnt (w.active r)) :
    Window.advance_loop1_loop0 I w ch rows 0#usize ⦃ x =>
      ∃ act', x.1 = { w with active := act' } ∧
        (∀ r, cnt (act' r) + rows.val.count r = cnt (w.active r)) ∧
        (∀ r n, act' r = some n → n.val ≠ 0) ∧ Tracks D w.active ch act' x.2 ⦄ := by
  unfold Window.advance_loop1_loop0
  refine loop.spec_decr_nat (fun x => rows.val.length - x.2.2.val)
    (fun x => x.2.2.val ≤ rows.val.length ∧ ∃ act', x.1 = { w with active := act' } ∧
        (∀ r, cnt (act' r) + (rows.val.take x.2.2.val).count r = cnt (w.active r)) ∧
        (∀ r n, act' r = some n → n.val ≠ 0) ∧ Tracks D w.active ch act' x.2.1) _ _ _ ?_ ?_
  · rintro ⟨w₁, ch₁, i⟩ ⟨hi, act₁, hw, hc, hnz, ht⟩
    dsimp only at hi hw hc hnz ht ⊢
    subst hw
    unfold Window.advance_loop1_loop0.body
    by_cases hlt : i.val < rows.val.length
    · have hlt' : i < alloc.vec.Vec.len rows := by scalar_tac
      simp only [hlt', if_true, alloc.vec.Vec.index_slice_index]
      refine WP.spec_bind (alloc.vec.Vec.index_usize_spec rows i (by scalar_tac)) ?_
      rintro r hr
      have hcr := count_take_succ rows.val i.val hlt
      have hb := count_take_le rows.val (i.val + 1) r
      have hm := hle r
      have hcr' := hc r
      rw [hcr, if_pos hr.symm] at hb
      refine WP.spec_bind (leave_spec I _ r ch₁ (hD r (by rw [hr]; exact List.getElem_mem _)) hnz (by dsimp only; omega)) ?_
      rintro ⟨w₂, ch₂⟩ ⟨act₂, hw₂, hc₂, hnz₂, ht₂⟩
      dsimp only at hw₂ hc₂ hnz₂ ht₂ ⊢
      refine WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)) ?_
      intro j hj
      have hj : j.val = i.val + 1 := by simpa using hj
      rw [WP.spec_ok]
      refine ⟨⟨by dsimp only; omega, act₂, hw₂, ?_, hnz₂, ht.trans ht₂⟩, by dsimp only; omega⟩
      intro r'
      have h₁ := hc₂ r'
      have h₂ := hc r'
      dsimp only
      rw [hj, hcr, ← hr]
      omega
    · have hlt' : ¬ i < alloc.vec.Vec.len rows := by scalar_tac
      simp only [hlt', if_false, WP.spec_ok]
      refine ⟨act₁, rfl, ?_, hnz, ht⟩
      intro r
      rw [← hc, List.take_of_length_le (by omega)]
  · exact ⟨by simp, w.active, rfl, by simp, nz, Tracks.refl _ _ _⟩

/-! ### Schedules -/

instance : Finite U64 :=
  Finite.of_injective (fun k : U64 => (⟨k.val, by scalar_tac⟩ : Fin (U64.max + 1))) fun x y h =>
    UScalar.eq_of_val_eq (by simpa using h)

/-- The number of times with rows. -/
noncomputable def pending (s : Schedule R) : ℕ := Set.ncard {k : U64 | s k ≠ []}

theorem pop_cases (I : coll.Key R) (s : Schedule R) (u : U64)
    (hlen : ∀ k, (s k).length ≤ Usize.max) :
    (coll.Schedule.pop_until I s u = ok (none, s) ∧ ∀ k : U64, k.val ≤ u.val → s k = []) ∨
    ∃ k, ∃ rows : alloc.vec.Vec R, k.val ≤ u.val ∧ s k ≠ [] ∧ rows.val = s k ∧
      coll.Schedule.pop_until I s u = ok (some rows, Function.update s k []) := by
  unfold coll.Schedule.pop_until
  cases h : Model.Schedule.first s u with
  | none => exact Or.inl ⟨rfl, Schedule.first_none h⟩
  | some k =>
    obtain ⟨h₁, h₂⟩ := Schedule.first_some h
    refine Or.inr ⟨k, .from (s k) (hlen k), h₁, h₂, by simp, ?_⟩
    simp only [dif_pos (hlen k)]

theorem without_empty (s : Schedule R) : without s ∅ = s := by
  funext k; simp [without]

theorem without_ne {s : Schedule R} {P : Set U64} {k : U64} (h : without s P k ≠ []) :
    k ∉ P ∧ without s P k = s k := by
  unfold without at *
  split_ifs at h ⊢ with hk
  · exact absurd rfl h
  · exact ⟨hk, rfl⟩

theorem update_without (s : Schedule R) (P : Set U64) (k : U64) :
    Function.update (without s P) k [] = without s (insert k P) := by
  funext k'
  by_cases e : k' = k
  · subst e; simp [without]
  · rw [Function.update_of_ne e]; simp [without, e]

theorem pending_update {s : Schedule R} {k : U64} (h : s k ≠ []) :
    pending (Function.update s k []) < pending s := by
  refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
  refine ⟨fun k' hk' => ?_, fun hsub => ?_⟩
  · by_cases e : k' = k
    · subst e; simp at hk'
    · simpa [Function.update_of_ne e] using hk'
  · have := hsub (show k ∈ {k | s k ≠ []} from h)
    simp at this

theorem length_without_le (s : Schedule R) (P : Set U64) (k : U64) :
    (without s P k).length ≤ (s k).length := by
  unfold without; split_ifs <;> simp

/-! ### Moving to a later time -/

section Advance
variable {a : ℕ} {b : Option ℕ} {now₀ : ℕ} {T : Obs R} {act₀ : Counts R} {ent lea : Schedule R}
  {latest : Set R}

theorem length_ent (h : WInv a b now₀ T act₀ ent lea latest) (k : U64) :
    (ent k).length ≤ T.card := by
  rw [← Multiset.coe_card, h.h_ent]; exact card_rowsAt_le _ _

theorem length_lea (h : WInv a b now₀ T act₀ ent lea latest) (k : U64) :
    (lea k).length ≤ T.card := by
  rw [← Multiset.coe_card, h.h_lea]; exact card_rowsAt_le _ _

theorem usize_le_u64 : Usize.max ≤ U64.max := by
  rcases Usize.bounds_eq with h | h <;> simp [h, U32.max_eq, U64.max_eq]

/-- The first loop of `advance`: the rows that are due enter. -/
theorem loop0_spec (I : coll.Key R) (w : Window R) (now : U64) (ch : Changes R)
    (h : WInv a b now₀ T w.active w.entering lea latest) (hn : now₀ ≤ now.val)
    (hT : T.card ≤ Usize.max) :
    Window.advance_loop0 I now w ch ⦃ x => ∃ P act' ch',
      x = (w.a, w.b, w.now, act', without w.entering P, w.leaving, w.latest, ch') ∧
      Entering a b now₀ now.val T P act' ∧ Tracks (observed T) w.active ch act' ch' ∧
      ∀ k : U64, k.val ≤ now.val → without w.entering P k = [] ⦄ := by
  unfold Window.advance_loop0
  refine loop.spec_decr_nat (fun x => pending x.1.entering)
    (fun x => ∃ P act', x.1 = { w with active := act', entering := without w.entering P } ∧
      Entering a b now₀ now.val T P act' ∧ Tracks (observed T) w.active ch act' x.2) _ _ _ ?_ ?_
  · rintro ⟨w₁, ch₁⟩ ⟨P, act₁, hw, hE, ht⟩
    dsimp only at hw ht ⊢
    subst hw
    unfold Window.advance_loop0.body
    dsimp only
    rcases pop_cases I (without w.entering P) now (fun k =>
        (length_without_le _ _ _).trans ((length_ent h k).trans hT)) with
      ⟨he, hnone⟩ | ⟨k, rows, hk, hne, hrows, he⟩
    · rw [he]
      refine WP.spec_bind (WP.spec_ok _ |>.2 (rfl : _ = _)) ?_
      rintro _ rfl
      exact (WP.spec_ok _).2 ⟨P, act₁, ch₁, rfl, hE, ht, hnone⟩
    · rw [he]
      refine WP.spec_bind (WP.spec_ok _ |>.2 (rfl : _ = _)) ?_
      rintro _ rfl
      obtain ⟨hP, hkk⟩ := without_ne hne
      refine WP.spec_bind (enterAll_spec I _ ch₁ rows (D := observed T) (fun r hr => mem_observed (by
        rw [hrows, hkk, ← Multiset.mem_coe, h.h_ent] at hr; exact hr)) hE.nz ?_) ?_
      · intro r
        dsimp only
        rw [hrows, hkk, h.entering_num hE hk hP r]
        exact (num_le_card _ _ _).trans (hT.trans usize_le_u64)
      · rintro ⟨w₂, ch₂⟩ ⟨act₂, hw₂, hc₂, hnz₂, ht₂⟩
        dsimp only at hw₂ hc₂ hnz₂ ht₂ ⊢
        subst hw₂
        refine (WP.spec_ok _).2 ?_
        refine ⟨⟨insert k P, act₂, ?_, ?_, ht.trans ht₂⟩, ?_⟩
        · dsimp only; rw [update_without]
        · exact h.entering_step hE hk hP (fun r => by rw [hc₂, hrows, hkk]) hnz₂
        · exact pending_update hne
  · exact ⟨∅, w.active, by rw [without_empty], h.entering_start hn, Tracks.refl _ _ _⟩

/-- The second loop of `advance`: the rows that are due leave. -/
theorem loop1_spec (I : coll.Key R) (w : Window R) (now : U64) (ch : Changes R)
    (h : WInv a b now₀ T act₀ ent w.leaving latest)
    (hL : Leaving a b now₀ now.val T ∅ w.active) (hT : T.card ≤ Usize.max) :
    Window.advance_loop1 I now w ch ⦃ x => ∃ P act' ch',
      x = (w.a, w.b, w.now, act', w.entering, without w.leaving P, w.latest, ch') ∧
      Leaving a b now₀ now.val T P act' ∧ Tracks (observed T) w.active ch act' ch' ∧
      ∀ k : U64, k.val ≤ now.val → without w.leaving P k = [] ⦄ := by
  unfold Window.advance_loop1
  refine loop.spec_decr_nat (fun x => pending x.1.leaving)
    (fun x => ∃ P act', x.1 = { w with active := act', leaving := without w.leaving P } ∧
      Leaving a b now₀ now.val T P act' ∧ Tracks (observed T) w.active ch act' x.2) _ _ _ ?_ ?_
  · rintro ⟨w₁, ch₁⟩ ⟨P, act₁, hw, hE, ht⟩
    dsimp only at hw ht ⊢
    subst hw
    unfold Window.advance_loop1.body
    dsimp only
    rcases pop_cases I (without w.leaving P) now (fun k =>
        (length_without_le _ _ _).trans ((length_lea h k).trans hT)) with
      ⟨he, hnone⟩ | ⟨k, rows, hk, hne, hrows, he⟩
    · rw [he]
      refine WP.spec_bind (WP.spec_ok _ |>.2 (rfl : _ = _)) ?_
      rintro _ rfl
      exact (WP.spec_ok _).2 ⟨P, act₁, ch₁, rfl, hE, ht, hnone⟩
    · rw [he]
      refine WP.spec_bind (WP.spec_ok _ |>.2 (rfl : _ = _)) ?_
      rintro _ rfl
      obtain ⟨hP, hkk⟩ := without_ne hne
      refine WP.spec_bind (leaveAll_spec I _ ch₁ rows (D := observed T) (fun r hr => mem_observed (by
        rw [hrows, hkk, ← Multiset.mem_coe, h.h_lea] at hr; exact hr)) hE.nz ?_) ?_
      · intro r
        rw [hrows, hkk]
        exact h.leaving_count_le hE hk hP r
      · rintro ⟨w₂, ch₂⟩ ⟨act₂, hw₂, hc₂, hnz₂, ht₂⟩
        dsimp only at hw₂ hc₂ hnz₂ ht₂ ⊢
        subst hw₂
        refine (WP.spec_ok _).2 ?_
        refine ⟨⟨insert k P, act₂, ?_, ?_, ht.trans ht₂⟩, ?_⟩
        · dsimp only; rw [update_without]
        · exact h.leaving_step hE hk hP (fun r => by rw [← hc₂, hrows, hkk]) hnz₂
        · exact pending_update hne
  · exact ⟨∅, w.active, by rw [without_empty], hL, Tracks.refl _ _ _⟩

end Advance

/-- `advance` moves a window to a later time, and reports what changes. -/
theorem advance_spec (I : coll.Key R) (w : Window R) (T : Obs R) (now : U64) (ch : Changes R)
    (h : Holds w T) (hn : w.now.val ≤ now.val) (hT : T.card ≤ Usize.max) :
    Window.advance I w now ch ⦃ x => Holds x.1 T ∧ x.1.now = now ∧ x.1.a = w.a ∧ x.1.b = w.b ∧
      x.1.latest = ∅ ∧ Tracks (observed T) w.active ch x.1.active x.2 ⦄ := by
  unfold Window.advance
  have hs : coll.Set.clear I w.latest = ok ∅ := rfl
  rw [hs]
  refine WP.spec_bind (WP.spec_ok _ |>.2 (rfl : _ = _)) ?_
  rintro _ rfl
  refine WP.spec_bind (loop0_spec (a := w.a.val) (b := w.b.map fun x : U64 => x.val) (now₀ := w.now.val)
    (lea := w.leaving) (latest := w.latest) I _ now ch h hn hT) ?_
  rintro _ ⟨Pe, act₁, ch₁, rfl, hE, ht₁, hd₁⟩
  dsimp only at hE ht₁ hd₁ ⊢
  have hL := h.leaving_start hE (by scalar_tac) hd₁
  refine WP.spec_bind (loop1_spec (a := w.a.val) (b := w.b.map fun x : U64 => x.val) (now₀ := w.now.val)
    (act₀ := w.active) (ent := w.entering) (latest := w.latest) I _ now ch₁ h hL hT) ?_
  rintro _ ⟨Pl, act₂, ch₂, rfl, hL₂, ht₂, hd₂⟩
  dsimp only at hL₂ ht₂ hd₂ ⊢
  refine (WP.spec_ok _).2 ?_
  exact ⟨h.advance hn (by scalar_tac) hE.le hL₂ hd₁ hd₂, rfl, rfl, rfl, rfl, ht₁.trans ht₂⟩

end EnfflashCore
