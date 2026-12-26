/-
  **Windows in the state file.**
-/
import Proof.Named.State.Runs

namespace EnfflashVerified.Gen.State
open Named Aeneas Aeneas.Std Result ControlFlow enfflash_core EnfflashCore
open Classical

variable {V : Type} [Vals V]

variable {H : Host V} {o : alloc.vec.Vec U8} {t : Ts V}

theorem ret_listOf {α : Type} {s : Set α} (h : s.Finite) : Ret (listOf s) fun v => v.val.Nodup ∧ ∀ x, x ∈ v.val ↔ x ∈ s := by
  unfold listOf
  rw [dif_pos h]
  exact (ret_ofList _).mono fun v hv => by rw [hv]; exact ⟨Finset.nodup_toList _, by simp⟩

/-! ### A set of rows -/

/-- The bytes of a set. -/
def SetB (H : Host V) (S : Set (Row V)) : List V → List ℕ → Prop := fun ts bs => ∀ w : Usize, (∀ r ∈ S, r.val.length = w.val) →
  Read (fun ts s i => restore.set H.key H.const H.row s ts i w) (· = S) ts bs

theorem set_writes (hf : H.Ok) (ht : TOk H t) {S : Set (Row V)} (hfin : S.Finite) :
    Ret (save.set H.key H.insp H.row o t S) (Step H o t (SetB H S)) := by
  unfold save.set
  refine Ret.bind (ret_listOf hfin) fun v hv => (rows_list_writes0 hf ht v).mono fun r h => h.mono ?_
  rintro ts _ ⟨_, _, rfl, rfl, bss, rfl, hb⟩ w hw tsv rfl s i hat
  unfold restore.set
  refine (usize_reads (alloc.vec.Vec.len v)).step (bs := bss.flatten) (by rw [vlen]; exact hat) ?_
  rintro _ j rfl hj hat
  refine rgo (x := (∅ : Set (Row V))) rfl ?_
  unfold restore.set_loop
  refine Ret.bind (reads_fold (fun pre S' => S' = {r | r ∈ pre}) hb (vlen v) ?_ ?_ (by simp) hat) ?_
  · intro pre x suf a i k bs hx _ hk ha hq hat
    have hxS : x ∈ S := by rw [← hv.2, hx]; simp
    refine rgo_if (fun _ => rgo_if (fun _ => (hq (some w) (by rintro _ ⟨⟩; exact (hw x hxS).symm) tsv rfl).last hat ?_) (fun h => absurd hk h)) (fun h => absurd rfl h)
    rintro _ j rfl hj
    refine rgo rfl ((ret_succ k).bind fun k' hk' => ret_ok.2 ⟨_, j, k', rfl, hk', hj, ?_⟩)
    rw [ha]; ext y; simp [or_comm]
  · intro a i k hk
    exact rgo_if (fun _ => rgo_if (fun h => absurd (show k.val < _ from h) (by omega)) (fun _ => ret_ok.2 rfl)) (fun h => absurd rfl h)
  · rintro _ ⟨S', k, rfl, hS, hk⟩
    refine ret_ok.2 ⟨S', k, rfl, ?_, by rw [hS]; ext x; exact hv.2 x⟩
    rw [vlen] at hj
    simp only [List.length_append]; omega

/-! ### Rows with numbers -/

theorem counts_set {R : Type} (I : coll.Key R) (c : coll.Counts R) (r : R) (n : U64) :
    ∃ c', coll.Counts.set I c r n = ok c' ∧ c' r = some n ∧ ∀ r', r' ≠ r → c' r' = c r' :=
  ⟨_, rfl, Function.update_self .., fun _ h => Function.update_of_ne h ..⟩

/-- The bytes of the numbers of rows; no number is zero. -/
def CountsB (H : Host V) (c : coll.Counts (Row V)) : List V → List ℕ → Prop := fun ts bs => ∀ w : Usize,
  (∀ r n, c r = some n → r.val.length = w.val ∧ n.val ≠ 0) → Read (fun ts s i => restore.counts H.key H.const H.row s ts i w) (· = c) ts bs

theorem counts_writes (hf : H.Ok) (ht : TOk H t) {c : coll.Counts (Row V)} (hfin : {r | c r ≠ none}.Finite) :
    Ret (save.counts H.key H.insp H.row o t c) (Step H o t (CountsB H c)) := by
  unfold save.counts
  have hfin' : {p : (Row V) × U64 | c p.1 = some p.2}.Finite := by
    refine Set.Finite.subset (hfin.image fun r => (r, (c r).getD 0#u64)) ?_
    rintro ⟨r, n⟩ h
    have h : c r = some n := h
    exact ⟨r, by simp [h], by simp [h]⟩
  refine Ret.bind (ret_listOf hfin') fun v hv => (usize_writes _ _).bind fun o1 h1 => ?_
  rw [vlen] at h1
  have hs := Step.start (o' := o1) ht h1
  unfold save.counts_loop
  refine (writes_loop (xs := v.val) (fun x => RowB H x.1 ⋆ Just (num x.2.val)) ?_ ?_ ht).mono fun r' h => (hs.andThen h).mono ?_
  · intro o t i hi ht
    refine rgo_if (fun _ => rgo (index_eq _ i hi) ((row_writes hf ht _).bind ?_)) (fun h => absurd ((lt_len _ i).2 hi) h)
    rintro ⟨o', t'⟩ h
    exact (number_writes _ _).bind fun o2 h2 => (ret_succ i).bind fun j hj => ret_ok.2 ⟨o2, t', j, rfl, hj, h.just h2⟩
  · intro o t i hi
    exact rgo_if (fun h => absurd ((lt_len _ i).1 h) (by omega)) (fun _ => ret_ok.2 rfl)
  rintro ts _ ⟨_, _, rfl, rfl, bss, rfl, hb⟩ w hw tsv rfl s i hat
  unfold restore.counts
  refine (usize_reads (alloc.vec.Vec.len v)).step (bs := bss.flatten) (by rw [vlen]; exact hat) ?_
  rintro _ j rfl hj hat
  refine rgo (x := fun _ => none) rfl ?_
  unfold restore.counts_loop
  refine Ret.bind (reads_fold (fun pre c' => ∀ r, c' r = if ∃ n, (r, n) ∈ pre then c r else none) hb (vlen v) ?_ ?_ (by simp) hat) ?_
  · rintro pre ⟨r, n⟩ suf a i k _ hx _ hk ha ⟨a1, _, rfl, hq, rfl⟩ hat
    have hxS : c r = some n := (hv.2 (r, n)).1 (by rw [hx]; simp)
    refine rgo_if (fun _ => rgo_if (fun _ => (hq (some w) (by rintro _ ⟨⟩; exact (hw r n hxS).1.symm) tsv rfl).step hat ?_) (fun h => absurd hk h)) (fun h => absurd rfl h)
    rintro b j rfl hj hat
    refine (number_reads n).last hat ?_
    rintro b_1 j' rfl hj'
    obtain ⟨c'', hc0, hc1, hc2⟩ := counts_set H.row.KeyInst a b b_1
    refine rgo_if (fun h => absurd (by rw [h]; rfl) (hw _ _ hxS).2) (fun _ => rgo hc0 ((ret_succ k).bind fun k' hk' => ret_ok.2 ⟨_, j', k', rfl, hk', by simp only [List.length_append]; omega, ?_⟩))
    intro r'
    by_cases hr : r' = b
    · subst hr
      rw [hc1, if_pos ⟨b_1, by simp⟩, hxS]
    · rw [hc2 r' hr, ha]
      have : (∃ n, (r', n) ∈ pre ++ [(b, b_1)]) ↔ ∃ n, (r', n) ∈ pre := by simp [hr]
      simp only [this]
  · intro a i k hk
    exact rgo_if (fun _ => rgo_if (fun h => absurd (show k.val < _ from h) (by omega)) (fun _ => ret_ok.2 rfl)) (fun h => absurd rfl h)
  · rintro _ ⟨c', k, rfl, hc, hk⟩
    refine ret_ok.2 ⟨c', k, rfl, ?_, ?_⟩
    · rw [vlen] at hj
      simp only [List.length_append]; omega
    · funext r
      rw [hc]
      split_ifs with h
      · rfl
      · cases hr : c r with
        | none => rfl
        | some n => exact absurd ⟨n, (hv.2 (r, n)).2 hr⟩ h

/-! ### Rows with times -/

/-- The bytes of the rows of a schedule; the order of the rows of one time does not matter. -/
def ScheduleB (H : Host V) (c : coll.Schedule (Row V)) : List V → List ℕ → Prop := fun ts bs => ∀ w : Usize,
  (∀ k, ∀ r ∈ c k, r.val.length = w.val) →
    Read (fun ts s i => restore.schedule H.key H.const H.row s ts i w) (fun c' => ∀ k, (c' k : Multiset (Row V)) = c k) ts bs

theorem push_copies_ret (I : coll.Key (Row V)) (c : coll.Schedule (Row V)) (k : U64) (r : Row V) (n : Usize) :
    Ret (restore.push_copies I c k r n) fun c' => c' = Function.update c k (c k ++ List.replicate n.val r) := by
  unfold restore.push_copies restore.push_copies_loop
  refine Ret.loop (fun x : coll.Schedule (Row V) × Usize => x.2.val ≤ n.val ∧ x.1 = Function.update c k (c k ++ List.replicate x.2.val r))
    (fun x => n.val - x.2.val) _ ?_ ⟨by simp, by simp⟩
  rintro ⟨c', j⟩ ⟨hj, hc⟩
  dsimp only at hj hc ⊢
  unfold restore.push_copies_loop.body
  refine rgo_if (fun h => ?_) (fun h => ret_ok.2 ?_)
  · have h : j.val < n.val := h
    refine rgo rfl ((ret_succ j).bind fun j' hj' => ret_ok.2 ⟨⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩)
    dsimp only
    rw [hc, hj', List.replicate_succ']
    simp [Model.Schedule.push]
  · have h : ¬ j.val < n.val := h
    show c' = _
    rw [hc, show j.val = n.val by omega]

/-- `due` reads the rows of one time. -/
theorem due_reads {rs : List (Row V)} {tsv : alloc.vec.Vec V} {bs : List ℕ} (h : CopiesB H rs tsv.val bs) (hmax : rs.length ≤ Usize.max) {w : Usize}
    (hw : ∀ r ∈ rs, r.val.length = w.val) (k : U64) (c : coll.Schedule (Row V)) {s : Slice U8} {i : Usize} (hat : At s i.val bs) :
    Ret (restore.due H.key H.const H.row s tsv i w k c) fun r => ∃ (j : Usize) (c' : coll.Schedule (Row V)), r = (some j, c') ∧ j.val = i.val + bs.length ∧
      (c' k : Multiset (Row V)) = c k + rs ∧ ∀ k', k' ≠ k → c' k' = c k' := by
  obtain ⟨_, _, rfl, rfl, bss, rfl, hb⟩ := h
  have hrl : (runs rs).length ≤ rs.length := by
    have h1 := congrArg List.length (runs_flat rs)
    rw [← h1, List.length_flatMap]
    have : (runs rs).length = ((runs rs).map fun _ => 1).sum := by simp
    rw [this]
    refine List.sum_le_sum fun g hg => ?_
    have := runs_pos rs g hg
    simp only [List.length_replicate]; omega
  obtain ⟨n, hn⟩ := ret_usize_of (show (runs rs).length ≤ Usize.max by omega)
  unfold restore.due
  refine (usize_reads n).step (bs := bss.flatten) (by rw [hn]; exact hat) ?_
  rintro _ j rfl hj hat
  unfold restore.due_loop
  refine Ret.bind (reads_fold (fun pre c' => (c' k : Multiset (Row V)) = c k + ((pre.flatMap fun g => List.replicate g.2 g.1 : List (Row V)) : Multiset (Row V)) ∧ ∀ k', k' ≠ k → c' k' = c k')
    hb hn ?_ ?_ (by simp) hat) ?_
  · rintro pre ⟨r, m⟩ suf a i q _ hx _ hk ⟨ha, ha'⟩ ⟨a1, _, rfl, hq, rfl⟩ hat
    have hg : (r, m) ∈ runs rs := by rw [hx]; simp
    obtain ⟨hr, hm⟩ := runs_mem hg
    have hm0 := runs_pos _ _ hg
    dsimp only at hr hm hm0 hq hat ⊢
    refine rgo_if (fun _ => rgo_if (fun _ => (hq (some w) (by rintro _ ⟨⟩; exact (hw r hr).symm) tsv rfl).step hat ?_) (fun h => absurd hk h)) (fun h => absurd rfl h)
    rintro b j rfl hj hat
    obtain ⟨u, hu⟩ := ret_usize_of (show m ≤ Usize.max by omega)
    refine (usize_reads u).last (by rw [hu]; exact hat) ?_
    rintro b_1 j' rfl hj'
    refine rgo_if (fun h => absurd (by rw [h]; rfl) (show b_1.val ≠ 0 by omega)) (fun _ => (push_copies_ret _ _ _ _ _).bind fun c'' hc => (ret_succ q).bind fun q' hq' =>
      ret_ok.2 ⟨_, j', q', rfl, hq', by simp only [List.length_append]; rw [hu] at hj'; omega, ?_, ?_⟩)
    · rw [hc, Function.update_self, hu, ← Multiset.coe_add, ha, List.flatMap_append, ← Multiset.coe_add, add_assoc]; simp
    · intro k' hk'
      rw [hc, Function.update_of_ne hk', ha' k' hk']
  · intro a i k hk
    exact rgo_if (fun _ => rgo_if (fun h => absurd (show k.val < _ from h) (by omega)) (fun _ => ret_ok.2 rfl)) (fun h => absurd rfl h)
  · rintro _ ⟨c', q, rfl, ⟨hc, hc'⟩, hk⟩
    refine ret_ok.2 ⟨q, c', rfl, ?_, by rw [hc, runs_flat], hc'⟩
    rw [hn] at hj
    simp only [List.length_append]; omega

theorem schedule_writes (hf : H.Ok) (ht : TOk H t) (c : coll.Schedule (Row V)) :
    Ret (save.schedule H.key H.insp H.row o t c) (Step H o t (ScheduleB H c)) := by
  unfold save.schedule
  -- the times with rows
  refine Ret.bind (p := fun v : alloc.vec.Vec (U64 × alloc.vec.Vec (Row V)) => (v.val.map (·.1)).Nodup ∧ (∀ x ∈ v.val, x.2.val = c x.1) ∧
      ∀ k, c k ≠ [] → k ∈ v.val.map (·.1)) ?_ fun v hv => (usize_writes _ _).bind fun o1 h1 => ?_
  · unfold coll.Schedule.entries
    rw [dif_pos (Set.toFinite _)]
    split
    · refine (ret_ofList _).mono fun v hv => ?_
      rw [hv, List.map_map]
      refine ⟨?_, ?_, ?_⟩
      · simpa [Function.comp_def] using Finset.nodup_toList _
      · intro x hx
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
        simp [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from, Slice.val, Data.ListN.ListN.from_to_inverse]
      · intro k hk; simpa [Function.comp_def] using hk
    · exact ret_fail
  obtain ⟨hnd, hrows, hall⟩ := hv
  rw [vlen] at h1
  have hs := Step.start (o' := o1) ht h1
  unfold save.schedule_loop
  refine (writes_loop (xs := v.val) (fun x => Just (num x.1.val) ⋆ CopiesB H x.2.val) ?_ ?_ ht).mono fun r' h => (hs.andThen h).mono ?_
  · intro o t i hi ht
    refine rgo_if (fun _ => rgo (index_eq _ i hi) ((number_writes _ _).bind fun o2 h2 => (copies_writes hf ht _).bind ?_)) (fun h => absurd ((lt_len _ i).2 hi) h)
    rintro ⟨o', t'⟩ h
    exact (ret_succ i).bind fun j hj => ret_ok.2 ⟨o', t', j, rfl, hj, (Step.start ht h2).andThen h⟩
  · intro o t i hi
    exact rgo_if (fun h => absurd ((lt_len _ i).1 h) (by omega)) (fun _ => ret_ok.2 rfl)
  rintro ts _ ⟨_, _, rfl, rfl, bss, rfl, hb⟩ w hw tsv rfl s i hat
  unfold restore.schedule
  refine (usize_reads (alloc.vec.Vec.len v)).step (bs := bss.flatten) (by rw [vlen]; exact hat) ?_
  rintro _ j rfl hj hat
  refine rgo (x := fun _ => []) rfl ?_
  unfold restore.schedule_loop
  refine Ret.bind (reads_fold (fun pre c' => ∀ k, (c' k : Multiset (Row V)) = if k ∈ pre.map (·.1) then (c k : Multiset (Row V)) else 0) hb (vlen v) ?_ ?_ (by simp) hat) ?_
  · rintro pre ⟨k, rs⟩ suf a i q _ hx _ hk ha ⟨_, a2, rfl, rfl, hq⟩ hat
    have hrs : rs.val = c k := hrows (k, rs) (by rw [hx]; simp)
    have hnew : k ∉ pre.map (·.1) := by
      rw [hx, List.map_append, List.nodup_append] at hnd
      intro h
      exact hnd.2.2 _ h _ (by simp) rfl
    refine rgo_if (fun _ => rgo_if (fun _ => (number_reads k).step hat ?_) (fun h => absurd hk h)) (fun h => absurd rfl h)
    rintro b j rfl hj hat
    refine (due_reads hq rs.property (w := w) (by rw [hrs]; exact hw _) b a hat).bind ?_
    rintro _ ⟨j', c', rfl, hj', h1, h2⟩
    refine (ret_succ q).bind fun q' hq' => ret_ok.2 ⟨_, j', q', rfl, hq', by simp only [List.length_append]; omega, ?_⟩
    intro k'
    by_cases hk' : k' = b
    · subst hk'
      rw [h1, ha, if_neg hnew, if_pos (by simp), hrs]; simp
    · rw [h2 k' hk', ha]
      simp [hk']
  · intro a i k hk
    exact rgo_if (fun _ => rgo_if (fun h => absurd (show k.val < _ from h) (by omega)) (fun _ => ret_ok.2 rfl)) (fun h => absurd rfl h)
  · rintro _ ⟨c', q, rfl, hc, hk⟩
    refine ret_ok.2 ⟨c', q, rfl, ?_, ?_⟩
    · rw [vlen] at hj
      simp only [List.length_append]; omega
    · intro k
      rw [hc]
      split_ifs with h
      · rfl
      · have : c k = [] := by by_contra hc; exact h (hall k hc)
        rw [this]; rfl

/-! ### A window -/

/-- `w'` is as good as `w`. -/
structure LikeWindow (w w' : window.Window (Row V)) : Prop where
  a : w'.a = w.a
  b : w'.b = w.b
  now : w'.now = w.now
  active : w'.active = w.active
  entering : ∀ k, (w'.entering k : Multiset (Row V)) = w.entering k
  leaving : ∀ k, (w'.leaving k : Multiset (Row V)) = w.leaving k
  latest : w'.latest = w.latest

/-- What a window needs to be written and read. -/
structure WindowFits (x : window.Window (Row V)) (w : ℕ) : Prop where
  finite : {r | x.active r ≠ none}.Finite
  active : ∀ r n, x.active r = some n → r.val.length = w ∧ n.val ≠ 0
  entering : ∀ k, ∀ r ∈ x.entering k, r.val.length = w
  leaving : ∀ k, ∀ r ∈ x.leaving k, r.val.length = w
  finite' : x.latest.Finite
  latest : ∀ r ∈ x.latest, r.val.length = w

def WindowB (H : Host V) (x : window.Window (Row V)) (w : ℕ) : List V → List ℕ → Prop := fun ts bs => ∀ w' : Usize, w'.val = w →
  Read (fun ts s i => restore.window H.key H.const H.row s ts i w') (LikeWindow x) ts bs

theorem window_writes (hf : H.Ok) (ht : TOk H t) {x : window.Window (Row V)} {w : ℕ} (hx : WindowFits x w) :
    Ret (save.window H.key H.insp H.row o t x) (Step H o t (WindowB H x w)) := by
  unfold save.window
  refine (number_writes _ _).bind fun o1 h1 => (opt_writes _ _).bind fun o2 h2 => (number_writes _ _).bind fun o3 h3 => ?_
  have s3 := ((Step.start ht h1).just h2).just h3
  refine (counts_writes hf s3.tok hx.finite).bind ?_
  rintro ⟨o4, t4⟩ h4
  have s4 := s3.andThen h4
  refine (schedule_writes hf s4.tok _).bind ?_
  rintro ⟨o5, t5⟩ h5
  have s5 := s4.andThen h5
  refine (schedule_writes hf s5.tok _).bind ?_
  rintro ⟨o6, t6⟩ h6
  have s6 := s5.andThen h6
  refine (set_writes hf s6.tok hx.finite').mono fun r h7 => (s6.andThen h7).mono ?_
  rintro ts _ ⟨_, b7, rfl, ⟨_, b6, rfl, ⟨_, b5, rfl, ⟨_, b4, rfl, ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, rfl⟩, q4⟩, q5⟩, q6⟩, q7⟩ w' rfl tsv rfl s i hat
  simp only [List.append_assoc] at hat
  unfold restore.window
  refine (number_reads _).step hat ?_
  rintro _ j1 rfl hj1 hat
  refine (opt_reads _).step hat ?_
  rintro _ j2 rfl hj2 hat
  refine (number_reads _).step hat ?_
  rintro _ j3 rfl hj3 hat
  refine (q4 w' hx.active tsv rfl).step hat ?_
  rintro _ j4 rfl hj4 hat
  refine (q5 w' hx.entering tsv rfl).step hat ?_
  rintro c5 j5 hc5 hj5 hat
  refine (q6 w' hx.leaving tsv rfl).step hat ?_
  rintro c6 j6 hc6 hj6 hat
  refine (q7 w' hx.latest tsv rfl).last hat ?_
  rintro _ j7 rfl hj7
  exact ret_ok.2 ⟨_, j7, rfl, by simp only [List.length_append]; omega, ⟨rfl, rfl, rfl, rfl, hc5, hc6, rfl⟩⟩

end EnfflashVerified.Gen.State
