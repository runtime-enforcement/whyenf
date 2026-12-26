/-
  **Rows in the state file**: a row, a list of rows, a set of rows, rows with numbers.
-/
import Proof.Named.State.Values

namespace EnfflashVerified.Gen.State
open Named Aeneas Aeneas.Std Result ControlFlow enfflash_core EnfflashCore

variable {V : Type} [Vals V]

/-! ### Reading one thing after the other -/

theorem Gives.step {β γ : Type} {dec : Slice U8 → Usize → Result (Option (β × Usize))} {a bs : List ℕ} {P : β → Prop}
    (hg : Gives dec a P) {s : Slice U8} {i : Usize} (h : At s i.val (a ++ bs)) {k : Option (β × Usize) → Result γ} {p : γ → Prop}
    (hk : ∀ b (j : Usize), P b → j.val = i.val + a.length → At s j.val bs → Ret (k (some (b, j))) p) :
    Ret (do let o ← dec s i; k o) p := by
  refine (hg s i h.left).bind ?_
  rintro _ ⟨b, j, rfl, hj, hb⟩
  exact hk b j hb hj (by rw [hj]; exact h.right)

/-- The last thing. -/
theorem Gives.last {β γ : Type} {dec : Slice U8 → Usize → Result (Option (β × Usize))} {a : List ℕ} {P : β → Prop}
    (hg : Gives dec a P) {s : Slice U8} {i : Usize} (h : At s i.val a) {k : Option (β × Usize) → Result γ} {p : γ → Prop}
    (hk : ∀ b (j : Usize), P b → j.val = i.val + a.length → Ret (k (some (b, j))) p) :
    Ret (do let o ← dec s i; k o) p :=
  hg.step (bs := []) (by rwa [List.append_nil]) fun b j hb hj _ => hk b j hb hj

/-- A loop that reads the elements of a vector. -/
theorem reads_vec {β : Type} {body : alloc.vec.Vec β × Usize × Bool → Result (ControlFlow (alloc.vec.Vec β × Usize × Bool) (alloc.vec.Vec β × Usize × Bool))}
    {s : Slice U8} {xs : List β} {bss : List (List ℕ)} {Q : β → List ℕ → Prop} (hQ : List.Forall₂ Q xs bss) {n : Usize} (hn : n.val = xs.length)
    (hstep : ∀ v (i : Usize) x bs, v.val.length < n.val → x ∈ xs → Q x bs → At s i.val bs →
      Ret (body (v, i, true)) fun r => ∃ v' j, r = .cont (v', j, true) ∧ v'.val = v.val ++ [x] ∧ j.val = i.val + bs.length)
    (hexit : ∀ v (i : Usize), v.val.length = n.val → Ret (body (v, i, true)) (· = .done (v, i, true)))
    {i : Usize} (hat : At s i.val bss.flatten) :
    Ret (loop body (alloc.vec.Vec.new β, i, true)) fun r => ∃ v j, r = (v, j, true) ∧ v.val = xs ∧ j.val = i.val + bss.flatten.length := by
  refine reads_loop (body := body) (s := s) (Good := fun pre p x => x.1.val = pre ∧ x.2.1.val = p ∧ x.2.2 = true)
    (Post := fun p r => ∃ v j, r = (v, j, true) ∧ v.val = xs ∧ j.val = p) hQ ?_ ?_
    (st := (alloc.vec.Vec.new β, i, true)) (p := i.val) ⟨by simp, rfl, rfl⟩ hat
  · rintro pre x suf p ⟨v, i, b⟩ bs hx hq ⟨h1, h2, h3⟩ hat
    dsimp only at h1 h2 h3; subst h1 h2 h3
    refine (hstep v i x bs (by rw [hn, hx]; simp) (by rw [hx]; simp) hq hat).mono ?_
    rintro _ ⟨v', j, rfl, h1, h2⟩
    exact ⟨_, rfl, h1, h2, rfl⟩
  · rintro p ⟨v, i, b⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3; subst h2 h3
    refine (hexit v i (by rw [h1, hn])).mono ?_
    rintro _ rfl
    exact ⟨_, rfl, v, i, rfl, h1, rfl⟩

/-- A loop that reads elements and puts them into a collection. -/
theorem reads_fold {α σ : Type} {body : σ × Usize × Usize × Bool → Result (ControlFlow (σ × Usize × Usize × Bool) (σ × Usize × Bool))}
    {s : Slice U8} {xs : List α} {bss : List (List ℕ)} {Q : α → List ℕ → Prop} (Good : List α → σ → Prop) (hQ : List.Forall₂ Q xs bss)
    {n : Usize} (hn : n.val = xs.length)
    (hstep : ∀ pre x suf a (i k : Usize) bs, xs = pre ++ x :: suf → k.val = pre.length → k.val < n.val → Good pre a → Q x bs → At s i.val bs →
      Ret (body (a, i, k, true)) fun r => ∃ a' j k', r = .cont (a', j, k', true) ∧ k'.val = k.val + 1 ∧ j.val = i.val + bs.length ∧ Good (pre ++ [x]) a')
    (hexit : ∀ a (i k : Usize), k.val = n.val → Ret (body (a, i, k, true)) (· = .done (a, i, true)))
    {a₀ : σ} (h0 : Good [] a₀) {i : Usize} (hat : At s i.val bss.flatten) :
    Ret (loop body (a₀, i, 0#usize, true)) fun r => ∃ a j, r = (a, j, true) ∧ Good xs a ∧ j.val = i.val + bss.flatten.length := by
  refine reads_loop (body := body) (s := s) (Good := fun pre p x => Good pre x.1 ∧ x.2.1.val = p ∧ x.2.2.1.val = pre.length ∧ x.2.2.2 = true)
    (Post := fun p r => ∃ a j, r = (a, j, true) ∧ Good xs a ∧ j.val = p) hQ ?_ ?_
    (st := (a₀, i, 0#usize, true)) (p := i.val) ⟨h0, rfl, rfl, rfl⟩ hat
  · rintro pre x suf p ⟨a, i, k, b⟩ bs hx hq ⟨h1, h2, h3, h4⟩ hat
    dsimp only at h1 h2 h3 h4; subst h2 h4
    refine (hstep pre x suf a i k bs hx h3 (by rw [hn, hx, h3]; simp) h1 hq hat).mono ?_
    rintro _ ⟨a', j, k', rfl, h1, h2, h5⟩
    exact ⟨_, rfl, h5, h2, by dsimp only; rw [h1, h3]; simp, rfl⟩
  · rintro p ⟨a, i, k, b⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4; subst h2 h4
    refine (hexit a i k (by rw [h3, hn])).mono ?_
    rintro _ rfl
    exact ⟨_, rfl, a, i, rfl, h1, rfl⟩

theorem not_lt_len {α : Type} {v : alloc.vec.Vec α} {n : Usize} (h : v.val.length = n.val) : ¬ alloc.vec.Vec.len v < n := by scalar_tac
theorem len_lt {α : Type} {v : alloc.vec.Vec α} {n : Usize} (h : v.val.length < n.val) : alloc.vec.Vec.len v < n := by scalar_tac

theorem vlen {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.len v).val = v.val.length := by simp
theorem dlen {α : Type} (v : alloc.vec.Vec α) : (Slice.len (alloc.vec.Vec.deref v)).val = v.val.length := by rw [← deref_val]; simp

/-! ### A row -/

variable (H : Host V)

/-- The bytes of a row: they can be read for every width that fits. -/
def RowB (r : Row V) : List V → List ℕ → Prop := fun ts bs => ∀ width : Option Usize, (∀ w, width = some w → w.val = r.val.length) →
  Read (fun ts s i => restore.row H.key H.const H.row s ts i width) (· = r) ts bs

variable {H} {o : alloc.vec.Vec U8} {t : Ts V}

theorem row_writes (hf : H.Ok) (ht : TOk H t) (r : Row V) : Ret (save.row H.key H.insp H.row o t r) (Step H o t (RowB H r)) := by
  unfold save.row
  refine rgo (x := r.deref) rfl ((usize_writes _ _).bind fun o1 h1 => ?_)
  rw [dlen] at h1
  have hs := Step.start (o' := o1) ht h1
  unfold save.row_loop
  refine (writes_loop (xs := r.val) (ValB H) ?_ ?_ ht).mono fun r' h => (hs.andThen h).mono ?_
  · intro o t i hi ht
    have hi' : i.val < r.deref.val.length := by rw [deref_val]; exact hi
    refine rgo_if (fun _ => rgo (slice_index_eq _ i hi') ((value_writes hf ht _).bind ?_)) (fun h => absurd ((slice_lt _ i).2 hi') h)
    rintro ⟨o', t'⟩ h
    refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨o', t', j, rfl, hj, ?_⟩
    simpa only [deref_val] using h
  · intro o t i hi
    exact rgo_if (fun h => absurd ((slice_lt _ i).1 h) (by rw [deref_val]; omega)) (fun _ => ret_ok.2 rfl)
  · rintro ts _ ⟨_, _, rfl, rfl, bss, rfl, hb⟩ width hw tsv rfl s i hat
    unfold restore.row
    refine (usize_reads r.deref.len).step (bs := bss.flatten) (by rw [dlen]; exact hat) ?_
    rintro _ j rfl hj hat
    refine Ret.bind (p := (· = true)) ?_ ?_
    · cases width with
      | none => exact ret_ok.2 rfl
      | some w => exact ret_ok.2 (decide_eq_true (UScalar.eq_of_val_eq ((dlen r).trans (hw w rfl).symm)))
    rintro _ rfl
    unfold restore.row_loop
    refine Ret.bind (reads_vec hb (dlen r) ?_ ?_ hat) ?_
    · intro v i x bs hv _ hq hat
      refine rgo_if (fun _ => rgo_if (fun _ => (hq tsv rfl).last hat ?_) (fun h => absurd (len_lt hv) h)) (fun h => absurd rfl h)
      rintro _ j rfl hj
      exact (ret_push _ _).bind fun v' hv' => ret_ok.2 ⟨v', j, rfl, hv', hj⟩
    · intro v i hv
      exact rgo_if (fun _ => rgo_if (fun h => absurd h (not_lt_len hv)) (fun _ => ret_ok.2 rfl)) (fun h => absurd rfl h)
    · rintro _ ⟨v, k, rfl, hv, hk⟩
      refine rgo (x := v) rfl (ret_ok.2 ⟨v, k, rfl, ?_, alloc.vec.Vec.ext _ _ hv⟩)
      rw [dlen] at hj
      simp only [List.length_append]; omega

/-! ### Rows -/

/-- The width asked for is the width of every row. -/
def Wide (width : Option Usize) (rs : List (Row V)) : Prop := ∀ w, width = some w → ∀ r ∈ rs, w.val = r.val.length

variable (H) in
def RowsListB (rs : alloc.vec.Vec (Row V)) : List V → List ℕ → Prop := fun ts bs => ∀ width, Wide width rs.val →
  Read (fun ts s i => restore.rows_list H.key H.const H.row s ts i width) (· = rs) ts bs

theorem ret_ofList {α : Type} (l : List α) : Ret (ofList l) fun v => v.val = l := by
  unfold ofList
  split
  · exact ret_ok.2 (by simp [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from, Slice.val, Data.ListN.ListN.from_to_inverse])
  · exact ret_fail

/-- The bytes of a list of rows: a number and the rows. -/
def RowsB (H : Host V) (rs : List (Row V)) : List V → List ℕ → Prop := Just (num rs.length) ⋆ Each (RowB H) rs

theorem rows_list_writes0 (hf : H.Ok) (ht : TOk H t) (rs : alloc.vec.Vec (Row V)) :
    Ret (save.rows_list H.key H.insp H.row o t rs) (Step H o t (RowsB H rs.val)) := by
  unfold save.rows_list
  refine (usize_writes _ _).bind fun o1 h1 => ?_
  rw [vlen] at h1
  have hs := Step.start (o' := o1) ht h1
  unfold save.rows_list_loop
  refine (writes_loop (xs := rs.val) (RowB H) ?_ ?_ ht).mono fun r' h => hs.andThen h
  · intro o t i hi ht
    refine rgo_if (fun _ => rgo (index_eq _ i hi) ((row_writes hf ht _).bind ?_)) (fun h => absurd ((lt_len _ i).2 hi) h)
    rintro ⟨o', t'⟩ h
    exact (ret_succ i).bind fun j hj => ret_ok.2 ⟨o', t', j, rfl, hj, h⟩
  · intro o t i hi
    exact rgo_if (fun h => absurd ((lt_len _ i).1 h) (by omega)) (fun _ => ret_ok.2 rfl)

theorem rows_list_reads {rs : alloc.vec.Vec (Row V)} {ts bs} (h : RowsB H rs.val ts bs) : RowsListB H rs ts bs := by
  obtain ⟨_, _, rfl, rfl, bss, rfl, hb⟩ := h
  rintro width hw tsv rfl s i hat
  unfold restore.rows_list
  refine (usize_reads (alloc.vec.Vec.len rs)).step (bs := bss.flatten) (by rw [vlen]; exact hat) ?_
  rintro _ j rfl hj hat
  unfold restore.rows_list_loop
  refine Ret.bind (reads_vec hb (vlen rs) ?_ ?_ hat) ?_
  · intro v i x bs hv hx hq hat
    refine rgo_if (fun _ => rgo_if (fun _ => (hq width (fun w h => hw w h x hx) tsv rfl).last hat ?_) (fun h => absurd (len_lt hv) h)) (fun h => absurd rfl h)
    rintro _ j rfl hj
    exact (ret_push _ _).bind fun v' hv' => ret_ok.2 ⟨v', j, rfl, hv', hj⟩
  · intro v i hv
    exact rgo_if (fun _ => rgo_if (fun h => absurd h (not_lt_len hv)) (fun _ => ret_ok.2 rfl)) (fun h => absurd rfl h)
  · rintro _ ⟨v, k, rfl, hv, hk⟩
    refine ret_ok.2 ⟨v, k, rfl, ?_, alloc.vec.Vec.ext _ _ hv⟩
    rw [vlen] at hj
    simp only [List.length_append]; omega

variable (H) in
/-- The bytes of a set of rows. -/
def FinB (S : Finset (Row V)) : List V → List ℕ → Prop := fun ts bs => ∀ w : Usize, (∀ r ∈ S, r.val.length = w.val) →
  Read (fun ts s i => restore.rows H.key H.const H.row s ts i w) (· = S) ts bs

theorem ret_usize_of {n : ℕ} (h : n ≤ Usize.max) : ∃ u : Usize, u.val = n :=
  ⟨UScalar.ofNatCore n (by have : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by simp [Usize.max, Usize.numBits]
                           have : 0 < 2 ^ UScalarTy.Usize.numBits := by positivity
                           omega), by simp⟩

open Classical in
theorem rows_reads {S : Finset (Row V)} {v : alloc.vec.Vec (Row V)} (hv : v.val = S.toList) {ts bs} (h : RowsB H v.val ts bs) : FinB H S ts bs := by
  revert h; revert bs; revert ts
  rintro ts _ ⟨_, _, rfl, rfl, bss, rfl, hb⟩ w hw tsv rfl s i hat
  unfold restore.rows
  refine (usize_reads (alloc.vec.Vec.len v)).step (bs := bss.flatten) (by rw [vlen]; exact hat) ?_
  rintro _ j rfl hj hat
  refine rgo (x := (∅ : Finset (Row V))) rfl ?_
  unfold restore.rows_loop
  refine Ret.bind (reads_fold (fun pre S' => S' = pre.toFinset) hb (vlen v) ?_ ?_ (by simp) hat) ?_
  · intro pre x suf a i k bs hx _ hk ha hq hat
    have hxS : x ∈ S := by rw [← Finset.mem_toList, ← hv, hx]; simp
    refine rgo_if (fun _ => rgo_if (fun _ => (hq (some w) (by rintro _ ⟨⟩; exact (hw x hxS).symm) tsv rfl).last hat ?_) (fun h => absurd hk h)) (fun h => absurd rfl h)
    rintro _ j rfl hj
    refine rgo rfl ((ret_succ k).bind fun k' hk' => ret_ok.2 ⟨_, j, k', rfl, hk', hj, ?_⟩)
    rw [ha]; ext y; simp [or_comm]
  · intro a i k hk
    exact rgo_if (fun _ => rgo_if (fun h => absurd (show k.val < _ from h) (by omega)) (fun _ => ret_ok.2 rfl)) (fun h => absurd rfl h)
  · rintro _ ⟨S', k, rfl, hS, hk⟩
    refine ret_ok.2 ⟨S', k, rfl, ?_, by rw [hS, hv]; simp⟩
    rw [vlen] at hj
    simp only [List.length_append]; omega

theorem rows_writes (hf : H.Ok) (ht : TOk H t) (S : Finset (Row V)) :
    Ret (save.rows H.key H.insp H.row o t S) (Step H o t (FinB H S)) := by
  unfold save.rows
  exact Ret.bind (ret_ofList _) fun v hv => (rows_list_writes0 hf ht v).mono fun r h => h.mono fun _ _ => rows_reads hv

end EnfflashVerified.Gen.State
