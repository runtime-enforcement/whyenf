/-
  **Lists with repeated rows** (`copies` of `save.rs`): each run of equal rows is written once, with its length.
-/
import Proof.Named.State.Rows

namespace EnfflashVerified.Gen.State
open Named Aeneas Aeneas.Std Result ControlFlow enfflash_core EnfflashCore
open Classical

variable {V : Type} [Vals V]

/-! ### Runs -/

/-- The runs of equal elements, with their lengths. -/
noncomputable def runs {α : Type} : List α → List (α × ℕ)
  | [] => []
  | x :: xs => (x, (xs.takeWhile fun y => y = x).length + 1) :: runs (xs.dropWhile fun y => y = x)
termination_by l => l.length
decreasing_by simp only [List.length_cons]; have := (List.dropWhile_sublist (fun y => decide (y = x)) (l := xs)).length_le; omega

variable {α : Type}

theorem dropWhile_drop (p : α → Bool) (l : List α) : l.dropWhile p = l.drop (l.takeWhile p).length := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [List.dropWhile_cons, List.takeWhile_cons, h, ih]

theorem runs_flat (l : List α) : ((runs l).flatMap fun g => List.replicate g.2 g.1) = l := by
  fun_induction runs l with
  | case1 => rfl
  | case2 x xs ih =>
    rw [List.flatMap_cons, ih, List.replicate_succ, List.cons_append]
    congr 1
    have : List.replicate (xs.takeWhile fun y => y = x).length x = xs.takeWhile fun y => y = x := by
      symm; rw [List.eq_replicate_iff]
      exact ⟨rfl, fun b hb => by simpa using List.mem_takeWhile_imp hb⟩
    rw [this, List.takeWhile_append_dropWhile]

theorem runs_pos (l : List α) : ∀ g ∈ runs l, 0 < g.2 := by
  fun_induction runs l with
  | case1 => simp
  | case2 x xs ih => intro g hg; rcases List.mem_cons.1 hg with rfl | h; exacts [Nat.succ_pos _, ih g h]

theorem runs_mem {l : List α} {g : α × ℕ} (h : g ∈ runs l) : g.1 ∈ l ∧ g.2 ≤ l.length := by
  have hp := runs_pos l g h
  have hf := runs_flat l
  obtain ⟨a, b, hab⟩ := List.append_of_mem h
  rw [hab, List.flatMap_append, List.flatMap_cons] at hf
  constructor
  · rw [← hf]; simp [hp.ne']
  · have := congrArg List.length hf; simp at this; omega

/-- The number of runs that begin in `l`, after `prev`. -/
noncomputable def begins : Option α → List α → ℕ
  | _, [] => 0
  | prev, x :: xs => (if prev = some x then 0 else 1) + begins (some x) xs

theorem begins_some (x : α) (xs : List α) : begins (some x) xs = (runs (xs.dropWhile fun y => y = x)).length := by
  induction xs generalizing x with
  | nil => simp [begins, runs]
  | cons y ys ih =>
    by_cases h : y = x
    · subst h; simp [begins, ih, List.dropWhile_cons]
    · have h' : ¬ x = y := fun e => h e.symm
      simp only [begins, Option.some.injEq, h', if_false, ih y, List.dropWhile_cons, h, decide_false]
      simp only [Bool.false_eq_true, if_false]
      rw [runs, List.length_cons, Nat.add_comm]

theorem begins_none (xs : List α) : begins none xs = (runs xs).length := by
  cases xs with
  | nil => simp [begins, runs]
  | cons x xs => simp only [begins, begins_some, reduceCtorEq, if_false]; rw [runs, List.length_cons, Nat.add_comm]

/-- The elements equal to `x` at the head. -/
noncomputable def lead (x : α) (l : List α) : List α := l.takeWhile fun y => y = x

theorem lead_cons_eq {x y : α} (h : y = x) (l : List α) : lead x (y :: l) = y :: lead x l := by simp [lead, List.takeWhile_cons, h]
theorem lead_cons_ne {x y : α} (h : ¬ y = x) (l : List α) : lead x (y :: l) = [] := by simp [lead, List.takeWhile_cons, h]
theorem lead_le (x : α) (l : List α) : (lead x l).length ≤ l.length := (List.takeWhile_sublist _).length_le

theorem runs_cons (x : α) (xs : List α) : runs (x :: xs) = (x, (lead x xs).length + 1) :: runs (xs.drop (lead x xs).length) := by
  rw [runs, dropWhile_drop]; rfl

/-! ### Equal rows -/

variable {H : Host V}

theorem same_ret (a b : Row V) : Ret (save.same H.key H.row a b) fun r => (r = true ↔ a = b) := by
  unfold save.same
  refine rgo (x := a.deref) rfl (rgo (x := b.deref) rfl ?_)
  have hne : (Slice.len a.deref != Slice.len b.deref) = true ↔ a.val.length ≠ b.val.length := by
    rw [bne_iff_ne, Ne, Ne, ← dlen a, ← dlen b]
    exact not_congr ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
  refine rgo_if (fun h => ret_ok.2 ?_) (fun h => ?_)
  · simp only [Bool.false_eq_true, false_iff]
    rintro rfl; exact hne.1 h rfl
  have hl : a.val.length = b.val.length := by by_contra hc; exact h (hne.2 hc)
  unfold save.same_loop
  refine Ret.loop (fun x : Bool × Usize => x.2.val ≤ a.val.length ∧ (x.1 = true ↔ a.val.take x.2.val = b.val.take x.2.val))
    (fun x => a.val.length - x.2.val) _ ?_ ⟨by simp, by simp⟩
  rintro ⟨c, i⟩ ⟨hi, hc⟩
  dsimp only at hi hc ⊢
  unfold save.same_loop.body
  refine rgo_if (fun hlt => ?_) (fun hlt => ret_ok.2 ?_)
  · have hlt := (slice_lt _ i).1 hlt
    have hla : i.val < a.val.length := by rwa [deref_val] at hlt
    have hlb : i.val < b.val.length := by omega
    refine rgo (slice_index_eq _ i hlt) (rgo (slice_index_eq _ i (by rw [deref_val]; exact hlb)) (rgo rfl ?_))
    refine Ret.bind (p := fun d : Bool => (d = true ↔ a.val.take (i.val + 1) = b.val.take (i.val + 1))) ?_ fun d hd =>
      (ret_succ i).bind fun j hj => ret_ok.2 ⟨⟨by dsimp only; omega, by dsimp only; rw [hj]; exact hd⟩, by dsimp only; omega⟩
    rw [← List.take_append_getElem hla, ← List.take_append_getElem hlb]
    simp only [deref_val]
    refine rgo_if (fun he => ret_ok.2 ?_) (fun he => ret_ok.2 ?_)
    · have he : a.val[i.val] = b.val[i.val] := by simpa using he
      rw [hc, he]; exact ⟨fun h => by rw [h], fun h => List.append_cancel_right h⟩
    · have he : ¬ a.val[i.val] = b.val[i.val] := by simpa using he
      simp only [Bool.false_eq_true, false_iff]
      intro h
      exact he (by simpa using (List.append_inj' h rfl).2)
  · have : ¬ i.val < a.val.length := fun h => hlt ((slice_lt _ i).2 (by rwa [deref_val]))
    show c = true ↔ a = b
    rw [hc, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    exact ⟨alloc.vec.Vec.ext _ _, fun h => by rw [h]⟩

/-! ### `copies` -/

theorem count_ret (v : alloc.vec.Vec (Row V)) : Ret (save.copies_loop0 H.key H.row v 0#usize 0#usize) fun n => n.val = (runs v.val).length := by
  unfold save.copies_loop0
  refine Ret.loop (fun x : Usize × Usize => x.2.val ≤ v.val.length ∧
      x.1.val + begins (if x.2.val = 0 then none else v.val[x.2.val - 1]?) (v.val.drop x.2.val) = (runs v.val).length)
    (fun x => v.val.length - x.2.val) _ ?_ ⟨by simp, by simp [begins_none]⟩
  rintro ⟨g, i⟩ ⟨hi, hg⟩
  dsimp only at hi hg ⊢
  unfold save.copies_loop0.body
  refine rgo_if (fun hlt => ?_) (fun hlt => ret_ok.2 ?_)
  · have hlt := (lt_len _ i).1 hlt
    rw [List.drop_eq_getElem_cons hlt, begins] at hg
    refine Ret.bind (p := fun g' : Usize => g'.val + begins (some v.val[i.val]) (v.val.drop (i.val + 1)) = (runs v.val).length) ?_ fun g' hg' =>
      (ret_succ i).bind fun j hj => ret_ok.2 ⟨⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
    · refine rgo_if (fun h0 => ?_) (fun h0 => ?_)
      · have h0 : i.val = 0 := by rw [h0]; rfl
        rw [if_pos h0, if_neg (by simp)] at hg
        exact (ret_succ g).mono fun g' h => by omega
      · have h0 : i.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
        rw [if_neg h0] at hg
        refine rgo (index_eq v i hlt) ((ret_sub_usize (a := i) (b := 1#usize) (by simp; omega)).bind fun i' hi' => ?_)
        have hi' : i'.val = i.val - 1 := by simpa using hi'
        have hlt' : i'.val < v.val.length := by omega
        refine rgo (index_eq v i' hlt') ((same_ret _ _).bind fun b hb => rgo_if (fun hb' => ret_ok.2 ?_) (fun hb' => ?_))
        · have he := hb.1 hb'
          rw [if_pos (by rw [he, ← hi']; exact List.getElem?_eq_getElem hlt')] at hg; omega
        · have he : ¬ v.val[i.val] = v.val[i'.val] := fun h => hb' (hb.2 h)
          rw [if_neg (by rw [← hi', List.getElem?_eq_getElem hlt']; exact fun h => he (Option.some.inj h).symm)] at hg
          exact (ret_succ g).mono fun g' h => by omega
    · dsimp only
      rw [hj, if_neg (by omega), Nat.add_sub_cancel, List.getElem?_eq_getElem hlt]; exact hg'
  · have : v.val.length ≤ i.val := by
      by_contra hc; exact hlt ((lt_len _ i).2 (by omega))
    rw [List.drop_eq_nil_of_le this] at hg
    simpa [begins] using hg

theorem run_ret (v : alloc.vec.Vec (Row V)) (i j : Usize) (hi : i.val < v.val.length) (hj : j.val = i.val + 1) :
    Ret (save.copies_loop1_loop0 H.key H.row v i j) fun e =>
      e.val = i.val + 1 + (lead v.val[i.val] (v.val.drop (i.val + 1))).length := by
  unfold save.copies_loop1_loop0
  refine Ret.loop (fun x : Usize => i.val + 1 ≤ x.val ∧ x.val ≤ v.val.length ∧
      x.val + (lead v.val[i.val] (v.val.drop x.val)).length = i.val + 1 + (lead v.val[i.val] (v.val.drop (i.val + 1))).length)
    (fun x => v.val.length - x.val) _ ?_ ⟨by omega, by omega, by rw [hj]⟩
  rintro e ⟨h1, h2, h3⟩
  unfold save.copies_loop1_loop0.body
  refine rgo_if (fun hlt => ?_) (fun hlt => ret_ok.2 ?_)
  · have hlt := (lt_len _ e).1 hlt
    rw [List.drop_eq_getElem_cons hlt] at h3
    refine rgo (index_eq v e hlt) (rgo (index_eq v i hi) ((same_ret _ _).bind fun b hb => rgo_if (fun hb' => ?_) (fun hb' => ret_ok.2 ?_)))
    · rw [lead_cons_eq (hb.1 hb'), List.length_cons] at h3
      exact (ret_succ e).bind fun e' he' => ret_ok.2 ⟨⟨by omega, by omega, by rw [he']; omega⟩, by omega⟩
    · rw [lead_cons_ne fun h => hb' (hb.2 h)] at h3
      simpa using h3
  · have : v.val.length ≤ e.val := by
      by_contra hc; exact hlt ((lt_len _ e).2 (by omega))
    rw [List.drop_eq_nil_of_le this] at h3
    simpa [lead] using h3

/-- The bytes of a row and its number. -/
def GroupB (H : Host V) (g : (Row V) × ℕ) : List V → List ℕ → Prop := RowB H g.1 ⋆ Just (num g.2)

/-- The bytes of a list of rows, with the runs in place of the rows. -/
def CopiesB (H : Host V) (rs : List (Row V)) : List V → List ℕ → Prop := Just (num (runs rs).length) ⋆ Each (GroupB H) (runs rs)

variable {o : alloc.vec.Vec U8} {t : Ts V}

theorem copies_writes (hf : H.Ok) (ht : TOk H t) (rs : alloc.vec.Vec (Row V)) :
    Ret (save.copies H.key H.insp H.row o t rs) (Step H o t (CopiesB H rs.val)) := by
  unfold save.copies
  refine rgo (x := rs) rfl ((count_ret rs).bind fun n hn => (usize_writes _ _).bind fun o1 h1 => ?_)
  rw [hn] at h1
  have hs := Step.start (o' := o1) ht h1
  unfold save.copies_loop1
  suffices h : ∀ n o t (i : Usize), TOk H t → i.val ≤ rs.val.length → rs.val.length - i.val ≤ n →
      Ret (loop (fun x : alloc.vec.Vec U8 × (Ts V) × Usize => save.copies_loop1.body H.key H.insp H.row rs x.1 x.2.1 x.2.2) (o, t, i))
        (Step H o t (Each (GroupB H) (runs (rs.val.drop i.val)))) from
    (h _ o1 t 0#usize ht (by simp) le_rfl).mono fun r h => by have := hs.andThen h; unfold CopiesB; simpa using this
  intro n
  induction n with
  | zero =>
    intro o t i ht hi hn
    refine loop_exit ?_
    unfold save.copies_loop1.body
    refine rgo_if (fun h => absurd ((lt_len _ i).1 h) (by omega)) (fun _ => ret_ok.2 ⟨(o, t), rfl, [], by simp, ht, List.prefix_rfl, fun ts _ => ⟨[], rfl, ?_⟩⟩)
    rw [List.drop_eq_nil_of_le (by omega), runs]; exact .nil
  | succ n ih =>
    intro o t i ht hi hn
    by_cases hlt : i.val < rs.val.length
    swap
    · exact ih o t i ht hi (by omega)
    have hr : runs (rs.val.drop i.val) = (rs.val[i.val], (lead rs.val[i.val] (rs.val.drop (i.val + 1))).length + 1) ::
        runs ((rs.val.drop (i.val + 1)).drop (lead rs.val[i.val] (rs.val.drop (i.val + 1))).length) := by
      rw [List.drop_eq_getElem_cons hlt, runs_cons]
    generalize hw : (lead rs.val[i.val] (rs.val.drop (i.val + 1))).length = w at hr
    have hwl : w ≤ rs.val.length - (i.val + 1) := by
      rw [← hw, ← List.length_drop]; exact lead_le _ _
    rw [List.drop_drop] at hr
    refine loop_step (p := fun x : alloc.vec.Vec U8 × (Ts V) × Usize => x.2.2.val = i.val + 1 + w ∧ Step H o t (GroupB H (rs.val[i.val], w + 1)) (x.1, x.2.1)) ?_ ?_
    · unfold save.copies_loop1.body
      refine rgo_if (fun _ => ?_) (fun h => absurd ((lt_len _ i).2 hlt) h)
      refine (ret_succ i).bind fun j hj => (run_ret rs i j hlt hj).bind fun e he => rgo (index_eq rs i hlt) ((row_writes hf ht _).bind ?_)
      rw [hw] at he
      rintro ⟨o2, t2⟩ h2
      refine (ret_sub_usize (a := e) (b := i) (by omega)).bind fun m hm => (usize_writes _ _).bind fun o3 h3 => ret_ok.2 ⟨_, rfl, he, h2.just ?_⟩
      rw [h3, show m.val = w + 1 by omega]
    · rintro ⟨o', t', e⟩ ⟨h1, h2⟩
      dsimp only at h1 h2
      refine (ih o' t' e h2.tok (by omega) (by omega)).mono fun r h => (h2.andThen h).mono ?_
      rintro ts _ ⟨a, _, rfl, ha, bss, rfl, hb⟩
      refine ⟨a :: bss, by simp, ?_⟩
      rw [hr]; rw [h1] at hb
      exact .cons ha hb

end EnfflashVerified.Gen.State
