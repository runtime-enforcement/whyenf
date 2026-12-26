/-
  **Lists in the state file**: what the loops of `save.rs` write, the loops of `restore.rs` read.
-/
import Proof.Named.State.Format

namespace EnfflashVerified.Gen.State
open Named Aeneas Aeneas.Std Result ControlFlow enfflash_core EnfflashCore

variable {V : Type} [Vals V]

/-! ### Loops -/

theorem loop_step {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {post : β → Prop} {p : α → Prop}
    (h : Ret (body x) fun r => ∃ x', r = .cont x' ∧ p x') (hk : ∀ x', p x' → Ret (loop body x') post) :
    Ret (loop body x) post := by
  rw [Std.loop.eq_1]
  refine h.sbind ?_
  rintro _ ⟨x', rfl, hx⟩
  exact hk x' hx

theorem loop_exit {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {post : β → Prop}
    (h : Ret (body x) fun r => ∃ y, r = .done y ∧ post y) : Ret (loop body x) post := by
  rw [Std.loop.eq_1]
  refine h.sbind ?_
  rintro _ ⟨x', rfl, hx⟩
  exact ret_ok.2 hx

/-- A loop that reads: `bss` are the bytes of the elements `xs`; `Good` holds after the elements read so far. -/
theorem reads_loop {α σ β : Type} {body : σ → Result (ControlFlow σ β)} {s : Slice U8} {xs : List α} {bss : List (List ℕ)}
    {Q : α → List ℕ → Prop} (Good : List α → ℕ → σ → Prop) {Post : ℕ → β → Prop} (hQ : List.Forall₂ Q xs bss)
    (hstep : ∀ pre x suf p st bs, xs = pre ++ x :: suf → Q x bs → Good pre p st → At s p bs →
      Ret (body st) fun r => ∃ st', r = .cont st' ∧ Good (pre ++ [x]) (p + bs.length) st')
    (hexit : ∀ p st, Good xs p st → Ret (body st) fun r => ∃ y, r = .done y ∧ Post p y)
    {st : σ} {p : ℕ} (h0 : Good [] p st) (hat : At s p bss.flatten) : Ret (loop body st) (Post (p + bss.flatten.length)) := by
  suffices h : ∀ (suf : List α) (bss : List (List ℕ)), List.Forall₂ Q suf bss → ∀ (pre : List α) (p : ℕ) (st : σ), xs = pre ++ suf →
      Good pre p st → At s p bss.flatten → Ret (loop body st) (Post (p + bss.flatten.length)) from
    h xs bss hQ [] p st rfl h0 hat
  intro suf bss hf
  induction hf with
  | nil =>
    intro pre p st hx hg _
    rw [List.append_nil] at hx; subst hx
    exact loop_exit (hexit p st hg)
  | @cons x bs suf bss hx _ ih =>
    intro pre p st he hg hat
    rw [List.flatten_cons] at hat
    refine loop_step (hstep pre x suf p st bs he hx hg hat.left) fun st' hg' => ?_
    have := ih (pre ++ [x]) (p + bs.length) st' (by rw [he]; simp) hg' hat.right
    rwa [List.flatten_cons, List.length_append, ← Nat.add_assoc]

/-- A loop that writes the elements of a list; `Q x` are the bytes of `x`. -/
theorem writes_loop0 {α : Type} {xs : List α} {body : alloc.vec.Vec U8 × Usize → Result (ControlFlow (alloc.vec.Vec U8 × Usize) (alloc.vec.Vec U8))}
    (f : α → List ℕ)
    (hstep : ∀ o (i : Usize) (h : i.val < xs.length), Ret (body (o, i)) fun r => ∃ o' j, r = .cont (o', j) ∧ j.val = i.val + 1 ∧
      vals o'.val = vals o.val ++ f xs[i.val])
    (hexit : ∀ o (i : Usize), i.val = xs.length → Ret (body (o, i)) fun r => r = .done o) (o : alloc.vec.Vec U8) :
    Ret (loop body (o, 0#usize)) fun o' => vals o'.val = vals o.val ++ (xs.map f).flatten := by
  suffices h : ∀ n o (i : Usize), i.val + n = xs.length → Ret (loop body (o, i)) fun o' => vals o'.val = vals o.val ++ ((xs.drop i.val).map f).flatten by
    simpa using h xs.length o 0#usize (by simp)
  intro n
  induction n with
  | zero =>
    intro o i hi
    refine loop_exit ((hexit o i (by omega)).mono ?_)
    rintro _ rfl
    exact ⟨o, rfl, by rw [List.drop_eq_nil_of_le (by omega)]; simp⟩
  | succ n ih =>
    intro o i hi
    have hlt : i.val < xs.length := by omega
    refine loop_step (p := fun x => x.2.val = i.val + 1 ∧ vals x.1.val = vals o.val ++ f xs[i.val]) ((hstep o i hlt).mono ?_) ?_
    · rintro _ ⟨o', j, rfl, h1, h2⟩; exact ⟨_, rfl, h1, h2⟩
    · rintro ⟨o', j⟩ ⟨h1, h2⟩
      dsimp only at h1 h2
      refine (ih o' j (by omega)).mono fun o'' h => ?_
      rw [h, h2, List.drop_eq_getElem_cons hlt, h1]; simp only [List.map_cons, List.flatten_cons, List.append_assoc]

/-! ### Maps -/

open Classical in
/-- The value of a key. -/
noncomputable def look {K T : Type} (m : coll.Map K T) (k : K) : Option T := List.lookup k m

theorem find_eq {K T : Type} (I : coll.Key K) (C : core.clone.Clone T) (m : coll.Map K T) (k : K) : coll.Map.find I C m k = ok (look m k) := rfl

open Classical in
theorem lookup_cons' {K T : Type} (a : K × T) (m : List (K × T)) (k : K) :
    List.lookup k (a :: m) = if k = a.1 then some a.2 else List.lookup k m := by
  obtain ⟨a, x⟩ := a
  by_cases h : k = a
  · simp [List.lookup, h]
  · have h' : (k == a) = false := by simpa using h
    simp [List.lookup, h, h']

open Classical in
theorem insert_eq {K T : Type} (I : coll.Key K) (m : coll.Map K T) (k : K) (x : T) :
    ∃ m', coll.Map.insert I m k x = ok (look m k, m') ∧ look m' k = some x ∧ ∀ k', k' ≠ k → look m' k' = look m k' := by
  refine ⟨_, rfl, ?_, ?_⟩
  · unfold look
    induction m with
    | nil => simp [lookup_cons']
    | cons a m ih =>
      by_cases h : a.1 = k
      · rw [List.filter_cons_of_neg (by simpa using h)]; exact ih
      · rw [List.filter_cons_of_pos (by simpa using h), List.cons_append, lookup_cons', if_neg fun h' => h h'.symm]; exact ih
  · intro k' hk
    unfold look
    induction m with
    | nil => simp [lookup_cons', hk]
    | cons a m ih =>
      by_cases h : a.1 = k
      · rw [List.filter_cons_of_neg (by simpa using h), lookup_cons', if_neg (by rw [h]; exact hk)]; exact ih
      · rw [List.filter_cons_of_pos (by simpa using h), List.cons_append, lookup_cons', lookup_cons']
        split_ifs
        · rfl
        · exact ih

/-! ### Writing with the list of strings -/

abbrev Ts (V : Type) := save.Texts V

/-- The strings of the file so far: `at_` says where each stands in `all`. -/
structure TOk (H : Host V) (t : Ts V) : Prop where
  at_ : ∀ v (p : U64), look t.at v = some p → t.all.val[p.val]? = some v
  strs : ∀ v ∈ t.all.val, ∃ x, H.insp.view v = .ok (.Str x) ∧ H.const.str x = .ok (some v)

/-- From `o` and `t`, bytes `bs` were written with `Q ts bs` for the strings `ts` at the end of the file. -/
def Step (H : Host V) (o : alloc.vec.Vec U8) (t : Ts V) (Q : List V → List ℕ → Prop) (r : alloc.vec.Vec U8 × (Ts V)) : Prop :=
  ∃ bs, vals r.1.val = vals o.val ++ bs ∧ TOk H r.2 ∧ t.all.val <+: r.2.all.val ∧ ∀ ts, r.2.all.val <+: ts → Q ts bs

/-- First `Q`, then `Q'`. -/
def Seq (Q Q' : List V → List ℕ → Prop) : List V → List ℕ → Prop := fun ts bs => ∃ a b, bs = a ++ b ∧ Q ts a ∧ Q' ts b

/-- The bytes `b`. -/
def Just (b : List ℕ) : List V → List ℕ → Prop := fun _ bs => bs = b

infixr:67 " ⋆ " => Seq

variable {H : Host V} {o o' o'' : alloc.vec.Vec U8} {t t' : Ts V} {Q Q' : List V → List ℕ → Prop} {r : alloc.vec.Vec U8 × (Ts V)}

theorem Step.start (ht : TOk H t) {b : List ℕ} (h : vals o'.val = vals o.val ++ b) : Step H o t (Just b) (o', t) :=
  ⟨b, h, ht, List.prefix_rfl, fun _ _ => rfl⟩

theorem Step.tok (h : Step H o t Q r) : TOk H r.2 := h.choose_spec.2.1

theorem Step.andThen (h : Step H o t Q (o', t')) (h' : Step H o' t' Q' r) : Step H o t (Q ⋆ Q') r := by
  obtain ⟨a, h1, h2, h3, h4⟩ := h
  obtain ⟨b, h1', h2', h3', h4'⟩ := h'
  exact ⟨a ++ b, by rw [h1', h1, List.append_assoc], h2', h3.trans h3', fun ts h => ⟨a, b, rfl, h4 ts (h3'.trans h), h4' ts h⟩⟩

theorem Step.just (h : Step H o t Q (o', t')) {b : List ℕ} (h' : vals o''.val = vals o'.val ++ b) : Step H o t (Q ⋆ Just b) (o'', t') :=
  h.andThen (Step.start h.tok h')

theorem Step.mono (h : Step H o t Q r) (hq : ∀ ts bs, Q ts bs → Q' ts bs) : Step H o t Q' r := by
  obtain ⟨a, h1, h2, h3, h4⟩ := h
  exact ⟨a, h1, h2, h3, fun ts h => hq ts a (h4 ts h)⟩

/-- The elements `xs`, one after the other. -/
def Each {α : Type} (Q : α → List V → List ℕ → Prop) (xs : List α) : List V → List ℕ → Prop := fun ts bs =>
  ∃ bss : List (List ℕ), bs = bss.flatten ∧ List.Forall₂ (fun x b => Q x ts b) xs bss

/-- A loop that writes the elements of a list. -/
theorem writes_loop {α : Type} {xs : List α}
    {body : alloc.vec.Vec U8 × (Ts V) × Usize → Result (ControlFlow (alloc.vec.Vec U8 × (Ts V) × Usize) (alloc.vec.Vec U8 × (Ts V)))}
    (Q : α → List V → List ℕ → Prop)
    (hstep : ∀ o t (i : Usize) (h : i.val < xs.length), TOk H t → Ret (body (o, t, i)) fun r => ∃ o' t' j, r = .cont (o', t', j) ∧
      j.val = i.val + 1 ∧ Step H o t (Q xs[i.val]) (o', t'))
    (hexit : ∀ o t (i : Usize), i.val = xs.length → Ret (body (o, t, i)) fun r => r = .done (o, t)) (ht : TOk H t) :
    Ret (loop body (o, t, 0#usize)) (Step H o t (Each Q xs)) := by
  suffices h : ∀ n o t (i : Usize), TOk H t → i.val + n = xs.length → Ret (loop body (o, t, i)) (Step H o t (Each Q (xs.drop i.val))) by
    simpa using h xs.length o t 0#usize ht (by simp)
  intro n
  induction n with
  | zero =>
    intro o t i ht hi
    refine loop_exit ((hexit o t i (by omega)).mono ?_)
    rintro _ rfl
    refine ⟨(o, t), rfl, [], by simp, ht, List.prefix_rfl, fun ts _ => ⟨[], rfl, ?_⟩⟩
    rw [List.drop_eq_nil_of_le (by omega)]; exact .nil
  | succ n ih =>
    intro o t i ht hi
    have hlt : i.val < xs.length := by omega
    refine loop_step (p := fun x => x.2.2.val = i.val + 1 ∧ Step H o t (Q xs[i.val]) (x.1, x.2.1)) ((hstep o t i hlt ht).mono ?_) ?_
    · rintro _ ⟨o', t', j, rfl, h1, h2⟩; exact ⟨_, rfl, h1, h2⟩
    · rintro ⟨o', t', j⟩ ⟨h1, h2⟩
      dsimp only at h1 h2
      refine (ih o' t' j h2.tok (by omega)).mono fun r h => (h2.andThen h).mono ?_
      rintro ts _ ⟨a, _, rfl, ha, bss, rfl, hb⟩
      refine ⟨a :: bss, by simp, ?_⟩
      rw [List.drop_eq_getElem_cons hlt]
      rw [h1] at hb
      exact .cons ha hb

/-! ### Small numbers -/

theorem cast_us (n : Usize) : (UScalar.cast .U64 n).val = n.val := by
  refine UScalar.cast_val_mod_pow_of_inBounds_eq .U64 n ?_
  have := n.hBounds
  have h : (2 : ℕ) ^ System.Platform.numBits ≤ 2 ^ 64 := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num
  simp only [UScalarTy.numBits] at this ⊢; omega

theorem cast_u32 (n : U32) : (UScalar.cast .U64 n).val = n.val :=
  UScalar.cast_val_mod_pow_greater_numBits_eq .U64 n (by simp [UScalarTy.numBits])

theorem usize_writes (o : alloc.vec.Vec U8) (n : Usize) : Ret (save.usize_ o n) fun o' => vals o'.val = vals o.val ++ num n.val := by
  unfold save.usize_
  exact rgo rfl ((number_writes o _).mono fun o' h => by rw [h, cast_us])

theorem u32_writes (o : alloc.vec.Vec U8) (n : U32) : Ret (save.number o (UScalar.cast .U64 n)) fun o' => vals o'.val = vals o.val ++ num n.val :=
  (number_writes o _).mono fun o' h => by rw [h, cast_u32]

theorem usize_reads (n : Usize) : Gives restore.usize_ (num n.val) (· = n) := by
  intro s i hs
  unfold restore.usize_
  refine ((number_reads (UScalar.cast .U64 n)) s i (by rwa [cast_us])).bind ?_
  rintro _ ⟨m, j, rfl, hj, rfl⟩
  refine rgo rfl (rgo_if (fun _ => rgo rfl (ret_ok.2 ⟨_, j, rfl, by rwa [cast_us] at hj, ?_⟩)) (fun h => absurd ?_ h))
  · apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq .Usize _ (by rw [cast_us]; exact n.hBounds), cast_us]
  · show (UScalar.cast .U64 n).val ≤ (UScalar.cast .U64 core.num.Usize.MAX).val
    rw [cast_us, cast_us]
    have := n.hmax
    have : (core.num.Usize.MAX).val = Usize.max := by simp [core.num.Usize.MAX]
    scalar_tac

theorem u32_reads (n : U32) : Gives restore.u32_ (num n.val) (· = n) := by
  intro s i hs
  unfold restore.u32_
  refine ((number_reads (UScalar.cast .U64 n)) s i (by rwa [cast_u32])).bind ?_
  rintro _ ⟨m, j, rfl, hj, rfl⟩
  refine rgo_if (fun _ => rgo rfl (ret_ok.2 ⟨_, j, rfl, by rwa [cast_u32] at hj, ?_⟩)) (fun h => absurd ?_ h)
  · apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 _ (by rw [cast_u32]; exact n.hBounds), cast_u32]
  · show (UScalar.cast .U64 n).val ≤ _
    rw [cast_u32]; scalar_tac

/-- `0` for false, `1` for true. -/
def bit (b : Bool) : ℕ := if b then 1 else 0

theorem bool_writes (o : alloc.vec.Vec U8) (b : Bool) : Ret (save.bool_ o b) fun o' => vals o'.val = vals o.val ++ [bit b] := by
  unfold save.bool_
  cases b
  · exact (ret_push _ _).mono fun o' h => by rw [h]; simp [vals, bit]
  · exact (ret_push _ _).mono fun o' h => by rw [h]; simp [vals, bit]

theorem push_writes (o : alloc.vec.Vec U8) (b : U8) : Ret (alloc.vec.Vec.push o b) fun o' => vals o'.val = vals o.val ++ [b.val] :=
  (ret_push _ _).mono fun o' h => by rw [h]; simp [vals]

theorem bool_reads (b : Bool) : Gives restore.bool_ [bit b] (· = b) := by
  intro s i h
  unfold restore.bool_
  refine (byte_reads _ s i h).bind ?_
  rintro _ ⟨x, j, rfl, hj, hb⟩
  cases b with
  | false =>
    obtain rfl : x = 0#u8 := UScalar.eq_of_val_eq (by rw [hb]; rfl)
    exact ret_ok.2 ⟨false, j, rfl, hj, rfl⟩
  | true =>
    obtain rfl : x = 1#u8 := UScalar.eq_of_val_eq (by rw [hb]; rfl)
    exact ret_ok.2 ⟨true, j, rfl, hj, rfl⟩

end EnfflashVerified.Gen.State
