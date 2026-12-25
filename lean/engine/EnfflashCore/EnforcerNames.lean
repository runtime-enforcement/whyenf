/-
  The enforcer (`enfflash/core/src/enforcer.rs`): names. What `compare`, `search`, `set`, `number`, `hidden` do, and
  what `new` puts into `inputs`, the sorted table of the names that the log may use.
-/
import EnfflashCore.EvalBasics
import EnfflashCore.EngineParts

set_option linter.unusedSimpArgs false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.enforcer

/-- The bytes as numbers; they are ordered as in the dictionary. -/
def nums (l : List U8) : List ℕ := l.map fun x => x.val

theorem nums_inj {l l' : List U8} (h : nums l = nums l') : l = l' :=
  List.map_injective_iff.2 (fun _ _ h => UScalar.eq_of_val_eq h) h

theorem nums_split {l : List U8} {i : ℕ} (hi : i < l.length) :
    nums l = nums (l.take i) ++ (l[i].val :: nums (l.drop (i + 1))) := by
  have h : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have h' := congrArg nums h
  rw [h']; simp only [nums, List.map_append, List.map_cons]

theorem nums_lt_of {l l' : List U8} {i : ℕ} (h : l.take i = l'.take i) (hi : i < l.length) (hi' : i < l'.length)
    (hlt : l[i].val < l'[i].val) : nums l < nums l' := by
  rw [nums_split hi, nums_split hi', h]
  exact List.append_left_lt (List.Lex.rel hlt)

theorem nums_lt_prefix {l l' : List U8} (h : l = l'.take l.length) (hlt : l.length < l'.length) : nums l < nums l' := by
  rw [nums_split hlt, ← h]
  conv_lhs => rw [← List.append_nil (nums l)]
  exact List.append_left_lt List.Lex.nil

/-- What `compare` says. -/
def Compared (a b : List U8) : Order → Prop
  | .Less => nums a < nums b
  | .Equal => a = b
  | .Greater => nums b < nums a

theorem compare_spec (a b : Slice U8) : Ret (enforcer.compare a b) (Compared a.val b.val) := by
  unfold enforcer.compare enforcer.compare_loop
  have hend : ∀ (i : ℕ), i ≤ a.val.length → i ≤ b.val.length → a.val.take i = b.val.take i →
      (a.val.length = i ∨ b.val.length = i) →
      Ret (if Slice.len a < Slice.len b then ok (done Order.Less)
        else if Slice.len a > Slice.len b then ok (done Order.Greater) else ok (done Order.Equal) :
          Result (ControlFlow Usize Order)) fun r => match r with
        | .done o => Compared a.val b.val o
        | .cont _ => False := by
    intro i ha hb ht he
    refine rgo_if (fun h => ret_ok.2 ?_) (fun h => rgo_if (fun h' => ret_ok.2 ?_) (fun h' => ret_ok.2 ?_))
    · have h : a.val.length < b.val.length := by scalar_tac
      obtain rfl : a.val.length = i := by omega
      exact nums_lt_prefix (by rw [← ht, List.take_length]) h
    · have h : b.val.length < a.val.length := by scalar_tac
      obtain rfl : b.val.length = i := by omega
      exact nums_lt_prefix (by rw [ht, List.take_length]) h
    · have h : a.val.length = b.val.length := by scalar_tac
      obtain rfl : a.val.length = i := by omega
      show a.val = b.val
      rw [List.take_length, h, List.take_length] at ht; exact ht
  refine Ret.loop (fun i => i.val ≤ a.val.length ∧ i.val ≤ b.val.length ∧ a.val.take i.val = b.val.take i.val)
    (fun i => a.val.length - i.val) _ ?_ (by simp)
  rintro i ⟨ha, hb, ht⟩
  unfold enforcer.compare_loop.body
  refine rgo_if (fun h₁ => ?_) (fun h₁ => ?_)
  · have h₁ := (slice_lt a i).1 h₁
    refine rgo_if (fun h₂ => ?_) (fun h₂ => ?_)
    · have h₂ := (slice_lt b i).1 h₂
      refine rgo (slice_index_eq a i h₁) (rgo (slice_index_eq b i h₂) ?_)
      refine rgo_if (fun h => ret_ok.2 (nums_lt_of ht h₁ h₂ (by scalar_tac))) (fun h => ?_)
      refine rgo_if (fun h' => ret_ok.2 (nums_lt_of ht.symm h₂ h₁ (by scalar_tac))) (fun h' => ?_)
      refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨⟨by omega, by omega, ?_⟩, by omega⟩
      rw [hj, ← List.take_append_getElem h₁, ← List.take_append_getElem h₂, ht]
      congr 2; exact UScalar.eq_of_val_eq (by scalar_tac)
    · refine (hend i.val ha hb ht (.inr ?_)).mono ?_
      · have := (slice_lt b i).not.1 h₂; omega
      · rintro (_ | _) h; exacts [h.elim, h]
  · refine (hend i.val ha hb ht (.inl ?_)).mono ?_
    · have := (slice_lt a i).not.1 h₁; omega
    · rintro (_ | _) h; exacts [h.elim, h]

theorem equal_spec (a b : Slice U8) : Ret (enforcer.equal a b) fun r => r = true ↔ a.val = b.val := by
  unfold enforcer.equal
  refine (compare_spec a b).bind fun o ho => ?_
  cases o with
  | Less => exact ret_ok.2 (by simpa using fun h => absurd ho (by rw [Compared, h]; exact lt_irrefl _))
  | Equal => exact ret_ok.2 (iff_of_true rfl ho)
  | Greater => exact ret_ok.2 (by simpa using fun h => absurd ho (by rw [Compared, h]; exact lt_irrefl _))

theorem text_spec (s : Slice U8) : Ret (enforcer.text s) fun v => v.val = s.val := by
  unfold enforcer.text enforcer.text_loop
  refine Ret.loop (fun x => x.2.val ≤ s.val.length ∧ x.1.val = s.val.take x.2.val)
    (fun x => s.val.length - x.2.val) _ ?_ (by simp)
  rintro ⟨v, i⟩ ⟨hi, hv⟩
  dsimp only at hi hv
  unfold enforcer.text_loop.body
  refine rgo_if (fun h => ?_) (fun h => ?_)
  · have h := (slice_lt s i).1 h
    refine rgo (slice_index_eq s i h) ((ret_push _ _).bind fun v' hv' => (ret_succ i).bind fun j hj => ret_ok.2 ?_)
    dsimp only
    exact ⟨⟨by omega, by rw [hv', hv, hj, ← List.take_append_getElem h]⟩, by omega⟩
  · have := (slice_lt s i).not.1 h
    exact ret_ok.2 (by dsimp only; rw [hv, List.take_of_length_le (by omega)])

/-! ### The table of names -/

/-- The table `inputs` says that the name `n` is `x`. -/
def Has (l : List (alloc.vec.Vec U8 × Input)) (n : List U8) (x : Input) : Prop := ∃ y ∈ l, y.1.val = n ∧ y.2 = x

/-- The names are in order, each once. -/
def Sorted (l : List (alloc.vec.Vec U8 × Input)) : Prop := l.Pairwise fun x y => nums x.1.val < nums y.1.val

theorem insertIdx_split {α : Type} : ∀ (l : List α) (i : ℕ) (x : α), i ≤ l.length → l.insertIdx i x = l.take i ++ x :: l.drop i
  | _, 0, _, _ => rfl
  | [], i + 1, _, h => by simp at h
  | a :: l, i + 1, x, h => by
    simp only [List.insertIdx_succ_cons, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    rw [insertIdx_split l i x (by simpa using h)]

theorem search_spec (l : alloc.vec.Vec (alloc.vec.Vec U8 × Input)) (hl : Sorted l.val) (n : Slice U8) :
    Ret (enforcer.search l n) fun r => (r.1 = true ∧ ∃ h : r.2.val < l.val.length, l.val[r.2.val].1.val = n.val) ∨
      (r.1 = false ∧ r.2.val ≤ l.val.length ∧ (∀ x ∈ l.val.take r.2.val, nums x.1.val < nums n.val) ∧
        ∀ x ∈ l.val.drop r.2.val, nums n.val < nums x.1.val) := by
  unfold enforcer.search enforcer.search_loop
  refine Ret.loop (fun x : Usize × Usize => x.1.val ≤ x.2.val ∧ x.2.val ≤ l.val.length ∧
      (∀ y ∈ l.val.take x.1.val, nums y.1.val < nums n.val) ∧ ∀ y ∈ l.val.drop x.2.val, nums n.val < nums y.1.val)
    (fun x => x.2.val - x.1.val) _ ?_ (by simp)
  rintro ⟨lo, hi⟩ ⟨h₁, h₂, h₃, h₄⟩
  dsimp only at h₁ h₂ h₃ h₄
  unfold enforcer.search_loop.body
  refine rgo_if (fun h => ?_) (fun h => ?_)
  · have h : lo.val < hi.val := by scalar_tac
    refine Ret.bind (p := fun i : Usize => i.val = hi.val - lo.val) (ret_of_spec ?_) fun i hi' => ?_
    · refine WP.spec_mono (Usize.sub_spec (x := hi) (y := lo) (by omega)) ?_
      intro z hz; omega
    refine Ret.bind (p := fun j : Usize => j.val = i.val / 2) (ret_of_spec ?_) fun j hj => ?_
    · refine WP.spec_mono (Usize.div_spec i (y := 2#usize) (by simp)) ?_
      intro z hz; simpa using hz
    have hmax : l.val.length ≤ Usize.max := l.property
    refine Ret.bind (p := fun m : Usize => m.val = lo.val + j.val) (ret_of_spec ?_) fun m hm => ?_
    · refine WP.spec_mono (Usize.add_spec (x := lo) (y := j) (by omega)) ?_
      intro z hz; omega
    have hmlt : m.val < l.val.length := by omega
    refine rgo (index_eq l m hmlt) ?_
    have hs := List.pairwise_iff_getElem.1 hl
    generalize hx : l.val[m.val] = x
    obtain ⟨v, y⟩ := x
    refine (compare_spec _ n).bind fun o ho => ?_
    rw [deref_val] at ho
    cases o with
    | Less =>
      have ho : nums v.val < nums n.val := ho
      refine (ret_succ m).bind fun k hk => ret_ok.2 ⟨⟨by dsimp only; omega, h₂, fun z hz => ?_, h₄⟩, by dsimp only; omega⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 hz
      rw [List.length_take] at ha
      rw [List.getElem_take]
      dsimp only at ha
      rcases Nat.lt_or_ge a m.val with h' | h'
      · refine lt_trans (hs a m.val (by omega) hmlt h') ?_
        rw [hx]; exact ho
      · obtain rfl : a = m.val := by omega
        rw [hx]; exact ho
    | Equal => exact ret_ok.2 (.inl ⟨rfl, hmlt, by dsimp only; rw [hx]; exact ho⟩)
    | Greater =>
      have ho : nums n.val < nums v.val := ho
      refine ret_ok.2 ⟨⟨by dsimp only; omega, by dsimp only; omega, h₃, fun z hz => ?_⟩, by dsimp only; omega⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 hz
      rw [List.length_drop] at ha
      rw [List.getElem_drop]
      dsimp only at ha ⊢
      rcases Nat.eq_zero_or_pos a with rfl | h'
      · simp only [Nat.add_zero]; rw [hx]; exact ho
      · refine lt_trans ?_ (hs m.val (m.val + a) hmlt (by omega) (by omega))
        rw [hx]; exact ho
  · have : lo.val = hi.val := by scalar_tac
    exact ret_ok.2 (.inr ⟨rfl, by dsimp only; omega, h₃, by dsimp only; rw [this]; exact h₄⟩)

theorem Sorted.has_unique {l : List (alloc.vec.Vec U8 × Input)} (hl : Sorted l) {n : List U8} {x y : Input}
    (h : Has l n x) (h' : Has l n y) : x = y := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  obtain ⟨b, hb, he, rfl⟩ := h'
  have hs := List.pairwise_iff_getElem.1 hl
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
  rcases lt_trichotomy i j with h | h | h
  · have := hs i j hi hj h; rw [he] at this; exact absurd this (lt_irrefl _)
  · subst h; rfl
  · have := hs j i hj hi h; rw [he] at this; exact absurd this (lt_irrefl _)

theorem set_spec (l : alloc.vec.Vec (alloc.vec.Vec U8 × Input)) (hl : Sorted l.val) (n : alloc.vec.Vec U8) (x : Input) :
    Ret (enforcer.set l n x) fun l' => Sorted l'.val ∧
      ∀ m y, Has l'.val m y ↔ if m = n.val then y = x else Has l.val m y := by
  unfold enforcer.set
  refine (search_spec l hl _).bind ?_
  rintro ⟨b, i⟩ h
  rw [deref_val] at h
  -- a new name at its place
  have hnew : b = false → i.val ≤ l.val.length → (∀ x ∈ l.val.take i.val, nums x.1.val < nums n.val) →
      (∀ x ∈ l.val.drop i.val, nums n.val < nums x.1.val) → ∀ v : alloc.vec.Vec U8, v.val = n.val →
      ∀ l' : List (alloc.vec.Vec U8 × Input), l' = l.val.take i.val ++ (v, x) :: l.val.drop i.val → Sorted l' ∧
        ∀ m y, Has l' m y ↔ if m = n.val then y = x else Has l.val m y := by
    rintro - hi h₁ h₂ v hv l' rfl
    have hsplit : l.val.take i.val ++ l.val.drop i.val = l.val := List.take_append_drop _ _
    have hl₂ := hl; unfold Sorted at hl₂; rw [← hsplit] at hl₂
    obtain ⟨g₁, g₂, g₃⟩ := List.pairwise_append.1 hl₂
    refine ⟨?_, fun m y => ?_⟩
    · refine List.pairwise_append.2 ⟨g₁, List.pairwise_cons.2 ⟨fun z hz => by dsimp only; rw [hv]; exact h₂ z hz, g₂⟩, ?_⟩
      intro z hz w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · dsimp only; rw [hv]; exact h₁ z hz
      · exact g₃ z hz w hw
    · have hno : ∀ z ∈ l.val, z.1.val ≠ n.val := by
        intro z hz he
        rw [← hsplit] at hz
        rcases List.mem_append.1 hz with hz | hz
        · have := h₁ z hz; rw [he] at this; exact lt_irrefl _ this
        · have := h₂ z hz; rw [he] at this; exact lt_irrefl _ this
      have hmem : ∀ z, z ∈ l.val.take i.val ++ (v, x) :: l.val.drop i.val ↔ z = (v, x) ∨ z ∈ l.val := by
        intro z
        conv_rhs => rw [← hsplit]
        simp only [List.mem_append, List.mem_cons]; tauto
      split_ifs with hm
      · subst hm
        constructor
        · rintro ⟨z, hz, h, rfl⟩
          rcases (hmem z).1 hz with rfl | hz
          · rfl
          · exact absurd h (hno z hz)
        · rintro rfl; exact ⟨_, (hmem _).2 (.inl rfl), hv, rfl⟩
      · constructor
        · rintro ⟨z, hz, h, rfl⟩
          rcases (hmem z).1 hz with rfl | hz
          · exact absurd (h.symm.trans hv) hm
          · exact ⟨z, hz, h, rfl⟩
        · rintro ⟨z, hz, h⟩; exact ⟨z, (hmem _).2 (.inr hz), h⟩
  dsimp only at h ⊢
  rcases h with ⟨rfl, hi, he⟩ | ⟨rfl, hi, h₁, h₂⟩
  · refine (index_mut_ret l i hi).bind ?_
    rintro ⟨⟨v, w⟩, back⟩ ⟨hv, hback⟩
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hv
    refine ret_ok.2 ?_
    dsimp only at hv hback ⊢
    rw [hback]
    have hvn : v.val = n.val := by rw [hv] at he; exact he
    have hkey : (l.val.set i.val (v, x)).map (fun z => nums z.1.val) = l.val.map fun z => nums z.1.val := by
      rw [List.map_set]
      refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
      rw [List.getElem_set]
      split_ifs with h
      · subst h; rw [List.getElem_map, hv]
      · rfl
    refine ⟨?_, fun m y => ?_⟩
    · unfold Sorted at hl ⊢
      rw [← List.pairwise_map (f := fun z : alloc.vec.Vec U8 × Input => nums z.1.val) (R := (· < ·))] at hl ⊢
      rw [hkey]; exact hl
    · have hs := List.pairwise_iff_getElem.1 hl
      have hne : ∀ j (hj : j < l.val.length), j ≠ i.val → l.val[j].1.val ≠ n.val := by
        intro j hj hji h
        rcases Nat.lt_or_gt_of_ne hji with h' | h'
        · have := hs j i.val hj hi h'; rw [h, he] at this; exact lt_irrefl _ this
        · have := hs i.val j hi hj h'; rw [h, he] at this; exact lt_irrefl _ this
      have hget : ∀ z, z ∈ l.val.set i.val (v, x) ↔ z = (v, x) ∨ ∃ j, ∃ hj : j < l.val.length, j ≠ i.val ∧ l.val[j] = z := by
        intro z
        constructor
        · intro hz
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hz
          rw [List.length_set] at hj
          rw [List.getElem_set]
          split_ifs with h
          · exact .inl rfl
          · exact .inr ⟨j, hj, fun h' => h h'.symm, rfl⟩
        · rintro (rfl | ⟨j, hj, hji, rfl⟩)
          · exact List.mem_iff_getElem.2 ⟨i.val, by simpa using hi, by simp⟩
          · exact List.mem_iff_getElem.2 ⟨j, by simpa using hj, by rw [List.getElem_set_ne (fun h => hji h.symm)]⟩
      split_ifs with hm
      · subst hm
        constructor
        · rintro ⟨z, hz, h, rfl⟩
          rcases (hget z).1 hz with rfl | ⟨j, hj, hji, rfl⟩
          · rfl
          · exact absurd h (hne j hj hji)
        · rintro rfl; exact ⟨_, (hget _).2 (.inl rfl), hvn, rfl⟩
      · constructor
        · rintro ⟨z, hz, h, rfl⟩
          rcases (hget z).1 hz with rfl | ⟨j, hj, hji, rfl⟩
          · exact absurd (h.symm.trans hvn) hm
          · exact ⟨_, List.getElem_mem hj, h, rfl⟩
        · rintro ⟨z, hz, h, rfl⟩
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hz
          refine ⟨_, (hget _).2 (.inr ⟨j, hj, ?_, rfl⟩), h, rfl⟩
          rintro rfl; exact hm (h.symm.trans he)
  · refine rgo_if (fun h => ?_) (fun h => ?_)
    · have h : i.val = l.val.length := by rw [h]; simp
      refine (text_spec _).bind fun v hv => (ret_push _ _).mono fun l' hl' => ?_
      refine hnew rfl hi h₁ h₂ v (hv.trans (deref_val n)) _ ?_
      rw [hl', h, List.take_length, List.drop_length]
    · have h : i.val < l.val.length := by
        rcases Nat.lt_or_ge i.val l.val.length with h' | h'
        · exact h'
        · exact absurd (UScalar.eq_of_val_eq (by simp; omega)) h
      refine (text_spec _).bind fun v hv => ?_
      unfold alloc.vec.Vec.insert
      rw [if_pos (by exact h)]
      split
      · refine ret_ok.2 (hnew rfl hi h₁ h₂ v (hv.trans (deref_val n)) _ ?_)
        rw [alloc.vec.Vec.from_val]; exact insertIdx_split _ _ _ h.le
      · exact ret_fail

theorem first_idxOf {α : Type} [BEq α] [LawfulBEq α] {l : List α} {x : α} {i : ℕ} (hi : i < l.length) (h : l[i] = x)
    (hno : ∀ j (hj : j < l.length), j < i → l[j] ≠ x) : i = l.idxOf x := by
  have hm : x ∈ l := h ▸ List.getElem_mem hi
  have hlt := List.idxOf_lt_length_iff.2 hm
  rcases lt_trichotomy i (l.idxOf x) with h' | h' | h'
  · have := List.not_of_lt_findIdx (p := (· == x)) h'; exact (Bool.false_ne_true (this.symm.trans (beq_iff_eq.2 h))).elim
  · exact h'
  · exact absurd (List.getElem_idxOf hlt) (hno _ hlt h')

/-- `o` is the number of the name `n` in `names`: its place, if it is there. -/
def IsNumber (names : List (List U8)) (n : List U8) (o : Option U32) : Prop :=
  o.map (fun x => x.val) = if n ∈ names then some (names.idxOf n) else none

theorem IsNumber.unique {names : List (List U8)} {n : List U8} {o o' : Option U32} (h : IsNumber names n o)
    (h' : IsNumber names n o') : o = o' :=
  Option.map_injective (fun _ _ h => UScalar.eq_of_val_eq h) (h.trans h'.symm)

theorem number_spec (names : alloc.vec.Vec (alloc.vec.Vec U8)) (h32 : names.val.length ≤ U32.max) (n : Slice U8) :
    Ret (enforcer.number names n) (IsNumber (names.val.map (·.val)) n.val) := by
  unfold enforcer.number enforcer.number_loop
  refine Ret.loop (fun i => i.val ≤ names.val.length ∧ ∀ v ∈ names.val.take i.val, v.val ≠ n.val)
    (fun i => names.val.length - i.val) _ ?_ (by simp)
  rintro i ⟨hi, hno⟩
  unfold enforcer.number_loop.body
  refine rgo_if (fun h => ?_) (fun h => ?_)
  · have h := (lt_len _ i).1 h
    refine rgo (index_eq names i h) ((equal_spec _ n).bind fun b hb => ?_)
    rw [deref_val] at hb
    refine rgo_if (fun ht => ?_) (fun ht => ?_)
    · refine rgo rfl (ret_ok.2 ?_)
      have he := hb.1 ht
      have hc : (UScalar.cast .U32 i).val = i.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by
          have h32 : names.val.length ≤ 2 ^ 32 - 1 := by simpa [U32.max, U32.numBits] using h32
          show i.val < 2 ^ 32
          omega)
      have hmem : n.val ∈ names.val.map (·.val) := by rw [← he]; exact List.mem_map_of_mem (List.getElem_mem h)
      show Option.map _ (some (UScalar.cast .U32 i)) = _
      rw [if_pos hmem, Option.map_some, hc]
      refine congrArg some (first_idxOf (l := names.val.map (·.val)) (by simpa using h) ((List.getElem_map _).trans he) fun j hj hji => ?_)
      simp only [List.getElem_map]
      exact hno _ (by rw [List.mem_take_iff_getElem]; exact ⟨j, by omega, rfl⟩)
    · refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨⟨by omega, fun v hv => ?_⟩, by omega⟩
      rw [hj, ← List.take_append_getElem h] at hv
      rcases List.mem_append.1 hv with hv | hv
      · exact hno v hv
      · rw [List.mem_singleton.1 hv]; exact fun h => ht (hb.2 h)
  · have := (lt_len _ i).not.1 h
    refine ret_ok.2 ?_
    rw [List.take_of_length_le (by omega)] at hno
    show Option.map _ none = _
    rw [if_neg]; · rfl
    intro hm
    obtain ⟨v, hv, he⟩ := List.mem_map.1 hm
    exact hno v hv he

theorem starts_spec (n p : Slice U8) : Ret (enforcer.starts n p) fun b => b = true ↔ p.val <+: n.val := by
  unfold enforcer.starts
  refine rgo_if (fun h => ret_ok.2 ?_) (fun h => ?_)
  · have h : n.val.length < p.val.length := by scalar_tac
    simp only [Bool.false_eq_true, false_iff]
    intro hp; have := hp.length_le; omega
  · have hle : p.val.length ≤ n.val.length := by scalar_tac
    unfold enforcer.starts_loop
    refine Ret.loop (fun i => i.val ≤ p.val.length ∧ n.val.take i.val = p.val.take i.val)
      (fun i => p.val.length - i.val) _ ?_ (by simp)
    rintro i ⟨hi, ht⟩
    unfold enforcer.starts_loop.body
    refine rgo_if (fun h => ?_) (fun h => ?_)
    · have h := (slice_lt p i).1 h
      have h' : i.val < n.val.length := by omega
      refine rgo (slice_index_eq n i h') (rgo (slice_index_eq p i h) ?_)
      by_cases he : n.val[i.val] = p.val[i.val]
      · rw [he, if_neg (by simp)]
        refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hj, ← List.take_append_getElem h, ← List.take_append_getElem h', ht, he]
      · rw [if_pos (by simpa using fun h => he (UScalar.eq_of_val_eq h))]
        refine ret_ok.2 ?_
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨t, ht⟩
        apply he
        simp only [← ht]
        rw [List.getElem_append_left h]
    · have := (slice_lt p i).not.1 h
      refine ret_ok.2 (iff_of_true rfl ?_)
      rw [List.take_of_length_le (l := p.val) (by omega)] at ht
      rw [← ht]; exact List.take_prefix _ _

/-- The bytes of `Cau_` and `Sup_`. -/
def cauBytes : List U8 := [67#u8, 97#u8, 117#u8, 95#u8]
def supBytes : List U8 := [83#u8, 117#u8, 112#u8, 95#u8]

theorem hidden_spec (n : Slice U8) :
    Ret (enforcer.hidden n) fun b => b = true ↔ cauBytes <+: n.val ∨ supBytes <+: n.val := by
  unfold enforcer.hidden
  refine rgo rfl ((starts_spec _ _).bind fun b hb => ?_)
  refine rgo_if (fun h => ret_ok.2 (iff_of_true rfl (.inl (hb.1 h)))) (fun h => ?_)
  refine rgo rfl ((starts_spec _ _).mono fun b' hb' => hb'.trans ⟨.inr, fun h' => h'.resolve_left fun h' => h (hb.2 h')⟩)

end EnfflashCore
