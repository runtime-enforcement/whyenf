/-
  **The numbers of the state file**: what `number` of `save.rs` writes, `number` of `restore.rs` reads. The format is
  given as lists of byte values (`num`, `opt`), and a reader is right if from these bytes, wherever they stand, it gives
  the value and the place after them (`Gives`).
-/
import Spec.Tool
import EnfflashCore.EngineRules
import EnfflashCore.EnforcerStep

namespace EnfflashVerified.Gen.State
open Named Aeneas Aeneas.Std Result ControlFlow enfflash_core EnfflashCore

variable {V : Type} [Vals V]

/-! ### Arithmetic -/

theorem ret_mul_u64 (a b : U64) : Ret (a * b) fun c => c.val = a.val * b.val := by
  by_cases h : a.val * b.val ≤ U64.max
  · exact ret_of_spec (WP.spec_mono (U64.mul_spec (x := a) (y := b) h) fun c hc => hc)
  · have hu : (a * b) = fail .integerOverflow := by
      show UScalar.mul a b = _
      have hb : ¬ UScalar.inBounds .U64 (a.val * b.val) := by
        intro hb
        have : a.val * b.val < 2 ^ UScalarTy.U64.numBits := by simpa [UScalar.inBounds] using hb
        apply h
        have h2 : U64.max = 2 ^ UScalarTy.U64.numBits - 1 := by simp [U64.max, U64.numBits]
        omega
      unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt
      rw [dif_neg (fun hc => hb (UScalar.check_bounds_imp_inBounds hc))]; rfl
    rw [hu]; exact ret_fail

theorem ret_div {ty : UScalarTy} (a b : UScalar ty) (h : b.val ≠ 0) : Ret (a / b) fun c => c.val = a.val / b.val := by
  obtain ⟨z, h1, h2⟩ := UScalar.div_spec a h
  rw [h1]; exact ret_ok.2 h2

theorem ret_mod {ty : UScalarTy} (a b : UScalar ty) (h : b.val ≠ 0) : Ret (a % b) fun c => c.val = a.val % b.val := by
  exact ret_of_spec (UScalar.rem_spec a h)

theorem ret_succ_i32 (k : I32) {n : ℕ} (hk : k.val = n) (hn : n ≤ 100) : Ret (k + 1#i32) fun q => q.val = ((n + 1 : ℕ) : ℤ) := by
  refine ret_of_spec (WP.spec_mono (I32.add_spec (x := k) (y := 1#i32) (by scalar_tac) (by scalar_tac)) fun q hq => ?_)
  rw [hq, hk]; push_cast; rfl

theorem cast_u8 (x : U64) (h : x.val < 256) : (UScalar.cast .U8 x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq .U8 x (by simpa [UScalarTy.numBits] using h)

theorem cast_u64 (x : U8) : (UScalar.cast .U64 x).val = x.val :=
  UScalar.cast_val_mod_pow_greater_numBits_eq .U64 x (by simp [UScalarTy.numBits])

/-! ### Bytes in a slice -/

/-- The values of the bytes. -/
def vals (l : List U8) : List ℕ := l.map (·.val)

/-- The bytes `bs` stand at position `i` of `s`. -/
def At (s : Slice U8) (i : ℕ) (bs : List ℕ) : Prop := bs <+: vals (s.val.drop i)

variable {s : Slice U8} {i : ℕ} {x : ℕ} {xs ys : List ℕ}

theorem At.left (h : At s i (xs ++ ys)) : At s i xs := (List.prefix_append xs ys).trans h

theorem At.right (h : At s i (xs ++ ys)) : At s (i + xs.length) ys := by
  obtain ⟨r, h⟩ := h
  refine ⟨r, ?_⟩
  have := congrArg (List.drop xs.length) h
  rw [List.append_assoc, List.drop_left] at this
  rw [this]; unfold vals; rw [← List.map_drop, List.drop_drop]

theorem At.tail (h : At s i (x :: xs)) : At s (i + 1) xs := At.right (xs := [x]) h

theorem At.lt (h : At s i (x :: xs)) : i < s.val.length := by
  have := h.length_le
  simp [vals] at this; omega

/-- The byte there. -/
theorem At.index {i : Usize} (h : At s i.val (x :: xs)) : ∃ b : U8, s.index_usize i = .ok b ∧ b.val = x := by
  have hl := h.lt
  refine ⟨s.val[i.val], ?_, ?_⟩
  · unfold Slice.index_usize
    have : s[i]? = some s.val[i.val] := by
      show s.val[i.val]? = _
      exact List.getElem?_eq_getElem hl
    rw [this]
  · obtain ⟨r, h⟩ := h
    rw [List.drop_eq_getElem_cons hl] at h
    simp only [vals, List.map_cons, List.cons_append, List.cons.injEq] at h
    exact h.1.symm

/-- From the bytes `bs`, wherever they stand, `dec` reads a value that satisfies `P`, and gives the place after them. -/
def Gives {β : Type} (dec : Slice U8 → Usize → Result (Option (β × Usize))) (bs : List ℕ) (P : β → Prop) : Prop :=
  ∀ (s : Slice U8) (i : Usize), At s i.val bs →
    Ret (dec s i) fun r => ∃ b j, r = some (b, j) ∧ j.val = i.val + bs.length ∧ P b

/-! ### Numbers -/

/-- A number in groups of seven bits, the lowest first; every group but the last has 128 added. -/
def num (n : ℕ) : List ℕ := if n < 128 then [n] else (n % 128 + 128) :: num (n / 128)
decreasing_by omega

theorem num_small {n : ℕ} (h : n < 128) : num n = [n] := by rw [num, if_pos h]
theorem num_big {n : ℕ} (h : ¬ n < 128) : num n = (n % 128 + 128) :: num (n / 128) := by rw [num, if_neg h]

/-- What `save` writes for a number. -/
theorem number_writes (out : alloc.vec.Vec U8) (n : U64) :
    Ret (save.number out n) fun out' => vals out'.val = vals out.val ++ num n.val := by
  unfold save.number
  refine Ret.bind (p := fun x : alloc.vec.Vec U8 × U64 => x.2.val < 128 ∧ vals x.1.val ++ [x.2.val] = vals out.val ++ num n.val) ?_ ?_
  · unfold save.number_loop
    refine Ret.loop (fun x : alloc.vec.Vec U8 × U64 => vals x.1.val ++ num x.2.val = vals out.val ++ num n.val)
      (fun x => x.2.val) _ ?_ rfl
    rintro ⟨o, m⟩ hinv
    dsimp only at hinv ⊢
    unfold save.number_loop.body
    refine rgo_if (fun h => ?_) (fun h => ret_ok.2 ?_)
    · have h : ¬ m.val < 128 := by scalar_tac
      refine (ret_mod m 128#u64 (by simp)).bind fun a ha => (ret_add_u64 a 128#u64).bind fun a' ha' => ?_
      have ha : a.val = m.val % 128 := by simpa using ha
      have ha' : a'.val = m.val % 128 + 128 := by rw [ha', ha]; rfl
      refine rgo rfl ((ret_push _ _).bind fun o' ho' => (ret_div m 128#u64 (by simp)).bind fun m' hm' => ret_ok.2 ?_)
      have hm' : m'.val = m.val / 128 := by simpa using hm'
      refine ⟨?_, by dsimp only; omega⟩
      dsimp only
      rw [ho', hm', ← hinv, num_big h]
      simp only [vals, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
      rw [cast_u8 a' (by omega), ha']
    · have h : m.val < 128 := by scalar_tac
      exact ⟨h, by rw [← hinv, num_small h]⟩
  · rintro ⟨o, m⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    refine rgo rfl ((ret_push _ _).mono fun o' ho' => ?_)
    rw [ho', ← h2]
    simp only [vals, List.map_append, List.map_cons, List.map_nil]
    rw [cast_u8 m (by omega)]

/-- And `restore` reads it back. -/
theorem number_reads (n : U64) : Gives restore.number (num n.val) (· = n) := by
  intro s i₀ hs
  have hn : n.val < 2 ^ 64 := by scalar_tac
  unfold restore.number
  refine Ret.bind (p := fun x : U64 × Usize × Bool => x.1.val = n.val ∧ x.2.1.val = i₀.val + (num n.val).length ∧ x.2.2 = true) ?_ ?_
  · unfold restore.number_loop
    -- before the last group, the rest `r` of the number stands at `i`
    refine Ret.loop (fun x : U64 × U64 × I32 × Usize × Bool × Bool => x.2.2.2.2.2 = true ∧
        ((x.2.2.2.2.1 = true ∧ x.1.val = n.val ∧ x.2.2.2.1.val = i₀.val + (num n.val).length) ∨
          (x.2.2.2.2.1 = false ∧ ∃ k r : ℕ, x.2.2.1.val = k ∧ k ≤ 9 ∧ x.2.1.val = 128 ^ k ∧ n.val = x.1.val + 128 ^ k * r ∧
            At s x.2.2.2.1.val (num r) ∧ x.2.2.2.1.val + (num r).length = i₀.val + (num n.val).length)))
      (fun x => if x.2.2.2.2.1 = true then 0 else s.val.length - x.2.2.2.1.val + 1) _ ?_
      ⟨rfl, .inr ⟨rfl, 0, n.val, rfl, by omega, by simp, by simp, hs, rfl⟩⟩
    rintro ⟨a, m, k, i, d, o⟩ ⟨ho, hinv⟩
    dsimp only at ho hinv ⊢
    subst ho
    unfold restore.number_loop.body
    simp only [if_true]
    rcases hinv with ⟨rfl, h1, h2⟩ | ⟨rfl, k', r, hk, hk9, hm, hr, hat, hlen⟩
    · simp only [if_true]; exact ret_ok.2 ⟨h1, h2, rfl⟩
    simp only [Bool.false_eq_true, if_false]
    -- the next byte
    obtain ⟨y, ys, hy, hyr⟩ : ∃ y ys, num r = y :: ys ∧ y % 128 = r % 128 ∧ (y < 128 ↔ r < 128) ∧ (¬ r < 128 → ys = num (r / 128)) ∧ (r < 128 → ys = []) := by
      by_cases h : r < 128
      · exact ⟨r, [], num_small h, rfl, Iff.rfl, fun h' => absurd h h', fun _ => rfl⟩
      · exact ⟨_, _, num_big h, by omega, by omega, fun _ => rfl, fun h' => absurd h' h⟩
    obtain ⟨hy1, hy2, hy3, hy4⟩ := hyr
    rw [hy] at hat hlen
    have hlt := hat.lt
    obtain ⟨b, hb, hbv⟩ := hat.index
    refine rgo_if (fun h => absurd h (by scalar_tac)) (fun _ => rgo hb ((ret_succ i).bind fun j hj => ?_))
    refine (ret_mod b 128#u8 (by simp)).bind fun g hg => rgo rfl ?_
    have hg : (UScalar.cast .U64 g).val = r % 128 := by
      rw [cast_u64, ← hy1, ← hbv]; simpa using hg
    generalize UScalar.cast .U64 g = g' at hg ⊢
    have hlt128 : b < 128#u8 ↔ b.val < 128 := Iff.rfl
    -- what is done with it in both cases of `k`
    have hrest : (k' = 9 → r < 128) → Ret (do
        let i4 ← g' * m
        let n1 ← a + i4
        if b < 128#u8 then ok (cont (n1, m, k, j, true, true))
        else do
          let m1 ← m * 128#u64
          let k1 ← k + 1#i32
          ok (cont (n1, m1, k1, j, false, true))) fun r' : ControlFlow (U64 × U64 × I32 × Usize × Bool × Bool) (U64 × Usize × Bool) => match r' with
        | .done y => y.1.val = n.val ∧ y.2.1.val = i₀.val + (num n.val).length ∧ y.2.2 = true
        | .cont x => (x.2.2.2.2.2 = true ∧
            ((x.2.2.2.2.1 = true ∧ x.1.val = n.val ∧ x.2.2.2.1.val = i₀.val + (num n.val).length) ∨
              (x.2.2.2.2.1 = false ∧ ∃ k r : ℕ, x.2.2.1.val = k ∧ k ≤ 9 ∧ x.2.1.val = 128 ^ k ∧ n.val = x.1.val + 128 ^ k * r ∧
                At s x.2.2.2.1.val (num r) ∧ x.2.2.2.1.val + (num r).length = i₀.val + (num n.val).length))) ∧
          (if x.2.2.2.2.1 = true then 0 else s.val.length - x.2.2.2.1.val + 1) <
            s.val.length - i.val + 1 := by
      intro h9
      refine (ret_mul_u64 g' m).bind fun p hp => (ret_add_u64 a p).bind fun a' ha' => ?_
      rw [hg, hm] at hp
      rw [hp] at ha'
      have hdm : r = r % 128 + 128 * (r / 128) := (Nat.mod_add_div r 128).symm
      refine rgo_if (fun h => ret_ok.2 ?_) (fun h => ?_)
      · have h : r < 128 := hy2.1 (hbv ▸ hlt128.1 h)
        refine ⟨⟨rfl, .inl ⟨rfl, ?_, ?_⟩⟩, by simp⟩
        · dsimp only; rw [ha', hr, Nat.mod_eq_of_lt h, Nat.mul_comm]
        · dsimp only; rw [hj, ← hlen, hy4 h]; rfl
      · have h : ¬ r < 128 := fun h' => h (hlt128.2 (by rw [hbv]; exact hy2.2 h'))
        have hk8 : k' ≤ 8 := by
          rcases Nat.lt_or_ge k' 9 with h' | h'
          · omega
          · exact absurd (h9 (by omega)) h
        refine (ret_mul_u64 m 128#u64).bind fun m' hm' => ?_
        have hk1 := ret_succ_i32 k hk (by omega)
        refine hk1.bind fun q hq => ret_ok.2 ⟨⟨rfl, .inr ⟨rfl, k' + 1, r / 128, hq, by omega, ?_, ?_, ?_, ?_⟩⟩, ?_⟩
        · dsimp only; rw [hm', hm, pow_succ]; rfl
        · dsimp only
          rw [ha', hr]
          conv_lhs => rw [hdm]
          ring
        · dsimp only; rw [hj, ← hy3 h]; exact hat.tail
        · dsimp only; rw [hj, ← hlen, ← hy3 h, List.length_cons]; omega
        · dsimp only
          simp only [Bool.false_eq_true, if_false]
          rw [hj]; omega
    refine rgo_if (fun h => ?_) (fun h => ?_)
    · -- the tenth group: it holds the last bit
      have h9 : k' = 9 := by
        have : k.val = 9 := by rw [h]; rfl
        omega
      have hr1 : r ≤ 1 := by
        subst h9
        by_contra hc
        have : 128 ^ 9 * 2 ≤ 128 ^ 9 * r := Nat.mul_le_mul_left _ (by omega)
        norm_num at this hr hn; omega
      have hr' : r % 128 = r := Nat.mod_eq_of_lt (by omega)
      refine rgo_if (fun h' => absurd h' ?_) (fun _ => rgo_if (fun h' => absurd h' ?_) (fun _ => (hrest fun _ => by omega).mono (by rintro (x | y) h <;> simpa using h)))
      · have : g'.val ≤ 1 := by rw [hg, hr']; exact hr1
        scalar_tac
      · have : b.val < 128 := by rw [hbv]; exact hy2.2 (by omega)
        scalar_tac
    · refine (hrest fun h9 => absurd ?_ h).mono (by rintro (x | y) h <;> simpa using h)
      apply IScalar.eq_of_val_eq
      rw [hk, h9]; rfl
  · rintro ⟨a, i, o⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    subst h3
    exact ret_ok.2 ⟨a, i, rfl, h2, UScalar.eq_of_val_eq h1⟩

/-- `0` for none; `1` and the number. -/
def opt : Option ℕ → List ℕ
  | none => [0]
  | some n => 1 :: num n

theorem opt_writes (out : alloc.vec.Vec U8) (x : Option U64) :
    Ret (save.opt_u64 out x) fun out' => vals out'.val = vals out.val ++ opt (x.map (·.val)) := by
  unfold save.opt_u64
  cases x with
  | none => exact (ret_push _ _).mono fun o ho => by rw [ho]; simp [vals, opt]
  | some n =>
    refine (ret_push _ _).bind fun o ho => (number_writes o n).mono fun o' ho' => ?_
    rw [ho', ho]; simp [vals, opt]

/-- One byte. -/
theorem byte_reads (x : ℕ) : Gives load.byte [x] (·.val = x) := by
  intro s i h
  obtain ⟨b, hb, hv⟩ := h.index
  unfold load.byte
  refine rgo_if (fun _ => rgo hb ((ret_succ i).bind fun j hj => ret_ok.2 ⟨b, j, rfl, by simpa using hj, hv⟩)) (fun hn => absurd ?_ hn)
  have := h.lt
  scalar_tac

theorem opt_reads (x : Option U64) : Gives restore.opt_u64 (opt (x.map (·.val))) (· = x) := by
  intro s i h
  unfold restore.opt_u64
  cases x with
  | none =>
    refine (byte_reads 0 s i h).bind ?_
    rintro _ ⟨b, j, rfl, hj, hb⟩
    obtain rfl : b = 0#u8 := UScalar.eq_of_val_eq (by rw [hb]; rfl)
    exact ret_ok.2 ⟨none, j, rfl, hj, rfl⟩
  | some n =>
    have h : At s i.val ([1] ++ num n.val) := h
    refine (byte_reads 1 s i h.left).bind ?_
    rintro _ ⟨b, j, rfl, hj, hb⟩
    obtain rfl : b = 1#u8 := UScalar.eq_of_val_eq (by rw [hb]; rfl)
    refine (number_reads n s j (hj ▸ h.right)).bind ?_
    rintro _ ⟨m, k, rfl, hk, rfl⟩
    refine ret_ok.2 ⟨some m, k, rfl, ?_, rfl⟩
    simp only [Option.map_some, opt, List.length_cons, List.length_nil] at hk hj ⊢
    omega

end EnfflashVerified.Gen.State
