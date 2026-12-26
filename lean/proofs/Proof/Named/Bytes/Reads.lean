/-
  **What a reader finds** (`Reads`): the bytes of a value at some place, wherever they stand, give this value and the
  place after them. The readers are the functions of `enfflash/core/src/load.rs`, translated by Aeneas.
-/
import Spec.Alg
import Efc.Bytes

namespace EnfflashVerified.Gen.Bytes
open Named Aeneas Aeneas.Std Efc.Bytes enfflash_core

variable {V : Type} [Vals V]

@[simp] theorem u8_val (b : UInt8) : (u8 b).val = b.toNat := by simp [u8]

/-- The bytes `xs` stand at position `i` of `s`. -/
def At (s : Slice U8) (i : ℕ) (xs : List UInt8) : Prop := ∃ rest, s.val.drop i = xs.map u8 ++ rest

variable {s : Slice U8} {i : ℕ} {x : UInt8} {xs ys : List UInt8}

theorem At.left (h : At s i (xs ++ ys)) : At s i xs := by
  obtain ⟨r, h⟩ := h; exact ⟨ys.map u8 ++ r, by simp [h]⟩

theorem At.right (h : At s i (xs ++ ys)) : At s (i + xs.length) ys := by
  obtain ⟨r, h⟩ := h
  refine ⟨r, ?_⟩
  rw [← List.drop_drop, h]; simp

theorem At.tail (h : At s i (x :: xs)) : At s (i + 1) xs := At.right (xs := [x]) h

/-- They are inside the slice. -/
theorem At.le (h : At s i xs) (hx : xs ≠ []) : i + xs.length ≤ s.val.length := by
  obtain ⟨r, h⟩ := h
  have := congrArg List.length h
  have h0 : 0 < xs.length := List.length_pos_iff.2 hx
  simp at this; omega

theorem At.le_max (h : At s i xs) (hx : xs ≠ []) : i + xs.length ≤ Usize.max := (h.le hx).trans s.property

/-- The byte that indexing finds. -/
theorem At.index {i : Usize} (h : At s i.val (x :: xs)) : s.index_usize i = .ok (u8 x) := by
  obtain ⟨r, h⟩ := h
  have hg : s.val[i.val]? = some (u8 x) := by
    have := congrArg (·[0]?) h
    simpa using this
  have : s[i]? = some (u8 x) := by simpa using hg
  simp [Slice.index_usize, this]

@[simp] theorem le_length (k n : ℕ) : (le k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [le, ih]

/-- The number that bytes stand for, the lowest first. -/
def value : List UInt8 → ℕ
  | [] => 0
  | b :: bs => b.toNat + 256 * value bs

theorem value_lt : ∀ bs : List UInt8, value bs < 256 ^ bs.length
  | [] => by simp [value]
  | b :: bs => by
    have := value_lt bs; have := b.toNat_lt
    simp only [value, List.length_cons, pow_succ]; omega

theorem value_le (k n : ℕ) (h : n < 256 ^ k) : value (le k n) = n := by
  induction k generalizing n with
  | zero => simp at h; simp [le, value, h]
  | succ k ih =>
    rw [pow_succ] at h
    simp only [le, value, ih (n / 256) (by omega), UInt8.toNat_ofNat']
    omega

/-- Four bytes, as the reader of a `u32` finds them. -/
theorem le4 {n : ℕ} (h : n < 2 ^ 32) : ∃ a b c d : UInt8, le 4 n = [a, b, c, d] ∧
    a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat)) = n := by
  refine ⟨_, _, _, _, rfl, ?_⟩
  simpa [le, value] using value_le 4 n (by omega)

/-- Eight bytes: two numbers of four bytes. -/
theorem le8 (n : ℕ) (h : n < 2 ^ 64) : ∃ lo hi, lo < 2 ^ 32 ∧ hi < 2 ^ 32 ∧ le 8 n = le 4 lo ++ le 4 hi ∧ lo + 2 ^ 32 * hi = n := by
  refine ⟨n % 2 ^ 32, n / 2 ^ 32, by omega, by omega, ?_, by omega⟩
  simp only [le, List.cons_append, List.nil_append, List.cons.injEq, and_true, ← UInt8.toNat_inj, UInt8.toNat_ofNat']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ## Constants: the model gives back what was written -/

theorem the_eq {α : Type} {p : α → Prop} {a : α} (h : p a) (hu : ∀ b, p b → b = a) : the p = some a := by
  have hex : ∃ a, p a := ⟨a, h⟩
  simp only [the, dif_pos hex, hu _ hex.choose_spec]

/-- With the hypothesis of `Enforces`, no other. -/
theorem the_float (hf : ∀ a b : Float, a.toBits = b.toBits → a = b) (f : Float) :
    the (fun x : Float => x.toBits.toNat = f.toBits.toNat) = some f :=
  the_eq rfl fun b h => hf b f (UInt64.toNat_inj.1 h)

theorem the_str (t : String) :
    the (fun x : String => x.toByteArray.data.toList.map u8 = t.toByteArray.data.toList.map u8) = some t := by
  refine the_eq rfl fun b h => String.toByteArray_inj.1 ?_
  have inj : Function.Injective u8 := fun a b h => UInt8.toNat_inj.1 (by simpa using congrArg UScalar.val h)
  exact ByteArray.ext (Array.toList_inj.1 (List.map_injective_iff.2 inj h))

/-! ## Readers -/

/-- From the bytes `bs`, wherever they stand, `dec` reads `b` and gives the position after them. -/
def Reads {β : Type} (dec : Slice U8 → Usize → Result (Option (β × Usize))) (bs : List UInt8) (b : β) : Prop :=
  ∀ (s : Slice U8) (i : Usize), At s i.val bs →
    ∃ j : Usize, j.val = i.val + bs.length ∧ dec s i = .ok (some (b, j))

theorem ok_of {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) : ∃ x, m = .ok x ∧ p x := by
  obtain ⟨x, h1, h2⟩ := WP.spec_exists (WP.spec_and h (p := p) (q := fun x => m = .ok x) (by
    cases m <;> simp_all))
  exact ⟨x, h2, h1⟩

theorem add_ok {ty : UScalarTy} {x y : UScalar ty} (h : x.val + y.val ≤ UScalar.max ty) :
    ∃ z : UScalar ty, (HAdd.hAdd x y : Result (UScalar ty)) = .ok z ∧ z.val = x.val + y.val := ok_of (UScalar.add_spec h)

theorem mul_ok {ty : UScalarTy} {x y : UScalar ty} (h : x.val * y.val ≤ UScalar.max ty) :
    ∃ z : UScalar ty, (HMul.hMul x y : Result (UScalar ty)) = .ok z ∧ z.val = x.val * y.val := ok_of (UScalar.mul_spec h)

theorem byte_at {s : Slice U8} {i : Usize} {x : UInt8} {xs : List UInt8} (h : At s i.val (x :: xs)) :
    ∃ j : Usize, j.val = i.val + 1 ∧ load.byte s i = .ok (some (u8 x, j)) ∧ At s j.val xs := by
  have hl := h.le (by simp)
  have hm := h.le_max (by simp)
  simp only [List.length_cons] at hl hm
  obtain ⟨j, hj, hj'⟩ := add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
  have hj' : j.val = i.val + 1 := by simpa using hj'
  refine ⟨j, hj', ?_, by rw [hj']; exact h.tail⟩
  unfold load.byte
  rw [if_pos (by simp [Slice.len]; scalar_tac)]
  simp [h.index, hj]

end EnfflashVerified.Gen.Bytes
