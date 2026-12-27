/-
  **Numbers, lists and options**: their readers give back what `Efc/Bytes.lean` and `trusted/Program/Compiler/Bytes.lean` write.
-/
import Proof.Named.Bytes.Reads

namespace EnfflashVerified.Gen.Bytes
open Named Aeneas Aeneas.Std Efc.Bytes enfflash_core

variable {V : Type} [Vals V]

/-- One step of a reader. -/
theorem go {α β : Type} {m : Result α} {a : α} {f : α → Result β} {r : Result β} (h : m = .ok a) (h' : f a = r) :
    (do let x ← m; f x) = r := by rw [h, bind_ok]; exact h'

theorem At.sub {s : Slice U8} {i : ℕ} {x : UInt8} {xs : List UInt8} {j : Usize} (h : At s i (x :: xs))
    (hj : j.val = i + 1) : At s j.val xs := hj ▸ h.tail

theorem cast32 (b : UInt8) : (UScalar.cast .U32 (u8 b)).val = b.toNat := by
  have := b.toNat_lt
  rw [UScalar.cast_val_eq, u8_val]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

theorem word_reads (v : U32) : Reads load.word (le 4 v.val) v := by
  intro s i h
  have hv : v.val < 2 ^ 32 := by have := v.hBounds; simpa [UScalarTy.numBits] using this
  obtain ⟨a, b, c, d, hl, hn⟩ := le4 hv
  have h4 : (le 4 v.val).length = 4 := le_length 4 _
  rw [hl] at h h4 ⊢
  have hle := h.le (by simp)
  have hm := h.le_max (by simp)
  simp only [List.length_cons, List.length_nil] at hle hm
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt; have hd := d.toNat_lt
  obtain ⟨i1, e1, w1⟩ := add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
  obtain ⟨i2, e2, w2⟩ := add_ok (x := i) (y := 2#usize) (by simp; scalar_tac)
  obtain ⟨i3, e3, w3⟩ := add_ok (x := i) (y := 3#usize) (by simp; scalar_tac)
  obtain ⟨i4, e4, w4⟩ := add_ok (x := i) (y := 4#usize) (by simp; scalar_tac)
  have w1 : i1.val = i.val + 1 := by simpa using w1
  have w2 : i2.val = i.val + 2 := by simpa using w2
  have w3 : i3.val = i.val + 3 := by simpa using w3
  have w4 : i4.val = i.val + 4 := by simpa using w4
  have x0 := h.index
  have x1 := (At.sub h w1).index
  have x2 := (At.sub (h.tail) (j := i2) (by omega)).index
  have x3 := (At.sub (h.tail.tail) (j := i3) (by omega)).index
  obtain ⟨n, en, wn⟩ : ∃ z : Usize, (HSub.hSub (Slice.len s) i : Result Usize) = .ok z ∧ z.val = s.val.length - i.val := by
    obtain ⟨z, h1, h2⟩ := ok_of (UScalar.sub_spec (x := Slice.len s) (y := i) (by simp [Slice.len]; omega))
    exact ⟨z, h1, by simp [Slice.len] at h2; omega⟩
  have M : UScalar.max .U32 = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
  have K : (256#u32).val = 256 := rfl
  obtain ⟨p1, f1, u1⟩ := mul_ok (x := 256#u32) (y := UScalar.cast .U32 (u8 d)) (by rw [cast32, M, K]; omega)
  rw [cast32, K] at u1
  obtain ⟨q1, g1, v1⟩ := add_ok (x := UScalar.cast .U32 (u8 c)) (y := p1) (by rw [cast32, u1, M]; omega)
  rw [cast32, u1] at v1
  obtain ⟨p2, f2, u2⟩ := mul_ok (x := 256#u32) (y := q1) (by rw [v1, M, K]; omega)
  rw [v1, K] at u2
  obtain ⟨q2, g2, v2⟩ := add_ok (x := UScalar.cast .U32 (u8 b)) (y := p2) (by rw [cast32, u2, M]; omega)
  rw [cast32, u2] at v2
  obtain ⟨p3, f3, u3⟩ := mul_ok (x := 256#u32) (y := q2) (by rw [v2, M, K]; omega)
  rw [v2, K] at u3
  obtain ⟨q3, g3, v3⟩ := add_ok (x := UScalar.cast .U32 (u8 a)) (y := p3) (by rw [cast32, u3, M]; omega)
  rw [cast32, u3] at v3
  have hq : q3 = v := by apply UScalar.eq_of_val_eq; rw [v3, ← hn]
  subst hq
  refine ⟨i4, w4, ?_⟩
  have c1 : i < Slice.len s := by simp [Slice.len]; scalar_tac
  have c2 : 3#usize < n := by scalar_tac
  simp only [load.word, if_pos c1, en, bind_ok, if_pos c2, x0, x1, x2, x3, e1, e2, e3, e4, lift, f1, g1, f2, g2, f3, g3]

theorem dword_reads (v : U64) : Reads load.dword (le 8 v.val) v := by
  intro s i h
  have hv : v.val < 2 ^ 64 := by have := v.hBounds; simpa [UScalarTy.numBits] using this
  obtain ⟨lo, hi, hlo, hhi, hl, hn⟩ := le8 _ hv
  let l : U32 := UScalar.ofNatCore lo (by simpa [UScalarTy.numBits] using hlo)
  let g : U32 := UScalar.ofNatCore hi (by simpa [UScalarTy.numBits] using hhi)
  have ll : l.val = lo := by simp [l]
  have gg : g.val = hi := by simp [g]
  rw [hl, ← ll, ← gg] at h
  obtain ⟨j, hj, e1⟩ := word_reads l s i h.left
  obtain ⟨k, hk, e2⟩ := word_reads g s j (by rw [hj]; exact h.right)
  have M : UScalar.max .U64 = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  have K : (4294967296#u64).val = 4294967296 := rfl
  have c (x : U32) : (UScalar.cast .U64 x).val = x.val := by
    have := x.hBounds
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits] at *; omega)
  obtain ⟨p, f1, u1⟩ := mul_ok (x := 4294967296#u64) (y := UScalar.cast .U64 g) (by rw [c, M, gg, K]; omega)
  rw [c, gg, K] at u1
  obtain ⟨q, g1, v1⟩ := add_ok (x := UScalar.cast .U64 l) (y := p) (by rw [c, u1, M, ll]; omega)
  rw [c, u1, ll] at v1
  have hq : q = v := by apply UScalar.eq_of_val_eq; rw [v1, ← hn]; omega
  subst hq
  refine ⟨k, by simp at *; omega, ?_⟩
  unfold load.dword
  exact go e1 (go e2 (go rfl (go rfl (go f1 (go g1 rfl)))))

theorem nat32 (v : U32) : nat 4 v.val = 1 :: le 4 v.val := by
  have := v.hBounds
  exact if_pos (by simp [UScalarTy.numBits] at this; omega)

theorem nat64 (v : U64) : nat 8 v.val = 1 :: le 8 v.val := by
  have := v.hBounds
  exact if_pos (by simp [UScalarTy.numBits] at this; omega)

/-- One byte, then what follows it. -/
theorem Reads.tag {β : Type} {dec : Slice U8 → Usize → Result (Option (β × Usize))} {t : UInt8} {bs : List UInt8} {b : β}
    (h : ∀ (s : Slice U8) (i j : Usize), load.byte s i = .ok (some (u8 t, j)) → At s j.val bs →
      ∃ k : Usize, k.val = j.val + bs.length ∧ dec s i = .ok (some (b, k))) : Reads dec (t :: bs) b := by
  intro s i hs
  obtain ⟨j, hj, e, h'⟩ := byte_at hs
  obtain ⟨k, hk, e'⟩ := h s i j e h'
  exact ⟨k, by simp; omega, e'⟩

theorem u8_reads (b : UInt8) : Reads U8.Insts.Enfflash_coreLoadCode.read [b] (u8 b) := by
  intro s i h
  obtain ⟨j, hj, e, -⟩ := byte_at h
  exact ⟨j, hj, e⟩

theorem bool_reads (b : Bool) : Reads Bool.Insts.Enfflash_coreLoadCode.read (bool b) b := by
  intro s i h
  obtain ⟨j, hj, e, -⟩ := byte_at h
  refine ⟨j, hj, ?_⟩
  unfold Bool.Insts.Enfflash_coreLoadCode.read
  refine go e ?_; cases b <;> rfl

theorem u32_reads (v : U32) : Reads U32.Insts.Enfflash_coreLoadCode.read (nat 4 v.val) v := by
  rw [nat32]
  refine Reads.tag fun s i j e h => ?_
  obtain ⟨k, hk, e'⟩ := word_reads v s j h
  refine ⟨k, hk, ?_⟩
  unfold U32.Insts.Enfflash_coreLoadCode.read
  exact go e e'

theorem u64_reads (v : U64) : Reads U64.Insts.Enfflash_coreLoadCode.read (nat 8 v.val) v := by
  rw [nat64]
  refine Reads.tag fun s i j e h => ?_
  obtain ⟨k, hk, e'⟩ := dword_reads v s j h
  refine ⟨k, hk, ?_⟩
  unfold U64.Insts.Enfflash_coreLoadCode.read
  exact go e e'

/-! ## Lists and options -/

theorem list_length_le {α : Type} (enc : α → List UInt8) : ∀ l : List α, l.length < (list enc l).length
  | [] => by simp [list]
  | a :: l => by have := list_length_le enc l; simp [list]; omega

theorem list_loop {α T : Type} (C : load.Code T) (enc : α → List UInt8) {l : List α} {ys : List T}
    (h : List.Forall₂ (fun a y => Reads C.read (enc a) y) l ys) (s : Slice U8) :
    ∀ (i : Usize) (v w : alloc.vec.Vec T), w.val = v.val ++ ys → At s i.val (list enc l) →
      ∃ j : Usize, j.val = i.val + (list enc l).length ∧
        alloc.vec.Vec.Insts.Enfflash_coreLoadCode.read_loop C i s v = .ok (some (w, j)) := by
  induction h with
  | nil =>
    intro i v w hw hs
    obtain ⟨j, hj, e, -⟩ := byte_at hs
    have : w = v := by
      apply alloc.vec.Vec.ext; rw [hw]; simp
    subst this
    refine ⟨j, hj, ?_⟩
    unfold alloc.vec.Vec.Insts.Enfflash_coreLoadCode.read_loop
    rw [loop.eq_def]
    exact go (a := .done (some (w, j))) (go e rfl) rfl
  | @cons a y l ys h1 _ ih =>
    intro i v w hw hs
    obtain ⟨j, hj, e, hs⟩ := byte_at hs
    obtain ⟨k, hk, e1⟩ := h1 s j hs.left
    have hp : v.val.length < Usize.max := by
      have h1 := congrArg List.length hw; have h2 := w.property
      rw [List.length_append, List.length_cons] at h1; omega
    obtain ⟨v1, e2, hv1⟩ := ok_of (alloc.vec.Vec.push_spec v y hp)
    obtain ⟨m, hm, e3⟩ := ih k v1 w (by rw [hw, hv1]; simp) (by rw [hk]; exact hs.right)
    refine ⟨m, by simp [list]; omega, ?_⟩
    rw [← e3]
    unfold alloc.vec.Vec.Insts.Enfflash_coreLoadCode.read_loop
    rw [loop.eq_def]
    exact go (a := .cont (k, v1)) (go e (go e1 (go e2 rfl))) rfl

/-- A list of at most `Usize.max` elements. -/
theorem vec_reads {α T : Type} (C : load.Code T) (enc : α → List UInt8) {l : List α} (w : alloc.vec.Vec T)
    (h : List.Forall₂ (fun a y => Reads C.read (enc a) y) l w.val) :
    Reads (alloc.vec.Vec.Insts.Enfflash_coreLoadCode.read C) (list enc l) w := fun s i hs =>
  list_loop C enc h s i _ w (by simp [alloc.vec.Vec.new]) hs

theorem none_reads {α T : Type} (C : load.Code T) (enc : α → List UInt8) :
    Reads (core.option.Option.Insts.Enfflash_coreLoadCode.read C) (opt enc none) none := by
  intro s i h
  obtain ⟨j, hj, e, -⟩ := byte_at h
  refine ⟨j, hj, ?_⟩
  unfold core.option.Option.Insts.Enfflash_coreLoadCode.read
  exact go e rfl

theorem some_reads {α T : Type} (C : load.Code T) (enc : α → List UInt8) {a : α} {y : T} (h : Reads C.read (enc a) y) :
    Reads (core.option.Option.Insts.Enfflash_coreLoadCode.read C) (opt enc (some a)) (some y) := by
  refine Reads.tag fun s i j e hs => ?_
  obtain ⟨k, hk, e1⟩ := h s j hs
  refine ⟨k, hk, ?_⟩
  unfold core.option.Option.Insts.Enfflash_coreLoadCode.read
  exact go e (go e1 rfl)

end EnfflashVerified.Gen.Bytes
