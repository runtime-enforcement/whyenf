/-
  **Constants and terms**: their readers give back what `Efc/Encode.lean` writes, in the engine's types
  (`Spec/Loaded.lean`).
-/
import Proof.Named.Bytes.Numbers
import Efc.Encode
import Spec.Loaded

namespace EnfflashVerified.Named.Bytes
open Aeneas Aeneas.Std Efc.Bytes enfflash_core

/-- What `Enforces` assumes of floats. -/
abbrev Floats : Prop := ∀ a b : Float, a.toBits = b.toBits → a = b

section
variable {β : Type} {dec : Slice U8 → Usize → Result (Option (β × Usize))} {xs ys : List UInt8} {b : β}

/-- Read `xs`, and what follows is next. -/
theorem Reads.next (h : Reads dec xs b) {s : Slice U8} {i : Usize} (hs : At s i.val (xs ++ ys)) :
    ∃ j : Usize, j.val = i.val + xs.length ∧ dec s i = .ok (some (b, j)) ∧ At s j.val ys := by
  obtain ⟨j, hj, e⟩ := h s i hs.left
  exact ⟨j, hj, e, hj ▸ hs.right⟩
end

/-- A string: its bytes fit in a vector, as they are in the slice. -/
theorem str_reads (t : String) (s : Slice U8) (i : Usize) (hs : At s i.val (str t)) :
    ∃ (v : alloc.vec.Vec U8) (j : Usize), v.val = utf8 t ∧ j.val = i.val + (str t).length ∧
      alloc.vec.Vec.Insts.Enfflash_coreLoadCode.read U8.Insts.Enfflash_coreLoadCode s i = .ok (some (v, j)) := by
  have h1 := list_length_le (fun b : UInt8 => [b]) t.toByteArray.data.toList
  have h2 := hs.le_max (by intro h; rw [str] at h; rw [h] at h1; simp at h1)
  have h3 : (utf8 t).length ≤ Usize.max := by rw [str] at h2; simp only [utf8, bytes, List.length_map]; omega
  obtain ⟨j, hj, e⟩ := vec_reads U8.Insts.Enfflash_coreLoadCode (fun b : UInt8 => [b]) (l := t.toByteArray.data.toList)
    (alloc.vec.Vec.from (utf8 t) h3) (by
      rw [alloc.vec.Vec.from_val, utf8, bytes, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun b _ => u8_reads b) s i hs
  exact ⟨_, j, alloc.vec.Vec.from_val _ _, hj, e⟩

theorem hcast_small {u : U64} (h : u.val < 2 ^ 63) : (UScalar.hcast .I64 u).val = u.val := by
  obtain ⟨y, h1, h2⟩ := ok_of (UScalar.hcast_inBounds_spec .I64 u (by simp [I64.max, I64.numBits]; omega))
  simp only [lift, Result.ok.injEq] at h1
  rw [h1]; exact h2

theorem constant_reads (hf : Floats) (v : V) (hv : Efc.Fits.val v = true) :
    Reads (load.constant constant) (Efc.Encode.val v) v := by
  cases v with
  | int n =>
    have hn : -2 ^ 63 ≤ n ∧ n < 2 ^ 63 := by simpa [Efc.Fits.val] using hv
    refine Reads.tag fun s i j e hs => ?_
    cases n with
    | ofNat n =>
      have hlt : n < 2 ^ 63 := by have := hn.2; simp only [Int.ofNat_eq_natCast] at this; omega
      let u : U64 := UScalar.ofNatCore n (by simp [UScalarTy.numBits]; omega)
      have hu : u.val = n := by simp [u]
      have E : int (Int.ofNat n) = 1 :: le 8 u.val := by rw [hu]; exact if_pos hlt
      rw [E] at hs ⊢
      obtain ⟨k, hk, e1, hs⟩ := byte_at hs
      obtain ⟨m, hm, e2⟩ := dword_reads u s k hs
      refine ⟨m, by simp at *; omega, ?_⟩
      unfold load.constant
      refine go e (go e1 (go e2 ?_))
      have hc : u < 9223372036854775808#u64 := by
        show u.val < 9223372036854775808; omega
      refine (if_pos hc).trans (go rfl (go rfl ?_))
      rw [hcast_small (by rw [hu]; exact hlt), hu]; rfl
    | negSucc n =>
      have hlt : n < 2 ^ 63 := by have := hn.1; rw [Int.negSucc_eq] at this; omega
      let u : U64 := UScalar.ofNatCore n (by simp [UScalarTy.numBits]; omega)
      have hu : u.val = n := by simp [u]
      have E : int (Int.negSucc n) = 2 :: le 8 u.val := by rw [hu]; exact if_pos hlt
      rw [E] at hs ⊢
      obtain ⟨k, hk, e1, hs⟩ := byte_at hs
      obtain ⟨m, hm, e2⟩ := dword_reads u s k hs
      have hh := hcast_small (u := u) (by rw [hu]; exact hlt)
      have hone : ((-1)#i64 : I64).val = -1 := rfl
      obtain ⟨z, e3, hz⟩ := ok_of (IScalar.sub_spec (x := (-1)#i64) (y := UScalar.hcast .I64 u)
        (by rw [hh, hu, hone]; simp [I64.min, I64.numBits]; omega) (by rw [hh, hu, hone]; simp [I64.max, I64.numBits]; omega))
      refine ⟨m, by simp at *; omega, ?_⟩
      unfold load.constant
      refine go e (go e1 (go e2 ?_))
      have hc : u < 9223372036854775808#u64 := by
        show u.val < 9223372036854775808; omega
      refine (if_pos hc).trans (go rfl (go e3 (go (a := .int (Int.negSucc n)) ?_ rfl)))
      have : z.val = Int.negSucc n := by rw [hz, hh, hu, hone, Int.negSucc_eq]; ring
      simp only [constant, this]
  | bool b =>
    refine Reads.tag fun s i j e hs => ?_
    obtain ⟨k, hk, e1⟩ := bool_reads b s j hs
    refine ⟨k, hk, ?_⟩
    unfold load.constant
    exact go e (go e1 (go rfl rfl))
  | str t =>
    refine Reads.tag fun s i j e hs => ?_
    obtain ⟨v, k, hv, hk, e1⟩ := str_reads t s j hs
    refine ⟨k, hk, ?_⟩
    unfold load.constant
    refine go e (go e1 (go (a := some (.str t)) ?_ rfl))
    have := the_str t
    simp only [constant, hv, utf8, bytes, this, Option.map_some]
  | float f =>
    refine Reads.tag fun s i j e hs => ?_
    let u : U64 := UScalar.ofNatCore f.toBits.toNat (by simpa [UScalarTy.numBits] using f.toBits.toNat_lt)
    have hu : u.val = f.toBits.toNat := by simp [u]
    have E : float f = le 8 u.val := by rw [hu]; rfl
    rw [E] at hs ⊢
    obtain ⟨k, hk, e1⟩ := dword_reads u s j hs
    refine ⟨k, hk, ?_⟩
    unfold load.constant
    refine go e (go e1 (go (a := some (.float f)) ?_ rfl))
    simp only [constant, hu, the_float hf f, Option.map_some]

/-! ## Numbers and lists, as they are copied today -/

theorem u32_eq {n : ℕ} {v : U32} (h : u32 n = some v) : n = v.val := by
  unfold u32 at h; split at h <;> simp_all; subst h; simp
theorem u64_eq {n : ℕ} {v : U64} (h : u64 n = some v) : n = v.val := by
  unfold u64 at h; split at h <;> simp_all; subst h; simp

theorem reads32 {n : ℕ} {v : U32} (h : u32 n = some v) : Reads U32.Insts.Enfflash_coreLoadCode.read (nat 4 n) v :=
  u32_eq h ▸ u32_reads v
theorem reads64 {n : ℕ} {v : U64} (h : u64 n = some v) : Reads U64.Insts.Enfflash_coreLoadCode.read (nat 8 n) v :=
  u64_eq h ▸ u64_reads v

theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β}, l.mapM f = some l' →
    List.Forall₂ (fun a b => a ∈ l ∧ f a = some b) l l'
  | [], l', h => by simp at h; subst h; exact .nil
  | a :: l, l', h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨b, hb, l'', h2, rfl⟩ := h
    exact .cons ⟨by simp, hb⟩ ((mapM_some h2).imp fun _ _ h => ⟨by simp [h.1], h.2⟩)

theorem vec_eq {α : Type} {l : List α} {w : alloc.vec.Vec α} (h : vec l = some w) : w.val = l := by
  unfold vec at h; split at h <;> simp_all; subst h; exact alloc.vec.Vec.from_val _ _

theorem list_reads {α β : Type} (C : load.Code β) (enc : α → List UInt8) {f : α → Option β} {l : List α}
    {w : alloc.vec.Vec β} (h : liftList f l = some w) (hr : ∀ a ∈ l, ∀ b, f a = some b → Reads C.read (enc a) b) :
    Reads (alloc.vec.Vec.Insts.Enfflash_coreLoadCode.read C) (list enc l) w := by
  simp only [liftList, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨l', h1, h2⟩ := h
  refine vec_reads C enc w ?_
  rw [vec_eq h2]
  exact (mapM_some h1).imp fun a b h => hr a h.1 b h.2

theorem opt_reads {α β : Type} (C : load.Code β) (enc : α → List UInt8) {f : α → Option β} {o : Option α}
    {w : Option β} (h : liftOpt f o = some w) (hr : ∀ a, o = some a → ∀ b, f a = some b → Reads C.read (enc a) b) :
    Reads (core.option.Option.Insts.Enfflash_coreLoadCode.read C) (opt enc o) w := by
  cases o with
  | none => simp only [liftOpt, Option.some.injEq] at h; subst h; exact none_reads C enc
  | some a =>
    simp only [liftOpt, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, rfl⟩ := h
    exact some_reads C enc (hr a rfl b hb)

/-! ## Terms -/

mutual
theorem term_reads (hf : Floats) : ∀ (t : Efc.Core.Term) (b : eval.Term V), liftTerm t = some b →
    Efc.Fits.term t = true → Reads (load.term constant) (Efc.Encode.term t) b
  | .var x, b, h, _ => by
    simp only [liftTerm, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    rw [Efc.Encode.term]
    refine Reads.tag fun s i j e hs => ?_
    obtain ⟨k, hk, e1⟩ := reads32 hu s j hs
    refine ⟨k, hk, ?_⟩
    rw [load.term]
    exact go e (go e1 rfl)
  | .const v, b, h, hv => by
    simp only [liftTerm, Option.some.injEq] at h
    subst h
    rw [Efc.Encode.term]
    refine Reads.tag fun s i j e hs => ?_
    obtain ⟨k, hk, e1⟩ := constant_reads hf v (by simpa [Efc.Fits.term] using hv) s j hs
    refine ⟨k, hk, ?_⟩
    rw [load.term]
    exact go e (go e1 rfl)
  | .app f ts, b, h, hv => by
    simp only [liftTerm, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨u, hu, us, hus, rfl⟩ := h
    rw [Efc.Encode.term]
    refine Reads.tag fun s i j e hs => ?_
    obtain ⟨k, hk, e1, hs⟩ := (reads32 hu).next hs
    obtain ⟨m, hm, e2⟩ := terms_reads hf ts us hus (by simpa [Efc.Fits.term] using hv) s k hs
    refine ⟨m, by simp; omega, ?_⟩
    rw [load.term]
    exact go e (go e1 (go e2 rfl))
theorem terms_reads (hf : Floats) : ∀ (ts : List Efc.Core.Term) (b : eval.Terms V), liftTerms ts = some b →
    Efc.Fits.terms ts = true → Reads (load.terms constant) (Efc.Encode.terms ts) b
  | [], b, h, _ => by
    simp only [liftTerms, Option.some.injEq] at h
    subst h
    rw [Efc.Encode.terms]
    refine Reads.tag fun s i j e hs => ⟨j, by simp, ?_⟩
    rw [load.terms]
    exact go e rfl
  | t :: ts, b, h, hv => by
    simp only [liftTerms, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨u, hu, us, hus, rfl⟩ := h
    simp only [Efc.Fits.terms, Bool.and_eq_true] at hv
    rw [Efc.Encode.terms]
    refine Reads.tag fun s i j e hs => ?_
    obtain ⟨k, hk, e1, hs⟩ := (term_reads hf t u hu hv.1).next hs
    obtain ⟨m, hm, e2⟩ := terms_reads hf ts us hus hv.2 s k hs
    refine ⟨m, by simp; omega, ?_⟩
    rw [load.terms]
    exact go e (go e1 (go e2 rfl))
end
end EnfflashVerified.Named.Bytes
