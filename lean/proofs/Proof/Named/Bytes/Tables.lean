/-
  **The tables block**: the reader finds the names, functions, comparisons, operators, flags and events that the
  compiler wrote (`load_tables`).
-/
import Proof.Named.Bytes.Load

namespace EnfflashVerified.Gen.Bytes
open Named Aeneas Aeneas.Std Efc.Bytes enfflash_core Efc

variable {V : Type} [Vals V]

/-! ## Reading them -/

theorem mem_le {α : Type} (enc : α → List UInt8) {a : α} : ∀ {l : List α}, a ∈ l → (enc a).length ≤ (list enc l).length
  | b :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp [list]; omega
    · have := mem_le enc h; simp [list]; omega

/-- A list whose elements can be read, each as something that `R` relates to it. -/
theorem list_ex {α β : Type} (C : load.Code β) (enc : α → List UInt8) (R : α → β → Prop) {l : List α}
    (hl : (list enc l).length ≤ Usize.max) (h : ∀ a ∈ l, ∃ b, R a b ∧ Reads C.read (enc a) b) :
    ∃ w : alloc.vec.Vec β, List.Forall₂ R l w.val ∧ Reads (alloc.vec.Vec.Insts.Enfflash_coreLoadCode.read C) (list enc l) w := by
  have : ∃ l' : List β, List.Forall₂ (fun a b => R a b ∧ Reads C.read (enc a) b) l l' := by
    clear hl
    induction l with
    | nil => exact ⟨[], .nil⟩
    | cons a l ih =>
      obtain ⟨b, hb⟩ := h a (by simp)
      obtain ⟨l', hl⟩ := ih fun a ha => h a (by simp [ha])
      exact ⟨b :: l', .cons hb hl⟩
  obtain ⟨l', hl'⟩ := this
  have hn : l'.length ≤ Usize.max := by have := list_length_le enc l; rw [← hl'.length_eq]; omega
  refine ⟨.from l' hn, ?_, vec_reads C enc _ ?_⟩ <;> rw [alloc.vec.Vec.from_val]
  · exact hl'.imp fun _ _ h => h.1
  · exact hl'.imp fun _ _ h => h.2

theorem str_ex (t : String) (h : (Efc.Bytes.str t).length ≤ Usize.max) : ∃ v : alloc.vec.Vec U8, v.val = utf8 t ∧
    Reads (alloc.vec.Vec.Insts.Enfflash_coreLoadCode.read U8.Insts.Enfflash_coreLoadCode) (Efc.Bytes.str t) v := by
  obtain ⟨w, h1, h2⟩ := list_ex U8.Insts.Enfflash_coreLoadCode (fun b : UInt8 => [b]) (fun a b => u8 a = b)
    (l := t.toByteArray.data.toList) h fun a _ => ⟨_, rfl, u8_reads a⟩
  refine ⟨w, ?_, h2⟩
  rw [utf8, bytes, ← List.forall₂_eq_eq_eq, List.forall₂_map_right_iff]
  exact h1.flip.imp fun _ _ h => h.symm

theorem num_ex {n : ℕ} (h : n < 2 ^ 32) : ∃ v : Usize, v.val = n ∧ Reads Usize.Insts.Enfflash_coreLoadCode.read (nat 4 n) v :=
  have e : usize n = some (UScalar.ofNatCore n (lt_of_lt_of_le h pow32_le_usize)) := dif_pos h
  ⟨_, UScalar.ofNatCore_val_eq _, usize_reads e⟩

theorem cmp_ex (c : EF.Cmp) : ∃ d, readCmp d = c ∧ Reads load.Cmp.Insts.Enfflash_coreLoadCode.read (Encode.cmp c) d := by
  cases c
  · exact ⟨.Eq, rfl, Reads.tag fun s i j e _ => ⟨j, by simp, go e rfl⟩⟩
  · exact ⟨.Neq, rfl, Reads.tag fun s i j e _ => ⟨j, by simp, go e rfl⟩⟩
  · exact ⟨.Lt, rfl, Reads.tag fun s i j e _ => ⟨j, by simp, go e rfl⟩⟩
  · exact ⟨.Le, rfl, Reads.tag fun s i j e _ => ⟨j, by simp, go e rfl⟩⟩
  · exact ⟨.Gt, rfl, Reads.tag fun s i j e _ => ⟨j, by simp, go e rfl⟩⟩
  · exact ⟨.Ge, rfl, Reads.tag fun s i j e _ => ⟨j, by simp, go e rfl⟩⟩

theorem op_ex (o : Core.Operator) (h : (Encode.operator o).length ≤ Usize.max) :
    ∃ p, SameOp p o ∧ Reads load.Operator.Insts.Enfflash_coreLoadCode.read (Encode.operator o) p := by
  cases o with
  | python f =>
    obtain ⟨v, h1, h2⟩ := str_ex f (by simp [Encode.operator] at h; omega)
    refine ⟨.Python v, h1, Reads.tag fun s i j e hs => ?_⟩
    obtain ⟨k, hk, e1⟩ := h2 s j hs
    exact ⟨k, hk, go e (go e1 rfl)⟩
  | builtin a =>
    have key (x : UInt8) (p : load.AggOp) (hx : Encode.aggOp a = [x])
        (hr : ∀ (s : Slice U8) (i j k : Usize), load.byte s i = .ok (some (u8 0, j)) → load.byte s j = .ok (some (u8 x, k)) →
          load.Operator.Insts.Enfflash_coreLoadCode.read s i = .ok (some (.Builtin p, k))) :
        Reads load.Operator.Insts.Enfflash_coreLoadCode.read (Encode.operator (.builtin a)) (.Builtin p) := by
      rw [Encode.operator, hx]
      refine Reads.tag fun s i j e hs => ?_
      obtain ⟨k, hk, e1, -⟩ := byte_at hs
      exact ⟨k, by simpa using hk, hr s i j k e e1⟩
    cases a
    · exact ⟨.Builtin .Sum, rfl, key 0 _ rfl fun s i j k e e1 => go e (go e1 rfl)⟩
    · exact ⟨.Builtin .Avg, rfl, key 1 _ rfl fun s i j k e e1 => go e (go e1 rfl)⟩
    · exact ⟨.Builtin .Med, rfl, key 2 _ rfl fun s i j k e e1 => go e (go e1 rfl)⟩
    · exact ⟨.Builtin .Cnt, rfl, key 3 _ rfl fun s i j k e e1 => go e (go e1 rfl)⟩
    · exact ⟨.Builtin .Min, rfl, key 4 _ rfl fun s i j k e e1 => go e (go e1 rfl)⟩
    · exact ⟨.Builtin .Max, rfl, key 5 _ rfl fun s i j k e e1 => go e (go e1 rfl)⟩
    · exact ⟨.Builtin .Std, rfl, key 6 _ rfl fun s i j k e e1 => go e (go e1 rfl)⟩

/-- **The tables block**: the reader finds the names, functions, comparisons, operators and flags of the program. -/
theorem load_tables {c : Core.Compiled}
    (hc : ∀ x ∈ c.calls, x.2 < 2 ^ 32) (ho : ∀ x ∈ c.operators, x.2.1 < 2 ^ 32 ∧ x.2.2 < 2 ^ 32)
    (hd : ∀ x ∈ c.declared, x.2 < 2 ^ 32)
    (ht : c.tables = Encode.tablesOf c.names c.calls c.tests c.operators c.builtins c.declared) (hb : small c.tables = true) :
    ∃ v t, vecOf (bytes c.tables) = .ok v ∧ load.tables v.slice = .ok (some t) ∧ Same t c := by
  obtain ⟨program, tables, names, calls, tests, operators, builtins, declared⟩ := c
  simp only at hc ho hd ht hb ⊢
  subst ht
  obtain ⟨v, e, hs⟩ := vecOf_small hb
  have hlen : (Encode.tablesOf names calls tests operators builtins declared).length ≤ Usize.max := by
    have := v.slice.property; rw [hs, List.length_map] at this; exact this
  have E : Encode.tablesOf names calls tests operators builtins declared =
      (list Efc.Bytes.str names ++ (list (fun x : String × ℕ => Efc.Bytes.str x.1 ++ nat 4 x.2) (calls) ++ list Encode.cmp tests)) ++
      (list (fun x : Core.Operator × ℕ × ℕ => Encode.operator x.1 ++ (nat 4 x.2.1 ++ nat 4 x.2.2)) (operators) ++
        ((bool builtins.1 ++ (bool builtins.2.1 ++ bool builtins.2.2)) ++
          list (fun x : String × ℕ => Efc.Bytes.str x.1 ++ nat 4 x.2) declared)) := by
    simp only [Encode.tablesOf, List.append_assoc]
  rw [E] at hs hlen
  simp only [List.length_append] at hlen
  obtain ⟨ns, n1, n2⟩ := list_ex (alloc.vec.Vec.Insts.Enfflash_coreLoadCode U8.Insts.Enfflash_coreLoadCode) Efc.Bytes.str
    (fun a b => b.val = utf8 a) (l := names) (by omega) fun a ha => str_ex a (by have := mem_le Efc.Bytes.str ha; omega)
  obtain ⟨cs, c1, c2⟩ := list_ex (Pair.Insts.Enfflash_coreLoadCode
      (alloc.vec.Vec.Insts.Enfflash_coreLoadCode U8.Insts.Enfflash_coreLoadCode) Usize.Insts.Enfflash_coreLoadCode)
    (fun x : String × ℕ => Efc.Bytes.str x.1 ++ nat 4 x.2) (fun a b => b.1.val = utf8 a.1 ∧ b.2.val = a.2) (l := calls) (by omega)
    fun a ha => by
      have := mem_le (fun x : String × ℕ => Efc.Bytes.str x.1 ++ nat 4 x.2) ha
      simp only [List.length_append] at this
      obtain ⟨x, x1, x2⟩ := str_ex a.1 (by omega)
      obtain ⟨y, y1, y2⟩ := num_ex (hc a ha)
      exact ⟨(x, y), ⟨x1, y1⟩, pair_reads (alloc.vec.Vec.Insts.Enfflash_coreLoadCode U8.Insts.Enfflash_coreLoadCode) _ x2 y2⟩
  obtain ⟨ds, d1, d2⟩ := list_ex (Pair.Insts.Enfflash_coreLoadCode
      (alloc.vec.Vec.Insts.Enfflash_coreLoadCode U8.Insts.Enfflash_coreLoadCode) Usize.Insts.Enfflash_coreLoadCode)
    (fun x : String × ℕ => Efc.Bytes.str x.1 ++ nat 4 x.2) (fun a b => b.1.val = utf8 a.1 ∧ b.2.val = a.2) (l := declared) (by omega)
    fun a ha => by
      have := mem_le (fun x : String × ℕ => Efc.Bytes.str x.1 ++ nat 4 x.2) ha
      simp only [List.length_append] at this
      obtain ⟨x, x1, x2⟩ := str_ex a.1 (by omega)
      obtain ⟨y, y1, y2⟩ := num_ex (hd a ha)
      exact ⟨(x, y), ⟨x1, y1⟩, pair_reads (alloc.vec.Vec.Insts.Enfflash_coreLoadCode U8.Insts.Enfflash_coreLoadCode) _ x2 y2⟩
  obtain ⟨ts, t1, t2⟩ := list_ex load.Cmp.Insts.Enfflash_coreLoadCode Encode.cmp (fun a b => readCmp b = a) (l := tests) (by omega)
    fun a _ => cmp_ex a
  obtain ⟨os, o1, o2⟩ := list_ex (TupleABC.Insts.Enfflash_coreLoadCode load.Operator.Insts.Enfflash_coreLoadCode
      Usize.Insts.Enfflash_coreLoadCode Usize.Insts.Enfflash_coreLoadCode)
    (fun x : Core.Operator × ℕ × ℕ => Encode.operator x.1 ++ (nat 4 x.2.1 ++ nat 4 x.2.2))
    (fun b a => SameOp a.1 b.1 ∧ a.2.1.val = b.2.1 ∧ a.2.2.val = b.2.2) (l := operators) (by omega)
    fun a ha => by
      have := mem_le (fun x : Core.Operator × ℕ × ℕ => Encode.operator x.1 ++ (nat 4 x.2.1 ++ nat 4 x.2.2)) ha
      simp only [List.length_append] at this
      obtain ⟨x, x1, x2⟩ := op_ex a.1 (by omega)
      obtain ⟨y, y1, y2⟩ := num_ex (ho a ha).1
      obtain ⟨z, z1, z2⟩ := num_ex (ho a ha).2
      exact ⟨(x, y, z), ⟨x1, y1, z1⟩, trip_reads _ _ _ x2 y2 z2⟩
  have h0 := At.all hs
  obtain ⟨j, hj, e1, h1⟩ := (trip_reads (alloc.vec.Vec.Insts.Enfflash_coreLoadCode
    (alloc.vec.Vec.Insts.Enfflash_coreLoadCode U8.Insts.Enfflash_coreLoadCode))
    (alloc.vec.Vec.Insts.Enfflash_coreLoadCode (Pair.Insts.Enfflash_coreLoadCode
      (alloc.vec.Vec.Insts.Enfflash_coreLoadCode U8.Insts.Enfflash_coreLoadCode) Usize.Insts.Enfflash_coreLoadCode))
    (alloc.vec.Vec.Insts.Enfflash_coreLoadCode load.Cmp.Insts.Enfflash_coreLoadCode) n2 c2 t2).next h0
  obtain ⟨k, hk, e2, h2⟩ := o2.next h1
  obtain ⟨m, hm, e3, h3⟩ := (trip_reads Bool.Insts.Enfflash_coreLoadCode Bool.Insts.Enfflash_coreLoadCode
    Bool.Insts.Enfflash_coreLoadCode (bool_reads builtins.1) (bool_reads builtins.2.1) (bool_reads builtins.2.2)).next h2
  obtain ⟨n, hn, e4⟩ := d2 v.slice m h3
  refine ⟨v, ⟨ns, cs, ts, os, builtins.1, builtins.2.1, builtins.2.2, ds⟩, e, ?_, ?_⟩
  · unfold load.tables
    refine go e1 (go e2 (go e3 (go e4 (if_pos ?_))))
    apply UScalar.eq_of_val_eq
    rw [hn, hm, hk, hj]
    simp only [Slice.len, UScalar.ofNatCore_val_eq, Slice.length, hs, List.length_map, List.length_append]
    simp; try omega
  · have mapEq {α β γ : Type} {f : α → γ} {g : β → γ} {l : List α} {l' : List β} (h : List.Forall₂ (fun a b => g b = f a) l l') :
        l'.map g = l.map f := by
      induction h with
      | nil => rfl
      | cons h _ ih => simp [h, ih]
    exact ⟨mapEq n1, mapEq (c1.imp fun _ _ h => Prod.ext h.1 h.2), by simpa using mapEq (f := id) t1, o1.flip, rfl,
      mapEq (d1.imp fun _ _ h => Prod.ext h.1 h.2)⟩
end EnfflashVerified.Gen.Bytes

namespace EnfflashVerified.Gen
open Efc
open Bytes (small)

/-- What `checked` checks. -/
theorem checked_ok {sg : Sig} {l : Core.Loaded} {c : Core.Compiled} (h : Encode.checked sg l = .ok c) :
    c = Encode.compiled sg l ∧ Fits.loaded l = true ∧ (∀ x ∈ c.calls, x.2 < 2 ^ 32) ∧
      (∀ x ∈ c.operators, x.2.1 < 2 ^ 32 ∧ x.2.2 < 2 ^ 32) ∧
      (∀ x ∈ c.declared, x.2 < 2 ^ 32) ∧ small c.program = true ∧ small c.tables = true := by
  unfold Encode.checked at h
  simp only at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i h1 h2 h3
  simp only [Except.ok.injEq] at h
  subst h
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.all_eq_true, Encode.below, decide_eq_true_eq] at h1 h2 h3
  exact ⟨rfl, h1, h2.1.1, h2.1.2, h2.2, decide_eq_true h3.1, decide_eq_true h3.2⟩

end EnfflashVerified.Gen
