/-
  **Values and rows in the state file.**
-/
import Proof.Named.State.Lists
import Proof.Named.Bytes.Terms
import Proof.AlgRun

namespace EnfflashVerified.Named.State
open Aeneas Aeneas.Std Result ControlFlow enfflash_core EnfflashCore

/-! ### Eight bytes -/

/-- The lowest `k` bytes of a number, the lowest first. -/
def low : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => n % 256 :: low k (n / 256)

theorem low_length (k n : ℕ) : (low k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [low, ih]

theorem low_get {k n j : ℕ} (h : j < k) : (low k n)[j]? = some (n / 256 ^ j % 256) := by
  induction k generalizing n j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [low]
    | succ j =>
      simp only [low, List.getElem?_cons_succ]
      rw [ih (by omega), Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm (256 ^ j)]

theorem eight_writes (o : alloc.vec.Vec U8) (u : U64) :
    Ret (save.value_loop o u 0#i32) fun o' => vals o'.val = vals o.val ++ low 8 u.val := by
  unfold save.value_loop
  refine Ret.loop (fun x : alloc.vec.Vec U8 × U64 × I32 => ∃ j : ℕ, x.2.2.val = j ∧ j ≤ 8 ∧
      vals x.1.val ++ low (8 - j) x.2.1.val = vals o.val ++ low 8 u.val) (fun x => 8 - x.2.2.val.toNat) _ ?_ ⟨0, rfl, by omega, rfl⟩
  rintro ⟨a, w, k⟩ ⟨j, hj, hj8, h⟩
  dsimp only at hj h ⊢
  unfold save.value_loop.body
  have hk8 : k < 8#i32 ↔ j < 8 := by
    rw [show k < 8#i32 ↔ k.val < 8 from Iff.rfl, hj]; omega
  refine rgo_if (fun hlt => ?_) (fun hlt => ret_ok.2 ?_)
  · have hlt := hk8.1 hlt
    refine (ret_mod w 256#u64 (by simp)).bind fun b hb => rgo rfl ?_
    have hb : b.val = w.val % 256 := by simpa using hb
    refine (ret_push _ _).bind fun a' ha' => (ret_div w 256#u64 (by simp)).bind fun w' hw' => ?_
    have hw' : w'.val = w.val / 256 := by simpa using hw'
    refine (ret_succ_i32 k hj (by omega)).bind fun k' hk' => ret_ok.2 ⟨⟨j + 1, hk', by omega, ?_⟩, ?_⟩
    · dsimp only
      rw [← h, ha', hw', show 8 - j = (8 - (j + 1)) + 1 by omega]
      simp only [vals, low, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
      rw [cast_u8 b (by omega), hb]
    · dsimp only; rw [hj, hk']; simp only [Int.toNat_natCast]; omega
  · have : j = 8 := by
      have h' : ¬ j < 8 := fun h => hlt (hk8.2 h)
      omega
    subst this
    simpa [low] using h

/-- One step of the way back. -/
theorem low_back (n m : ℕ) : n / 256 ^ (m + 1) * 256 + n / 256 ^ m % 256 = n / 256 ^ m := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega

theorem ret_sub_usize {a b : Usize} (h : b.val ≤ a.val) : Ret (a - b) fun c => c.val = a.val - b.val :=
  ret_of_spec (WP.spec_mono (Usize.sub_spec (x := a) (y := b) h) fun c hc => by omega)

theorem ret_add_usize {a b : Usize} (h : a.val + b.val ≤ Usize.max) : Ret (a + b) fun c => c.val = a.val + b.val :=
  ret_of_spec (WP.spec_mono (Usize.add_spec (x := a) (y := b) h) fun c hc => hc)

theorem eight_reads (v : alloc.vec.Vec U8) (u : U64) (h : vals v.val = low 8 u.val) :
    Ret (restore.value_loop v 0#u64 8#usize) (· = u) := by
  have hlen : v.val.length = 8 := by simpa [vals, low_length] using congrArg List.length h
  unfold restore.value_loop
  refine Ret.loop (fun x : U64 × Usize => x.2.val ≤ 8 ∧ x.1.val = u.val / 256 ^ x.2.val) (fun x => x.2.val) _ ?_
    ⟨by simp, by have : u.val < 2 ^ 64 := by scalar_tac
                 show 0 = _; symm; apply Nat.div_eq_of_lt; norm_num at this ⊢; exact this⟩
  rintro ⟨a, m⟩ ⟨hm, ha⟩
  dsimp only at hm ha ⊢
  unfold restore.value_loop.body
  refine rgo_if (fun hp => ?_) (fun hp => ret_ok.2 ?_)
  · have hp : 0 < m.val := by scalar_tac
    refine (ret_sub_usize (a := m) (b := 1#usize) (by simp; omega)).bind fun m' hm' => ?_
    have hm' : m'.val = m.val - 1 := by simpa using hm'
    refine (ret_mul_u64 a 256#u64).bind fun p hp' => rgo (index_eq v m' (by omega)) (rgo rfl ?_)
    refine (ret_add_u64 p _).bind fun a' ha' => ret_ok.2 ⟨⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
    dsimp only
    have hd : (v.val[m'.val]'(by omega)).val = u.val / 256 ^ m'.val % 256 := by
      have h1 := low_get (k := 8) (n := u.val) (j := m'.val) (by omega)
      rw [← h] at h1
      simpa [vals, List.getElem?_eq_getElem (show m'.val < v.val.length by omega)] using h1
    have hb := low_back u.val m'.val
    rw [show m'.val + 1 = m.val by omega] at hb
    rw [ha', hp', cast_u64, hd, ha]; exact hb
  · have : m.val = 0 := by scalar_tac
    apply UScalar.eq_of_val_eq
    rw [ha, this]; simp

/-! ### Bytes copied -/

theorem At.le {s : Slice U8} {i : ℕ} {xs : List ℕ} (h : At s i xs) (h' : i ≤ s.val.length) : i + xs.length ≤ s.val.length := by
  have := h.length_le
  simp [vals] at this; omega

theorem At.le' {s : Slice U8} {i : ℕ} {xs : List ℕ} (h : At s i xs) (h' : xs ≠ []) : i + xs.length ≤ s.val.length := by
  have := h.length_le
  have := List.length_pos_iff.2 h'
  simp [vals] at *; omega

theorem bytes_reads {s : Slice U8} {i len : Usize} {bs : List ℕ} (h : At s i.val bs) (hl : bs.length = len.val) (hi : i.val ≤ s.val.length) :
    Ret (restore.bytes s i len) fun r => ∃ v j, r = some (v, j) ∧ j.val = i.val + bs.length ∧ vals v.val = bs := by
  have hle := h.le hi
  have hmax : s.val.length ≤ Usize.max := s.property
  unfold restore.bytes
  refine rgo_if (fun hc => absurd hc (by scalar_tac)) fun _ => ?_
  refine (ret_sub_usize (a := Slice.len s) (b := len) (by simp; omega)).bind fun e he => ?_
  have he : e.val = s.val.length - len.val := by simpa using he
  refine rgo_if (fun hc => absurd hc (by scalar_tac)) fun _ => ?_
  refine Ret.bind (p := fun v : alloc.vec.Vec U8 => vals v.val = bs) ?_ fun v hv =>
    (ret_add_usize (by omega)).bind fun j hj => ret_ok.2 ⟨v, j, rfl, by omega, hv⟩
  unfold restore.bytes_loop
  refine Ret.loop (fun x : alloc.vec.Vec U8 × Usize => x.2.val ≤ len.val ∧ vals x.1.val = bs.take x.2.val) (fun x => len.val - x.2.val) _ ?_
    ⟨by simp, by simp [vals]⟩
  rintro ⟨v, k⟩ ⟨hk, hv⟩
  dsimp only at hk hv ⊢
  unfold restore.bytes_loop.body
  refine rgo_if (fun hc => ?_) (fun hc => ret_ok.2 ?_)
  · have hc : k.val < len.val := by scalar_tac
    refine (ret_add_usize (a := i) (b := k) (by omega)).bind fun q hq => ?_
    have hb : At s q.val (bs[k.val] :: bs.drop (k.val + 1)) := by
      rw [← List.drop_eq_getElem_cons (by omega), hq]
      have h2 : At s i.val (bs.take k.val ++ bs.drop k.val) := by rwa [List.take_append_drop]
      have := h2.right
      rwa [List.length_take, Nat.min_eq_left (by omega)] at this
    obtain ⟨b, hb1, hb2⟩ := hb.index
    refine rgo hb1 ((ret_push _ _).bind fun v' hv' => (ret_succ k).bind fun k' hk' => ret_ok.2 ⟨⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩)
    dsimp only
    rw [hv', hk', ← List.take_append_getElem (by omega), ← hv, ← hb2]; simp [vals]
  · have : k.val = len.val := by scalar_tac
    show vals v.val = bs
    rw [hv, this, ← hl, List.take_length]

/-! ### The strings -/

theorem position_writes (K : coll.Key V) {t : Ts} (ht : TOk t) (s : String) :
    Ret (save.Texts.position K t (.str s)) fun r => TOk r.2 ∧ t.all.val <+: r.2.all.val ∧ r.2.all.val[r.1.val]? = some (.str s) := by
  unfold save.Texts.position
  refine rgo (find_eq _ _ _ _) ?_
  cases h : look t.at (Efc.EF.Val.str s) with
  | some p => exact ret_ok.2 ⟨ht, List.prefix_rfl, ht.at_ _ _ h⟩
  | none =>
    obtain ⟨m, hm, h1, h2⟩ := insert_eq K t.at (Efc.EF.Val.str s) (UScalar.cast .U64 (alloc.vec.Vec.len t.all))
    refine rgo rfl (rgo rfl (rgo hm ((ret_push _ _).bind fun a ha => ret_ok.2 ⟨⟨?_, ?_⟩, ⟨_, ha.symm⟩, ?_⟩)))
    · intro v p hp
      dsimp only at hp ⊢
      by_cases hv : v = .str s
      · subst hv
        rw [h1] at hp; cases hp
        rw [ha, cast_us]; simp
      · rw [h2 v hv] at hp
        have := ht.at_ v p hp
        rw [ha, List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1]; exact this
    · intro v hv
      dsimp only at hv
      rw [ha, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact ht.strs v hv
      · exact ⟨s, rfl⟩
    · dsimp only
      rw [ha, cast_us]; simp

/-! ### Values -/

/-- For the strings `ts`, `dec` reads from the bytes a value that satisfies `P`. -/
def Read {β : Type} (dec : alloc.vec.Vec V → Slice U8 → Usize → Result (Option (β × Usize))) (P : β → Prop) : List V → List ℕ → Prop :=
  fun ts bs => ∀ tsv : alloc.vec.Vec V, tsv.val = ts → Gives (dec tsv) bs P

/-- The bytes of a value. -/
def ValB (K : coll.Key V) (v : V) : List V → List ℕ → Prop := Read (fun ts s i => restore.value K constant s ts i) (· = v)

theorem hcast_u64 (i : I64) (h : 0 ≤ i.val) : ((IScalar.hcast .U64 i).val : ℤ) = i.val := by
  obtain ⟨y, h1, h2⟩ := Bytes.ok_of (IScalar.hcast_inBounds_spec .U64 i ⟨h, by
    have := i.hBounds
    have hm : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
    simp [UScalar.max, IScalarTy.numBits] at *; omega⟩)
  simp only [lift, Result.ok.injEq] at h1
  rw [h1]; exact h2

theorem ret_tryMk (n : ℤ) : Ret (IScalar.tryMk .I64 n) (·.val = n) := by
  have := IScalar.tryMkOpt_eq .I64 n
  unfold IScalar.tryMk
  cases h : IScalar.tryMkOpt .I64 n with
  | none => exact ret_fail
  | some i => rw [h] at this; exact ret_ok.2 this.1

theorem ret_neg (a : I64) : Ret ((-1)#i64 - a) fun c => c.val = -1 - a.val := by
  refine ret_of_spec (WP.spec_mono (I64.sub_spec (x := (-1)#i64) (y := a) ?_ ?_) fun c hc => by rw [hc]; rfl)
  · have := a.hBounds; scalar_tac
  · have := a.hBounds; scalar_tac

/-- The bytes `x` and the rest. -/
theorem read_byte {β : Type} {s : Slice U8} {i : Usize} {x : U8} {bs : List ℕ} (h : At s i.val ([x.val] ++ bs))
    {k : Option (U8 × Usize) → Result β} {p : β → Prop}
    (hk : ∀ j : Usize, j.val = i.val + 1 → At s j.val bs → Ret (k (some (x, j))) p) : Ret (do let o ← load.byte s i; k o) p := by
  refine (byte_reads _ s i h.left).bind ?_
  rintro _ ⟨y, j, rfl, hj, hy⟩
  obtain rfl : y = x := UScalar.eq_of_val_eq hy
  exact hk j hj (by rw [hj]; exact h.right)

theorem value_writes (hf : Bytes.Floats) (K : coll.Key V) {o : alloc.vec.Vec U8} {t : Ts} (ht : TOk t) (v : V) :
    Ret (save.value K inspect o t v) (Step o t (ValB K v)) := by
  unfold save.value
  cases v with
  | int n =>
    simp only [inspect]
    refine Ret.bind (p := fun w => ∃ i : I64, w = save.View.Int i ∧ i.val = n) ((ret_tryMk n).bind fun i hi => ret_ok.2 ⟨i, rfl, hi⟩) ?_
    rintro _ ⟨i, rfl, rfl⟩
    refine (push_writes _ _).bind fun o1 h1 => ?_
    -- in both cases the number `m` is written
    have hread : ∀ m : U64, (m.val : ℤ) = (if 0 ≤ i.val then 2 * i.val else 2 * (-1 - i.val) + 1) →
        ∀ ts, ValB K (.int i.val) ts ([(0#u8).val] ++ num m.val) := by
      intro m hm ts tsv _ s a hat
      have hib := i.hBounds
      simp only [IScalarTy.numBits] at hib
      unfold restore.value
      refine read_byte hat fun j hj hat => ?_
      refine ((number_reads m) s j hat).bind ?_
      rintro _ ⟨m', k, rfl, hk, rfl⟩
      refine (ret_div m' 2#u64 (by simp)).bind fun d hd => rgo rfl ((ret_mod m' 2#u64 (by simp)).bind fun e he => ?_)
      have hd : d.val = m'.val / 2 := by simpa using hd
      have he : e.val = m'.val % 2 := by simpa using he
      have hh := hcast_val d (by scalar_tac)
      refine Ret.bind (p := fun x : I64 => x.val = i.val) ?_ fun x hx => rgo (x := Efc.EF.Val.int x.val) rfl (ret_ok.2 ⟨_, k, rfl, ?_, by rw [hx]⟩)
      · refine rgo_if (fun h0 => ret_ok.2 ?_) (fun h0 => (ret_neg _).mono fun x hx => ?_)
        · have h0 : e.val = 0 := by rw [h0]; rfl
          rw [hh]
          split_ifs at hm <;> omega
        · have h0 : e.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
          rw [hx, hh]
          split_ifs at hm <;> omega
      · simp only [List.length_append, List.length_singleton]; omega
    refine rgo_if (fun h => ?_) (fun h => ?_)
    · have h : 0 ≤ i.val := h
      refine rgo rfl ((ret_mul_u64 _ _).bind fun m hm => (number_writes _ _).bind fun o2 h2 => ret_ok.2 ?_)
      have hc := hcast_u64 i h
      refine (Step.start ht (b := [(0#u8).val] ++ num m.val) (by rw [h2, h1, List.append_assoc])).mono ?_
      rintro ts _ rfl
      refine hread m ?_ ts
      rw [if_pos h, hm]; push_cast; rw [hc]; rfl
    · have h : ¬ 0 ≤ i.val := h
      refine (ret_neg _).bind fun g hg => rgo rfl ((ret_mul_u64 _ _).bind fun m hm => (ret_add_u64 _ _).bind fun m' hm' =>
        (number_writes _ _).bind fun o2 h2 => ret_ok.2 ?_)
      have hc := hcast_u64 g (by omega)
      refine (Step.start ht (b := [(0#u8).val] ++ num m'.val) (by rw [h2, h1, List.append_assoc])).mono ?_
      rintro ts _ rfl
      refine hread m' ?_ ts
      rw [if_neg h, hm', hm]; push_cast; rw [hc, hg]; rfl
  | str s =>
    simp only [inspect]
    refine Ret.bind (p := fun w => ∃ x, w = save.View.Str x) ((ret_vecOf _).bind fun x _ => ret_ok.2 ⟨x, rfl⟩) ?_
    rintro _ ⟨x, rfl⟩
    refine (push_writes _ _).bind fun o1 h1 => (position_writes K ht s).bind ?_
    rintro ⟨p, t'⟩ ⟨ht', hpre, hp⟩
    dsimp only at ht' hpre hp ⊢
    refine (number_writes _ _).bind fun o2 h2 => ret_ok.2 ⟨[(1#u8).val] ++ num p.val, by rw [h2, h1, List.append_assoc], ht', hpre, ?_⟩
    rintro ts hts tsv rfl s' a hat
    unfold restore.value
    have hlt := (List.getElem?_eq_some_iff.1 hp).1
    have hu : ∃ q : Usize, q.val = p.val := ⟨UScalar.cast .Usize p, UScalar.cast_val_mod_pow_of_inBounds_eq .Usize p (by
      have := t'.all.property
      have h3 : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by simp [Usize.max, Usize.numBits]
      have h4 : 0 < 2 ^ UScalarTy.Usize.numBits := by positivity
      omega)⟩
    obtain ⟨q, hq⟩ := hu
    refine read_byte hat fun j hj hat => ?_
    refine ((usize_reads q) s' j (by rwa [hq])).bind ?_
    rintro _ ⟨q', k, rfl, hk, rfl⟩
    have hv : tsv.val[q'.val]? = some (.str s) := by
      rw [hq]
      obtain ⟨r, hr⟩ := hts
      rw [← hr, List.getElem?_append_left hlt]; exact hp
    obtain ⟨hl, hv⟩ := List.getElem?_eq_some_iff.1 hv
    refine rgo_if (fun _ => rgo (index_eq _ _ hl) (rgo rfl (ret_ok.2 ⟨_, k, rfl, ?_, hv⟩))) (fun h => absurd ((lt_len _ _).2 hl) h)
    simp only [List.length_append, List.length_singleton]; rw [hk, hj, hq]; omega
  | float x =>
    simp only [inspect]
    refine Ret.bind (p := fun w => ∃ u : U64, w = save.View.Float u ∧ u.val = x.toBits.toNat) ((ret_u64Of _).bind fun u hu => ret_ok.2 ⟨u, rfl, hu⟩) ?_
    rintro _ ⟨u, rfl, hu⟩
    refine (push_writes _ _).bind fun o1 h1 => (eight_writes _ _).bind fun o2 h2 => ret_ok.2 ?_
    refine (Step.start ht (b := [(2#u8).val] ++ low 8 u.val) (by rw [h2, h1, List.append_assoc])).mono ?_
    rintro ts _ rfl tsv _ s a hat
    unfold restore.value
    have hle := hat.le' (by simp)
    refine read_byte hat fun j hj hat => ?_
    simp only [List.length_append, List.length_singleton] at hle
    refine (bytes_reads (len := 8#usize) hat (by rw [low_length]; rfl) (by omega)).bind ?_
    rintro _ ⟨w, k, rfl, hk, hw⟩
    refine (eight_reads w u hw).bind ?_
    rintro _ rfl
    refine rgo (x := some (.float x)) ?_ (ret_ok.2 ⟨_, k, rfl, ?_, rfl⟩)
    · simp only [constant]; rw [hu, Bytes.the_float hf]; rfl
    · simp only [List.length_append, List.length_singleton]; omega
  | bool b =>
    simp only [inspect]
    refine rgo (x := save.View.Bool b) rfl ((push_writes _ _).bind fun o1 h1 => (bool_writes _ _).bind fun o2 h2 => ret_ok.2 ?_)
    refine (Step.start ht (b := [(3#u8).val] ++ [bit b]) (by rw [h2, h1, List.append_assoc])).mono ?_
    rintro ts _ rfl tsv _ s a hat
    unfold restore.value
    refine read_byte hat fun j hj hat => ?_
    refine ((bool_reads b) s j hat).bind ?_
    rintro _ ⟨_, k, rfl, hk, rfl⟩
    exact rgo rfl (ret_ok.2 ⟨_, k, rfl, by simp at hk ⊢; omega, rfl⟩)

end EnfflashVerified.Named.State
