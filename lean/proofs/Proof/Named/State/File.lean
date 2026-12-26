/-
  **The state file**: what `save` writes, `restore` reads into a new enforcer.
-/
import Proof.Named.State.Whole

namespace EnfflashVerified.Gen.State
open Named Aeneas Aeneas.Std Result ControlFlow enfflash_core EnfflashCore
open Classical

variable {V : Type} [Vals V]

variable {H : Host V} {o : alloc.vec.Vec U8} {t : Ts V}

/-! ### The strings at the end -/

theorem num_ne (n : ℕ) : num n ≠ [] := by rw [num]; split <;> simp

/-- The bytes of a string: its length and itself. -/
noncomputable def strB (H : Host V) (v : V) : List ℕ :=
  if h : ∃ x, H.insp.view v = .ok (.Str x) then num h.choose.val.length ++ vals h.choose.val else num 0

theorem strB_eq {v : V} {x : alloc.vec.Vec U8} (h : H.insp.view v = .ok (.Str x)) : strB H v = num x.val.length ++ vals x.val := by
  have hex : ∃ x, H.insp.view v = .ok (.Str x) := ⟨x, h⟩
  have h2 := h.symm.trans hex.choose_spec
  simp only [Result.ok.injEq, save.View.Str.injEq] at h2
  unfold strB
  rw [dif_pos hex, ← h2]

theorem string_writes (o : alloc.vec.Vec U8) (s : alloc.vec.Vec U8) :
    Ret (save.finish_loop0_loop0 o s 0#usize) fun o' => vals o'.val = vals o.val ++ vals s.val := by
  unfold save.finish_loop0_loop0
  refine (writes_loop0 (xs := s.val) (fun b => [b.val]) ?_ ?_ o).mono fun o2 h2 => by
    rw [h2]; congr 1; unfold vals; generalize s.val = l; induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  · intro o i hi
    exact rgo_if (fun _ => rgo (index_eq _ i hi) ((push_writes _ _).bind fun o' h => (ret_succ i).bind fun j hj => ret_ok.2 ⟨o', j, rfl, hj, h⟩))
      (fun h => absurd ((lt_len _ i).2 hi) h)
  · intro o i hi
    exact rgo_if (fun h => absurd ((lt_len _ i).1 h) (by omega)) (fun _ => ret_ok.2 rfl)

theorem finish_loop (o : alloc.vec.Vec U8) (u : U64) : save.finish_loop1 o u 0#i32 = save.value_loop o u 0#i32 := by
  have : save.finish_loop1.body = save.value_loop.body := by
    funext a b c; unfold save.finish_loop1.body save.value_loop.body; rfl
  unfold save.finish_loop1 save.value_loop
  rw [this]

theorem finish_writes (o : alloc.vec.Vec U8) (ht : TOk H t) :
    Ret (save.finish H.key H.insp o t) fun o' => vals o'.val = vals o.val ++ listB (strB H) t.all.val ++ low 8 o.val.length := by
  unfold save.finish
  refine rgo rfl ((usize_writes _ _).bind fun o1 h1 => ?_)
  rw [vlen] at h1
  refine Ret.bind (p := fun o2 : alloc.vec.Vec U8 => vals o2.val = vals o.val ++ listB (strB H) t.all.val) ?_ fun o2 h2 => ?_
  · unfold save.finish_loop0
    refine (writes_loop0 (xs := t.all.val) (strB H) ?_ ?_ o1).mono fun o2 h2 => by rw [h2, h1, List.append_assoc]; rfl
    · intro o i hi
      refine rgo_if (fun _ => rgo (index_eq _ i hi) ?_) (fun h => absurd ((lt_len _ i).2 hi) h)
      obtain ⟨x, hx, -⟩ := ht.strs _ (List.getElem_mem hi)
      refine rgo hx ?_
      refine (usize_writes _ _).bind fun o2 h2 => (string_writes o2 x).bind fun o3 h3 => (ret_succ i).bind fun j hj => ret_ok.2 ⟨o3, j, rfl, hj, ?_⟩
      rw [vlen] at h2
      rw [h3, h2, strB_eq hx, List.append_assoc]
    · intro o i hi
      exact rgo_if (fun h => absurd ((lt_len _ i).1 h) (by omega)) (fun _ => ret_ok.2 rfl)
  · rw [finish_loop]
    refine (eight_writes o2 _).mono fun o' h => ?_
    rw [h, h2, cast_us, vlen]

/-- `texts` reads the strings, which end at `e`. -/
theorem texts_reads (v : alloc.vec.Vec V) (hv : ∀ v' ∈ v.val, ∃ x, H.insp.view v' = .ok (.Str x) ∧ H.const.str x = .ok (some v')) {s : Slice U8} {i e : Usize} (hat : At s i.val (listB (strB H) v.val))
    (he : e.val = i.val + (listB (strB H) v.val).length) : Ret (restore.texts H.const s i e) (· = some v) := by
  unfold restore.texts
  refine (usize_reads (alloc.vec.Vec.len v)).step (by rw [vlen]; exact hat) ?_
  rintro _ j rfl hj hat
  rw [vlen] at hj
  unfold restore.texts_loop
  refine Ret.bind (reads_vec (forall₂_map _ _) (vlen v) ?_ ?_ hat) ?_
  · rintro w i v' _ hw hx rfl hat
    obtain ⟨y, hy, hback⟩ := hv v' hx
    refine rgo_if (fun _ => rgo_if (fun _ => ?_) (fun h => absurd (len_lt hw) h)) (fun h => absurd rfl h)
    rw [strB_eq hy] at hat ⊢
    have hle := hat.left.le' (num_ne _)
    have hall := hat.le' (by simp [num_ne])
    have hmax : s.val.length ≤ Usize.max := s.property
    obtain ⟨n, hn⟩ := ret_usize_of (show y.val.length ≤ Usize.max by simp [vals] at hall; omega)
    refine (usize_reads n).step (by rw [hn]; exact hat) ?_
    rintro _ j rfl hj hat
    rw [hn] at hj
    refine (bytes_reads hat (by rw [hn]; simp [vals]) (by omega)).bind ?_
    rintro _ ⟨z, k, rfl, hk, hz⟩
    have hz : z = y := alloc.vec.Vec.ext _ _ <| List.map_injective_iff.2 (fun a b h => UScalar.eq_of_val_eq h) hz
    subst hz
    refine rgo hback ((ret_push _ _).bind fun w' hw' => ret_ok.2 ⟨w', k, rfl, hw', ?_⟩)
    simp only [List.length_append]; omega
  · intro w i hw
    exact rgo_if (fun _ => rgo_if (fun h => absurd h (not_lt_len hw)) (fun _ => ret_ok.2 rfl)) (fun h => absurd rfl h)
  · rintro _ ⟨w, k, rfl, hw, hk⟩
    obtain rfl := alloc.vec.Vec.ext _ _ hw
    have : k = e := UScalar.eq_of_val_eq (by rw [he, hk, hj]; simp only [listB, List.length_append]; omega)
    subst this
    show Ret (if true = true then (if k = k then ok (some w) else ok none) else ok none) _
    rw [if_pos rfl, if_pos rfl]
    exact ret_ok.2 rfl

/-- The last eight bytes. -/
theorem start_reads {s : Slice U8} {e : Usize} {n : ℕ} (hn : n < 2 ^ 64) (hat : At s e.val (low 8 n)) :
    Ret (restore.restore_loop s e 0#u64 8#usize) (·.val = n) := by
  have hle := hat.le' (by simp [low])
  rw [low_length] at hle
  have hmax : s.val.length ≤ Usize.max := s.property
  unfold restore.restore_loop
  refine Ret.loop (fun x : U64 × Usize => x.2.val ≤ 8 ∧ x.1.val = n / 256 ^ x.2.val) (fun x => x.2.val) _ ?_
    ⟨by simp, by show 0 = _; symm; apply Nat.div_eq_of_lt; norm_num at hn ⊢; exact hn⟩
  rintro ⟨a, m⟩ ⟨hm, ha⟩
  dsimp only at hm ha ⊢
  unfold restore.restore_loop.body
  refine rgo_if (fun hp => ?_) (fun hp => ret_ok.2 ?_)
  · have hp : 0 < m.val := by scalar_tac
    refine (ret_sub_usize (a := m) (b := 1#usize) (by simp; omega)).bind fun m' hm' => ?_
    have hm' : m'.val = m.val - 1 := by simpa using hm'
    refine (ret_mul_u64 a 256#u64).bind fun p hp' => (ret_add_usize (a := e) (b := m') (by omega)).bind fun q hq => ?_
    have hb : At s q.val (n / 256 ^ m'.val % 256 :: (low 8 n).drop (m'.val + 1)) := by
      have hl : m'.val < (low 8 n).length := by rw [low_length]; omega
      have h2 : At s e.val ((low 8 n).take m'.val ++ (low 8 n).drop m'.val) := by rwa [List.take_append_drop]
      have h3 := h2.right
      rw [List.length_take, Nat.min_eq_left hl.le, ← hq, List.drop_eq_getElem_cons hl] at h3
      have h4 := low_get (k := 8) (n := n) (j := m'.val) (by omega)
      rw [List.getElem?_eq_getElem hl] at h4
      rwa [Option.some.inj h4] at h3
    obtain ⟨b, hb1, hb2⟩ := hb.index
    refine rgo hb1 (rgo rfl ((ret_add_u64 p _).bind fun a' ha' => ret_ok.2 ⟨⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩))
    dsimp only
    have hb := low_back n m'.val
    rw [show m'.val + 1 = m.val by omega] at hb
    rw [ha', hp', cast_u64, hb2, ha]; exact hb
  · have : m.val = 0 := by scalar_tac
    show a.val = n
    rw [ha, this]; simp

/-! ### `save` and `restore` -/

/-- What is written before the strings. -/
def BodyB (H : Host V) (prog : engine.Program V) (now : Option U64) (rec out : ℕ) (e : Eng V) : List V → List ℕ → Prop :=
  Just (opt (now.map (·.val))) ⋆ Just (num rec) ⋆ Just (num out) ⋆ EngineB H prog e

theorem hcast_back {i : I64} (h : 0 ≤ i.val) : (IScalar.hcast .U64 i).val ≤ 2 ^ 63 - 1 ∧ UScalar.hcast .I64 (IScalar.hcast .U64 i) = i := by
  have h1 := hcast_u64 i h
  have h2 := i.hBounds
  simp only [IScalarTy.numBits] at h2
  have h3 : (IScalar.hcast .U64 i).val ≤ 2 ^ 63 - 1 := by omega
  exact ⟨h3, IScalar.eq_of_val_eq (by rw [hcast_val _ h3, h1])⟩

/-- **The state file**: `restore` reads what `write` and `finish` have written of `x`, into the new enforcer `x₀`. -/
theorem file_round (hf : H.Ok) {x x₀ : enforcer.Enforcer V (Row V)} (hprog : x₀.program = x.program) (hx : EngineFits x.program x.engine x₀.engine)
    (hrec : 0 ≤ x.received.val) (hout : 0 ≤ x.output.val) (hnow : ∀ u, x.now = some u → u.val < 2 ^ 63) :
    Ret (do
      let t ← save.Texts.new H.key
      let (out, t1) ← save.write H.key H.const H.insp H.row (alloc.vec.Vec.new U8) t x
      save.finish H.key H.insp out t1) fun b =>
      Ret (restore.restore H.key H.const H.row x₀ b.slice) fun r => ∃ e', LikeEngine x.program x.engine x₀.engine e' ∧
        r = (some (), { x₀ with engine := e', now := x.now, received := x.received, output := x.output, next := x.now.getD 0#u64, react := false }) := by
  have hnew : save.Texts.new H.key = ok { «at» := [], all := alloc.vec.Vec.new V } := by
    unfold save.Texts.new; simp only [coll.Map.new, bind_ok]
  refine rgo hnew ?_
  have ht : TOk H { «at» := [], all := alloc.vec.Vec.new V } := ⟨by intro v p h; simp [look] at h, by simp⟩
  refine Ret.bind (p := Step H (alloc.vec.Vec.new U8) { «at» := [], all := alloc.vec.Vec.new V } (BodyB H x.program x.now (IScalar.hcast .U64 x.received).val (IScalar.hcast .U64 x.output).val x.engine)) ?_ ?_
  · unfold save.write
    refine (opt_writes _ _).bind fun o1 h1 => ?_
    refine rgo rfl ?_
    refine (number_writes _ _).bind fun o2 h2 => ?_
    refine rgo rfl ?_
    refine (number_writes _ _).bind fun o3 h3 => ?_
    exact (engine_writes hf ht hx).mono fun r h => (Step.start ht h1).andThen ((Step.start ht h2).andThen ((Step.start ht h3).andThen h))
  rintro ⟨o, t⟩ ⟨bs, hbs, ht, -, hq⟩
  dsimp only at hbs ht hq ⊢
  refine (finish_writes (H := H) o ht).mono fun b hb => ?_
  have hbs : vals o.val = bs := by simpa [vals] using hbs
  have hol : o.val.length = bs.length := by rw [← hbs]; simp [vals]
  rw [hbs, hol, List.append_assoc] at hb
  -- where the parts stand
  have hbl : b.val.length = bs.length + (listB (strB H) t.all.val).length + 8 := by
    have := congrArg List.length hb
    simp only [vals, List.length_map, List.length_append, low_length] at this; omega
  have hmax : b.val.length ≤ Usize.max := b.property
  have h0 : At b.slice 0 (bs ++ (listB (strB H) t.all.val ++ low 8 bs.length)) := by
    refine ⟨[], ?_⟩
    rw [List.append_nil, List.drop_zero, ← hb]; rfl
  have h1 := h0.right
  rw [Nat.zero_add] at h1
  have h2 := h1.right
  have hslen : (Slice.len b.slice).val = b.val.length := by simp [alloc.vec.Vec.val]
  unfold restore.restore
  refine rgo_if (fun h => absurd (show (Slice.len b.slice).val < 8 from h) (by omega)) fun _ => ?_
  refine (ret_sub_usize (a := Slice.len b.slice) (b := 8#usize) (by simp only [hslen]; show 8 ≤ _; omega)).bind fun e he => ?_
  have he : e.val = bs.length + (listB (strB H) t.all.val).length := by rw [he, hslen]; show _ - 8 = _; omega
  have h64 : bs.length < 2 ^ 64 := by
    have := (alloc.vec.Vec.len o).hBounds
    have h3 := cast_us (alloc.vec.Vec.len o)
    have h4 := (UScalar.cast .U64 (alloc.vec.Vec.len o)).hBounds
    rw [h3, vlen, hol] at h4; simpa using h4
  refine (start_reads h64 (by rw [he]; exact h2)).bind fun u hu => rgo rfl ?_
  refine rgo_if (fun h => absurd (show (UScalar.cast .U64 e).val < u.val from h) (by rw [cast_us, he, hu]; omega)) fun _ => rgo rfl ?_
  have hst : (UScalar.cast .Usize u).val = bs.length := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq .Usize u, hu]
    have h3 := (alloc.vec.Vec.len o).hBounds
    rw [vlen, hol] at h3; rw [hu]; exact h3
  generalize UScalar.cast .Usize u = st at hst ⊢
  refine (texts_reads t.all ht.strs (i := st) (e := e) (by rw [hst]; exact h1.left) (by rw [he, hst])).bind ?_
  rintro _ rfl
  -- the part before the strings
  refine Ret.bind (p := fun s : Slice U8 => At s 0 bs) ?_ fun s hs => ?_
  · refine (ret_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := st } b.slice (by
      show st.val ≤ b.slice.val.length
      have : b.slice.val.length = b.val.length := by simp [alloc.vec.Vec.val]
      omega))).mono ?_
    rintro s ⟨hs, -⟩
    refine ⟨[], ?_⟩
    have h3 : s.val = b.val.take st.val := by rw [hs]; simp [List.slice, alloc.vec.Vec.val]
    rw [List.append_nil, List.drop_zero, h3, vals, List.map_take]
    show _ = List.take st.val (vals b.val)
    rw [hb, hst, List.take_left]
  obtain ⟨_, _, rfl, rfl, _, _, rfl, rfl, _, be, rfl, rfl, q⟩ := hq _ List.prefix_rfl
  obtain ⟨hr1, hr2⟩ := hcast_back hrec
  obtain ⟨ho1, ho2⟩ := hcast_back hout
  refine (opt_reads x.now).step hs ?_
  rintro _ j1 rfl hj1 hat
  refine (number_reads _).step hat ?_
  rintro _ j2 rfl hj2 hat
  refine (number_reads _).step hat ?_
  rintro _ j3 rfl hj3 hat
  refine rgo_if (fun h => absurd (show 9223372036854775807 < (IScalar.hcast .U64 x.received).val from h) (by omega)) fun _ => ?_
  refine rgo_if (fun h => absurd (show 9223372036854775807 < (IScalar.hcast .U64 x.output).val from h) (by omega)) fun _ => ?_
  have hj0 : (0#usize).val = 0 := rfl
  rw [hj0] at hj1
  simp only [List.length_append] at hst
  have hend : ∀ j : Usize, j.val = j3.val + be.length → j = st := fun j hj => UScalar.eq_of_val_eq (by omega)
  have hE := engine_reads (H := H) hx q hat
  rw [← hprog] at hE ⊢
  cases hn : x.now with
  | none =>
    refine hE.bind ?_
    rintro _ ⟨j, e', rfl, hj, hlk⟩
    refine rgo_if (fun h => absurd h (by simp [hend j hj])) fun _ => rgo rfl (rgo rfl (ret_ok.2 ⟨e', hlk, ?_⟩))
    rw [hr2, ho2]; rfl
  | some u =>
    refine rgo_if (fun h => absurd (show 9223372036854775807 < u.val from h) (by have := hnow u hn; omega)) fun _ => ?_
    refine hE.bind ?_
    rintro _ ⟨j, e', rfl, hj, hlk⟩
    refine rgo_if (fun h => absurd h (by simp [hend j hj])) fun _ => rgo rfl (rgo rfl (ret_ok.2 ⟨e', hlk, ?_⟩))
    rw [hr2, ho2]; rfl

end EnfflashVerified.Gen.State
