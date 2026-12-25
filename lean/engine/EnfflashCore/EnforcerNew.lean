/-
  The enforcer (`enfflash/core/src/enforcer.rs`): `new`. What the names of the log are (`Kind`), from the names of the
  program and the events that the signature declares.
-/
import EnfflashCore.EnforcerStep

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.eval enfflash_core.table enfflash_core.engine
open enfflash_core.enforcer (Input)

variable {R V : Type}

def tpBytes : List U8 := [116#u8, 112#u8]
def tsBytes : List U8 := [116#u8, 115#u8]
def outTpBytes : List U8 := [95#u8, 116#u8, 112#u8]

/-- The names that `new` treats apart. -/
def Special (n : List U8) : Prop := n = tpBytes ∨ n = tsBytes ∨ n = tickBytes ∨ n = outTpBytes

instance (n : List U8) : Decidable (Special n) := inferInstanceAs (Decidable (_ ∨ _))

/-- `x` is the event `n` with `k` arguments. -/
def IsInput (names : List (List U8)) (n : List U8) (k : Usize) (x : Input) : Prop :=
  ∃ o, IsNumber names n o ∧ x = .Event o k

/-- What a declared name is: the last declaration counts; a name of the program that is not declared is internal. -/
def Declared (names : List (List U8)) (ds : List (List U8 × Usize)) (n : List U8) (x : Input) : Prop :=
  match ds.reverse.find? fun d => decide (d.1 = n) with
  | some d => IsInput names n d.2 x
  | none => n ∈ names ∧ x = .Internal

/-- What the name `n` of the log is. -/
def Kind (names : List (List U8)) (ds : List (List U8 × Usize)) (n : List U8) (x : Input) : Prop :=
  if n = outTpBytes then x = .Internal
  else if n = tickBytes then IsInput names n 0#usize x
  else if n = tsBytes then IsInput names n 1#usize x
  else if n = tpBytes then IsInput names n 1#usize x
  else Declared names ds n x

theorem new_names (v : alloc.vec.Vec (alloc.vec.Vec U8)) :
    Ret (enforcer.Enforcer.new_loop0 v (alloc.vec.Vec.new _) 0#usize) fun r => r.val = v.val := by
  unfold enforcer.Enforcer.new_loop0
  refine Ret.vec_loop v (fun n (r : alloc.vec.Vec (alloc.vec.Vec U8)) => r.val = v.val.take n) _ ?_ ?_ (by simp)
  · intro r i hi hr
    unfold enforcer.Enforcer.new_loop0.body
    simp only [(lt_len _ i).2 hi, if_true]
    refine rgo (index_eq _ i hi) ((text_spec _).bind fun w hw => ?_)
    rw [deref_val] at hw
    refine (ret_push _ _).bind fun r' hr' => (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, ?_⟩
    rw [hr', hr, ← List.take_append_getElem hi, alloc.vec.Vec.ext _ _ hw]
  · intro r i hr hi
    unfold enforcer.Enforcer.new_loop0.body
    simp only [(lt_len _ i).not.2 hi, if_false]
    exact ret_ok.2 (by simpa using hr)

open Classical in
theorem new_internal (names : alloc.vec.Vec (alloc.vec.Vec U8)) :
    Ret (enforcer.Enforcer.new_loop1 names (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize)
      fun r => r.1.val = names.val.map (fun n => decide (OwnName n.val)) ∧
        r.2.1.val = List.replicate names.val.length false ∧ Sorted r.2.2.val ∧
        ∀ n x, Has r.2.2.val n x ↔ n ∈ names.val.map (·.val) ∧ x = .Internal := by
  unfold enforcer.Enforcer.new_loop1
  refine Ret.loop (fun s : alloc.vec.Vec Bool × alloc.vec.Vec Bool × alloc.vec.Vec (alloc.vec.Vec U8 × Input) × Usize =>
      s.2.2.2.val ≤ names.val.length ∧ s.1.val = (names.val.take s.2.2.2.val).map (fun n => decide (OwnName n.val)) ∧
        s.2.1.val = List.replicate s.2.2.2.val false ∧ Sorted s.2.2.1.val ∧
        ∀ n x, Has s.2.2.1.val n x ↔ n ∈ (names.val.take s.2.2.2.val).map (·.val) ∧ x = .Internal)
    (fun s => names.val.length - s.2.2.2.val) _ ?_ ?_
  · rintro ⟨hid, seen, inputs, i⟩ ⟨hi, h₁, h₂, h₃, h₄⟩
    dsimp only at hi h₁ h₂ h₃ h₄
    unfold enforcer.Enforcer.new_loop1.body
    refine rgo_if (fun h => ?_) (fun h => ?_)
    · have h := (lt_len _ i).1 h
      refine rgo (index_eq _ i h) ((hidden_spec _).bind fun b hb => ?_)
      rw [deref_val] at hb
      refine (ret_push _ _).bind fun hid' hhid => (ret_push _ _).bind fun seen' hseen => ?_
      refine (set_spec _ h₃ _ _).bind fun inputs' hin => (ret_succ i).bind fun j hj => ret_ok.2 ?_
      dsimp only
      rw [hj, ← List.take_append_getElem h]
      refine ⟨⟨by omega, ?_, ?_, hin.1, fun n x => ?_⟩, by omega⟩
      · rw [hhid, h₁, List.map_append, List.map_singleton]
        congr 2
        exact Bool.eq_iff_iff.2 (hb.trans (by simp [OwnName]))
      · rw [hseen, h₂, List.replicate_succ']
      · rw [hin.2, h₄, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
        split_ifs with hn
        · simp [hn]
        · simp [hn]
    · have := (lt_len _ i).not.1 h
      have hl : i.val = names.val.length := by omega
      rw [List.take_of_length_le (by omega)] at h₁ h₄
      rw [hl] at h₂
      exact ret_ok.2 ⟨h₁, h₂, h₃, h₄⟩
  · refine ⟨by simp, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new], ?_, fun n x => ?_⟩
    · exact List.Pairwise.nil
    · simp [Has, alloc.vec.Vec.new]

/-- The declarations, with the bytes of the names. -/
def decls (ds : List (alloc.vec.Vec U8 × Usize)) : List (List U8 × Usize) := ds.map fun d => (d.1.val, d.2)

theorem declared_snoc {names : List (List U8)} {ds : List (List U8 × Usize)} {d : List U8 × Usize} {n : List U8}
    {x : Input} : Declared names (ds ++ [d]) n x ↔ if n = d.1 then IsInput names n d.2 x else Declared names ds n x := by
  unfold Declared
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]
  by_cases h : d.1 = n
  · simp [h]
  · rw [if_neg fun h' => h (Eq.symm h')]; simp [h]

theorem new_declared (names : alloc.vec.Vec (alloc.vec.Vec U8)) (h32 : names.val.length ≤ U32.max)
    (ds : alloc.vec.Vec (alloc.vec.Vec U8 × Usize)) (inputs : alloc.vec.Vec (alloc.vec.Vec U8 × Input))
    (hs : Sorted inputs.val) (hi : ∀ n x, Has inputs.val n x ↔ n ∈ names.val.map (·.val) ∧ x = .Internal)
    {tp ts tick otp : alloc.vec.Vec U8} (h₁ : tp.val = tpBytes) (h₂ : ts.val = tsBytes) (h₃ : tick.val = tickBytes)
    (h₄ : otp.val = outTpBytes) :
    Ret (enforcer.Enforcer.new_loop2 ds names inputs tp ts tick otp 0#usize) fun r => Sorted r.val ∧
      ∀ n x, ¬ Special n → (Has r.val n x ↔ Declared (names.val.map (·.val)) (decls ds.val) n x) := by
  unfold enforcer.Enforcer.new_loop2
  refine Ret.vec_loop ds (fun k (r : alloc.vec.Vec (alloc.vec.Vec U8 × Input)) => Sorted r.val ∧
      ∀ n x, ¬ Special n → (Has r.val n x ↔ Declared (names.val.map (·.val)) (decls (ds.val.take k)) n x)) _ ?_ ?_
    ⟨hs, fun n x _ => by rw [hi]; simp [Declared, decls]⟩
  · rintro r i hlt ⟨hr, hh⟩
    unfold enforcer.Enforcer.new_loop2.body
    simp only [(lt_len _ i).2 hlt, if_true]
    refine rgo (index_eq _ i hlt) ?_
    have htake : decls (ds.val.take (i.val + 1)) = decls (ds.val.take i.val) ++ [(ds.val[i.val].1.val, ds.val[i.val].2)] := by
      rw [← List.take_append_getElem hlt]; simp only [decls, List.map_append, List.map_singleton]
    generalize ds.val[i.val] = d at htake ⊢
    obtain ⟨n, k⟩ := d
    dsimp only at htake ⊢
    -- a name that `new` treats apart is left out
    have hskip : Special n.val → ∀ m x, ¬ Special m → (Has r.val m x ↔
        Declared (names.val.map (·.val)) (decls (ds.val.take (i.val + 1))) m x) := by
      intro hn m x hm
      rw [htake, declared_snoc, if_neg (fun h => hm (by rw [h]; exact hn))]; exact hh m x hm
    refine (equal_spec _ _).bind fun b₁ hb₁ => ?_
    rw [deref_val, deref_val, h₁] at hb₁
    refine Ret.bind (p := fun r' : alloc.vec.Vec (alloc.vec.Vec U8 × Input) => Sorted r'.val ∧ ∀ m x, ¬ Special m →
        (Has r'.val m x ↔ Declared (names.val.map (·.val)) (decls (ds.val.take (i.val + 1))) m x)) ?_
      fun r' hr' => (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, hr'⟩
    refine rgo_if (fun hb => ret_ok.2 ⟨hr, hskip (.inl (hb₁.1 hb))⟩) (fun n₁ => ?_)
    refine (equal_spec _ _).bind fun b₂ hb₂ => ?_
    rw [deref_val, deref_val, h₂] at hb₂
    refine rgo_if (fun hb => ret_ok.2 ⟨hr, hskip (.inr (.inl (hb₂.1 hb)))⟩) (fun n₂ => ?_)
    refine (equal_spec _ _).bind fun b₃ hb₃ => ?_
    rw [deref_val, deref_val, h₃] at hb₃
    refine rgo_if (fun hb => ret_ok.2 ⟨hr, hskip (.inr (.inr (.inl (hb₃.1 hb))))⟩) (fun n₃ => ?_)
    refine (equal_spec _ _).bind fun b₄ hb₄ => ?_
    rw [deref_val, deref_val, h₄] at hb₄
    refine rgo_if (fun hb => ret_ok.2 ⟨hr, hskip (.inr (.inr (.inr (hb₄.1 hb))))⟩) (fun n₄ => ?_)
    refine (number_spec names h32 _).bind fun o ho => ?_
    rw [deref_val] at ho
    refine (set_spec r hr _ _).mono fun r' hr' => ⟨hr'.1, fun m x hm => ?_⟩
    rw [hr'.2, htake, declared_snoc, hh m x hm]
    dsimp only
    split_ifs with hmn
    · subst hmn
      exact ⟨fun hx => ⟨o, ho, hx⟩, fun ⟨o', ho', hx⟩ => by rw [hx, ho.unique ho']⟩
    · rfl
  · rintro r i ⟨hr, hh⟩ hge
    unfold enforcer.Enforcer.new_loop2.body
    simp only [(lt_len _ i).not.2 hge, if_false]
    rw [List.take_length] at hh
    exact ret_ok.2 ⟨hr, hh⟩

/-- The number of a built-in event that the program reads (`b`). -/
def IsBuiltin (names : List (List U8)) (b : Bool) (n : List U8) (o : Option U32) : Prop :=
  if b then IsNumber names n o else o = none

/-- **The enforcer at the start.** -/
theorem new_enforcer (K : coll.Key V) (C : load.Constant V) (I : coll.Tuple R V) {G : Setup R V}
    (e : engine.Engine V R) (t : load.Tables) (log : Bool) (hlen : t.names.val.length = G.kinds.length)
    (h32 : t.names.val.length ≤ U32.max) :
    Ret (enforcer.Enforcer.new K C I G.prog e t log) fun s => ∃ tp ts otp,
      Fixed G (t.names.val.map (·.val)) (Kind (t.names.val.map (·.val)) (decls t.declared.val)) tp ts otp s ∧
      IsBuiltin (t.names.val.map (·.val)) t.tp tpBytes tp ∧ IsBuiltin (t.names.val.map (·.val)) t.ts tsBytes ts ∧
      IsBuiltin (t.names.val.map (·.val)) t.out_tp outTpBytes otp ∧
      (∃ n, s.engine = { e with notes := n }) ∧ s.now = none ∧ s.received.val = 0 ∧ s.output.val = 0 ∧ s.next.val = 0 ∧ s.react = false := by
  unfold enforcer.Enforcer.new
  refine Ret.bind (p := fun _ => True) (rgo_if (fun _ => ret_ok.2 trivial) fun _ => ret_ok.2 trivial) fun notes _ => ?_
  refine (new_names t.names).bind fun names hnames => ?_
  obtain rfl : names = t.names := alloc.vec.Vec.ext _ _ hnames
  refine (new_internal _).bind ?_
  rintro ⟨hid, seen, in₀⟩ ⟨h₁, h₂, h₃, h₄⟩
  dsimp only at h₁ h₂ h₃ h₄ ⊢
  refine rgo rfl ((text_spec _).bind fun tp htp => ?_)
  refine rgo rfl ((text_spec _).bind fun ts hts => ?_)
  refine rgo rfl ((text_spec _).bind fun tick htick => ?_)
  refine rgo rfl ((text_spec _).bind fun otp hotp => ?_)
  have htp : tp.val = tpBytes := htp
  have hts : ts.val = tsBytes := hts
  have htick : tick.val = tickBytes := htick
  have hotp : otp.val = outTpBytes := hotp
  refine (new_declared _ h32 _ _ h₃ h₄ htp hts htick hotp).bind fun in₁ hin₁ => ?_
  refine (number_spec _ h32 _).bind fun o₁ ho₁ => (set_spec _ hin₁.1 _ _).bind fun in₂ hin₂ => ?_
  refine (number_spec _ h32 _).bind fun o₂ ho₂ => (set_spec _ hin₂.1 _ _).bind fun in₃ hin₃ => ?_
  refine (number_spec _ h32 _).bind fun o₃ ho₃ => (set_spec _ hin₃.1 _ _).bind fun in₄ hin₄ => ?_
  refine (set_spec _ hin₄.1 _ _).bind fun in₅ hin₅ => ?_
  rw [deref_val] at ho₁ ho₂ ho₃
  rw [htp] at ho₁ hin₂; rw [hts] at ho₂ hin₃; rw [htick] at ho₃ hin₄; rw [hotp] at hin₅
  have hb : ∀ (b : Bool) (v : alloc.vec.Vec U8),
      Ret (if b then enforcer.number t.names (alloc.vec.Vec.deref v) else ok none)
        (IsBuiltin (t.names.val.map (·.val)) b v.val) := by
    intro b v
    refine rgo_if (fun h => (number_spec _ h32 _).mono fun o ho => ?_) (fun h => ret_ok.2 ?_)
    · rw [deref_val] at ho; unfold IsBuiltin; rw [if_pos h]; exact ho
    · unfold IsBuiltin; rw [if_neg h]
  refine (hb _ _).bind fun ntp hntp => (hb _ _).bind fun nts hnts => (hb _ _).bind fun nout hnout => ret_ok.2 ?_
  rw [htp] at hntp; rw [hts] at hnts; rw [hotp] at hnout
  refine ⟨ntp, nts, nout, ⟨rfl, ?_, by rw [List.length_map, hlen], by rw [← hlen]; exact h₂, hin₅.1, fun n x => ?_, rfl, rfl, rfl⟩,
    hntp, hnts, hnout, ⟨notes, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only; rw [h₁, List.map_map]; rfl
  · dsimp only
    unfold Kind
    rw [hin₅.2, hin₄.2, hin₃.2, hin₂.2]
    have hu : ∀ {m : List U8} {o : Option U32} {k : Usize}, IsNumber (t.names.val.map (·.val)) m o →
        (x = .Event o k ↔ IsInput (t.names.val.map (·.val)) m k x) := fun ho =>
      ⟨fun hx => ⟨_, ho, hx⟩, fun ⟨o', ho', hx⟩ => by rw [hx, ho.unique ho']⟩
    split_ifs with g₁ g₂ g₃ g₄
    · rfl
    · subst g₂; exact hu ho₃
    · subst g₃; exact hu ho₂
    · subst g₄; exact hu ho₁
    · exact hin₁.2 n x (by rintro (h | h | h | h); exacts [g₄ h, g₃ h, g₂ h, g₁ h])

end EnfflashCore
