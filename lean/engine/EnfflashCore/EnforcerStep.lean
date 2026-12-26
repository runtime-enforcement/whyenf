/-
  The enforcer (`enfflash/core/src/enforcer.rs`): `events`, `begin`, `act` and `step`. A step of the enforcer is one
  `ν` or one `μ` of the semantics (`act_ret`, `step_react`), and it refuses only at the limits of 64 bits.
-/
import EnfflashCore.EnforcerCommands

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace EnfflashCore
open Aeneas Aeneas.Std Result ControlFlow
open enfflash_core enfflash_core.eval enfflash_core.table enfflash_core.engine
open Classical

variable {R V F Ev : Type}

/-- The program's own names. -/
def OwnName (n : List U8) : Prop := cauBytes <+: n ∨ supBytes <+: n

/-- What `new` puts into the enforcer, and no step changes: `names` are the names of the program, and the log's name
    `n` is `x` if `kind n x`. -/
structure Fixed (G : Setup R V) (names : List (List U8)) (kind : List U8 → enforcer.Input → Prop)
    (tp ts otp : Option U32) (en : enforcer.Enforcer V R) : Prop where
  program : en.program = G.prog
  hidden : en.hidden.val = names.map fun n => decide (OwnName n)
  len : names.length = G.kinds.length
  seen : en.seen.val = List.replicate G.kinds.length false
  sorted : Sorted en.inputs.val
  inputs : ∀ n x, Has en.inputs.val n x ↔ kind n x
  tp : en.tp = tp
  ts : en.ts = ts
  out_tp : en.out_tp = otp

/-- The event `p(v)`, if the program reads it. -/
def builtinEv (p : Option U32) (v : V) : List (U32 × List V) := (p.map fun p => (p, [v])).toList

/-- The events `evs`, with their values. -/
def pairs (cells : R → List V) (evs : List (U32 × R)) : List (U32 × List V) := evs.map fun y => (y.1, cells y.2)

theorem mem_pairs {cells : R → List V} {evs : List (U32 × R)} {x : U32 × List V} :
    x ∈ pairs cells evs ↔ x ∈ evsOf cells evs := by
  simp [pairs, evsOf]

section
variable {C : load.Constant V} {intV : ℤ → V} (hC : ∀ i : I64, C.int i = ok (intV i.val)) {I : coll.Tuple R V}
  {cells : R → List V} (hR : Rowlike I cells)
include hC hR

theorem builtin_spec (p : Option U32) (i : I64) (evs : alloc.vec.Vec (U32 × R)) :
    Ret (enforcer.builtin C I p i evs) fun evs' => pairs cells evs'.val = pairs cells evs.val ++ builtinEv p (intV i.val) := by
  unfold enforcer.builtin
  cases p with
  | none => exact ret_ok.2 (by simp [builtinEv])
  | some p =>
    refine rgo (hC i) ((ret_push _ _).bind fun row hrow => ?_)
    obtain ⟨r, hr, hrv⟩ := hR.make row
    refine rgo hr ((ret_push _ _).mono fun evs' h => ?_)
    have : row.val = [intV i.val] := by rw [hrow]; simp [alloc.vec.Vec.new]
    simp [pairs, builtinEv, h, hrv, this]

end

/-! ### The events of an entry -/

section
variable {G : Setup R V} {names : List (List U8)} {kind : List U8 → enforcer.Input → Prop} {tp ts otp : Option U32}
  (K : coll.Key V) (C : load.Constant V) {I : coll.Tuple R V} (hR : Rowlike I G.cells)
  (O : enforcer.Event Ev R) {nm : Ev → List U8} {rw' : Ev → R}
  (hnm : ∀ e, ∃ s : Slice U8, O.name e = ok s ∧ s.val = nm e) (hrow : ∀ e, O.row e = ok (rw' e))

/-- The event `e` must be refused: the program uses its name inside, or it has another number of arguments. -/
def WrongEv (cells : R → List V) (kind : List U8 → enforcer.Input → Prop) (n : List U8) (r : R) : Prop :=
  kind n .Internal ∨ ∃ p k, kind n (.Event p k) ∧ (cells r).length ≠ k.val

theorem input_spec {self : enforcer.Enforcer V R} (h : Fixed G names kind tp ts otp self) (n : Slice U8) :
    Ret (enforcer.Enforcer.input K C I self n) fun o => ∀ x, o = some x ↔ kind n.val x := by
  unfold enforcer.Enforcer.input
  refine (search_spec _ h.sorted n).bind ?_
  rintro ⟨b, i⟩ (⟨hb, hi, he⟩ | ⟨hb, hi, h₁, h₂⟩)
  · dsimp only at hb hi he; subst hb
    refine rgo (index_eq _ i hi) (ret_ok.2 fun x => ?_)
    rw [← h.inputs]
    have hh : Has self.inputs.val n.val self.inputs.val[i.val].2 := ⟨_, List.getElem_mem hi, he, rfl⟩
    constructor
    · intro hx; cases hx; exact hh
    · intro hx; exact congrArg some (h.sorted.has_unique hh hx)
  · dsimp only at hb hi h₁ h₂; subst hb
    refine ret_ok.2 fun x => ?_
    rw [← h.inputs]
    refine iff_of_false (by simp) ?_
    rintro ⟨y, hy, he, -⟩
    rw [← List.take_append_drop i.val self.inputs.val] at hy
    rcases List.mem_append.1 hy with hy | hy
    · have := h₁ y hy; rw [he] at this; exact lt_irrefl _ this
    · have := h₂ y hy; rw [he] at this; exact lt_irrefl _ this

include hnm hrow hR in
theorem events_spec {self : enforcer.Enforcer V R} (h : Fixed G names kind tp ts otp self) (evs : alloc.vec.Vec Ev) :
    Ret (enforcer.Enforcer.impl.events K C I O self evs) fun r => match r with
      | .Err r => (r ≠ .Overflow ∧ r ≠ .Pending) ∧ ∃ e ∈ evs.val, WrongEv G.cells kind (nm e) (rw' e)
      | .Ok es => (∀ e ∈ evs.val, ¬ WrongEv G.cells kind (nm e) (rw' e)) ∧
          ∀ x, x ∈ es.val ↔ ∃ e ∈ evs.val, x.2 = rw' e ∧ ∃ k, kind (nm e) (.Event (some x.1) k) := by
  unfold enforcer.Enforcer.impl.events enforcer.Enforcer.impl.events_loop
  refine Ret.vec_loop evs (fun n (es : alloc.vec.Vec (U32 × R)) =>
    (∀ e ∈ evs.val.take n, ¬ WrongEv G.cells kind (nm e) (rw' e)) ∧
      ∀ x, x ∈ es.val ↔ ∃ e ∈ evs.val.take n, x.2 = rw' e ∧ ∃ k, kind (nm e) (.Event (some x.1) k)) _ ?_ ?_ (by simp)
  · rintro es i hi ⟨h₁, h₂⟩
    unfold enforcer.Enforcer.impl.events_loop.body
    simp only [(lt_len _ i).2 hi, if_true]
    refine rgo (index_eq _ i hi) ?_
    have hmem : evs.val[i.val] ∈ evs.val := List.getElem_mem hi
    have htake : ∀ e, e ∈ evs.val.take (i.val + 1) ↔ e ∈ evs.val.take i.val ∨ e = evs.val[i.val] := by
      intro e; rw [← List.take_append_getElem hi, List.mem_append, List.mem_singleton]
    generalize evs.val[i.val] = e at hmem htake ⊢
    obtain ⟨s, hs, hsv⟩ := hnm e
    refine rgo hs ((input_spec K C h s).bind fun o ho => ?_)
    rw [hsv] at ho
    -- the next event, which is right, gives `new`
    have hnext : ∀ es' : alloc.vec.Vec (U32 × R), ¬ WrongEv G.cells kind (nm e) (rw' e) →
        (∀ x, x ∈ es'.val ↔ x ∈ es.val ∨ (x.2 = rw' e ∧ ∃ k, kind (nm e) (.Event (some x.1) k))) →
        (∀ e ∈ evs.val.take (i.val + 1), ¬ WrongEv G.cells kind (nm e) (rw' e)) ∧
          ∀ x, x ∈ es'.val ↔ ∃ e ∈ evs.val.take (i.val + 1), x.2 = rw' e ∧ ∃ k, kind (nm e) (.Event (some x.1) k) := by
      intro es' hw hx
      refine ⟨fun e' he' => ?_, fun x => ?_⟩
      · rcases (htake e').1 he' with he' | rfl
        · exact h₁ e' he'
        · exact hw
      · rw [hx, h₂]
        constructor
        · rintro (⟨e', he', hh⟩ | hh)
          · exact ⟨e', (htake _).2 (.inl he'), hh⟩
          · exact ⟨e, (htake _).2 (.inr rfl), hh⟩
        · rintro ⟨e', he', hh⟩
          rcases (htake e').1 he' with he' | rfl
          · exact .inl ⟨e', he', hh⟩
          · exact .inr hh
    have huniq : ∀ x y, kind (nm e) x → kind (nm e) y → x = y := fun x y hx hy =>
      h.sorted.has_unique ((h.inputs _ _).2 hx) ((h.inputs _ _).2 hy)
    cases o with
    | none =>
      have hno : ∀ x, ¬ kind (nm e) x := fun x hx => by cases (ho x).2 hx
      refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, hnext es ?_ fun x => ?_⟩
      · rintro (hk | ⟨p, k, hk, -⟩)
        · exact hno _ hk
        · exact hno _ hk
      · simp [hno]
    | some y =>
      have hy := (ho y).1 rfl
      cases y with
      | Internal => exact ret_ok.2 ⟨⟨by simp, by simp⟩, e, hmem, .inl hy⟩
      | Event p k =>
        refine rgo (hrow e) ?_
        obtain ⟨c, hc, hcv⟩ := hR.rows (rw' e)
        refine rgo hc ?_
        have hlen : (Slice.len c).val = (G.cells (rw' e)).length := by rw [← hcv]; simp
        refine rgo_if (fun hne => ret_ok.2 ⟨⟨by simp, by simp⟩, e, hmem, .inr ⟨p, k, hy, ?_⟩⟩) (fun hne => ?_)
        · rw [← hlen]; exact fun he => by simp [UScalar.eq_of_val_eq he] at hne
        · have hk : (G.cells (rw' e)).length = k.val := by
            rw [← hlen]
            have : Slice.len c = k := UScalar.eq_of_val_eq (by simpa using hne)
            rw [this]
          have hw : ¬ WrongEv G.cells kind (nm e) (rw' e) := by
            rintro (hk' | ⟨p', k', hk', hne'⟩)
            · cases huniq _ _ hy hk'
            · cases huniq _ _ hy hk'; exact hne' hk
          refine Ret.bind (p := fun es' : alloc.vec.Vec (U32 × R) => ∀ x, x ∈ es'.val ↔ x ∈ es.val ∨
              (x.2 = rw' e ∧ p = some x.1)) ?_ fun es' hes' => ?_
          · cases p with
            | none => exact ret_ok.2 fun x => by simp
            | some p =>
              refine (ret_push _ _).mono fun es' hes' x => ?_
              rw [hes', List.mem_append, List.mem_singleton]
              refine or_congr_right ⟨fun hx => by rw [hx]; exact ⟨rfl, rfl⟩, fun hx => ?_⟩
              exact Prod.ext (Option.some.inj hx.2).symm hx.1
          · refine (ret_succ i).bind fun j hj => ret_ok.2 ⟨hj, hnext es' hw fun x => (hes' x).trans ?_⟩
            refine or_congr_right (and_congr_right fun _ => ⟨fun hp => ⟨k, hp ▸ hy⟩, fun ⟨k', hk'⟩ => ?_⟩)
            cases huniq _ _ hy hk'; rfl
  · rintro es i ⟨h₁, h₂⟩ hi
    unfold enforcer.Enforcer.impl.events_loop.body
    simp only [(lt_len _ i).not.2 hi, if_false]
    rw [List.take_length] at h₁ h₂
    exact ret_ok.2 ⟨h₁, h₂⟩

end

/-! ### Taking an entry -/

theorem max_val : enforcer.MAX.val = 2 ^ 63 - 1 := by unfold enforcer.MAX; rfl

theorem len_max {x : I64} {len : ℕ} (h : x = 9223372036854775807#i64) (hl : x.val = len) : len = 2 ^ 63 - 1 := by
  have h2 : x.val = 9223372036854775807 := by rw [h]; rfl
  omega

theorem ret_add_i64 (a : I64) (h : a ≠ 9223372036854775807#i64) : Ret (a + 1#i64) fun c => c.val = a.val + 1 := by
  have h1 : a.val ≠ 9223372036854775807 := fun h' => h (IScalar.eq_of_val_eq (by rw [h']; rfl))
  refine ret_of_spec (WP.spec_mono (IScalar.add_spec (x := a) (y := 1#i64) (by scalar_tac) (by scalar_tac)) fun c hc => ?_)
  simpa using hc

theorem hcast_val (u : U64) (h : u.val ≤ 2 ^ 63 - 1) : (UScalar.hcast .I64 u).val = u.val := by
  rw [UScalar.hcast_val_eq]
  have hn : IScalarTy.I64.numBits = 64 := rfl
  rw [hn, Int.bmod_eq_of_le] <;> omega

/-- The bytes of `tick`. -/
def tickBytes : List U8 := [116#u8, 105#u8, 99#u8, 107#u8]

theorem idle_eq (K : coll.Key V) (C : load.Constant V) (I : coll.Tuple R V) (self : enforcer.Enforcer V R)
    (h : ∀ t, self.now = some t → self.next = t ∧ self.react = false) :
    enforcer.Enforcer.idle K C I self = ok true := by
  unfold enforcer.Enforcer.idle
  cases hn : self.now with
  | none => rfl
  | some t => obtain ⟨h₁, h₂⟩ := h t hn; simp [h₁, h₂]

section
variable {G : Setup R V} {names : List (List U8)} {kind : List U8 → enforcer.Input → Prop} {tp ts otp : Option U32}
  (K : coll.Key V) {C : load.Constant V} {intV : ℤ → V} (hC : ∀ i : I64, C.int i = ok (intV i.val))
  {I : coll.Tuple R V} (hR : Rowlike I G.cells)
  (O : enforcer.Event Ev R) {nm : Ev → List U8} {rw' : Ev → R}
  (hnm : ∀ e, ∃ s : Slice U8, O.name e = ok s ∧ s.val = nm e) (hrow : ∀ e, O.row e = ok (rw' e))

include hC hR hnm hrow

/-- `begin`, when no step of the last entry is left: it refuses only a wrong entry, or one at the limits of 64 bits. -/
theorem begin_spec {self : enforcer.Enforcer V R} (h : Fixed G names kind tp ts otp self)
    (hidle : ∀ t, self.now = some t → self.next = t ∧ self.react = false) (time : U64) (evs : alloc.vec.Vec Ev) :
    Ret (enforcer.Enforcer.begin K C I O self time evs) fun r =>
      (r = (.Err .Overflow, self) ∧
        (2 ^ 63 ≤ max ((self.now.map (·.val)).getD 0) time.val ∨ self.received.val = 2 ^ 63 - 1)) ∨
      (∃ why, r = (.Err why, self) ∧ why ≠ .Overflow ∧ why ≠ .Pending ∧
        ∃ e ∈ evs.val, WrongEv G.cells kind (nm e) (rw' e)) ∨
      ∃ (nw nx : U64) (k : I64) (es : alloc.vec.Vec (U32 × R)) (tick : Bool),
        r = (.Ok (), { self with now := some nw, received := k, events := es, next := nx, react := !tick }) ∧
        nw.val = max ((self.now.map (·.val)).getD 0) time.val ∧ nw.val < 2 ^ 63 ∧ nx = self.now.getD nw ∧ k.val = self.received.val + 1 ∧
        (tick = true ↔ ∃ e, evs.val = [e] ∧ nm e = tickBytes) ∧
        (∀ e ∈ evs.val, ¬ WrongEv G.cells kind (nm e) (rw' e)) ∧
        (tick = false → ∀ x, x ∈ pairs G.cells es.val ↔ x ∈ builtinEv tp (intV self.received.val) ∨
          x ∈ builtinEv ts (intV nw.val) ∨
          ∃ e ∈ evs.val, x.2 = G.cells (rw' e) ∧ ∃ k, kind (nm e) (.Event (some x.1) k)) := by
  unfold enforcer.Enforcer.begin
  refine rgo (idle_eq K C I self hidle) (rgo_if (fun _ => ?_) (fun h => absurd rfl h))
  refine (events_spec K C hR O hnm hrow h evs).bind ?_
  rintro (es | why) hes
  swap
  · exact ret_ok.2 (.inr (.inl ⟨why, rfl, hes.1.1, hes.1.2, hes.2⟩))
  obtain ⟨hgood, hes⟩ := hes
  dsimp only
  refine Ret.bind (p := fun x : Option U64 × U64 => x.1 = self.now ∧
      x.2.val = max ((self.now.map (·.val)).getD 0) time.val) ?_ ?_
  · cases hn : self.now with
    | none => exact ret_ok.2 ⟨rfl, by simp⟩
    | some t =>
      refine Ret.bind (p := fun x : U64 => x.val = max t.val time.val) ?_ fun x hx => ret_ok.2 ⟨rfl, by simpa using hx⟩
      refine rgo_if (fun hlt => ret_ok.2 ?_) (fun hlt => ret_ok.2 ?_)
      · have : t.val < time.val := by scalar_tac
        omega
      · have : ¬ t.val < time.val := by scalar_tac
        omega
  rintro ⟨o, nw⟩ ⟨ho, hnw⟩
  dsimp only at ho hnw ⊢
  subst ho
  refine rgo_if (fun hm => ret_ok.2 (.inl ⟨rfl, .inl ?_⟩)) (fun hmax => ?_)
  · have := max_val
    have : enforcer.MAX.val < nw.val := by scalar_tac
    omega
  refine rgo_if (fun hr => ret_ok.2 (.inl ⟨rfl, .inr (by rw [hr]; rfl)⟩)) (fun hrec => ?_)
  have hmax : nw.val ≤ 2 ^ 63 - 1 := by
    rw [← max_val]; scalar_tac
  refine Ret.bind (p := fun b : Bool => b = true ↔ ∃ e, evs.val = [e] ∧ nm e = tickBytes) ?_ fun tick htick => ?_
  · refine rgo_if (fun h1 => ?_) (fun h1 => ret_ok.2 ?_)
    · have h1 : evs.val.length = 1 := by
        have := congrArg UScalar.val h1; simpa using this
      obtain ⟨e, he⟩ := List.length_eq_one_iff.1 h1
      refine rgo (index_eq evs 0#usize (by rw [h1]; simp)) ?_
      have h0 : evs.val[(0#usize : Usize).val]'(by rw [h1]; simp) = e := by simp [he]
      rw [h0]
      obtain ⟨s, hs, hsv⟩ := hnm e
      refine rgo hs (rgo rfl ((equal_spec _ _).mono fun b hb => hb.trans ?_))
      rw [hsv, he]
      constructor
      · intro hh; exact ⟨e, rfl, hh⟩
      · rintro ⟨e', h', hh⟩; cases h'; exact hh
    · refine iff_of_false (by simp) ?_
      rintro ⟨e, he, -⟩
      exact h1 (UScalar.eq_of_val_eq (by simp [he]))
  refine (ret_add_i64 _ hrec).bind fun k hk => ?_
  refine Ret.bind (p := fun x : U64 => x = self.now.getD nw) ?_ fun nx hnx => ?_
  · cases self.now with
    | none => exact ret_ok.2 rfl
    | some t => exact ret_ok.2 rfl
  refine rgo_if (fun ht => ret_ok.2 (.inr (.inr ?_))) (fun ht => ?_)
  · exact ⟨nw, nx, k, es, tick, by simp, hnw, by omega, hnx, hk, htick, hgood, fun h => by rw [ht] at h; cases h⟩
  · refine (builtin_spec hC hR _ _ _).bind fun e₁ he₁ => rgo rfl ((builtin_spec hC hR _ _ _).bind fun e₂ he₂ => ret_ok.2 (.inr (.inr ?_)))
    refine ⟨nw, nx, k, e₂, tick, by simp, hnw, by omega, hnx, hk, htick, hgood, fun _ x => ?_⟩
    rw [he₂, he₁, hcast_val nw hmax, h.tp, h.ts]
    simp only [List.mem_append]
    have : x ∈ pairs G.cells es.val ↔ ∃ e ∈ evs.val, x.2 = G.cells (rw' e) ∧ ∃ k, kind (nm e) (.Event (some x.1) k) := by
      simp only [pairs, List.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨e, he, h₁, h₂⟩ := (hes y).1 hy
        exact ⟨e, he, by rw [h₁], h₂⟩
      · rintro ⟨e, he, h₁, h₂⟩
        exact ⟨(x.1, rw' e), (hes _).2 ⟨e, he, rfl, h₂⟩, Prod.ext rfl h₁.symm⟩
    rw [this]
    constructor
    · rintro ((h | h) | h)
      exacts [.inr (.inr h), .inl h, .inr (.inl h)]
    · rintro (h | h | h)
      exacts [.inl (.inr h), .inr h, .inl (.inl h)]

end

/-! ### The steps -/

section
variable {G : Setup R V} {names : List (List U8)} {kind : List U8 → enforcer.Input → Prop} {tp ts otp : Option U32}
  (K : coll.Key V) {C : load.Constant V} {intV : ℤ → V} (hC : ∀ i : I64, C.int i = ok (intV i.val))
  {I : coll.Tuple R V} (hR : Rowlike I G.cells) (J : coll.Functions F V) {funs : F} (hf : Lawful J funs G.S)
  (hG : Good G) {X : Ext.XProgram G.S.voc} (hX : ProgramIs G X)

/-- The commands for the visible events of `C` and `N`, when the events `D` happened. -/
def CommandsAre (G : Setup R V) (names : List (List U8)) (D C N : Set (U32 × List V)) (o : enforcer.Out R) : Prop :=
  Lists G.cells (names.map fun n => decide (OwnName n)) (C \ D) o.cause.val ∧
    Lists G.cells (names.map fun n => decide (OwnName n)) ((N ∩ D) \ C) o.suppress.val ∧
    (∀ x ∈ C ∪ N, ∃ r, G.cells r = x.2) ∧ o.cause.val.Nodup ∧ o.suppress.val.Nodup

/-- `commands` after a step of the engine. -/
theorem commands_after (hR : Rowlike I G.cells) {self : enforcer.Enforcer V R} (h : Fixed G names kind tp ts otp self)
    {t₀ τ len : ℕ} {s : Ext.XState G.S.voc} (hst : StateIs G t₀ τ len s self.engine) (time : U64) (pro ins : Bool) :
    Ret (enforcer.Enforcer.commands K C I self time pro ins) fun r => r.2 = self ∧ r.1.time = time ∧
      r.1.proactive = pro ∧ r.1.inserted = ins ∧ CommandsAre G names (evSet G.cells self.engine.input.val)
        (evSet G.cells self.engine.caused.val) (evSet G.cells self.engine.suppressed.val) r.1 := by
  obtain ⟨⟨E, hI⟩, -, -⟩ := hst
  have hrows : ∀ x ∈ evSet G.cells self.engine.caused.val ∪ evSet G.cells self.engine.suppressed.val, ∃ r, G.cells r = x.2 := by
    rintro x (⟨_, -, r, -, h⟩ | ⟨_, -, r, -, h⟩)
    · exact ⟨r, h⟩
    · exact ⟨r, h⟩
  unfold CommandsAre
  rw [← h.hidden]
  refine (commands_spec K C I hR.inj self time pro ins G.kinds.length h.seen (by rw [h.hidden, List.length_map, h.len])
    hI.lens hI.inRange fun x hx => hI.listed x ?_).mono fun r hr =>
    ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hrows, hr.2.2.2.2.2.2⟩
  rcases hx with hx | hx
  · exact .inl (.inr hx)
  · exact .inr hx

include hC hR hf hG hX

/-- **A proactive step is `ν`.** -/
theorem act_ret {self : enforcer.Enforcer V R} (h : Fixed G names kind tp ts otp self) {t₀ τ len : ℕ}
    {s : Ext.XState G.S.voc} (hst : StateIs G t₀ τ len s self.engine) (hlen : self.output.val = len) (t : U64)
    (hτ : τ ≤ t.val) (ht : t₀ ≤ t.val) {D : Set (U32 × List V)}
    (hD : ∀ evs : alloc.vec.Vec (U32 × R), pairs G.cells evs.val = builtinEv otp (intV len) → InputIs G D evs) :
    Ret (enforcer.Enforcer.act K C I J self funs t) fun r =>
      (r = (.Err .Overflow, self) ∧ len = 2 ^ 63 - 1) ∨ ∃ o e k, r = (.Ok o, { self with engine := e, output := k }) ∧
        Fixed G names kind tp ts otp { self with engine := e, output := k } ∧ o.time = t ∧ o.proactive = true ∧
        ((o.inserted = false ∧ k = self.output ∧ Ext.nu X s len t.val D = some (s, none) ∧ o.cause.val = [] ∧
            o.suppress.val = [] ∧ ∃ τ' ≤ t.val, StateIs G (t.val + 1) τ' len s e) ∨
          (o.inserted = true ∧ k.val = (len + 1 : ℕ) ∧ ∃ s' C N, Ext.nu X s len t.val D = some (s', some (C, N)) ∧
            StateIs G (t.val + 1) t.val (len + 1) s' e ∧
            CommandsAre G names {x | x ∈ builtinEv otp (intV len)} C N o)) := by
  unfold enforcer.Enforcer.act
  refine rgo_if (fun ho => ret_ok.2 (.inl ⟨rfl, len_max ho hlen⟩)) (fun hout => ?_)
  refine (builtin_spec hC hR _ _ _).bind fun evs hevs => ?_
  have hevs : pairs G.cells evs.val = builtinEv otp (intV len) := by
    rw [hevs, h.out_tp, hlen]; simp [pairs, alloc.vec.Vec.new]
  -- the note of the step (`--label`) changes nothing else
  refine (note_spec K I self.engine _).bind ?_
  rintro _ ⟨n, rfl⟩
  have hact := act_spec K I J hR hf hG hX (hst.noted n) t hτ ht (hD evs hevs)
  rw [← h.program] at hact
  refine hact.bind ?_
  rintro ⟨b, e⟩ (⟨hb, hnu, hst'⟩ | ⟨hb, s', C', N, hnu, hst', hC', hN, hin⟩)
  · dsimp only at hb hst' ⊢; subst hb
    refine ret_ok.2 (.inr ⟨_, e, self.output, rfl, ⟨h.program, h.hidden, h.len, h.seen, h.sorted, h.inputs, h.tp, h.ts, h.out_tp⟩,
      rfl, rfl, .inl ⟨rfl, rfl, hnu, rfl, rfl, hst'⟩⟩)
  · dsimp only at hb hst' hC' hN hin ⊢; subst hb
    refine (ret_add_i64 _ hout).bind fun k hk => ?_
    have hfix : Fixed G names kind tp ts otp { self with engine := e, output := k } :=
      ⟨h.program, h.hidden, h.len, h.seen, h.sorted, h.inputs, h.tp, h.ts, h.out_tp⟩
    refine (commands_after K hR hfix hst' t true true).bind ?_
    rintro ⟨o, self'⟩ ⟨hs, h₁, h₂, h₃, h₄⟩
    dsimp only at hs h₁ h₂ h₃ h₄ ⊢; subst hs
    refine ret_ok.2 (.inr ⟨o, e, k, rfl, hfix, h₁, h₂, .inr ⟨h₃, by rw [hk, hlen]; push_cast; rfl, s', C', N, hnu, hst', ?_⟩⟩)
    rw [hC', hN, hin] at h₄
    convert h₄ using 1
    ext x; rw [← mem_pairs, hevs]; rfl

/-- **The reaction is `μ`.** -/
theorem step_react {self : enforcer.Enforcer V R} (h : Fixed G names kind tp ts otp self) {t₀ τ len : ℕ}
    {s : Ext.XState G.S.voc} (hst : StateIs G t₀ τ len s self.engine) (hlen : self.output.val = len) {t : U64}
    (hnow : self.now = some t) (hnext : self.next = t) (hreact : self.react = true)
    (hτ : τ ≤ t.val) (ht : t₀ ≤ t.val) {D : Set (U32 × List V)}
    (hD : ∀ evs : alloc.vec.Vec (U32 × R), pairs G.cells evs.val = pairs G.cells self.events.val ++ builtinEv otp (intV len) →
      InputIs G D evs) :
    Ret (enforcer.Enforcer.step K C I J self funs) fun r =>
      (r = (.Err .Overflow, self) ∧ len = 2 ^ 63 - 1) ∨ ∃ o e k es, r = (.Ok (some o), { self with engine := e, output := k, events := es, react := false }) ∧
        Fixed G names kind tp ts otp { self with engine := e, output := k, events := es, react := false } ∧
        o.time = t ∧ o.proactive = false ∧ o.inserted = false ∧ k.val = (len + 1 : ℕ) ∧ ∃ s' C N, Ext.mu X s len t.val D = some (s', C, N) ∧
          StateIs G t.val t.val (len + 1) s' e ∧
          CommandsAre G names {x | x ∈ pairs G.cells self.events.val ∨ x ∈ builtinEv otp (intV len)} C N o := by
  obtain ⟨pr, en, nms, hid, se, inp, tp', ts', otp', now, rec, out, evts, nx0, rct⟩ := self
  dsimp only at hnow hnext hreact hlen hst hD
  subst hnow
  unfold enforcer.Enforcer.step
  refine rgo_if (fun hlt => absurd hlt (by rw [hnext]; exact lt_irrefl _)) (fun _ => rgo_if (fun _ => ?_) (fun h => absurd hreact h))
  refine rgo_if (fun ho => ret_ok.2 (.inl ⟨rfl, len_max ho hlen⟩)) (fun hout => ?_)
  simp only [core.mem.replace]
  refine (builtin_spec hC hR _ _ _).bind fun evs hevs => ?_
  rw [show otp' = otp from h.out_tp, hlen] at hevs
  refine (ret_add_i64 _ hout).bind fun k hk => ?_
  -- the note of the step (`--label`) changes nothing else
  refine (note_spec K I en _).bind ?_
  rintro _ ⟨n, rfl⟩
  have hre := react_spec K I J hR hf hG hX (hst.noted n) t hτ ht (hD evs hevs)
  rw [show G.prog = pr from h.program.symm] at hre
  refine hre.bind ?_
  rintro e ⟨s', C', N, hmu, hst', hC', hN, hin⟩
  have hfix : Fixed G names kind tp ts otp ⟨pr, e, nms, hid, se, inp, tp', ts', otp', some t, rec, k, alloc.vec.Vec.new _, nx0, false⟩ :=
    ⟨h.program, h.hidden, h.len, h.seen, h.sorted, h.inputs, h.tp, h.ts, h.out_tp⟩
  refine (commands_after K hR hfix hst' t false false).bind ?_
  rintro ⟨o, self'⟩ ⟨hs, h₁, h₂, h₃, h₄⟩
  dsimp only at hs h₁ h₂ h₃ h₄ ⊢; subst hs
  refine ret_ok.2 (.inr ⟨o, e, k, _, rfl, hfix, h₁, h₂, h₃, by rw [hk, hlen]; push_cast; rfl, s', C', N, hmu, hst', ?_⟩)
  rw [hC', hN, hin] at h₄
  convert h₄ using 1
  ext x; rw [← mem_pairs, hevs, List.mem_append]; rfl

/-- A proactive step, in `step`. -/
theorem step_act {self : enforcer.Enforcer V R} (h : Fixed G names kind tp ts otp self) {t₀ τ len : ℕ}
    {s : Ext.XState G.S.voc} (hst : StateIs G t₀ τ len s self.engine) (hlen : self.output.val = len) {t : U64}
    (hnow : self.now = some t) (hnext : self.next.val < t.val)
    (hτ : τ ≤ self.next.val) (ht : t₀ ≤ self.next.val) {D : Set (U32 × List V)}
    (hD : ∀ evs : alloc.vec.Vec (U32 × R), pairs G.cells evs.val = builtinEv otp (intV len) → InputIs G D evs) :
    Ret (enforcer.Enforcer.step K C I J self funs) fun r =>
      (r = (.Err .Overflow, self) ∧ len = 2 ^ 63 - 1) ∨ ∃ o e k nx, r = (.Ok (some o), { self with engine := e, output := k, next := nx }) ∧
        nx.val = self.next.val + 1 ∧ Fixed G names kind tp ts otp { self with engine := e, output := k, next := nx } ∧
        o.time = self.next ∧ o.proactive = true ∧
        ((o.inserted = false ∧ k = self.output ∧ Ext.nu X s len self.next.val D = some (s, none) ∧ o.cause.val = [] ∧
            o.suppress.val = [] ∧ ∃ τ' ≤ self.next.val, StateIs G (self.next.val + 1) τ' len s e) ∨
          (o.inserted = true ∧ k.val = (len + 1 : ℕ) ∧ ∃ s' C N, Ext.nu X s len self.next.val D = some (s', some (C, N)) ∧
            StateIs G (self.next.val + 1) self.next.val (len + 1) s' e ∧
            CommandsAre G names {x | x ∈ builtinEv otp (intV len)} C N o)) := by
  obtain ⟨pr, en, nms, hid, se, inp, tp', ts', otp', now, rec, out, evts, nx0, rct⟩ := self
  dsimp only at hnow hnext hlen hst hτ ht hD
  subst hnow
  unfold enforcer.Enforcer.step
  refine rgo_if (fun _ => ?_) (fun hn => absurd (by scalar_tac) hn)
  refine (act_ret K hC hR J hf hG hX h hst hlen nx0 hτ ht hD).bind ?_
  rintro _ (⟨rfl, hov⟩ | ⟨o, e, k, rfl, hfix, h₁, h₂, h₃⟩)
  · exact ret_ok.2 (.inl ⟨rfl, hov⟩)
  · refine (ret_add_u64 _ _).bind fun nx hnx => ret_ok.2 (.inr ⟨o, e, k, nx, rfl, by simpa using hnx,
      ⟨h.program, h.hidden, h.len, h.seen, h.sorted, h.inputs, h.tp, h.ts, h.out_tp⟩, h₁, h₂, h₃⟩)

omit hC hR hf hG hX in
/-- No step is left. -/
theorem step_none (self : enforcer.Enforcer V R) (h : ∀ t, self.now = some t → self.next = t ∧ self.react = false) :
    enforcer.Enforcer.step K C I J self funs = ok (.Ok none, self) := by
  unfold enforcer.Enforcer.step
  cases hn : self.now with
  | none => rfl
  | some t => obtain ⟨h₁, h₂⟩ := h t hn; simp [h₁, h₂]

end

end EnfflashCore
