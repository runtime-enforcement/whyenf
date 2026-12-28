/-
  **Taking an entry** (`begin_ret`): what the tool gives to the engine for an entry (`inSet`), and when it refuses it.
-/
import Proof.Named.Tool.Points
import Proof.Named.Tool.Log
import Proof.Named.Engine
import Proof.Named.Bytes.Reads

namespace EnfflashVerified.Gen
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer Str)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Named Aeneas Aeneas.Std enfflash_core EnfflashCore
open Classical

variable {V : Type} [Vals V]

theorem outcome_ok {α : Type} {m : Result α} {a : α} (h : m = .ok a) : outcome m = .ok a := by
  unfold outcome; rw [OnLoaded.value?_ok h]

theorem outcome_fail {α : Type} {m : Result α} {e : Error} (h : m = .fail e) : outcome m = .error (.failed (some e)) := by
  unfold outcome
  rw [OnLoaded.value?_none (by rintro ⟨a, ha⟩; rw [h] at ha; simp at ha)]
  simp only
  rw [Bytes.the_eq (a := e) h fun b hb => (Result.fail_injective (h.symm.trans hb)).symm]

theorem outcome_ret {α : Type} {m : Result α} {p : α → Prop} (h : Ret m p) :
    (∃ a, m = .ok a ∧ outcome m = .ok a ∧ p a) ∨ ∃ e, EnfflashCore.Stop e ∧ outcome m = .error (.failed (some e)) := by
  rcases ret_iff.1 h with ⟨a, ha, hp⟩ | ⟨e, he, hs⟩
  · exact .inl ⟨a, ha, outcome_ok ha, hp⟩
  · exact .inr ⟨e, hs, outcome_fail he⟩

/-! ### The entry in Rust -/

theorem ret_events : ∀ es : List (List U8 × List V), Ret (es.mapM fun x : List U8 × List V => do
      let n ← vecOf x.1
      let args ← vecOf x.2
      .ok (n, args) : Result (List (alloc.vec.Vec U8 × (Row V)))) fun evs => evs.map (fun y => (y.1.val, y.2.val)) = es
  | [] => ret_ok.2 rfl
  | x :: es => by
    rw [List.mapM_cons]
    refine Ret.bind (p := fun y : alloc.vec.Vec U8 × (Row V) => (y.1.val, y.2.val) = x) ?_ fun y hy => ?_
    · exact (ret_vecOf _).bind fun n hn => (ret_vecOf _).bind fun a ha => ret_ok.2 (by rw [hn, ha])
    · exact (ret_events es).bind fun ys hys => ret_ok.2 (by rw [List.map_cons, hys, hy])

section
variable {M : Meaning V} {E : Finset (String × ℕ)} {sg : Efc.Sig} {l : Efc.Core.Loaded}

/-- The program reads the event `n` if it is `tp` or `ts`. -/
def rd (l : Efc.Core.Loaded) (n : String) : Prop := (n = "tp" → l.builtins.1 = true) ∧ (n = "ts" → l.builtins.2.1 = true)

variable (M E sg l) in
/-- The events that the engine gets from entry `n`, without `_tp`. -/
def inSet (inp : ℕ → (Entry V)) (n : ℕ) : Set (U32 × List V) :=
  {x | ∃ ev ∈ dbAt M E sg inp n, OnLoaded.Is M E l ev x ∧ ((utf8 ev.e.1.1, ev.args) ∈ (inp n).events ∨ rd l ev.e.1.1)}

theorem isNumber_some (hnd : l.names.Nodup) {n : String} {p : U32} :
    IsNumber (l.names.map utf8) (utf8 n) (some p) ↔ l.names[p.val]? = some n := by
  unfold IsNumber
  have hnd' : (l.names.map utf8).Nodup := hnd.map fun _ _ => utf8_inj
  have hget : l.names[p.val]? = some n ↔ (l.names.map utf8)[p.val]? = some (utf8 n) := by
    rw [List.getElem?_map, Option.map_eq_some_iff]
    exact ⟨fun h => ⟨n, h, rfl⟩, fun ⟨m, h, he⟩ => utf8_inj he ▸ h⟩
  rw [hget]
  constructor
  · intro h
    split_ifs at h with hm
    · simp only [Option.map_some, Option.some.injEq] at h
      rw [h]; exact List.getElem?_idxOf hm
    · simp at h
  · intro h
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 h
    rw [if_pos (List.mem_of_getElem? h), ← he, hnd'.idxOf_getElem _ hlt]; rfl

theorem isBuiltin_iff (hnd : l.names.Nodup) {b : Bool} {n : String} {p : Option U32}
    (h : IsBuiltin (l.names.map utf8) b (utf8 n) p) {v : V} {x : U32 × List V} :
    x ∈ builtinEv p v ↔ b = true ∧ l.names[x.1.val]? = some n ∧ x.2 = [v] := by
  have h1 : x ∈ builtinEv p v ↔ p = some x.1 ∧ x.2 = [v] := by
    unfold builtinEv
    cases p with
    | none => simp
    | some p =>
      simp only [Option.map_some, Option.toList_some, List.mem_singleton, Option.some.injEq]
      exact ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => Prod.ext h.1.symm h.2⟩
  rw [h1]
  unfold IsBuiltin at h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, if_false] at h
    simp [h]
  | true =>
    simp only [if_true] at h
    simp only [true_and]
    refine and_congr_left fun _ => ⟨fun hp => (isNumber_some hnd).1 (hp ▸ h), fun hp => ?_⟩
    exact h.unique ((isNumber_some hnd).2 hp)

variable {G : Setup (Row V) V} (hc : G.cells = fun r => r.val) (H : Host V) {c : Efc.Core.Compiled}
  (hnd : l.names.Nodup) (h32 : l.names.length ≤ U32.max) (hnames : c.names = l.names)
  {ds : List (List U8 × Usize)}
  (hds : ds.map (fun d => (d.1, d.2.val)) = (Efc.EF.eventDecls sg).map fun e => (utf8 e.name, e.types.length))
  (hE : ∀ n k, IsEvent sg n k → (n, k) ∈ E)
  {tp ts otp : Option U32} (htp : IsBuiltin (l.names.map utf8) l.builtins.1 tpBytes tp)
  (hts : IsBuiltin (l.names.map utf8) l.builtins.2.1 tsBytes ts)
include hc hnd h32 hnames hds hE htp hts

theorem begin_ret (hC : ∀ i : I64, H.const.int i = .ok (Vals.of (.int i.val))) {enf : enforcer.Enforcer V (Row V)}
    (h : Fixed G (l.names.map utf8) (Kind (l.names.map utf8) ds) tp ts otp enf)
    (hidle : ∀ t, enf.now = some t → enf.next = t ∧ enf.react = false) (inp : ℕ → (Entry V)) (n : ℕ)
    (hrec : enf.received.val = n) (htime : max ((enf.now.map (·.val)).getD 0) (inp n).ts = timeAt inp n) :
    Ret (begin H enf (inp n)) fun r =>
      (r = (.Err .Overflow, enf) ∧ 2 ^ 63 ≤ timeAt inp n + n + 1) ∨
      (∃ why, r = (.Err why, enf) ∧ why ≠ .Overflow ∧ why ≠ .Pending ∧ (inp n).wrong sg c) ∨
      ∃ (nw nx : U64) (k : I64) (es : alloc.vec.Vec (U32 × (Row V))) (tick : Bool),
        r = (.Ok (), { enf with now := some nw, received := k, events := es, next := nx, react := !tick }) ∧
        nw.val = timeAt inp n ∧ nw.val < 2 ^ 63 ∧ nx = enf.now.getD nw ∧ k.val = (n + 1 : ℕ) ∧
        (tick = true ↔ (inp n).isTick) ∧ ¬ (inp n).wrong sg c ∧
        (tick = false → {x | x ∈ pairs G.cells es.val} = inSet M E sg l inp n) := by
  have hR : Rowlike H.row G.cells := hc ▸ OnLoaded.rowlike_host H
  unfold begin
  refine (ret_u64Of _).bind fun time htm => (ret_events _).bind fun evs hevs => (ret_vecOf _).bind fun evv hevv => ?_
  refine Ret.mono (begin_spec H.key (C := H.const) (intV := fun i => (Vals.of (.int i) : V)) hC hR logEvent
    (nm := fun e => e.1.val) (rw' := fun e => e.2) (fun e => ⟨e.1.deref, rfl, deref_val _⟩) (fun _ => rfl) h hidle time evv) ?_
  rw [htm, htime, hrec, hevv]
  have hmem : ∀ b args, (b, args) ∈ (inp n).events ↔ ∃ e ∈ evs, e.1.val = b ∧ e.2.val = args := by
    intro b args
    rw [← hevs, List.mem_map]
    simp only [Prod.mk.injEq]
  have hwrong : (∃ e ∈ evs, WrongEv G.cells (Kind (l.names.map utf8) ds) e.1.val e.2) ↔ (inp n).wrong sg c := by
    rw [hc]
    unfold Entry.wrong
    rw [hnames]
    constructor
    · rintro ⟨e, he, hw⟩
      obtain ⟨m, hm, h1, h2⟩ := (wrong_iff hds h32).1 hw
      exact ⟨m, e.2.val, (hmem _ _).2 ⟨e, he, hm, rfl⟩, h1, h2⟩
    · rintro ⟨m, args, hm, h1, h2⟩
      obtain ⟨e, he, hb, rfl⟩ := (hmem _ _).1 hm
      exact ⟨e, he, (wrong_iff hds h32).2 ⟨m, hb, h1, h2⟩⟩
  rintro r (⟨rfl, hov⟩ | ⟨why, rfl, h1, h2, hw⟩ | ⟨nw, nx, k, es, tick, rfl, h1, h1', h2, h3, h4, h5, h6⟩)
  · refine .inl ⟨rfl, ?_⟩
    omega
  · exact .inr (.inl ⟨why, rfl, h1, h2, hwrong.1 hw⟩)
  refine .inr (.inr ⟨nw, nx, k, es, tick, rfl, h1, h1', h2, by rw [h3]; push_cast; rfl, ?_, ?_, fun ht => ?_⟩)
  · rw [h4]
    unfold Entry.isTick
    rw [← hevs, utf8_tick]
    constructor
    · rintro ⟨e, he, hb⟩
      subst he
      have hg := h5 e (by simp)
      have hk : IsEvent sg "tick" (0#usize : Usize).val := .inr (by decide)
      obtain ⟨o, ho⟩ := isNumber_ex h32 (utf8 "tick")
      have h0 : e.2.val.length = 0 := by
        by_contra hne
        refine hg (.inr ⟨o, 0#usize, ?_, ?_⟩)
        · rw [hb, ← utf8_tick]; exact (kind_iff hds).2 (.inl ⟨_, hk, o, ho, rfl⟩)
        · rw [hc]; exact hne
      simp only [List.map_cons, List.map_nil, hb, List.length_eq_zero_iff.1 h0]
    · intro he
      obtain ⟨e, he', he⟩ := List.map_eq_singleton_iff.1 he
      exact ⟨e, he', congrArg Prod.fst he⟩
  · rw [← hwrong]; rintro ⟨e, he, hw⟩; exact h5 e he hw
  · -- the events
    ext x
    have htp' : IsBuiltin (l.names.map utf8) l.builtins.1 (utf8 "tp") tp := by rw [utf8_tp]; exact htp
    have hts' : IsBuiltin (l.names.map utf8) l.builtins.2.1 (utf8 "ts") ts := by rw [utf8_ts]; exact hts
    rw [Set.mem_setOf_eq, h6 ht, h1, isBuiltin_iff hnd htp', isBuiltin_iff hnd hts']
    unfold inSet dbAt
    simp only [Set.mem_setOf_eq, hc]
    constructor
    · rintro (⟨hb, hn, hv⟩ | ⟨hb, hn, hv⟩ | ⟨e, he, hv, k, hk⟩)
      · have hev : IsEvent sg "tp" 1 := .inr (by decide)
        exact ⟨⟨⟨("tp", 1), hE _ _ hev⟩, [Vals.of (.int n)], rfl⟩, ⟨hev, .inr (by simp)⟩, ⟨hn, hv.symm⟩, .inr ⟨fun _ => hb, by simp⟩⟩
      · have hev : IsEvent sg "ts" 1 := .inr (by decide)
        exact ⟨⟨⟨("ts", 1), hE _ _ hev⟩, [Vals.of (.int (timeAt inp n))], rfl⟩, ⟨hev, .inr (by simp)⟩, ⟨hn, hv.symm⟩, .inr ⟨by simp, fun _ => hb⟩⟩
      · obtain ⟨m, hm⟩ := kind_string hds hk
        rw [hm] at hk
        rcases (kind_iff hds).1 hk with ⟨k', hk', o, ho, h'⟩ | ⟨-, -, h'⟩
        swap
        · cases h'
        cases h'
        have hlen : e.2.val.length = k.val := by
          by_contra hne
          exact h5 e he (.inr ⟨some x.1, k, by rw [hm]; exact hk, by rw [hc]; exact hne⟩)
        have hin : (utf8 m, e.2.val) ∈ (inp n).events := (hmem _ _).2 ⟨e, he, hm, rfl⟩
        exact ⟨⟨⟨(m, k.val), hE _ _ hk'⟩, e.2.val, hlen⟩, ⟨hk', .inl hin⟩, ⟨(isNumber_some hnd).1 ho, hv.symm⟩, .inl hin⟩
    · rintro ⟨ev, ⟨hev, h7⟩, ⟨hn, hv⟩, h8⟩
      by_cases h9 : (utf8 ev.e.1.1, ev.args) ∈ (inp n).events
      · obtain ⟨e, he, hb, ha⟩ := (hmem _ _).1 h9
        obtain ⟨k, hk⟩ := isEvent_usize hds hev
        refine .inr (.inr ⟨e, he, by rw [ha]; exact hv.symm, k, ?_⟩)
        rw [hb]
        exact (kind_iff hds).2 (.inl ⟨k, by rw [hk]; exact hev, _, (isNumber_some hnd).2 hn, rfl⟩)
      · have h8 := h8.resolve_left h9
        have h7 := h7.resolve_left h9
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h7
        rcases h7 with ⟨h, h'⟩ | ⟨h, h'⟩
        · exact .inl ⟨h8.1 h, h ▸ hn, hv.symm.trans h'⟩
        · exact .inr (.inl ⟨h8.2 h, h ▸ hn, hv.symm.trans h'⟩)

end

end EnfflashVerified.Gen
