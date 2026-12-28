/-
  **The names of the log in the enforcer** (`Kind`, `EnfflashCore/EnforcerNew.lean`) are what the statement says
  (`IsEvent`, `Entry.wrong`, `hidden`), for the tables that the compiler writes.
-/
import Spec.Alg
import EnfflashCore.EnforcerNew

namespace EnfflashVerified.Gen
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer Str)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Named Aeneas Aeneas.Std enfflash_core EnfflashCore

variable {V : Type} [Vals V]

theorem u8_inj {a b : UInt8} (h : u8 a = u8 b) : a = b := by
  have := congrArg UScalar.val h
  simp only [u8, UScalar.ofNatCore_val_eq] at this
  exact UInt8.toNat_inj.1 this

theorem bytes_inj {a b : List UInt8} (h : bytes a = bytes b) : a = b :=
  List.map_injective_iff.2 (fun _ _ h => u8_inj h) h

theorem utf8_inj {a b : String} (h : utf8 a = utf8 b) : a = b :=
  String.toByteArray_inj.1 (ByteArray.ext (Array.toList_inj.1 (bytes_inj h)))

theorem utf8_tp : utf8 "tp" = tpBytes := by decide +kernel
theorem utf8_ts : utf8 "ts" = tsBytes := by decide +kernel
theorem utf8_tick : utf8 "tick" = tickBytes := by decide +kernel
theorem utf8_outTp : utf8 "_tp" = outTpBytes := by decide +kernel

/-! ### Names that the output leaves out -/

theorem utf8_chars (s : String) : utf8 s = (s.toList.flatMap String.utf8EncodeChar).map u8 := by
  unfold utf8 bytes
  congr 1
  conv_lhs => rw [← String.ofList_toList (s := s), String.toByteArray_ofList]
  simp [List.utf8Encode]

theorem encode_ascii {c : Char} (h : c.val.toNat ≤ 0x7f) : String.utf8EncodeChar c = [UInt8.ofNat c.val.toNat] := by
  unfold String.utf8EncodeChar; simp only [h, if_true]

/-- The first byte of a character shows whether it is ASCII, and then which it is. -/
theorem encode_head {a c : Char} (ha : a.val.toNat ≤ 0x7f) {r l : List UInt8}
    (h : UInt8.ofNat a.val.toNat :: r <+: String.utf8EncodeChar c ++ l) : c = a ∧ r <+: l := by
  have hc := c.valid
  unfold String.utf8EncodeChar at h
  dsimp only at h
  have big : ∀ n, 0x80 ≤ n → n < 256 → UInt8.ofNat a.val.toNat ≠ UInt8.ofNat n := by
    intro n h1 h2 he
    have := congrArg UInt8.toNat he
    simp only [UInt8.toNat_ofNat'] at this
    omega
  split_ifs at h with h1 h2 h3
  · rw [List.singleton_append, List.cons_prefix_cons] at h
    refine ⟨?_, h.2⟩
    have := congrArg UInt8.toNat h.1
    simp only [UInt8.toNat_ofNat'] at this
    exact Char.ext (UInt32.toNat_inj.1 (by omega))
  all_goals
    simp only [List.cons_append, List.cons_prefix_cons] at h
    exact absurd h.1 (big _ (by omega) (by omega))

theorem ascii_prefix : ∀ {p : List Char} (l : List Char), (∀ c ∈ p, c.val.toNat ≤ 0x7f) →
    (p.flatMap String.utf8EncodeChar <+: l.flatMap String.utf8EncodeChar ↔ p <+: l)
  | [], l, _ => by simp
  | a :: p, l, hp => by
    have ha := hp a (by simp)
    rw [List.flatMap_cons, encode_ascii ha, List.singleton_append]
    cases l with
    | nil => simp
    | cons c l =>
      rw [List.flatMap_cons, List.cons_prefix_cons]
      constructor
      · intro h
        obtain ⟨rfl, h'⟩ := encode_head ha h
        exact ⟨rfl, (ascii_prefix l fun c hc => hp c (by simp [hc])).1 h'⟩
      · rintro ⟨rfl, h⟩
        rw [encode_ascii ha, List.singleton_append, List.cons_prefix_cons]
        exact ⟨rfl, (ascii_prefix l fun c hc => hp c (by simp [hc])).2 h⟩

theorem utf8_prefix {p s : String} (hp : ∀ c ∈ p.toList, c.val.toNat ≤ 0x7f) :
    utf8 p <+: utf8 s ↔ s.startsWith p = true := by
  rw [String.startsWith_string_iff, ← ascii_prefix _ hp, utf8_chars, utf8_chars]
  exact List.prefix_map_iff_of_injective fun _ _ h => u8_inj h

theorem utf8_cau : utf8 "Cau_" = cauBytes := by decide +kernel
theorem utf8_sup : utf8 "Sup_" = supBytes := by decide +kernel

theorem own_iff (n : String) : OwnName (utf8 n) ↔ Named.hidden n = true := by
  unfold OwnName Named.hidden
  have h1 : ∀ c ∈ "Cau_".toList, c.val.toNat ≤ 0x7f := by
    rw [show "Cau_" = String.ofList ['C', 'a', 'u', '_'] from rfl, String.toList_ofList]; simp
  have h2 : ∀ c ∈ "Sup_".toList, c.val.toNat ≤ 0x7f := by
    rw [show "Sup_" = String.ofList ['S', 'u', 'p', '_'] from rfl, String.toList_ofList]; simp
  rw [← utf8_cau, ← utf8_sup, utf8_prefix h1, utf8_prefix h2, Bool.or_eq_true]

/-! ### What a name of the log is -/

section
variable {sg : Efc.Sig} {l : Efc.Core.Loaded}

theorem isEvent_unique {n : String} {k k' : ℕ} (h : IsEvent sg n k) (h' : IsEvent sg n k') : k = k' := by
  rcases h with ⟨p, hp, -, rfl, hn⟩ | h <;> rcases h' with ⟨p', hp', -, rfl, hn'⟩ | h'
  · rw [hp] at hp'; cases hp'; rfl
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h' hn
    rcases h' with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at hn
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h hn'
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at hn'
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h h'
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
      first | rfl | (exact absurd h (by decide))

/-- The declared events are the trace events of the signature. -/
theorem mem_declared {n : String} {k : ℕ} : (n, k) ∈ ((Efc.EF.eventDecls sg).map fun e => (e.name, e.types.length)) ↔
    ∃ p, sg.find? n = some (.pred p) ∧ p.kind = .Trace ∧ p.argTtts.length = k ∧ n ≠ "~tp" ∧ n ≠ "tick" := by
  unfold Efc.EF.eventDecls Efc.EF.sigEntries
  simp only [List.mem_map, List.mem_mergeSort, List.mem_filterMap]
  constructor
  · rintro ⟨d, ⟨⟨n', e⟩, ⟨m, -, hm⟩, hd⟩, he⟩
    obtain ⟨e', he', h'⟩ := Option.map_eq_some_iff.1 hm
    cases h'
    cases e with
    | func _ => simp at hd
    | pred p =>
      simp only at hd
      split_ifs at hd with hc
      cases hd
      simp only [List.length_map, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [Bool.and_eq_true, bne_iff_ne] at hc
      have hk : p.kind = .Trace := by
        have := hc.1.1; revert this
        cases p.kind <;> first | (intro; rfl) | (intro h; exact absurd h (by decide))
      exact ⟨p, he', hk, rfl, hc.1.2, hc.2⟩
  · rintro ⟨p, hp, hk, rfl, h1, h2⟩
    have hc : (p.kind == .Trace && n != "~tp" && n != "tick") = true := by
      rw [hk, bne_iff_ne.2 h1, bne_iff_ne.2 h2]; rfl
    refine ⟨{ «name» := n, types := p.argTtts.map fun x => Efc.EF.tttToEf x.2 }, ⟨(n, .pred p), ⟨n, ?_, by rw [hp]; rfl⟩, ?_⟩, by simp⟩
    swap
    · dsimp only; rw [if_pos hc]
    rw [List.mem_eraseDups]
    unfold Efc.Sig.find? at hp
    obtain ⟨⟨a, b⟩, hx, -⟩ := Option.map_eq_some_iff.1 hp
    have ha : a = n := by simpa using List.find?_some hx
    subst ha
    exact List.mem_map_of_mem (List.mem_of_find?_eq_some hx)

variable {names : List String} {ds : List (List U8 × Usize)}
  (hds : ds.map (fun d => (d.1, d.2.val)) = (Efc.EF.eventDecls sg).map fun e => (utf8 e.name, e.types.length))
include hds

theorem mem_decls {b : List U8} {k : Usize} : (b, k) ∈ ds ↔ ∃ n, b = utf8 n ∧
    (n, k.val) ∈ ((Efc.EF.eventDecls sg).map fun e => (e.name, e.types.length)) := by
  have h1 : (b, k) ∈ ds ↔ (b, k.val) ∈ ds.map fun d => (d.1, d.2.val) := by
    simp only [List.mem_map, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨_, h, rfl, rfl⟩
    · rintro ⟨⟨a, c⟩, h, rfl, h'⟩; rwa [← UScalar.eq_of_val_eq h']
  rw [h1, hds]
  simp only [List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨e, he, rfl, h⟩; exact ⟨_, rfl, e, he, rfl, h⟩
  · rintro ⟨n, rfl, e, he, rfl, h⟩; exact ⟨e, he, rfl, h⟩

theorem declared_iff {n : String} {x : enforcer.Input} (hs : ¬ Special (utf8 n)) :
    Declared (names.map utf8) ds (utf8 n) x ↔
      (∃ k : Usize, IsEvent sg n k.val ∧ IsInput (names.map utf8) (utf8 n) k x) ∨
      ((∀ k, ¬ IsEvent sg n k) ∧ n ∈ names ∧ x = .Internal) := by
  have hn : n ≠ "tp" ∧ n ≠ "ts" ∧ n ≠ "tick" ∧ n ≠ "_tp" := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> apply hs <;> simp [Special, utf8_tp, utf8_ts, utf8_tick, utf8_outTp]
  have hev : ∀ k, IsEvent sg n k ↔ (n, k) ∈ ((Efc.EF.eventDecls sg).map fun e => (e.name, e.types.length)) := by
    intro k
    rw [mem_declared]
    unfold Named.IsEvent
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, hn, false_and, not_or, not_false_eq_true,
      true_and, and_true, ne_eq]
  unfold Declared
  cases hf : ds.reverse.find? fun d => decide (d.1 = utf8 n) with
  | some d =>
    have hm : d ∈ ds := List.mem_reverse.1 (List.mem_of_find?_eq_some hf)
    have hd : d.1 = utf8 n := by simpa using List.find?_some hf
    obtain ⟨b, k⟩ := d
    dsimp only at hd ⊢; subst hd
    obtain ⟨m, hm', hk⟩ := (mem_decls hds).1 hm
    cases utf8_inj hm'
    have hk := (hev _).2 hk
    constructor
    · intro h; exact .inl ⟨k, hk, h⟩
    · rintro (⟨k', hk', h⟩ | ⟨h, -⟩)
      · cases UScalar.eq_of_val_eq (isEvent_unique hk hk'); exact h
      · exact absurd hk (h _)
  | none =>
    have hno : ∀ k, ¬ IsEvent sg n k := by
      intro k hk
      have hk := (hev k).1 hk
      have h1 : (utf8 n, k) ∈ ds.map fun d => (d.1, d.2.val) := by
        rw [hds]
        obtain ⟨e, he, h⟩ := List.mem_map.1 hk
        cases h
        exact List.mem_map.2 ⟨e, he, rfl⟩
      obtain ⟨d, hd, h⟩ := List.mem_map.1 h1
      have := List.find?_eq_none.1 hf d (List.mem_reverse.2 hd)
      exact this (by simpa using congrArg Prod.fst h)
    dsimp only
    have : utf8 n ∈ names.map utf8 ↔ n ∈ names :=
      ⟨fun h => by obtain ⟨m, hm, he⟩ := List.mem_map.1 h; exact utf8_inj he ▸ hm, fun h => List.mem_map_of_mem h⟩
    rw [this]
    constructor
    · intro h; exact .inr ⟨hno, h⟩
    · rintro (⟨k, hk, -⟩ | ⟨-, h⟩)
      · exact absurd hk (hno _)
      · exact h

/-- **What a name of the log is.** -/
theorem kind_iff {n : String} {x : enforcer.Input} : Kind (names.map utf8) ds (utf8 n) x ↔
    (∃ k : Usize, IsEvent sg n k.val ∧ IsInput (names.map utf8) (utf8 n) k x) ∨
    ((∀ k, ¬ IsEvent sg n k) ∧ (n ∈ names ∨ n = "_tp") ∧ x = .Internal) := by
  have key : ∀ (m : String) (j : Usize), (m, j.val) ∈ [("tp", 1), ("ts", 1), ("tick", 0)] →
      (IsInput (names.map utf8) (utf8 m) j x ↔ (∃ k : Usize, IsEvent sg m k.val ∧ IsInput (names.map utf8) (utf8 m) k x) ∨
        ((∀ k, ¬ IsEvent sg m k) ∧ (m ∈ names ∨ m = "_tp") ∧ x = .Internal)) := by
    intro m j hj
    constructor
    · intro h; exact .inl ⟨j, .inr hj, h⟩
    · rintro (⟨k, hk, h⟩ | ⟨h, -⟩)
      · cases UScalar.eq_of_val_eq (isEvent_unique (sg := sg) hk (.inr hj)); exact h
      · exact absurd (.inr hj) (h _)
  unfold Kind
  split_ifs with h1 h2 h3 h4
  · rw [← utf8_outTp] at h1; cases utf8_inj h1
    have hno : ∀ k, ¬ IsEvent sg "_tp" k := by
      rintro k (⟨-, -, -, -, h⟩ | h)
      · simp at h
      · simp at h
    exact ⟨fun h => .inr ⟨hno, .inr rfl, h⟩, by rintro (⟨k, hk, -⟩ | ⟨-, -, h⟩); exacts [absurd hk (hno _), h]⟩
  · rw [← utf8_tick] at h2; cases utf8_inj h2; exact key "tick" 0#usize (by decide)
  · rw [← utf8_ts] at h3; cases utf8_inj h3; exact key "ts" 1#usize (by decide)
  · rw [← utf8_tp] at h4; cases utf8_inj h4; exact key "tp" 1#usize (by decide)
  · rw [declared_iff hds (by unfold Special; tauto)]
    have : n ≠ "_tp" := by rintro rfl; exact h1 utf8_outTp
    simp only [this, or_false]

/-- Only strings are names. -/
theorem kind_string {b : List U8} {x : enforcer.Input} (h : Kind (names.map utf8) ds b x) : ∃ n, b = utf8 n := by
  unfold Kind at h
  split_ifs at h with h1 h2 h3 h4
  · exact ⟨_, h1.trans utf8_outTp.symm⟩
  · exact ⟨_, h2.trans utf8_tick.symm⟩
  · exact ⟨_, h3.trans utf8_ts.symm⟩
  · exact ⟨_, h4.trans utf8_tp.symm⟩
  · unfold Declared at h
    split at h
    · rename_i d hf
      have hd : d.1 = b := by simpa using List.find?_some hf
      obtain ⟨n, hn, -⟩ := (mem_decls hds (b := d.1) (k := d.2)).1 (List.mem_reverse.1 (List.mem_of_find?_eq_some hf))
      exact ⟨n, hd.symm.trans hn⟩
    · obtain ⟨n, -, hn⟩ := List.mem_map.1 h.1; exact ⟨n, hn.symm⟩

omit hds in
theorem isNumber_ex (h32 : names.length ≤ U32.max) (b : List U8) : ∃ o, IsNumber (names.map utf8) b o := by
  unfold IsNumber
  split_ifs with h
  · have hlt := List.idxOf_lt_length_iff.2 h
    rw [List.length_map] at hlt
    exact ⟨some (UScalar.ofNatCore ((names.map utf8).idxOf b) (by scalar_tac)), by simp⟩
  · exact ⟨none, rfl⟩

theorem isEvent_usize {n : String} {k : ℕ} (h : IsEvent sg n k) : ∃ k' : Usize, k'.val = k := by
  rcases h with ⟨p, hp, h1, h2, hn⟩ | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    have h3 := mem_declared.2 ⟨p, hp, h1, h2, hn.1, hn.2.2.2.2⟩
    obtain ⟨e, he, h⟩ := List.mem_map.1 h3
    have : (utf8 e.name, e.types.length) ∈ ds.map fun d => (d.1, d.2.val) := by
      rw [hds]; exact List.mem_map_of_mem he
    obtain ⟨d, -, hd⟩ := List.mem_map.1 this
    exact ⟨d.2, (congrArg Prod.snd hd).trans (congrArg Prod.snd h)⟩
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [⟨1#usize, rfl⟩, ⟨1#usize, rfl⟩, ⟨0#usize, rfl⟩]

/-- The enforcer refuses the events that the statement calls wrong. -/
theorem wrong_iff (h32 : names.length ≤ U32.max) {cells : (Row V) → List V} {b : List U8} {r : Row V} :
    WrongEv cells (Kind (names.map utf8) ds) b r ↔ ∃ n, b = utf8 n ∧ ¬ IsEvent sg n (cells r).length ∧
      ((∃ k, IsEvent sg n k) ∨ n ∈ names ∨ n = "_tp") := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ : ∃ n, b = utf8 n := by
      rcases h with h | ⟨_, _, h, _⟩
      · exact kind_string hds h
      · exact kind_string hds h
    refine ⟨n, rfl, ?_⟩
    rcases h with h | ⟨p, k, h, hl⟩
    · rcases (kind_iff hds).1 h with ⟨k, -, o, -, h⟩ | ⟨h1, h2, -⟩
      · cases h
      · exact ⟨h1 _, .inr h2⟩
    · rcases (kind_iff hds).1 h with ⟨k', hk, o, -, h⟩ | ⟨-, -, h⟩
      · cases h; exact ⟨fun h => hl (isEvent_unique h hk), .inl ⟨_, hk⟩⟩
      · cases h
  · rintro ⟨n, rfl, h1, h2⟩
    by_cases hex : ∃ k, IsEvent sg n k
    · obtain ⟨k, hk⟩ := hex
      obtain ⟨k', rfl⟩ := isEvent_usize hds hk
      obtain ⟨o, ho⟩ := isNumber_ex h32 (utf8 n)
      exact .inr ⟨o, k', (kind_iff hds).2 (.inl ⟨k', hk, o, ho, rfl⟩), fun h => h1 (h ▸ hk)⟩
    · refine .inl ((kind_iff hds).2 (.inr ⟨fun k hk => hex ⟨k, hk⟩, h2.resolve_left hex, rfl⟩))

end

end EnfflashVerified.Gen
