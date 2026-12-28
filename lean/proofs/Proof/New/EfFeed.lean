/-
  **What the tool does on `.ef` files** (`ef_output`, `ef_keepsRunning`), for the functions `Tool.start`, `restart` and
  `Tool.feed` of the Rust library and the `run` of the statement for policies. The output is that of Algorithm 1 of the paper with
  the `μ` and `ν` of EF for the file (`fileEnforcer`), and the tool does not stop without a reason.
-/
import Proof.New.Points
import Proof.Named.EfGen

namespace EnfflashVerified.New
open Aeneas Aeneas.Std Result enfflash_core EnfflashCore
open Named (Same bytes utf8 IsEvent sigOf hidden stable)
open value (Value)
open Bridge (undb)
open Classical
open Gen.Ef.EfProof (fileEnforcer Full)
open EnfflashVerified.EfNew (runA)

/-! ## The signature -/

/-- The signature of a file, for the statement: the events that the log may contain. All may be caused and suppressed. -/
def efSig (s : Efc.EF.Src.Source) : EnfflashVerified.Sig :=
  ⟨(s.events.filter (!hidden ·.1)).map fun (p, ts) => ⟨p, ts.length, true, true⟩, ""⟩

/-- The number of arguments of each function, `0` for names that are no functions. -/
def efArity (s : Efc.EF.Src.Source) (f : String) : ℕ := match (sigOf s).find? f with
  | some (.func fn) => fn.arity
  | _ => 0

theorem sublist_eq {α : Type} {a b : List α} (h : a = b) : a.Sublist b := h ▸ List.Sublist.refl _

theorem find_nodup {α β : Type} [BEq α] [LawfulBEq α] : ∀ {L : List (α × β)}, (L.map (·.1)).Nodup → ∀ {a : α} {b : β}, (a, b) ∈ L →
    L.find? (·.1 == a) = some (a, b)
  | [], _, _, _, h => by cases h
  | (a', b') :: L, hn, a, b, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with h | h
    · cases h; simp
    · have : a' ≠ a := by rintro rfl; exact hn.1 (List.mem_map.2 ⟨_, h, rfl⟩)
      rw [List.find?_cons_of_neg (by simpa using this)]
      exact find_nodup hn.2 h

section
variable {s : Efc.EF.Src.Source} {l : Efc.Core.Loaded}

/-- The events of the signature. -/
theorem find_event (F : Gen.Ef.EfProof.Facts s l) {n : String} {p : Efc.Pred} : (sigOf s).find? n = some (.pred p) ↔
    ∃ ts, (n, ts) ∈ s.events ∧ hidden n = false ∧
      p = ⟨ts.length, ts.map fun t => ("", Efc.TTT.const t), (.Sup, .Cau), 0, .Trace⟩ := by
  have hsub : ((sigOf s).map (·.1)).Nodup := by
    have h1 := (List.nodup_append.1 F.nodup).1
    unfold Efc.EfLoad.names at h1
    refine h1.sublist ?_
    unfold sigOf
    simp only [List.map_append, List.map_map]
    refine List.Sublist.append ?_ (sublist_eq (List.map_congr_left fun _ _ => rfl))
    exact List.Sublist.map (fun x : String × List Efc.Ty => x.1) (List.filter_sublist (l := s.events))
  constructor
  · intro h
    unfold Efc.Sig.find? at h
    obtain ⟨⟨m, e'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    have hm := List.mem_of_find?_eq_some h1
    have hn : m = n := by simpa using List.find?_some h1
    simp only at h2; subst h2 hn
    simp only [sigOf, List.mem_append, List.mem_map, List.mem_filter, Prod.mk.injEq, reduceCtorEq, and_false, exists_const, or_false] at hm
    obtain ⟨⟨q, ts⟩, ⟨h3, h4⟩, rfl, h5⟩ := hm
    cases h5
    exact ⟨ts, h3, by simpa using h4, rfl⟩
  · rintro ⟨ts, h1, h2, rfl⟩
    unfold Efc.Sig.find?
    rw [find_nodup hsub (b := .pred ⟨ts.length, ts.map fun t => ("", Efc.TTT.const t), (.Sup, .Cau), 0, .Trace⟩)]
    · rfl
    · unfold sigOf
      exact List.mem_append_left _ (List.mem_map.2 ⟨(n, ts), List.mem_filter.2 ⟨h1, by simp [h2]⟩, rfl⟩)

theorem mem_efSig {d : EnfflashVerified.EventDecl} : d ∈ (efSig s).events ↔ ∃ ts, (d.event, ts) ∈ s.events ∧ hidden d.event = false ∧
    d = ⟨d.event, ts.length, true, true⟩ := by
  simp only [efSig, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨p, ts⟩, ⟨h1, h2⟩, rfl⟩; exact ⟨ts, h1, by simpa using h2, rfl⟩
  · rintro ⟨ts, h1, h2, h3⟩; exact ⟨(d.event, ts), ⟨h1, by simp [h2]⟩, h3.symm⟩

/-- The declared events are those of the loop. -/
theorem ef_decl_iff (F : Gen.Ef.EfProof.Facts s l) {n : String} {k : ℕ} :
    ((∃ d ∈ (efSig s).events, d.event = n ∧ d.arity = k) ∨ (n, k) ∈ [("tp", 1), ("ts", 1), ("tick", 0)]) ↔ IsEvent (sigOf s) n k := by
  refine or_congr_left ⟨?_, ?_⟩
  · rintro ⟨d, hd, rfl, rfl⟩
    obtain ⟨ts, h1, h2, h3⟩ := mem_efSig.1 hd
    refine ⟨_, (find_event F).2 ⟨ts, h1, h2, rfl⟩, rfl, by rw [h3]; simp, fun hr => ?_⟩
    refine F.reserved d.event (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨_, h1, rfl⟩))) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    tauto
  · rintro ⟨p, hp, -, h1, -⟩
    obtain ⟨ts, h2, h3, rfl⟩ := (find_event F).1 hp
    exact ⟨⟨n, ts.length, true, true⟩, mem_efSig.2 ⟨ts, h2, h3, rfl⟩, rfl, by simpa using h1⟩

/-- What the loader writes, the tool reads. -/
theorem ef_reads {c : Efc.Core.Compiled} (h : Efc.EfLoad.Loads s c) {P : alloc.vec.Vec U8 × alloc.vec.Vec U8}
    (h1 : P.1.val = bytes c.program) (h2 : P.2.val = bytes c.tables) : ∃ T N, Reads P c T N ∧ Same T c ∧ NamesOf T N := by
  obtain ⟨l, -, hchk⟩ := h
  obtain ⟨rfl, -, hck1, hck2, hck3, -, hck5⟩ := Gen.checked_ok hchk
  obtain ⟨v, T, hv, ht, hs⟩ := Gen.Bytes.load_tables hck1 hck2 hck3 rfl hck5
  obtain rfl : P.2 = v := Result.ok_injective ((vecOf_eq h2).symm.trans hv)
  obtain ⟨N, hN, hn⟩ := names_tot T
  exact ⟨T, N, ⟨h1, h2, by rw [deref_slice]; exact ht, hN⟩, hs, hn⟩

theorem ef_sees {c : Efc.Core.Compiled} (h : Efc.EfLoad.Loads s c) {T : load.Tables} (hS : Same T c) {E : Finset (String × ℕ)}
    (hE : ∀ n k, IsEvent (sigOf s) n k → (n, k) ∈ E) : Sees (efSig s) (sigOf s) c T E := by
  obtain ⟨l, hload, hchk⟩ := h
  have F := (Gen.Ef.EfProof.checked hload).facts
  obtain ⟨rfl, -⟩ := Gen.checked_ok hchk
  -- the events of the file have their names in the program
  have hnames : ∀ n ∈ s.events.map (·.1), n ∈ l.names := by
    intro n hn
    have h1 := F.events n (by unfold Efc.EfLoad.eventNames; simp only [List.mem_append]; exact .inl (.inl (.inl hn)))
    unfold Efc.EfLoad.eventOk at h1
    rw [Bool.and_eq_true] at h1
    have h1 := h1.1
    by_contra h2
    have h3 : l.rels.length = l.names.length := by
      have := F.namesOk; unfold Efc.RunCheck.namesOk at this; exact (beq_iff_eq.1 this).symm
    rw [List.idxOf_eq_length h2, ← h3, List.getElem?_eq_none le_rfl] at h1
    cases h1
  have hfit : ∀ n ∈ l.names, Bridge.Fits n := by
    intro n hn
    have : utf8 n ∈ T.names.val.map (·.val) := by rw [hS.names]; exact List.mem_map.2 ⟨n, hn, rfl⟩
    obtain ⟨v, -, h2⟩ := List.mem_map.1 this
    unfold Bridge.Fits; rw [← h2]; exact v.property
  have hfitD : ∀ d ∈ (efSig s).events, Bridge.Fits d.event := fun d hd => by
    obtain ⟨ts, h1, -⟩ := mem_efSig.1 hd
    exact hfit _ (hnames _ (List.mem_map.2 ⟨_, h1, rfl⟩))
  refine ⟨hS, hE, ?_, fun {n k} he => ?_, hfitD, fun d hd => (ef_decl_iff F).1 (.inl ⟨d, hd, rfl, rfl⟩), fun {n p} hp _ _ => ?_⟩
  · intro e
    simp only [← ef_decl_iff F]
    unfold EnfflashVerified.Sig.has
    constructor
    · rintro (⟨d, hd, h1, h2⟩ | h1)
      · exact ⟨d.event, h1.symm, .inl ⟨d, hd, rfl, h2⟩⟩
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1
        rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨_, h1, .inr (by simp [h2])⟩
    · rintro ⟨n, h1, ⟨d, hd, rfl, h2⟩ | h2⟩
      · exact .inl ⟨d, hd, h1.symm, h2⟩
      · right
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h2 ⊢
        rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> simp [h1, h2]
  · rcases (ef_decl_iff F).2 he with ⟨d, hd, rfl, -⟩ | h1
    · exact hfitD d hd
    · refine Bridge.fits_builtin ?_
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h1
      tauto
  · obtain ⟨ts, h1, h2, rfl⟩ := (find_event F).1 hp
    exact ⟨⟨n, ts.length, true, true⟩, mem_efSig.2 ⟨ts, h1, h2, rfl⟩, rfl, rfl, rfl, rfl⟩

end

/-! ## The runs -/

/-- What is assumed: the tool accepts the file `s` and writes the program `P`; `eq` is equality; the functions declared `sfun`,
    and the built-in ones that `stable` lists, are stable (for some order in which no value has infinitely many below it, they
    give a value at most as large as one of their arguments); no conjunction of guards is empty; the functions do what `M` says; time passes every bound. -/
structure EfSetting {F : Type} (s : Efc.EF.Src.Source) (P : EnfflashVerified.Program) (M : EnfflashVerified.Meaning)
    (I : EnfflashVerified.Funs F) (funs : F) (log : ℕ → EnfflashVerified.Entry) : Prop where
  loads : ∃ c, Efc.EfLoad.Loads s c ∧ P.1.val = bytes c.program ∧ P.2.val = bytes c.tables
  eq : ∀ x y, M.fn (EnfflashVerified.str "eq") [x, y] = .Int 1#i64 ↔ x = y
  stable : ∃ le : Value → Value → Prop, (∀ a b c, le a b → le b c → le a c) ∧ (∀ d, {d' | le d' d}.Finite) ∧
    ∀ f ts t, (f, ts, t) ∈ s.funs → stable s f = true → ∀ args : List Value, args.length = ts.length →
      ∃ a ∈ args, le (M.fn (EnfflashVerified.str f) args) a
  full : ∀ d ∈ s.items, ∀ c ∈ Efc.EfLoad.clausesOf d, Full c
  functions : I.Give funs M
  progress : ∀ t, ∃ n, ¬ (log n).isTick ∧ t < EnfflashVerified.timeAt log n

theorem ef_meaning {s : Efc.EF.Src.Source} {M : EnfflashVerified.Meaning}
    (eq : ∀ x y, M.fn (EnfflashVerified.str "eq") [x, y] = .Int 1#i64 ↔ x = y)
    (hst : ∃ le : Value → Value → Prop, (∀ a b c, le a b → le b c → le a c) ∧ (∀ d, {d' | le d' d}.Finite) ∧
      ∀ f ts t, (f, ts, t) ∈ s.funs → stable s f = true → ∀ args : List Value, args.length = ts.length →
        ∃ a ∈ args, le (M.fn (EnfflashVerified.str f) args) a) : (Bridge.gen M (efArity s)).Ok (sigOf s) where
  arity g fn h := by show efArity s g = _; unfold efArity; rw [h]
  eq x y := by
    have h1 : (Vals.of (.int 1) : Value) = .Int 1#i64 := by
      obtain ⟨i, hi, hi'⟩ := of_int (n := 1) (by norm_num)
      exact hi.trans (congrArg _ (IScalar.eq_of_val_eq (by rw [hi']; rfl)))
    rw [h1]; exact eq x y
  strict := by
    obtain ⟨le, h1, h2, h3⟩ := hst
    refine ⟨le, h1, h2, fun g fn hg hs args hl => ?_⟩
    unfold Efc.Sig.find? at hg
    obtain ⟨⟨m, e'⟩, h4, h5⟩ := Option.map_eq_some_iff.1 hg
    have hm := List.mem_of_find?_eq_some h4
    have hn : m = g := by simpa using List.find?_some h4
    simp only at h5; subst h5 hn
    simp only [sigOf, List.mem_append, List.mem_map, Prod.mk.injEq, reduceCtorEq, and_false, exists_const, false_or] at hm
    obtain ⟨⟨f, ts, t⟩, h6, rfl, h7⟩ := hm
    cases h7
    exact h3 _ _ _ h6 hs args hl

/-- What holds of the loop. -/
theorem ef_loop {F : Type} {s : Efc.EF.Src.Source} {P : EnfflashVerified.Program} {M : EnfflashVerified.Meaning} {I : EnfflashVerified.Funs F}
    {funs : F} {log : ℕ → EnfflashVerified.Entry} [Gen.Ef.NamesOf (Bridge.gen M (efArity s))] (S : EfSetting s P M I funs log) :
    ∃ c T N E, E = Gen.evT (Efc.EfLoad.sig s) [] ∧ Reads P c T N ∧ Same T c ∧ NamesOf T N ∧ Sees (efSig s) (sigOf s) c T E ∧
      ∃ ρ : EnfflashVerified.EfNew.Trace (Bridge.voc M (efArity s) E).toSignature, (∃ f : ℕ → ℕ, StrictMono f ∧ (∀ n, (∃ j, f j = n) ↔ ¬ (log n).isTick) ∧
        ∀ j, ρ.seq.get? j = some (EnfflashVerified.timeAt log (f j), Gen.dbAt (Bridge.gen M (efArity s)) E (sigOf s) (inp log) (f j))) ∧
      ∃ σ' : EnfflashVerified.EfNew.Trace (Bridge.voc M (efArity s) E).toSignature,
        (∀ k, ∃ st l σ, runA (fileEnforcer (Bridge.gen M (efArity s)) E s) ρ k = some (some st, σ) ∧ σ.seq = .fin l ∧
          k ≤ l.length ∧ ∀ i x, l[i]? = some x → σ'.seq.get? i = some x) ∧
        Gen.Runs (Bridge.gen M (efArity s)) E (host I funs T N) (sigOf s) c (Gen.Dom.ofC c) (inp log) σ' ∧ Gen.More (host I funs T N) c (inp log) := by
  obtain ⟨⟨c, hl, h1, h2⟩, heq, hst, hfull, hF, hprog⟩ := S
  obtain ⟨T, N, hR, hS, hN⟩ := ef_reads hl h1 h2
  obtain ⟨E, hEv, hE, num, hnum, h⟩ := Gen.Ef.EfProof.runsEF_more (V := Value) s c hl hfull (Bridge.gen M (efArity s)) (ef_meaning heq hst) constsOk
  have hB := byName_behaves (fn := M.fn) (agg := M.agg) ⟨hF.call, hF.aggregate⟩ (efArity s) hS hN hnum
  have e : meaning (efArity s) M.fn M.agg = Bridge.gen M (efArity s) := by
    have e : ∀ op : Efc.Core.Operator, opName op = Bridge.opName op := by rintro (a | s) <;> [cases a; skip] <;> rfl
    unfold meaning Bridge.gen
    simp only [str_eq, e]
  rw [e] at hB
  obtain ⟨ρ, ⟨f, h3, h4, h5⟩, σ', h6, h7, h8⟩ := h _ hB (host_ok I funs T N) (inp log) (fun t => by
    obtain ⟨n, h1, h2⟩ := hprog t
    exact ⟨n, fun h => h1 ((isTick_iff log n).1 h), h2⟩)
  exact ⟨c, T, N, E, hEv, hR, hS, hN, ef_sees hl hS hE, ρ, ⟨f, h3, fun n => (h4 n).trans (not_congr (isTick_iff log n)), h5⟩, σ', h6, h7, h8⟩

/-- `ef_output`, with the events `E` that `runsEF_more` takes: `evT (sig s) []`.
    **1. The output is that of Algorithm 1** with the `μ` and `ν` of the file, on the log without the entries that are `tick()`
    alone: with or without `--label`, however often the tool is stopped and started again. -/
theorem ef_output_at {F : Type} {s : Efc.EF.Src.Source} {P : EnfflashVerified.Program} {M : EnfflashVerified.Meaning} {I : EnfflashVerified.Funs F}
    {funs : F} {log : ℕ → EnfflashVerified.Entry} [Gen.Ef.NamesOf (Bridge.gen M (efArity s))] (S : EfSetting s P M I funs log) :
    ∃ E : Finset (String × ℕ), E = Gen.evT (Efc.EfLoad.sig s) [] ∧
    -- `ρ` is the log without the entries that are `tick()` alone, with the events that `seen` gives
    ∃ ρ : EnfflashVerified.EfNew.Trace (Bridge.voc M (efArity s) E).toSignature, (∃ f : ℕ → ℕ, StrictMono f ∧ (∀ n, (∃ j, f j = n) ↔ ¬ (log n).isTick) ∧
      ∀ j, ∃ D, ρ.seq.get? j = some (EnfflashVerified.timeAt log (f j), D) ∧
        (f j < 2 ^ 63 → EnfflashVerified.timeAt log (f j) < 2 ^ 63 → undb D = seen (efSig s) log (f j))) ∧
    -- `σ'` is the output of Algorithm 1 on `ρ`: it goes on from what each number `k` of iterations gives. None fails.
    ∃ σ' : EnfflashVerified.EfNew.Trace (Bridge.voc M (efArity s) E).toSignature,
      (∀ k, ∃ st l σ, runA (fileEnforcer (Bridge.gen M (efArity s)) E s) ρ k = some (some st, σ) ∧ σ.seq = .fin l ∧
        k ≤ l.length ∧ ∀ i x, l[i]? = some x → σ'.seq.get? i = some x) ∧
    ∀ label stops n t out, run I funs (efSig s) P label stops log n = .ok (some (t, out)) →
      -- the output of the tool is a beginning of `σ'`
      (∀ i p, out[i]? = some p → ∃ D, σ'.seq.get? i = some (p.time, D) ∧ undb D = p.events) ∧
      -- and as for policies
      (∀ p ∈ out, (∀ e ∈ p.cause, ∃ d ∈ (efSig s).events, EnfflashVerified.str d.event = e.1 ∧ d.arity = e.2.val.length ∧ d.causable) ∧
        ∀ e ∈ p.suppress, ∃ d ∈ (efSig s).events, EnfflashVerified.str d.event = e.1 ∧ d.arity = e.2.val.length ∧ d.suppressable) ∧
      (out.filter (·.inserted)).Pairwise (·.time < ·.time) ∧
      ∀ m < n, ∀ e ∈ (log m).events.val, (∃ d ∈ (efSig s).events, EnfflashVerified.str d.event = e.1) → (efSig s).has e := by
  obtain ⟨c, T, N, E, hEv, hR, hS, hN, K, ρ, ⟨f, h1, h2, h3⟩, σ', h4, h5, -, h6⟩ := ef_loop S
  refine ⟨E, hEv, ρ, ⟨f, h1, h2, fun j => ⟨_, h3 j, fun hj ht => K.undb_dbAt hj ht⟩⟩, σ', h4, fun label stops n t out h => ?_⟩
  obtain ⟨m, d, hp⟩ := run_place hR h
  obtain ⟨h63, hq⟩ := h6 label stops m d hp.turns
  have hst := (hq hp.quiet).1
  rw [hp.begun] at hst h63
  rw [hp.out fun m d h3 _ h5 => ((h6 label stops m d h3).2 h5).1]
  exact outputs_ok K h63.le (fun k hk => (Finset.sup_lt_iff (by norm_num)).2 fun j hj =>
    turns_ts hp.turns j (by rw [hp.begun]; have := Finset.mem_range.1 hj; omega)) hp.begun ((h5 label stops m).1 d hp.turns) hst

/-- **1. The output is that of Algorithm 1** with the `μ` and `ν` of the file, on the log without the entries that are `tick()`
    alone: with or without `--label`, however often the tool is stopped and started again. -/
theorem ef_output {F : Type} {s : Efc.EF.Src.Source} {P : EnfflashVerified.Program} {M : EnfflashVerified.Meaning} {I : EnfflashVerified.Funs F}
    {funs : F} {log : ℕ → EnfflashVerified.Entry} [Gen.Ef.NamesOf (Bridge.gen M (efArity s))] (S : EfSetting s P M I funs log) :
    ∃ E : Finset (String × ℕ),
    -- `ρ` is the log without the entries that are `tick()` alone, with the events that `seen` gives
    ∃ ρ : EnfflashVerified.EfNew.Trace (Bridge.voc M (efArity s) E).toSignature, (∃ f : ℕ → ℕ, StrictMono f ∧ (∀ n, (∃ j, f j = n) ↔ ¬ (log n).isTick) ∧
      ∀ j, ∃ D, ρ.seq.get? j = some (EnfflashVerified.timeAt log (f j), D) ∧
        (f j < 2 ^ 63 → EnfflashVerified.timeAt log (f j) < 2 ^ 63 → undb D = seen (efSig s) log (f j))) ∧
    -- `σ'` is the output of Algorithm 1 on `ρ`: it goes on from what each number `k` of iterations gives. None fails.
    ∃ σ' : EnfflashVerified.EfNew.Trace (Bridge.voc M (efArity s) E).toSignature,
      (∀ k, ∃ st l σ, runA (fileEnforcer (Bridge.gen M (efArity s)) E s) ρ k = some (some st, σ) ∧ σ.seq = .fin l ∧
        k ≤ l.length ∧ ∀ i x, l[i]? = some x → σ'.seq.get? i = some x) ∧
    ∀ label stops n t out, run I funs (efSig s) P label stops log n = .ok (some (t, out)) →
      -- the output of the tool is a beginning of `σ'`
      (∀ i p, out[i]? = some p → ∃ D, σ'.seq.get? i = some (p.time, D) ∧ undb D = p.events) ∧
      -- and as for policies
      (∀ p ∈ out, (∀ e ∈ p.cause, ∃ d ∈ (efSig s).events, EnfflashVerified.str d.event = e.1 ∧ d.arity = e.2.val.length ∧ d.causable) ∧
        ∀ e ∈ p.suppress, ∃ d ∈ (efSig s).events, EnfflashVerified.str d.event = e.1 ∧ d.arity = e.2.val.length ∧ d.suppressable) ∧
      (out.filter (·.inserted)).Pairwise (·.time < ·.time) ∧
      ∀ m < n, ∀ e ∈ (log m).events.val, (∃ d ∈ (efSig s).events, EnfflashVerified.str d.event = e.1) → (efSig s).has e := by
  obtain ⟨E, -, h⟩ := ef_output_at S
  exact ⟨E, h⟩

/-- **2. The tool does not stop without a reason.** (As `KeepsRunning` for policies.) -/
theorem ef_keepsRunning {F : Type} {s : Efc.EF.Src.Source} {P : EnfflashVerified.Program} {M : EnfflashVerified.Meaning} {I : EnfflashVerified.Funs F}
    {funs : F} {log : ℕ → EnfflashVerified.Entry} [Gen.Ef.NamesOf (Bridge.gen M (efArity s))] (S : EfSetting s P M I funs log) (label : Bool) (stops : ℕ → ℕ) :
    let run := run I funs (efSig s) P label stops log
    (∃ s, run 0 = .ok (some s)) ∧
    ∀ n t out, run n = .ok (some (t, out)) → (∃ s, run (n + 1) = .ok (some s)) ∨
      -- it refuses the entry, which has an event that the file does not declare with this number of arguments,
      (run (n + 1) = .ok none ∧ ∃ e ∈ (log n).events.val, ¬ (efSig s).has e) ∨
      -- it stops (not while it is started again) with an error that some function gives for some arguments,
      ((∃ t', EnfflashVerified.restart P label (stops n) t = .ok t') ∧ ∃ e, run (n + 1) = .fail e ∧
        ((∃ f args, I.call funs f args = .fail e) ∨ ∃ op m rows, I.aggregate funs op m rows = .fail e)) ∨
      -- a time or the number of time-points is beyond 63 bits,
      2 ^ 63 ≤ EnfflashVerified.timeAt log n + n + 1 ∨
      -- or a number or a size is too large for the machine
      run (n + 1) = .fail .integerOverflow ∨ run (n + 1) = .fail .maximumSizeExceeded := by
  obtain ⟨c, T, N, E, -, hR, hS, hN, K, ρ, -, σ', -, h5, h7, h6⟩ := ef_loop S
  refine ⟨?_, fun n t out h => ?_⟩
  · obtain ⟨e, he⟩ := h7 label
    have e1 : run I funs (efSig s) P label stops log 0 = (do let t ← accepted (tool.Tool.start Rows P label); ok (some (t, []))) := by
      rw [run]; rfl
    exact ⟨_, by rw [e1, start_eq I funs hR, he, bind_ok, bind_ok]⟩
  obtain ⟨m, d, hp⟩ := run_place hR h
  have hrep := byName_reports (I := I) (funs := funs) hS hN S.functions.ends
  have hsize : ∀ {e : Error}, EnfflashCore.Stop e → e = .integerOverflow ∨ e = .maximumSizeExceeded := fun {e} he => by
    cases e <;> first | exact .inl rfl | exact .inr rfl | exact he.elim
  have hfail : ∀ {m x}, Gen.turns (host I funs T N) c label stops (inp log) m = .error (.failed (some x)) →
      ((∃ f args, I.call funs f args = .fail x) ∨ ∃ op m rows, I.aggregate funs op m rows = .fail x) ∨ x = .integerOverflow ∨ x = .maximumSizeExceeded := by
    intro m x hx
    obtain ⟨e, he, h8⟩ := (h5 label stops m).2.2.2.2 _ _ hrep hx
    cases he
    rcases h8 with (h8 | h8 | h8) | h8
    · exact .inl (.inl h8)
    · exact .inl (.inr h8)
    · exact .inr (hsize h8)
    · exact .inr h8
  rcases run_step I funs (efSig s) hR h hp with ⟨t', out', m', d', h1, -⟩ | ⟨h1, m', w, -, h3⟩ | ⟨s', h1, -, -, h4, -⟩ | ⟨h0, x, h1, h2⟩ | ⟨-, m', -, h2⟩ |
    ⟨-, m', d', h1, -, x, hx, h3⟩
  · exact .inl ⟨_, h1⟩
  · have h4 := (h5 label stops m').2.2.1 _ _ h3
    have hw : (inp log n).wrong (sigOf s) c → ∃ e ∈ (log n).events.val, ¬ (efSig s).has e := by
      rintro ⟨a, args, h5, h6, -⟩
      obtain ⟨e, he, h7⟩ := List.mem_map.1 h5
      simp only [Prod.mk.injEq] at h7
      exact ⟨e, he, fun h8 => h6 (by rw [← h7.2]; exact (K.has_name h7.1).1 h8)⟩
    cases w with
    | Pending => exact h4.elim
    | Overflow => exact .inr (.inr (.inr (.inl h4)))
    | Arity _ _ _ => exact .inr (.inl ⟨h1, hw h4⟩)
    | Internal _ => exact .inr (.inl ⟨h1, hw h4⟩)
  · obtain ⟨e, he, rfl⟩ := ((h6 label stops m d hp.turns).2 hp.quiet).2 _ _ h1
    have h8 := h4 e rfl
    rcases hsize he with rfl | rfl
    · exact .inr (.inr (.inr (.inr (.inl h8))))
    · exact .inr (.inr (.inr (.inr (.inr h8))))
  · have h8 : ((∃ f args, I.call funs f args = .fail x) ∨ ∃ op m rows, I.aggregate funs op m rows = .fail x) ∨ x = .integerOverflow ∨ x = .maximumSizeExceeded := by
      rcases h2 with h2 | ⟨m', -, h2⟩
      · exact .inr (hsize h2)
      · exact hfail h2
    rcases h8 with h8 | rfl | rfl
    · exact .inr (.inr (.inl ⟨h0, x, h1, h8⟩))
    · exact .inr (.inr (.inr (.inr (.inl h1))))
    · exact .inr (.inr (.inr (.inr (.inr h1))))
  · obtain ⟨e, he, -⟩ := (h5 label stops m').2.2.2.2 _ _ hrep h2
    cases he
  -- every output has a name
  · exact absurd (table_of hS ((h5 label stops m').1 d' h1) x hx) h3

/-! ## The names of the events -/

theorem mem_evT {sg : Efc.Sig} {x : String × ℕ} (hx : x ∈ Gen.evT sg []) :
    (∃ e ∈ sg, e.1 = x.1 ∧ ∃ p, e.2 = .pred p) ∨ x.1 = "tp" ∨ x.1 = "ts" ∨ x.1 = "tick" := by
  unfold Gen.evT Gen.OnLoaded.evE at hx
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_append, List.mem_filterMap, List.filterMap_nil,
    List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
  have key : ∀ (y : String × ℕ) (e : String × Efc.SigEntry) (g : Efc.Pred → ℕ), e ∈ sg →
      (match e.2 with | .pred p => some (e.1, g p) | _ => none) = some y → ∃ e ∈ sg, e.1 = y.1 ∧ ∃ p, e.2 = .pred p := by
    intro y e g he h
    split at h
    · rename_i p hp; simp only [Option.some.injEq] at h; exact ⟨e, he, by rw [← h], p, hp⟩
    · cases h
  rcases hx with ⟨e, he, h⟩ | (⟨e, he, h⟩ | rfl | rfl | rfl)
  · exact .inl (key _ _ _ he h)
  · exact .inl (key _ _ _ he h)
  all_goals simp

theorem names_evT {s : Efc.EF.Src.Source} {x : String × ℕ} (hx : x ∈ Gen.evT (Efc.EfLoad.sig s) []) :
    (∃ ts, (x.1, ts) ∈ s.events ∧ hidden x.1 = false) ∨ x.1 = "tp" ∨ x.1 = "ts" ∨ x.1 = "tick" := by
  rcases mem_evT hx with ⟨e, he, h1, p, hp⟩ | h
  · rw [← h1]
    unfold Efc.EfLoad.sig at he
    simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (⟨⟨q, ts⟩, ⟨h3, h4⟩, rfl⟩ | ⟨⟨f, ts, t⟩, -, rfl⟩) | rfl | rfl | rfl
    · left; exact ⟨ts, h3, by simpa using (show (!Named.hidden q) = true from h4)⟩
    · cases hp
    all_goals simp
  · exact .inr h

/-- The names of the events fit in memory. -/
theorem fits_names {s : Efc.EF.Src.Source} {c : Efc.Core.Compiled} (hL : Efc.EfLoad.Loads s c)
    {B : alloc.vec.Vec U8 × alloc.vec.Vec U8} (h1 : B.1.val = bytes c.program) (h2 : B.2.val = bytes c.tables) :
    ∀ x ∈ Gen.evT (Efc.EfLoad.sig s) [], Bridge.Fits x.1 := by
  obtain ⟨T, N, -, hS, -⟩ := ef_reads hL h1 h2
  have K := ef_sees hL hS (E := Gen.evT (Efc.EfLoad.sig s) [])
    (fun n k h => Gen.evT_event ((Gen.Ef.EfProof.isEvent_sig s n k).2 h))
  intro x hx
  rcases names_evT hx with ⟨ts, h1, h2⟩ | h
  · exact K.fitsD ⟨x.1, ts.length, true, true⟩ (mem_efSig.2 ⟨ts, h1, h2, rfl⟩)
  · exact Bridge.fits_builtin h

end EnfflashVerified.New
