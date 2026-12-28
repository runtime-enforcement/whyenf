/-
  **What a file that the tool accepts gives** (`made`, `secs_in`): the hypotheses of the files before this one, from
  `efLoad s = .ok l`. The names of the program get the numbers of the loader (`efNames`), and the numbers of functions,
  operators and tests the meaning that `M` gives to their names (`efSem`).
-/
import Proof.Named.EfMu
import Proof.Compiler.LoadRules
import Proof.Compiler.MkNames

namespace EnfflashVerified.Gen.Ef.EfProof
open Named Efc.EF.Src Efc.EfLoad EfRead Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore LoadProof
open Efc (Load.St Core.Arg Core.Atom Core.Filter Core.Clause)

variable {V : Type} [Vals V]

/-! ### The checks -/

theorem find_none {α : Type} {L : List (α × Bool)} (h : L.find? (!·.2) = none) : ∀ x ∈ L, x.2 = true := fun x hx => by
  simpa using List.find?_eq_none.1 h x hx

/-- What `efLoad` checked. -/
structure Checked (s : Source) (l : Efc.Core.Loaded) : Prop where
  conds : ∀ x ∈ conds s, x.2 = true
  loaded : ∀ x ∈ loadedConds s l, x.2 = true
  load : ∃ pg, convert { s with items := expandItems [] s.items } = .ok pg ∧ Efc.Load.load pg = .ok l

theorem checked {s : Source} {l : Efc.Core.Loaded} (h : efLoad s = .ok l) : Checked s l := by
  unfold efLoad at h
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  have none_of : ∀ {L : List (String × Bool)}, (∀ why b, L.find? (!·.2) = some (why, b) → False) → L.find? (!·.2) = none := fun hf =>
    Option.eq_none_iff_forall_ne_some.2 fun x hx => hf x.1 x.2 hx
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i pg h2
  split at h
  · cases h
  rename_i l' h3
  split at h
  · cases h
  rename_i h4
  cases h
  exact ⟨find_none (none_of h1), find_none (none_of h4), pg, h2, h3⟩

/-- What the checks say. -/
structure Facts (s : Source) (l : Efc.Core.Loaded) : Prop where
  nodup : (names s ++ s.items.filterMap nameOf).Nodup
  reserved : ∀ n ∈ names s ++ s.items.filterMap nameOf, n ∉ ["tp", "ts", "_tp", "tick", "~tp"]
  declared : ∀ d ∈ s.items, declared (s.events.map (·.1)) (s.items.filterMap nameOf) d = true
  order : inOrder (s.items.filterMap nameOf) s.items = true
  validate : ∀ d ∈ expandItems [] s.items, validateOk d = true
  hok : Efc.Check.ok l = true
  sizes : Efc.Sizes.sizesOk l = true
  names32 : l.names.length < 2 ^ 32
  calls32 : l.calls.length < 2 ^ 32
  sigAr : Efc.Sizes.sigArity (sig s) l = true
  inputs : Efc.Sizes.inputsOk (sig s) l = true
  fns : fnsOk s l = true
  callAr : Efc.RunCheck.callArOk (sig s) l = true
  effects : Efc.Arity.effectsOk (sig s) l = true
  tp : Efc.Sizes.builtinOk (sig s) l l.builtins.1 "tp" = true
  ts : Efc.Sizes.builtinOk (sig s) l l.builtins.2.1 "ts" = true
  namesOk : Efc.RunCheck.namesOk l = true
  builtins : Efc.Sizes.builtinEvents (sig s) = true
  apart : l.names.Nodup
  events : ∀ n ∈ eventNames s l, eventOk l n = true
  cmps : ∀ op, cmpOk l op = true
  readTp : "tp" ∈ allReads s → l.builtins.1 = true
  readTs : "ts" ∈ allReads s → l.builtins.2.1 = true
  readOut : "_tp" ∈ allReads s → l.builtins.2.2 = true

theorem Checked.facts {s : Source} {l : Efc.Core.Loaded} (h : Checked s l) : Facts s l := by
  have a := h.conds
  have b := h.loaded
  simp only [Efc.EfLoad.conds, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, decide_eq_true_eq] at a
  simp only [loadedConds, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, decide_eq_true_eq,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at b
  obtain ⟨a1, a2, -, -, -, a5, a6, a7, -⟩ := a
  obtain ⟨b1, -, ⟨⟨⟨b3, b4⟩, b5⟩, -⟩, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b17', ⟨b18, b19⟩, b20⟩ := b
  have hr : ∀ (n : String) (u : Bool), ((allReads s).contains n = false ∨ u = true) → n ∈ allReads s → u = true := by
    intro n u h hn
    rcases h with h | h
    · rw [List.contains_iff_mem.2 hn] at h; cases h
    · exact h
  refine ⟨a1, fun n hn => ?_, List.all_eq_true.1 a5, a6, List.all_eq_true.1 a7, b1, b3, b4, b5, b7, b8, b9, b10, b11, b12, b13,
    b14, b15, b16, List.all_eq_true.1 b17, fun op => ?_, hr _ _ b18, hr _ _ b19, hr _ _ b20⟩
  · simpa using List.all_eq_true.1 a2 n hn
  · exact List.all_eq_true.1 b17' op (by cases op <;> simp)

/-! ### The loader -/

/-- The parts of the loaded program that are those of the loader's last state. -/
theorem loadGo_out {pg : Efc.EF.Program} {l : Efc.Core.Loaded} {sf : Load.St} (h : (Efc.Load.loadGo pg).run {} = .ok (l, sf)) :
    l.names = sf.names.toList ∧ l.calls = sf.calls.toList ∧ l.tests = sf.tests.toList := by
  have hR : LoadProof.Runs (Efc.Load.loadGo pg) {} l sf := h
  unfold Efc.Load.loadGo at hR
  obtain ⟨_, _, _, h⟩ := runs_bind hR
  obtain ⟨_, _, _, h⟩ := runs_bind h
  obtain ⟨_, _, _, h⟩ := runs_bind h
  obtain ⟨_, _, _, h⟩ := runs_bind h
  obtain ⟨_, _, _, h⟩ := runs_bind h
  obtain ⟨_, _, _, h⟩ := runs_bind h
  obtain ⟨_, _, _, h⟩ := runs_bind h
  obtain ⟨_, _, hg, h⟩ := runs_bind h
  obtain ⟨h1, h2⟩ := runs_get hg
  subst h1 h2
  obtain ⟨hl, h3⟩ := runs_pure h
  subst h3
  rw [← hl]
  exact ⟨rfl, rfl, rfl⟩

theorem mapM_ok_mem {α β : Type} {f : α → Except String β} : ∀ {L : List α} {r : List β}, L.mapM f = .ok r →
    List.Forall₂ (fun a b => f a = .ok b) L r
  | [], r, h => by cases h; exact .nil
  | a :: L, r, h => by
    rw [List.mapM_cons] at h
    simp only [Bind.bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    rename_i b hb
    split at h
    · cases h
    rename_i bs hbs
    cases h
    exact .cons hb (mapM_ok_mem hbs)

/-- The program that the loader gets. -/
structure Converted (s : Source) (pg : Efc.EF.Program) : Prop where
  items : ∃ ds, List.Forall₂ (fun d x => defOf d = .ok x) (expandItems [] s.items) ds ∧ pg.items = ds.filterMap id
  rules : pg.rules = (expandItems [] s.items).filterMap ruleOf
  secs : pg.sections.flatten = sectionsOf 0 (expandItems [] s.items)

theorem converted {s : Source} {pg : Efc.EF.Program} (h : convert { s with items := expandItems [] s.items } = .ok pg) :
    Converted s pg := by
  unfold convert at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i ds hds
  cases h
  exact ⟨⟨ds, mapM_ok_mem hds, rfl⟩, rfl, by simp⟩

theorem Converted.def_mem {s : Source} {pg : Efc.EF.Program} (h : Converted s pg) {d : SrcItem} (hd : d ∈ expandItems [] s.items)
    {it : Efc.EF.Item} (hi : defOf d = .ok (some it)) : it ∈ pg.items := by
  obtain ⟨ds, h1, h2⟩ := h.items
  obtain ⟨x, hx, hdx⟩ := forall₂_mem_left h1 hd
  rw [hi] at hdx; cases hdx
  rw [h2]; exact List.mem_filterMap.2 ⟨_, hx, rfl⟩

theorem Converted.mem_def {s : Source} {pg : Efc.EF.Program} (h : Converted s pg) {it : Efc.EF.Item} (hi : it ∈ pg.items) :
    ∃ d ∈ expandItems [] s.items, defOf d = .ok (some it) := by
  obtain ⟨ds, h1, h2⟩ := h.items
  rw [h2] at hi
  obtain ⟨x, hx, he⟩ := List.mem_filterMap.1 hi
  simp only [id_eq] at he; subst he
  exact forall₂_mem_right h1 hx

/-! ### Items -/

theorem nameOf_expand (lets : List (String × FLet)) (d : SrcItem) : nameOf (expandItem lets d) = nameOf d := by
  cases d with
  | let_ f => cases f <;> rfl
  | _ => rfl

theorem expand_mem {ds : List SrcItem} {d : SrcItem} (h : d ∈ expandItems [] ds) :
    ∃ lets d0, (lets, d0) ∈ withLets [] ds ∧ d0 ∈ ds ∧ d = expandItem lets d0 := by
  rw [expandItems_eq] at h
  obtain ⟨⟨lets, d0⟩, h1, rfl⟩ := List.mem_map.1 h
  refine ⟨lets, d0, h1, ?_, rfl⟩
  rw [← withLets_items [] ds]; exact List.mem_map.2 ⟨_, h1, rfl⟩

theorem mem_expand {ds : List SrcItem} {d : SrcItem} (h : d ∈ ds) : ∃ lets, expandItem lets d ∈ expandItems [] ds := by
  rw [← withLets_items [] ds] at h
  obtain ⟨⟨lets, d0⟩, h1, rfl⟩ := List.mem_map.1 h
  exact ⟨lets, by rw [expandItems_eq]; exact List.mem_map.2 ⟨_, h1, rfl⟩⟩

theorem defOf_name {d : SrcItem} {it : Efc.EF.Item} (h : defOf d = .ok (some it)) : nameOf d = some it.defName := by
  unfold defOf at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl
  · cases h

theorem defOf_num {s0 sf : Load.St} {it : Efc.EF.Item} {df : Efc.Core.Def} (h : DefOf s0 sf it df) :
    sf.numbers.find it.defName = some (Efc.Check.defName df) := by
  cases it <;> cases df <;> simp only [DefOf] at h
  all_goals first | exact h.elim | exact h.2.1 | exact h.1

/-! ### Meanings -/

/-- The arguments and results of the operator number `k` in `l`. -/
def opAr (l : Efc.Core.Loaded) (k : ℕ) : ℕ × ℕ := ((l.operators[k]?).map (Efc.Arity.opOf l)).getD (0, 0)

/-- The rows that the operator number `k` gives, for `m` results: those of `m` values. -/
def opVal (M : Meaning V) (l : Efc.Core.Loaded) (k m : ℕ) (X : Multiset (List V)) : Finset (List V) :=
  match l.operators[k]? with
  | some op => (M.agg op (opAr l k).1 m X).filter (·.length = m)
  | none => ∅

/-- The meaning of the numbers of `l`. -/
noncomputable def efSem (M : Meaning V) (sg : Efc.Sig) (l : Efc.Core.Loaded) : Sem V where
  ne := ⟨Vals.of (.int 0)⟩
  ι p := (Efc.Check.width l.rels p.val).getD 0
  ιF f := ((l.calls[f.val]?).bind (Efc.Arity.sigArity sg)).getD 0
  fhat f := M.fn (l.calls.getD f.val "")
  ι' k := opAr l k.val
  ωhat k m X := opVal M l k.val m X
  test f := {ds | ∃ op, l.tests[f.val]? = some op ∧ ∃ x y, ds = [x, y] ∧ M.fn (opFn op) [x, y] = Vals.of (.int 1)}
  fdom f := f.val < l.calls.length
  tdom f := f.val < l.tests.length
  odom f := f.val < l.operators.length

/-- The numbers of the names. -/
noncomputable def efNames (sf : Load.St) : EFNames V := mkNames sf (fun _ => sf.names.size) []

theorem sigArity_ok {M : Meaning V} {sg : Efc.Sig} (hM : M.Ok sg) {f : String} {a : ℕ} (h : Efc.Arity.sigArity sg f = some a) :
    M.arity f = a := by
  unfold Efc.Arity.sigArity at h
  split at h
  · rename_i fn hf; cases h; exact hM.arity f fn hf
  · cases h

theorem lookup_fun {α β : Type} [BEq α] [LawfulBEq α] : ∀ {L : List (α × β)}, (∀ x ∈ L, ∀ y ∈ L, x.1 = y.1 → x.2 = y.2) →
    ∀ {a : α} {b : β}, (a, b) ∈ L → L.lookup a = some b
  | [], _, _, _, h => by cases h
  | (a', b') :: L, hf, a, b, h => by
    rw [List.lookup_cons]
    cases he : a == a' with
    | true => exact congrArg some (hf _ (.head _) _ h (beq_iff_eq.1 he).symm)
    | false =>
      simp only
      refine lookup_fun (fun x hx y hy => hf x (.tail _ hx) y (.tail _ hy)) ?_
      rcases List.mem_cons.1 h with h | h
      · cases h; simp at he
      · exact h

section
variable {M : Meaning V} {s : Source} {l : Efc.Core.Loaded}

theorem lift_length {S : Sem V} : ∀ {ts : List Efc.Core.Term} {ets : eval.Terms V}, liftTerms ts = some ets →
    (Terms.abs S ets).length = ts.length
  | [], ets, h => by simp only [liftTerms, Option.some.injEq] at h; subst h; rfl
  | t :: ts, ets, h => by
    simp only [liftTerms, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨et, -, ets', hets', rfl⟩ := h
    simp only [Terms.abs, List.length_cons, lift_length hets']

mutual
theorem termAr {S : Sem V} : ∀ (t : Efc.Core.Term), (∀ q ∈ Efc.Arity.termApps t, ∀ f, u32 q.1 = some f → S.ιF f = q.2) →
    ∀ {et : eval.Term V}, liftTerm t = some et → TermArity (Term.abs S et)
  | .var x, _, et, h => by
    simp only [liftTerm, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨_, -, rfl⟩ := h; trivial
  | .const c, _, et, h => by simp only [liftTerm, Option.some.injEq] at h; subst h; trivial
  | .app f ts, hs, et, h => by
    simp only [liftTerm, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨f', hf', ets, hets, rfl⟩ := h
    refine ⟨?_, termsAr ts (fun q hq => hs q (by simp [Efc.Arity.termApps, hq])) hets⟩
    exact (lift_length hets).trans (hs (f, ts.length) (by simp [Efc.Arity.termApps]) f' hf').symm
theorem termsAr {S : Sem V} : ∀ (ts : List Efc.Core.Term), (∀ q ∈ Efc.Arity.termsApps ts, ∀ f, u32 q.1 = some f → S.ιF f = q.2) →
    ∀ {ets : eval.Terms V}, liftTerms ts = some ets → TermsArity (Terms.abs S ets)
  | [], _, ets, h => by simp only [liftTerms, Option.some.injEq] at h; subst h; trivial
  | t :: ts, hs, ets, h => by
    simp only [liftTerms, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨et, het, ets', hets', rfl⟩ := h
    exact ⟨termAr t (fun q hq => hs q (by simp [Efc.Arity.termsApps, hq])) het,
      termsAr ts (fun q hq => hs q (by simp [Efc.Arity.termsApps, hq])) hets'⟩
end

theorem fns_parts (h : fnsOk s l = true) : Efc.Sizes.callsOk (sig s) l = true ∧
    (∀ p f args groups vars c, Efc.Core.Def.agg p f args groups vars c ∈ l.prog.defs → f < l.operators.length ∧
      ∀ q ∈ Efc.Arity.termsApps args, (l.calls[q.1]?).bind (Efc.Arity.sigArity (sig s)) = some q.2) ∧
    ∀ x ∈ Efc.Arity.opClaims l, ∀ y ∈ Efc.Arity.opClaims l, x.1 = y.1 → x.2 = y.2 := by
  unfold fnsOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, ne_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun p f args groups vars c hd => ?_, fun x hx y hy he => (h3 x hx y hy).resolve_left fun hn => hn he⟩
  have := h2 _ hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at this
  exact this

theorem efAgg (h : fnsOk s l = true) (hB : BindsOk l) (hA : Efc.RunCheck.callArOk (sig s) l = true)
    (hN : Efc.RunCheck.callNumsOk l = true ∧ Efc.RunCheck.checksOk l = true) : AggArity (efSem M (sig s) l) l := by
  obtain ⟨-, h1, h2⟩ := fns_parts h
  refine ⟨?_, ?_, ⟨fun t ht q hq f hf => ⟨?_, ?_⟩, fun p k hk f hf => ?_, fun p k args groups vars c hd f hf => ?_, hB,
    fun f hf X w hw => ?_⟩⟩
  rotate_left 2
  · have := decide_eq_true_iff.1 (List.all_eq_true.1 (List.all_eq_true.1 hN.1 t ht) q hq)
    rw [← (u32_some hf).1] at this; exact this
  · have := beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 hA t ht) q hq)
    show q.2 = ((l.calls[f.val]?).bind _).getD 0
    rw [(u32_some hf).1, this]; rfl
  · have := decide_eq_true_iff.1 (List.all_eq_true.1 hN.2 _ (List.mem_of_getElem? hk))
    rw [← (u32_some hf).1] at this; exact this
  · have := (h1 p k args groups vars c hd).1
    rw [← (u32_some hf).1] at this; exact this
  · have hw : w ∈ opVal M l f.val (opAr l f.val).2 X := hw
    unfold opVal at hw
    split at hw
    · exact (Finset.mem_filter.1 hw).2
    · simp at hw
  · intro p f args groups vars c hd f' hf'
    obtain ⟨hlt, -⟩ := h1 p f args groups vars c hd
    show opAr l f'.val = _
    rw [(u32_some hf').1]
    unfold opAr
    rw [List.getElem?_eq_getElem hlt]
    simp only [Option.map_some, Option.getD_some, Efc.Arity.opOf]
    rw [lookup_fun h2 (b := (args.length, (Efc.Check.width l.rels p).getD 0 - groups.length))]
    · rfl
    · exact List.mem_filterMap.2 ⟨_, hd, by simp [List.getElem?_eq_getElem hlt]⟩
  · intro p f args groups vars c hd args' ha
    refine termsAr args (fun q hq g hg => ?_) ha
    show ((l.calls[g.val]?).bind _).getD 0 = _
    rw [(u32_some hg).1, (h1 p f args groups vars c hd).2 q hq]; rfl

end

end EnfflashVerified.Gen.Ef.EfProof
