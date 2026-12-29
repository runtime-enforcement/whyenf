import Proof.New.Checks.Built
import Proof.New.LetEnds
import Proof.New.Checks.Effects
import Proof.New.Checks.Names
import Proof.New.Bridge.Sig

/-! **Checks 23, 25 and 29 of `Fragment.checks`**, on the events of the signature in the loaded program: each has its number of
arguments, no definition writes it, and those that the formula names are in the table of names. For it: no relation that the program
defines has the name of an event (`prog_event`). -/

namespace EnfflashVerified.Checks
open Efc Efc.Load LoadProof EnfflashVerified.NoCircle EnfflashVerified.EnfNames EnfflashVerified.FrontNames EnfflashVerified.FreshNames
open EnfflashVerified.LetOrder (Made own_stems)
open Efc.EF (startAt)
open Efc.Pol (renameLets resugar lets names)

/-! ### The relations declared at the start -/

theorem declare_has {n : String} {r : Core.Rel} : ∀ {L : List (String × Core.Rel)} {s t : St} {u : Unit}, Runs (declare L) s u t →
    LoadProof.Ok s → (n, r) ∈ L → ∃ p : ℕ, t.numbers.find n = some p ∧ t.rels[p]? = some r
  | [], _, _, _, _, _, hm => by cases hm
  | (m, r') :: L, s, t, u, h, hs, hm => by
    simp only [declare] at h
    obtain ⟨_, t1, h1, h2⟩ := runs_bind h
    obtain ⟨p, hp, -⟩ := runs_map h1
    obtain ⟨-, k1, k2, hok, -, -⟩ := relation_le hp hs
    rcases List.mem_cons.1 hm with e | hm
    · cases e
      obtain ⟨hle, -, -⟩ := declare_step h2 hok
      exact ⟨p, hle.numbers _ _ k1, hle.rels _ _ k2⟩
    · exact declare_has h2 hok hm

theorem builtins_has {n : String} : ∀ {L : List String} {s t : St} {u : Unit}, Runs (declareBuiltins L) s u t → LoadProof.Ok s → n ∈ L →
    ∃ p : ℕ, t.numbers.find n = some p ∧ (s.numbers.find n = some p ∨ t.rels[p]? = some (.rows 1 false))
  | [], _, _, _, _, _, hm => by cases hm
  | m :: L, s, t, u, h, hs, hm => by
    have hst := declareBuiltins_step h
    simp only [declareBuiltins] at h
    obtain ⟨s', t1, hg, h2⟩ := runs_bind h
    obtain ⟨rfl, rfl⟩ := runs_get hg
    split at h2
    · rename_i hnone
      obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
      obtain ⟨p, hp, -⟩ := runs_map h3
      obtain ⟨-, k1, k2, hok, -, -⟩ := relation_le hp hs
      obtain ⟨hle, -, -⟩ := declareBuiltins_step h4 hok
      by_cases e : n = m
      · subst e; exact ⟨p, hle.numbers _ _ k1, .inr (hle.rels _ _ k2)⟩
      · obtain ⟨q, h5, h6⟩ := builtins_has h4 hok ((List.mem_cons.1 hm).resolve_left e)
        exact ⟨q, h5, h6.imp_left fun h => by rwa [Gen.Ef.EfProof.relation_find hp e] at h⟩
    · rename_i hsome
      obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
      obtain ⟨-, rfl⟩ := runs_pure h3
      rcases List.mem_cons.1 hm with rfl | hm
      · obtain ⟨p, hp⟩ := (Option.ne_none_iff_exists'.1 (by simpa using hsome) : ∃ p, t1.numbers.find n = some p)
        exact ⟨p, (hst hs).1.numbers _ _ hp, .inl hp⟩
      · exact builtins_has h4 hs hm

/-- The relation of a declared event has its columns, that of another of `tp`, `ts` and `_tp` has one. -/
theorem event_rel {pg : EF.Program} {l : Core.Loaded} {sf : St} (hgo : (loadGo pg).run {} = .ok (l, sf)) {n : String} :
    (∀ k : ℕ, (n, k) ∈ pg.eventDecls.map (fun e => (e.name, e.types.length)) →
        ∃ p : ℕ, sf.numbers.find n = some p ∧ sf.rels[p]? = some (.rows k true)) ∧
      (n ∈ ["tp", "ts", "_tp"] → n ∉ pg.eventDecls.map (·.name) →
        ∃ p : ℕ, sf.numbers.find n = some p ∧ sf.rels[p]? = some (.rows 1 false)) := by
  have hR : Runs (loadGo pg) {} l sf := hgo
  unfold loadGo at hR
  obtain ⟨os, t1, h1, h2⟩ := runs_bind hR
  obtain ⟨-, rfl⟩ := runs_lift h1
  obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
  have hok2 := setOrders_ok h3 ok_init
  obtain ⟨_, t3, h5, h6⟩ := runs_bind h4
  have hok3 := (declare_step h5 hok2).2.1
  obtain ⟨_, t4, h7, h8⟩ := runs_bind h6
  have hok4 := (declareBuiltins_step h7 hok3).2.1
  obtain ⟨_, t5, h9, h10⟩ := runs_bind h8
  obtain ⟨acc, t6, h11, h12⟩ := runs_bind h10
  obtain ⟨⟨ex, secs⟩, t7, h13, h14⟩ := runs_bind h12
  obtain ⟨s, t8, h15, h16⟩ := runs_bind h14
  obtain ⟨rfl, rfl⟩ := runs_get h15
  obtain ⟨-, rfl⟩ := runs_pure h16
  have hst : Step t4 _ := (declare_step h9).trans ((items_step h11).trans (sectionList_step h13))
  obtain ⟨hle, -, -⟩ := hst hok4
  constructor
  · intro k hk
    obtain ⟨e, he, e'⟩ := List.mem_map.1 hk
    cases e'
    obtain ⟨p, a, b⟩ := declare_has h5 hok2 (List.mem_map.2 ⟨e, he, rfl⟩)
    obtain ⟨hle', -, -⟩ := ((declareBuiltins_step h7).trans hst) hok3
    exact ⟨p, hle'.numbers _ _ a, hle'.rels _ _ b⟩
  · intro hb hn
    obtain ⟨p, a, b⟩ := builtins_has h7 hok3 hb
    refine ⟨p, hle.numbers _ _ a, hle.rels _ _ (b.resolve_left fun h => ?_)⟩
    rw [Gen.Ef.EfProof.declare_find h5 (by rw [List.map_map]; exact hn), Gen.Ef.EfProof.setOrders_numbers h3] at h
    cases h

/-! ### No table of the program is an event -/

variable {evs : List String} {sg : Efc.Sig} {φ φ' : MFOTL} {f : Formula} {f0 : TyFormula} {nf : Enf.NFormula} {fs b : Bool}
  {t t' : Enf.TNFormula} {py : Option String} {pg : EF.Program} {l : Core.Loaded}

/-- `front_lets`, with the numbers of the made names. -/
theorem front_letsE {lf : LFormula TVar} (h : lformulaChecked fs false f0 evs = .ok lf) {d : LetDef TVar} (hd : d ∈ lf.lets) :
    (∃ r ∈ lNames f0, Of r d.name) ∨ ∃ a ∈ EF.stems, ∃ k : ℕ, startAt evs ≤ k ∧ d.name = a ++ toString k := by
  obtain ⟨hc, hl, -, -⟩ := Front.lformulaChecked_eq h
  obtain ⟨-, f2, f5, h2, -, -, -, -, -, h5, -, -, -, hp⟩ := Front.frontChecks_spec hc
  obtain ⟨-, hpr, -, -, hnd, ls, g, n', -, hrun, -, hd', -, -⟩ := Front.pullChecks_spec hp
  obtain ⟨e1, -⟩ := Front.lformula_spec hl h2 h5 hrun
  obtain ⟨-, n2⟩ := front_names (fs := fs) h2 h5
  obtain ⟨-, -, md⟩ := LetOrder.pullLetsRun_scoped (Front.pullLetsRun_of hrun) ⟨_, hrun⟩ hpr hnd hd'
  rw [e1] at hd
  obtain ⟨d0, h0, rfl⟩ := List.mem_map.1 hd
  rcases md _ (List.mem_map_of_mem (f := (·.name)) h0) with h | ⟨n, a, ha, k, hk, -, h⟩
  · exact .inl (n2 _ (letNames_sub _ _ h))
  · refine .inr ⟨a, own_stems ha, k, le_trans ?_ hk, h⟩
    unfold startAt
    rw [List.foldl_append]
    generalize List.foldl _ 0 evs = m
    induction fNames _ generalizing m with
    | nil => exact le_rfl
    | cons s _ ih => exact le_trans (by dsimp only; split <;> omega) (ih _)

theorem isEvent_iff {n : String} : Arity.isEvent sg n = true ↔ ∃ p, sg.find? n = some (.pred p) := by
  unfold Arity.isEvent
  split
  · exact ⟨fun _ => ⟨_, by assumption⟩, fun _ => rfl⟩
  · exact ⟨fun h => (by cases h), fun ⟨p, hp⟩ => (by simp_all)⟩

/-- **No let of the program, with or without an ending, is an event of the signature.** `evs`: the events that `front` gives to
    `renameLets`, all those of the signature; no let of the policy is one. -/
theorem prog_event (hr : renameLets evs φ = some φ') (hs : resugar φ' = .ok f) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (hsub : ∀ n, Arity.isEvent sg n = true → n ∈ evs) (hlet : ∀ r ∈ lets φ', r ∉ evs)
    (ht : Result nf t) (hv : EF.revalidate sg t b = .ok t') {q : String × Enf.TLet} (hq : q ∈ t'.letMap) {e n : String} (he : e ∈ ends)
    (hev : Arity.isEvent sg n = true) : n ≠ q.2.name ++ e := by
  have hn := isEvent_mem hev
  obtain ⟨m, lf, h1, h3, h4⟩ := front_of hf
  obtain ⟨ctx, rfl, hty⟩ := types_of h4
  rw [← revalidate_named (result_named hty ht) hv q hq]
  obtain ⟨p, hp', hpq⟩ := revalidate_keys hv q hq
  rw [← hpq]
  rcases result_names hty ht hp' with ⟨d, hd, e'⟩ | ⟨i, hi, e'⟩ <;> rw [e']
  · rcases front_letsE h3 hd with ⟨r, hr', ho⟩ | ⟨a, ha, k, hk, h⟩
    · have hr1 := (TypeNames.front0_names hs h1).2 r hr'
      have apart : ∀ e', EF.isEnding e'.toList = true → n ≠ r ++ e' := fun e' he' =>
        renameLets_apart hr hr1 (List.mem_append_left _ (hsub n hev)) he'
      rcases of_ending ho e he with h | ⟨e', h, he'⟩
      · rw [h]
        rcases ended he with rfl | he'
        · rw [String.append_empty]; rintro rfl; exact hlet _ hr1 (hsub _ hev)
        · exact apart e he'
      · rw [show d.name ++ e = r ++ e' from h]; exact apart e' he'
    · rw [h]; exact startAt_fresh ha hk he (List.mem_append_left _ hn)
  · exact startAt_fresh (stem := "Held") (by simp [EF.stems]) hi he hn

/-- `renameLets` gives no let the name of an event, if none had one. -/
theorem lets_apart (hr : renameLets evs φ = some φ') (h : ∀ r ∈ lets φ, r ∉ evs) : ∀ r ∈ lets φ', r ∉ evs := by
  intro r hm he
  rcases lets_renamed hr hm with ⟨k, hk, rfl⟩ | ⟨h1, -⟩
  · exact startAt_new (stem := "Let") (e := "") (by simp [EF.stems]) hk (.inl rfl) (List.mem_append_left _ he) (by rw [String.append_empty]; rfl)
  · exact h r h1 he

/-! ### The checks -/

/-- What `front` leaves in the signature: events of the log and the built-in ones. -/
def Logged (sg : Efc.Sig) : Prop := ∀ n p, sg.find? n = some (.pred p) → (p.kind = .Trace ∧ n ≠ "~tp") ∨ n ∈ ["tp", "ts", "tick"]

/-- An event of the signature that the program names is declared, or one of `tp` and `ts`. -/
theorem event_declared (hL : Logged sg) (hc : EF.compile sg py t' = .ok pg) {n : String} {p : Efc.Pred} (hp : sg.find? n = some (.pred p))
    (hk : n ≠ "tick") : (n, p.argTtts.length) ∈ pg.eventDecls.map (fun e => (e.name, e.types.length)) ∨ n = "tp" ∨ n = "ts" := by
  obtain ⟨mh, en, lets, items, -, -, h3, -⟩ := compile_decls hc
  rcases hL n p hp with ⟨h1, h2⟩ | h
  · refine .inl ?_
    rw [h3, List.map_append]
    exact List.mem_append_left _ (Gen.mem_declared.2 ⟨p, hp, h1, rfl, h2, hk⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    tauto

/-- Where the items of the program have their names from. -/
theorem item_lets (hc : EF.compile sg py t' = .ok pg) : ∀ it ∈ pg.items, ∃ q ∈ t'.letMap, ∃ e ∈ ends, it.defName = q.2.name ++ e := by
  obtain ⟨mh, en, ls, items, h1, h2, -, -, h5⟩ := compile_decls hc
  intro it hit
  obtain ⟨it', hit', hn⟩ := List.mem_map.1 (h5 _ (List.mem_map_of_mem hit))
  obtain ⟨cl, hcl, e, he, hn'⟩ := compileLets_names h2 it' hit'
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcl
  have hF := LetMapOrder.mapM_forall (R := fun x tl => EF.findLet t'.letMap x = .ok tl) (fun _ _ h => h) h1
  obtain ⟨q, hq, -, e2⟩ := findLet_mem ((List.forall₂_iff_get.1 hF).2 j (hF.length_eq ▸ hj) hj)
  exact ⟨q, hq, e, he, by rw [← hn, hn', e2]; rfl⟩

/-- What the checks need of the signature `sg`, and of the lets and effects of the program (`t'`). -/
structure Events (sg : Efc.Sig) (t' : Enf.TNFormula) : Prop where
  logged : Logged sg
  ok : Efc.Pol.sigOk sg = true
  own : ∀ n, Arity.isEvent sg n = true → Efc.Pol.ownNames.contains n = false
  plain : ∀ n ∈ sg.eventNames, Efc.EF.reservedName n = false
  lets : ∀ q ∈ t'.letMap, ∀ e ∈ ends, ∀ n, Arity.isEvent sg n = true → n ≠ q.2.name ++ e
  tp : ∀ q ∈ t'.letMap, ∀ e ∈ ends, "_tp" ≠ q.2.name ++ e
  effects : EffectsNamed sg t'

/-- Only the events of the signature that `eventDecls` lists are declared. -/
theorem declared_sig (E : Events sg t') (hc : EF.compile sg py t' = .ok pg) {n : String} (hn : n ∈ pg.eventDecls.map (·.name))
    (hr : Efc.EF.reservedName n = false) : ∃ p, sg.find? n = some (.pred p) ∧ n ≠ "tick" ∧
      (n, p.argTtts.length) ∈ pg.eventDecls.map (fun e => (e.name, e.types.length)) := by
  obtain ⟨mh, en, ls, items, -, -, h3, -⟩ := compile_decls hc
  have key : ∃ d ∈ EF.eventDecls sg, d.name = n := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hn
    rw [h3] at hd
    rcases List.mem_append.1 hd with hd | hd
    · exact ⟨d, hd, rfl⟩
    · rcases (synth_names d hd).2 with h | ⟨c, hc, e, he, h⟩
      · rw [hr] at h; cases h
      · exact (E.effects c hc e he _ h).resolve_right (by rw [hr]; decide)
  obtain ⟨d, hd, rfl⟩ := key
  have hm := List.mem_map_of_mem (f := fun e : EF.EventDecl => (e.name, e.types.length)) hd
  obtain ⟨p, hp, h1, h2, h4, h5⟩ := Gen.mem_declared.1 hm
  refine ⟨p, hp, h5, ?_⟩
  rw [h3, List.map_append, h2]
  exact List.mem_append_left _ hm

/-- **An event of the signature in the table of names** has its number of arguments, and its rows are not defined by the program. -/
theorem event_place (E : Events sg t') (hc : EF.compile sg py t' = .ok pg) (hl : Load.load pg = .ok l) {sf : St}
    (hgo : (loadGo pg).run {} = .ok (l, sf)) {n : String} {k : ℕ} {r : Efc.Pred} (hr : sg.find? n = some (.pred r))
    (hn : l.names[k]? = some n) : r.argTtts.length = r.arity ∧ ∃ w, l.rels[k]? = some (.rows r.arity w) := by
  have hm : n ∈ sg.eventNames := isEvent_mem (isEvent_iff.2 ⟨r, hr⟩)
  have hplain := E.plain n hm
  have har : r.arity = r.argTtts.length := by
    obtain ⟨⟨a, x⟩, hx, he⟩ := Option.map_eq_some_iff.1 hr
    have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 E.ok).2 _ (List.mem_of_find?_eq_some hx)
    dsimp only at he; subst he
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  obtain ⟨-, sf', -, -, -, hrels, -, -, -, -, -, -, -, -, -, hgo'⟩ := load_full hl
  rw [hgo] at hgo'; cases hgo'
  have hpl : Placed sf := (keep_load hgo).2.2 (fun p n h => by simp at h)
  have hk : sf.numbers.find n = some k := hpl k n (by rw [← Array.getElem?_toList, ← (Gen.Ef.EfProof.loadGo_out hgo).1]; exact hn)
  refine ⟨har.symm, ?_⟩
  rw [hrels]
  simp only [Array.getElem?_toList]
  by_cases hd : n ∈ pg.eventDecls.map (·.name)
  · obtain ⟨p, hp, -, h⟩ := declared_sig E hc hd hplain
    rw [hr] at hp; cases hp
    obtain ⟨q, h1, h2⟩ := (event_rel hgo).1 _ h
    rw [hk] at h1; cases h1
    exact ⟨true, by rw [har]; exact h2⟩
  · rcases compile_names hc hl (List.mem_of_getElem? hn) with ⟨h, -⟩ | h | ⟨q, hq, e, he, h⟩ | ⟨op, h⟩
    · exact absurd h hd
    · obtain ⟨q, h1, h2⟩ := (event_rel hgo).2 h hd
      rw [hk] at h1; cases h1
      refine ⟨false, ?_⟩
      have h3 : n = "tp" ∨ n = "ts" := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h
        · exact .inl h
        · exact .inr h
        · subst h; exact absurd (E.own _ (isEvent_iff.2 ⟨r, hr⟩)) (by decide)
      have h4 := List.all_eq_true.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 E.ok).1).1 n (by rcases h3 with rfl | rfl <;> simp)
      rw [hr] at h4
      simp only [Bool.and_eq_true, beq_iff_eq] at h4
      rw [h4.1.1]; exact h2
    · exact absurd h (E.lets q hq e he n (isEvent_iff.2 ⟨r, hr⟩))
    · refine absurd (E.own _ (isEvent_iff.2 ⟨r, hr⟩)) ?_
      subst h; cases op <;> decide

/-- **Check 23**: each event of the signature in the table of names has the signature's number of arguments. -/
theorem sigArity_of (E : Events sg t') (hc : EF.compile sg py t' = .ok pg) (hl : Load.load pg = .ok l) {sf : St}
    (hgo : (loadGo pg).run {} = .ok (l, sf)) : Sizes.sigArity sg l = true := by
  refine List.all_eq_true.2 fun ⟨n, k⟩ hx => ?_
  rw [List.mem_zipIdx_iff_getElem?] at hx
  dsimp only at hx ⊢
  split
  · rename_i q hq
    obtain ⟨h1, w, h2⟩ := event_place E hc hl hgo hq hx
    simp [Check.width, h1, h2]
  · rfl

/-- No definition of the program writes an event of the signature or `_tp`. -/
theorem defs_apart (E : Events sg t') (hc : EF.compile sg py t' = .ok pg) (hl : Load.load pg = .ok l) {sf : St}
    (hgo : (loadGo pg).run {} = .ok (l, sf)) {n : String} {k : ℕ} (hn : Arity.isEvent sg n = true ∨ n = "_tp")
    (hk : sf.numbers.find n = some k) : ∀ d ∈ l.prog.defs, Check.defName d ≠ k := by
  obtain ⟨s0, sf', -, -, hok, -, hdefs, -, -, -, -, -, -, -, -, hgo'⟩ := load_full hl
  rw [hgo] at hgo'; cases hgo'
  rintro d hd rfl
  obtain ⟨it, hit, h⟩ := hdefs d hd
  obtain ⟨q, hq, e, he, hname⟩ := item_lets hc it hit
  have h3 : sf.numbers.find it.defName = some (Check.defName d) := by
    cases it <;> cases d <;> simp only [DefOf] at h <;> first | exact h.elim | exact h.2.1 | exact h.1
  have h4 : n = it.defName := by
    have a := hok.numName _ _ hk
    rw [hok.numName _ _ h3] at a; exact (Option.some.inj a).symm
  rw [hname] at h4
  rcases hn with hn | rfl
  · exact E.lets q hq e he n hn h4
  · exact E.tp q hq e he h4

/-- **Check 25**: the events that the tool gives the engine are relations with rows that no definition writes. -/
theorem inputsOk_of (E : Events sg t') (hc : EF.compile sg py t' = .ok pg) (hl : Load.load pg = .ok l) {sf : St}
    (hgo : (loadGo pg).run {} = .ok (l, sf)) : Sizes.inputsOk sg l = true := by
  obtain ⟨s0, sf', -, -, -, hrels, -, -, -, -, -, -, -, -, -, hgo'⟩ := load_full hl
  rw [hgo] at hgo'; cases hgo'
  have hpl : Placed sf := (keep_load hgo).2.2 (fun p n h => by simp at h)
  refine List.all_eq_true.2 fun ⟨n, k⟩ hx => ?_
  rw [List.mem_zipIdx_iff_getElem?] at hx
  dsimp only at hx ⊢
  by_cases hn : Arity.isEvent sg n = true ∨ n = "_tp"
  swap
  · rw [not_or] at hn
    simp [Bool.eq_false_iff.2 hn.1, hn.2]
  have hk : sf.numbers.find n = some k := hpl k n (by rw [← Array.getElem?_toList, ← (Gen.Ef.EfProof.loadGo_out hgo).1]; exact hx)
  have h1 : ∃ a w, l.rels[k]? = some (.rows a w) := by
    rcases hn with hn | rfl
    · obtain ⟨r, hr⟩ := isEvent_iff.1 hn
      obtain ⟨-, w, h⟩ := event_place E hc hl hgo hr hx
      exact ⟨_, w, h⟩
    · have hd : "_tp" ∉ pg.eventDecls.map (·.name) := fun hd => by
        obtain ⟨p, hp, -⟩ := declared_sig E hc hd (by decide)
        exact absurd (E.own "_tp" (isEvent_iff.2 ⟨p, hp⟩)) (by decide)
      obtain ⟨q, h1, h2⟩ := (event_rel hgo).2 (by simp) hd
      rw [hk] at h1; cases h1
      exact ⟨1, false, by rw [hrels, Array.getElem?_toList]; exact h2⟩
  have h2 := defs_apart E hc hl hgo hn hk
  obtain ⟨a, w, h1⟩ := h1
  simp only [h1, Bool.true_and, Bool.or_eq_true]
  exact .inr (List.all_eq_true.2 fun d hd => by simpa using h2 d hd)

/-- **Check 29**: every event of the signature that the formula names is in the table of names. -/
theorem sigNamed_of (hL : Logged sg) (hc : EF.compile sg py t' = .ok pg) {sf : St} (hgo : (loadGo pg).run {} = .ok (l, sf))
    (hl : Load.load pg = .ok l) (ht : "tick" ∉ fNames f0) : Sizes.sigNamed sg f0 l = true := by
  obtain ⟨-, sf', -, -, hok, -, -, -, -, -, -, -, -, -, -, hgo'⟩ := load_full hl
  rw [hgo] at hgo'; cases hgo'
  refine List.all_eq_true.2 fun n hn => ?_
  cases he : Arity.isEvent sg n with
  | false => rfl
  | true =>
    obtain ⟨p, hp⟩ := isEvent_iff.1 he
    have : ∃ q : ℕ, sf.numbers.find n = some q := by
      rcases event_declared hL hc hp (fun e => ht (e ▸ hn)) with h | h
      · obtain ⟨q, h, -⟩ := (event_rel hgo).1 _ h; exact ⟨q, h⟩
      · by_cases hd : n ∈ pg.eventDecls.map (·.name)
        · obtain ⟨d, hm, rfl⟩ := List.mem_map.1 hd
          obtain ⟨q, h, -⟩ := (event_rel hgo).1 _ (List.mem_map_of_mem (f := fun e : EF.EventDecl => (e.name, e.types.length)) hm); exact ⟨q, h⟩
        · obtain ⟨q, h, -⟩ := (event_rel hgo).2 (by rcases h with rfl | rfl <;> simp) hd; exact ⟨q, h⟩
    obtain ⟨q, hq⟩ := this
    have := List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hok.numName _ _ hq)
    rw [(Gen.Ef.EfProof.loadGo_out hgo).1]
    simpa using this

/-! ### After `front` -/

/-- What `front` gives: the events of the signature are built in or those that the policy's signature has, and neither the lets nor the
    events of the policy have a forbidden name. -/
theorem front_names' {ps : Efc.Pol.PSig} (h : Efc.Pol.front ps φ = .ok (sg, f)) :
    let evs := Efc.Pol.builtins ++ ps.events.map (·.event)
    Logged sg ∧ (∀ n, Arity.isEvent sg n = true → n ∈ evs) ∧ (∀ r ∈ lets φ, r ∉ evs) ∧ "tick" ∉ names φ := by
  intro evs
  unfold Efc.Pol.front at h
  dsimp only at h
  obtain ⟨s0, -, h⟩ := Enf.except_bind_ok h
  have hL : Logged (Efc.Pol.readable s0) := by
    intro n p hp
    obtain ⟨⟨a, x⟩, hx, he⟩ := Option.map_eq_some_iff.1 hp
    have ha : a = n := by simpa using List.find?_some hx
    have hm := (List.mem_filter.1 (List.mem_of_find?_eq_some hx)).2
    dsimp only at he; subst he ha
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, kindT] at hm
    exact hm.imp id fun h => by simpa [Efc.Pol.builtins] using h
  generalize Efc.Pol.readable s0 = s1 at h hL
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rename_i hev
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rename_i hle
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rename_i htick
  rw [pure_bind] at h
  split at h
  swap
  · cases h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  split at h
  · exact absurd h (Front.throw_bind_ne _ _ _)
  rw [pure_bind] at h
  obtain ⟨g, hg, h⟩ := Enf.except_bind_ok h
  cases h
  refine ⟨hL, fun n hn => ?_, fun r hr he => ?_, by simpa using htick⟩
  · have hev : Efc.Pol.sigEvents sg = ps.events := Bridge.decls_eq (by simpa [bne] using hev)
    obtain ⟨p, hp⟩ := isEvent_iff.1 hn
    rcases hL n p hp with ⟨h1, h2⟩ | h
    · by_cases ht : n = "tick"
      · subst ht; exact List.mem_append_left _ (by decide)
      · have := (Bridge.mem_sigEvents (d := ⟨n, p.arity, p.enftype.isCausable, p.enftype.isSuppressable⟩)).2 ⟨p, hp, h1, h2, ht, rfl, rfl, rfl⟩
        exact List.mem_append_right _ (List.mem_map_of_mem (f := (·.event)) (hev ▸ this))
    · exact List.mem_append_left _ (by simpa [Efc.Pol.builtins] using h)
  · have := List.find?_eq_none.1 (Option.eq_none_iff_forall_not_mem.2 fun a ha => hle a ha) r hr
    exact this (List.contains_iff_mem.2 he)

/-- What `front` gives makes the program of every build `Events`. -/
theorem events_of {ps : Efc.Pol.PSig} {o : Fragment.Out} (h : Efc.Pol.front ps φ = .ok (sg, f)) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (ht : Result nf t) (hb : Fragment.build fs sg f0 py t = .ok o) : Events sg o.tnf' := by
  obtain ⟨hL, hsub, hlet, -⟩ := front_names' h
  obtain ⟨hev, hown, φ', hr, hs⟩ := front_events h
  have hok := front_sigOk h
  obtain ⟨-, h2, h3, -, -⟩ := build_parts hb
  exact {
  logged := hL, ok := hok, plain := hev
  own := fun n hn => hown n (isEvent_mem hn) (by
    obtain ⟨p, hp⟩ := isEvent_iff.1 hn
    rcases hL n p hp with h | h
    · exact h.2
    · rintro rfl; simp at h)
  lets := fun q hq e he n hn => prog_event hr hs hf hsub (lets_apart hr hlet) ht h3 hq he hn
  tp := fun q hq e he => prog_lets hr hs hf ht h3 hq he (.inl rfl)
  effects := effectsNamed (enforceable_of hok) h2 h3 }

/-- **Checks 23, 25 and 29** of a program that is built. -/
theorem checks_events {ps : Efc.Pol.PSig} {o : Fragment.Out} (h : Efc.Pol.front ps φ = .ok (sg, f)) (hf : verifiedFront fs sg f = .ok (f0, nf))
    (ht : Result nf t) (hb : Fragment.build fs sg f0 py t = .ok o) :
    Sizes.sigArity sg o.l = true ∧ Sizes.inputsOk sg o.l = true ∧ Sizes.sigNamed sg f0 o.l = true := by
  obtain ⟨hL, -, -, htick⟩ := front_names' h
  obtain ⟨-, -, φ', hr, hs⟩ := front_events h
  obtain ⟨-, h2, h3, h4, h5⟩ := build_parts hb
  have hc := compile_of h2 h3
  have E := events_of h hf ht hb
  refine ⟨sigArity_of E hc h5 h4, inputsOk_of E hc h5 h4, sigNamed_of hL hc h4 h5 fun hn => ?_⟩
  obtain ⟨m, lf, h1, -, -⟩ := front_of hf
  rcases names_renamed hr ((TypeNames.front0_names hs h1).1 _ hn).1 with ⟨k, h⟩ | h
  · exact absurd (congrArg (·.toList.head?) h) (by simp [String.toList_append])
  · exact htick h

end EnfflashVerified.Checks
