/-
  **The run by names and by numbers**: Algorithm 1 with the `μ` and `ν` of the file (`efEnforcer`) gives the same trace as with
  those of the program that the engine runs (`Loop.ideal`), on the same log (`run_ef`).
-/
import Proof.Named.EfSecs
import Proof.Named.EfSig
import Proof.Named.Tool.Setup
import Proof.Named.Tool.Ideal

namespace EnfflashVerified.Gen.Ef.EfProof
open Paper Named Paper.Enforcer Efc.EF.Src Efc.EfLoad Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore LoadProof
open Efc (Load.St Core.Arg Core.Atom Core.Filter Core.Clause)

variable {V : Type} [Vals V]

/-! ### `_tp` has one column -/

theorem setOrders_numbers : ∀ {L : List (String × List ℕ)} {s t : Load.St} {u : Unit},
    LoadProof.Runs (Efc.Load.setOrders L) s u t → t.numbers = s.numbers
  | [], s, t, u, h => by simp only [Efc.Load.setOrders] at h; obtain ⟨-, rfl⟩ := runs_pure h; rfl
  | (n, o) :: L, s, t, u, h => by
    simp only [Efc.Load.setOrders] at h
    obtain ⟨s', t1, hg, h2⟩ := runs_bind h
    obtain ⟨rfl, rfl⟩ := runs_get hg
    split at h2
    · obtain ⟨_, _, h3, -⟩ := runs_bind h2; exact (runs_throw h3).elim
    · obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
      obtain ⟨-, rfl⟩ := runs_pure h3
      obtain ⟨_, t3, h5, h6⟩ := runs_bind h4
      have := runs_modify h5; subst this
      rw [setOrders_numbers h6]

theorem relation_find {m n : String} {r : Efc.Core.Rel} {s t : Load.St} {p : ℕ} (h : LoadProof.Runs (Efc.Load.relation m r) s p t)
    (hne : n ≠ m) : t.numbers.find n = s.numbers.find n := by
  unfold Efc.Load.relation at h
  obtain ⟨s', t', hg, h2⟩ := runs_bind h
  obtain ⟨rfl, rfl⟩ := runs_get hg
  dsimp only at h2
  split at h2
  · obtain ⟨_, _, h3, -⟩ := runs_bind h2; exact (runs_throw h3).elim
  · obtain ⟨_, t2, h3, h4⟩ := runs_bind h2
    obtain ⟨-, rfl⟩ := runs_pure h3
    simp only [LoadProof.Runs, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h4
    obtain ⟨-, rfl⟩ := h4
    exact find_set_ne _ _ _ _ hne

theorem declare_find {n : String} : ∀ {L : List (String × Efc.Core.Rel)} {s t : Load.St} {u : Unit},
    LoadProof.Runs (Efc.Load.declare L) s u t → n ∉ L.map (·.1) → t.numbers.find n = s.numbers.find n
  | [], s, t, u, h, _ => by simp only [Efc.Load.declare] at h; obtain ⟨-, rfl⟩ := runs_pure h; rfl
  | (m, r) :: L, s, t, u, h, hn => by
    simp only [Efc.Load.declare] at h
    obtain ⟨u1, t1, h1, h2⟩ := runs_bind h
    obtain ⟨p, hp, -⟩ := runs_map h1
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    rw [declare_find h2 hn.2, relation_find hp hn.1]

theorem builtins_outTp {s t : Load.St} {u : Unit} (hok : LoadProof.Ok s) (h : LoadProof.Runs (Efc.Load.declareBuiltins ["_tp"]) s u t)
    (hn : s.numbers.find "_tp" = none) : ∃ p, t.numbers.find "_tp" = some p ∧ t.rels[p]? = some (.rows 1 false) := by
  simp only [Efc.Load.declareBuiltins] at h
  obtain ⟨s', t1, hg, h2⟩ := runs_bind h
  obtain ⟨rfl, rfl⟩ := runs_get hg
  rw [hn] at h2
  simp only [Option.isNone_none, if_true] at h2
  obtain ⟨u1, t2, h3, h4⟩ := runs_bind h2
  obtain ⟨p, hp, -⟩ := runs_map h3
  obtain ⟨-, k1, k2, hok2, -, -⟩ := relation_le hp hok
  obtain ⟨hle, -, -⟩ := declareTests_step h4 hok2
  exact ⟨p, hle.numbers _ _ k1, hle.rels _ _ k2⟩

theorem builtins_other {m : String} {L : List String} {s t : Load.St} {u : Unit} (hok : LoadProof.Ok s)
    (h : LoadProof.Runs (Efc.Load.declareBuiltins (m :: L)) s u t) (hne : "_tp" ≠ m) (hn : s.numbers.find "_tp" = none) :
    ∃ s1 u1, LoadProof.Ok s1 ∧ LoadProof.Runs (Efc.Load.declareBuiltins L) s1 u1 t ∧ s1.numbers.find "_tp" = none := by
  simp only [Efc.Load.declareBuiltins] at h
  obtain ⟨s', t1, hg, h2⟩ := runs_bind h
  obtain ⟨rfl, rfl⟩ := runs_get hg
  split at h2
  · obtain ⟨u1, t2, h3, h4⟩ := runs_bind h2
    obtain ⟨p, hp, -⟩ := runs_map h3
    exact ⟨t2, _, (relation_step hp hok).2.1, h4, by rw [relation_find hp hne]; exact hn⟩
  · obtain ⟨u1, t2, h3, h4⟩ := runs_bind h2
    obtain ⟨-, rfl⟩ := runs_pure h3
    exact ⟨_, _, hok, h4, hn⟩

theorem outTp_unary {s : Source} {l : Efc.Core.Loaded} (h : Checked s l) : Efc.RunCheck.tpArOk l = true := by
  have F := h.facts
  obtain ⟨pg, hcv, hld⟩ := h.load
  have hev : pg.eventDecls.map (·.name) = s.events.map (·.1) := by
    unfold convert at hcv
    simp only [Bind.bind, Except.bind, pure, Except.pure] at hcv
    split at hcv
    · cases hcv
    cases hcv
    simp [List.map_map, Function.comp_def]
  obtain ⟨s0, sf, -, -, hokf, hrels, -, -, -, -, -, -, -, -, -, hgo⟩ := load_full hld
  obtain ⟨hn, -, -⟩ := loadGo_out hgo
  have hR : LoadProof.Runs (Efc.Load.loadGo pg) {} l sf := hgo
  unfold Efc.Load.loadGo at hR
  obtain ⟨os, t1, h1, h2⟩ := runs_bind hR
  obtain ⟨hos, rfl⟩ := runs_lift h1
  obtain ⟨u1, t2, h3, h4⟩ := runs_bind h2
  have hok2 := setOrders_ok h3 ok_init
  obtain ⟨u2, t3, h5, h6⟩ := runs_bind h4
  have hok3 := (declare_step h5 hok2).2.1
  obtain ⟨u3, t4, h7, h8⟩ := runs_bind h6
  have hok4 := (declareBuiltins_step h7 hok3).2.1
  obtain ⟨u4, t5, h9, h10⟩ := runs_bind h8
  obtain ⟨acc, t6, h11, h12⟩ := runs_bind h10
  obtain ⟨⟨exl, secs⟩, t7, h13, h14⟩ := runs_bind h12
  obtain ⟨sg, t8, hg, h15⟩ := runs_bind h14
  obtain ⟨hsg, ht8⟩ := runs_get hg
  subst sg; subst t8
  obtain ⟨-, rfl⟩ := runs_pure h15
  have hst : Step t4 t7 := (declare_step h9).trans ((items_step h11).trans (sectionList_step h13))
  have h0 : t3.numbers.find "_tp" = none := by
    rw [declare_find h5, setOrders_numbers h3]
    · rfl
    · intro hm
      rw [List.map_map] at hm
      have : "_tp" ∈ s.events.map (·.1) := by rw [← hev]; exact hm
      exact F.reserved _ (List.mem_append_left _ (List.mem_append_left _ this)) (by simp)
  obtain ⟨s1, _, k1, k2, k3⟩ := builtins_other hok3 h7 (by decide) h0
  obtain ⟨s2, _, k4, k5, k6⟩ := builtins_other k1 k2 (by decide) k3
  obtain ⟨p, h16, h17⟩ := builtins_outTp k4 k5 k6
  obtain ⟨hle, -, -⟩ := hst hok4
  have h18 := hle.numbers _ _ h16
  have h19 := hle.rels _ _ h17
  unfold Efc.RunCheck.tpArOk
  refine List.all_eq_true.2 fun q _ => ?_
  by_cases hq : l.names[q]? = some "_tp"
  · have hqp : q = p := by
      have a := idxOf_num F.apart hq
      have b := idxOf_num F.apart (n := "_tp") (p := p) (by rw [hn, Array.getElem?_toList]; exact hokf.numName _ _ h18)
      exact a.symm.trans b
    subst hqp
    have : Efc.Check.width l.rels q = some 1 := by
      unfold Efc.Check.width
      rw [hrels, Array.getElem?_toList, h19]
    simp [this]
  · simp [hq]

/-! ### The functions -/

/-- What the numbers of `l` stand for. -/
noncomputable def efNum (sg : Efc.Sig) (l : Efc.Core.Loaded) : Gen.OnLoaded.Numbers where
  fn k := (l.calls.getD k "", ((l.calls[k]?).bind (Efc.Arity.sigArity sg)).getD 0)
  op k := opArity l l.operators[k]?
  dom := ⟨(· < l.calls.length), (· < l.tests.length), (· < l.operators.length)⟩

theorem efNum_of (sg : Efc.Sig) (l : Efc.Core.Loaded) : (⟨(efNum sg l).fn, (efNum sg l).op⟩ : Numbers).Of (Efc.Encode.compiled sg l) := by
  constructor
  · intro k x hk
    simp only [Efc.Encode.compiled, List.getElem?_map, Option.map_eq_some_iff] at hk
    obtain ⟨n, hn, rfl⟩ := hk
    simp only [efNum, List.getD_eq_getElem?_getD, hn, Option.getD_some, Option.bind_some]
  · intro k x hk
    simp only [Efc.Encode.compiled, List.getElem?_map, Option.map_eq_some_iff] at hk
    obtain ⟨op, hn, rfl⟩ := hk
    simp only [efNum, hn]; rfl

theorem efLawful {M : Meaning V} {sg : Efc.Sig} {l : Efc.Core.Loaded} {H : Gen.Host V} (h : Gen.OnLoaded.Ideal.Behaves M H l (efNum sg l)) :
    Lawful H.calls H.funs (efSem M sg l) where
  call f args hf := by
    rw [h.call _ _ hf]
    congr 1
    have := Gen.toVec_map ((efSem M sg l).ιF f) (M.fn (l.calls.getD f.val "")) args.val
    show (if args.val.length = (efSem M sg l).ιF f then some (M.fn (l.calls.getD f.val "") args.val) else none) = _
    rw [← this]
    show _ = ((toVec ((efSem M sg l).ιF f) args.val).bind fun a => some (M.fn (l.calls.getD f.val "") (List.ofFn a)))
    cases toVec ((efSem M sg l).ιF f) args.val <;> rfl
  check f args hf := by
    obtain ⟨b, hb, hiff⟩ := h.check f args hf
    rw [hb]; congr 1
    classical
    refine Bool.eq_iff_iff.2 (hiff.trans (Iff.trans ?_ (@decide_eq_true_iff _ _).symm))
    show _ ↔ ∃ op, l.tests[f.val]? = some op ∧ ∃ x y, args.val = [x, y] ∧ M.fn (opFn op) [x, y] = Vals.of (.int 1)
    constructor
    · rintro ⟨op, x, y, h1, h2, h3⟩; exact ⟨op, h1, x, y, h2, h3⟩
    · rintro ⟨op, h1, x, y, h2, h3⟩; exact ⟨op, x, y, h1, h2, h3⟩
  aggregate f rows X hf hX := by
    refine ((h.returns f rows hf).and (may_of_eq_ok (h.aggregate f rows X hX))).mono fun out ⟨_, hout⟩ r => (hout r).trans ?_
    exact Gen.OnLoaded.aggMeaning_iff M l l.operators[f.val]? X r

theorem efTyped (M : Meaning V) (sg : Efc.Sig) (l : Efc.Core.Loaded) : Typed (efSem M sg l) l := fun p w h => by
  show (Efc.Check.width l.rels p.val).getD 0 = w
  rw [h]; rfl

/-- The functions declared stable are stable. -/
theorem efStable {M : Meaning V} {sg : Efc.Sig} (hM : M.Ok sg) (l : Efc.Core.Loaded) :
    ∃ O : Paper.StabOrder (efSem M sg l).voc, ∀ f ∈ stabOf (Efc.Check.stableOf sg l), Paper.Stable O f := by
  obtain ⟨le, htr, hfin, hst⟩ := hM.strict
  refine ⟨⟨le, htr, hfin⟩, fun f hf a => ?_⟩
  simp only [stabOf, Set.mem_setOf_eq, Efc.Check.stableOf] at hf
  split at hf
  · rename_i g hg
    split at hf
    · rename_i fn hfn
      have har : (efSem M sg l).ιF f = fn.arity := by
        show ((l.calls[f.val]?).bind _).getD 0 = _
        rw [hg]; simp [Efc.Arity.sigArity, hfn]
      obtain ⟨x, hx, hle⟩ := hst g fn hfn hf (List.ofFn a) (by rw [List.length_ofFn]; exact har)
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
      refine ⟨k, ?_⟩
      show le (M.fn (l.calls.getD f.val "") (List.ofFn a)) (a k)
      rw [List.getD_eq_getElem?_getD, hg]; exact hle
    · cases hf
  · cases hf

/-! ### The log and the output -/

section
variable {M : Meaning V} {E : Finset (String × ℕ)} {s : Source} {l : Efc.Core.Loaded} {T : Type} {table : ℕ → table.Table V T}
  {prog : engine.Program V} {kinds : List (eval.Relation V T)} {ws : List (U32 × U64 × Option U64)} {S : Sem V} {A : EFNames V}
  {s0 sf : Load.St} (F : Facts s l) (H : Made M S A (EvOf s l) s.items s0 sf l table prog kinds ws) (hn : l.names = sf.names.toList)

/-- The value of `_tp`. -/
def tpv : Ext.Place → V := fun a => Vals.of (Efc.EF.domToEf (.int a.2.1))

include H hn in
theorem Made.name_of {n : String} (h : EvN (EvOf s l) sf n) : l.names[(A.rel n).val]? = some n := by
  obtain ⟨-, p, hp⟩ := h
  rw [(u32_some (H.nums.agree.rel n p hp)).1, hn, Array.getElem?_toList]
  exact H.nums.ok.numName n p hp

include F H hn in
/-- An event of the log is no comparison. -/
theorem Made.cmp_not {op : Efc.EF.Cmp} {p : ℕ} (hc : CmpIs sf op p) {n : String} (h : l.names[(A.cmp op).val]? = some n)
    (he : Efc.Arity.isEvent (sig s) n = true ∨ (n = "_tp" ∧ l.builtins.2.2 = true)) : False := by
  obtain ⟨f, hf⟩ := H.cmps op p hc
  rw [(u32_some (H.nums.agree.cmp op p hc)).1] at h
  obtain ⟨⟨w, sp, hr⟩, -⟩ := inputs_of F.inputs h he
  rw [hf] at hr; cases hr

include F H hn in
/-- **The events that the program gets are those of the file's enforcer.** -/
theorem Made.events_is {D : DB (voc M E).toSignature} {De : Set (U32 × List V)} (hD : ∀ ev ∈ D, IsEvent (sig s) ev.e.1.1 ev.e.1.2)
    (hDe : ∀ x, x ∈ De → ∃ ev ∈ D, Gen.OnLoaded.Is M E l ev x)
    (hrd : ∀ ev ∈ D, ∀ x, Gen.OnLoaded.Is M E l ev x → Gen.rd l ev.e.1.1 → x ∈ De) (N : Ext.Place) :
    EventsIs M S A (EvOf s l) sf ((fun ev => (ev.e.1.1, ev.args)) '' D ∪ {("_tp", [Vals.of (.int N.2.1)])})
      (De ∪ fixedEvents (readback S l prog kinds ws tpv) N) := by
  have hnotTp : "_tp" ∉ s.events.map (·.1) := fun h =>
    F.reserved _ (List.mem_append_left _ (List.mem_append_left _ h)) (by simp)
  have hie : ∀ ev ∈ D, Efc.Arity.isEvent (sig s) ev.e.1.1 = true := fun ev hev => by
    obtain ⟨q, hq, -⟩ := Gen.isEvent_pred F.builtins (hD ev hev); exact Gen.OnLoaded.isEvent_iff.2 ⟨q, hq⟩
  constructor
  · intro n hN r
    have hnm := H.name_of hn hN
    obtain ⟨hEv, p, hp⟩ := id hN
    have hfx := H.fixed_none (tpv := tpv) (.inl hEv) hp
    constructor
    · rintro (h | h | h)
      · obtain ⟨ev, hev, h1, h2⟩ := hDe _ h
        rw [hnm] at h1
        exact .inl ⟨ev, hev, Prod.ext (Option.some.inj h1).symm h2⟩
      · have h : r ∈ (readback S l prog kinds ws tpv).fixed (A.rel n) := h
        rw [hfx] at h; exact h.elim
      · obtain ⟨-, h2, h3⟩ : l.builtins.2.2 = true ∧ l.names[(A.rel n).val]? = some "_tp" ∧ r = [tpv N] := h
        rw [hnm] at h2; cases h2
        exact .inr (by rw [h3]; rfl)
    · rintro (⟨ev, hev, h⟩ | h)
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine .inl (hrd ev hev _ ⟨hnm, rfl⟩ ?_)
        have hres := fun (m : String) (hm : m ∈ ["tp", "ts", "_tp", "tick", "~tp"]) (he : ev.e.1.1 = m) (h : ev.e.1.1 ∈ s.events.map (·.1)) =>
          F.reserved _ (List.mem_append_left _ (List.mem_append_left _ h)) (he ▸ hm)
        rcases mem_eventNames.1 hEv with h | ⟨h, hb⟩ | ⟨h, hb⟩ | ⟨h, hb⟩
        · exact ⟨fun he => (hres "tp" (by simp) he h).elim, fun he => (hres "ts" (by simp) he h).elim⟩
        · exact ⟨fun _ => hb, fun he => by rw [h] at he; exact absurd he (by decide)⟩
        · exact ⟨fun he => (by rw [h] at he; exact absurd he (by decide)), fun _ => hb⟩
        · exact ⟨fun he => (by rw [h] at he; exact absurd he (by decide)), fun he => (by rw [h] at he; exact absurd he (by decide))⟩
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rcases mem_eventNames.1 hEv with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hb⟩
        · exact (hnotTp h).elim
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact .inr (.inr ⟨hb, hnm, rfl⟩)
  · intro op p hc a b
    rw [← H.fixed_cmp (tpv := tpv) hc a b]
    constructor
    · rintro (h | h | h)
      · obtain ⟨ev, hev, h1, -⟩ := hDe _ h
        exact (H.cmp_not F hn hc h1 (.inl (hie ev hev))).elim
      · exact h
      · obtain ⟨h1, h2, -⟩ : l.builtins.2.2 = true ∧ l.names[(A.cmp op).val]? = some "_tp" ∧ [a, b] = [tpv N] := h
        exact (H.cmp_not F hn hc h2 (.inr ⟨rfl, h1⟩)).elim
    · intro h; exact .inr (.inl h)

include H hn in
/-- The output shows the same events. -/
theorem Made.shown_eq {Cs : Set (Fact V)} {Ce : Set (REv S.voc)} (h : FactsIs S A (EvOf s l) sf Cs Ce) {ok : Efc.Enftype → Bool}
    (hok : ok Efc.Enftype.obs = false) :
    (shown M E (allowed M E (sigOf s) ok) Cs).1 = (Gen.OnLoaded.visible M E l (allowed M E (sig s) ok) Ce).1 := by
  ext ev
  show (ev.e ∈ allowed M E (sigOf s) ok ∧ (ev.e.1.1, ev.args) ∈ Cs) ↔
    ev.e ∈ allowed M E (sig s) ok ∧ hidden ev.e.1.1 = false ∧ ∃ x ∈ Ce, Gen.OnLoaded.Is M E l ev x
  rw [allowed_sig M E s hok]
  refine and_congr_right fun ha => ?_
  constructor
  · intro hc
    exact ⟨(allowed_name ha).1, _, (H.fact_mem h (h.ev _ hc) _).2 hc, H.name_of hn (h.ev _ hc), rfl⟩
  · rintro ⟨-, x, hx, h1, h2⟩
    rw [h.eq] at hx
    obtain ⟨⟨n, r⟩, hc, rfl⟩ := hx
    have h3 := H.name_of hn (h.ev _ hc)
    have h1 : l.names[(A.rel n).val]? = some ev.e.1.1 := h1
    rw [h3] at h1
    obtain rfl := Option.some.inj h1
    have h2 : ev.args = r := h2
    rw [h2]; exact hc

/-! ### Algorithm 1 -/

variable {inN : ℕ → Set (U32 × List V)} {Cau Sup : Set U32}

section
variable {Sig : Signature} {Cs Ss : Set Sig.ℰ} {F : Enforcer Sig Cs Ss} {st st' : F.𝒮} {σ : Trace Sig} {t : ℕ} {ts : List ℕ}

theorem pro_none (h : F.ν st σ t = (st', none)) : F.proLoop (t :: ts) (st, σ) = F.proLoop ts (st', σ) := by
  simp only [proLoop, h]

theorem pro_some {C : DBOf Sig Cs} (h : F.ν st σ t = (st', some C)) :
    F.proLoop (t :: ts) (st, σ) = (σ.snoc? t C.1).bind fun σ' => F.proLoop ts (st', σ') := by
  simp only [proLoop, h]

theorem iter_mu {ρ : Trace Sig} {i : ℕ} {C : DBOf Sig Cs} {N : DBOf Sig Ss} (h : F.μ st σ (ρ.τ i) (ρ.D i) = (st', C, N)) :
    F.iter ρ i (st, σ) = (σ.snoc? (ρ.τ i) ((ρ.D i \ N.1) ∪ C.1)).bind fun σ' => F.proLoop (proRange ρ i) (st', σ') := by
  simp only [Enforcer.iter, h]
end

/-- Algorithm 1 with the program by numbers. -/
noncomputable abbrev byNum (M : Meaning V) (E : Finset (String × ℕ)) (s : Source) (l : Efc.Core.Loaded) {S : Sem V}
    (inN : ℕ → Set (U32 × List V)) (X : Ext.XProgram S.voc) (Cau Sup : Set U32) :
    Enforcer (voc M E).toSignature (Causable M E (sig s)) (Suppressable M E (sig s)) :=
  Gen.OnLoaded.Loop.ideal M E (sig s) l inN X Cau Sup

theorem byNum_none {X : Ext.XProgram S.voc} : ∀ (ts : List ℕ) (σ : Trace (voc M E).toSignature) (b : Option (Ext.XState S.voc × ℕ))
    (σ' : Trace (voc M E).toSignature), (byNum M E s l inN X Cau Sup).proLoop ts ((none : Option (Ext.XState S.voc × ℕ)), σ) = some (b, σ') → b = none
  | [], σ, b, σ', h => by cases h; rfl
  | t :: ts, σ, b, σ', h => by
    rw [pro_none (F := byNum M E s l inN X Cau Sup) (st := (none : Option (Ext.XState S.voc × ℕ)))
      (st' := (none : Option (Ext.XState S.voc × ℕ))) rfl] at h
    exact byNum_none ts σ b σ' h

section
variable {X : Ext.XProgram S.voc} {e e1 : Ext.XState S.voc} {j : ℕ} {σ : Trace (voc M E).toSignature} {t : ℕ}
  {Ce Ne : Set (REv S.voc)} {a a1 : EState M} {C N : Set (Fact V)} {D : DB (voc M E).toSignature}

theorem num_nu0 (h : Ext.nu X e σ.len t (fixedEvents X (true, σ.len, t)) = none) :
    (byNum M E s l inN X Cau Sup).ν (some (e, j) : Option (Ext.XState S.voc × ℕ)) σ t = ((none : Option (Ext.XState S.voc × ℕ)), none) := by
  simp only [byNum, Gen.OnLoaded.Loop.ideal, h]
  try rfl
theorem num_nu1 (h : Ext.nu X e σ.len t (fixedEvents X (true, σ.len, t)) = some (e1, none)) :
    (byNum M E s l inN X Cau Sup).ν (some (e, j) : Option (Ext.XState S.voc × ℕ)) σ t = ((some (e1, j) : Option (Ext.XState S.voc × ℕ)), none) := by
  simp only [byNum, Gen.OnLoaded.Loop.ideal, h]
  try rfl
theorem num_nu2 (h : Ext.nu X e σ.len t (fixedEvents X (true, σ.len, t)) = some (e1, some (Ce, Ne))) (hC : REv.InDB Ce Cau) :
    (byNum M E s l inN X Cau Sup).ν (some (e, j) : Option (Ext.XState S.voc × ℕ)) σ t =
      ((some (e1, j) : Option (Ext.XState S.voc × ℕ)), some (Gen.OnLoaded.visible M E l _ Ce)) := by
  simp only [byNum, Gen.OnLoaded.Loop.ideal, h, if_pos hC]
  try rfl
theorem num_nu3 (h : Ext.nu X e σ.len t (fixedEvents X (true, σ.len, t)) = some (e1, some (Ce, Ne))) (hC : ¬ REv.InDB Ce Cau) :
    (byNum M E s l inN X Cau Sup).ν (some (e, j) : Option (Ext.XState S.voc × ℕ)) σ t = ((none : Option (Ext.XState S.voc × ℕ)), none) := by
  simp only [byNum, Gen.OnLoaded.Loop.ideal, h, if_neg hC]
  try rfl
theorem num_mu0 (h : Ext.mu X e σ.len t (inN j ∪ fixedEvents X (false, σ.len, t)) = none) :
    (byNum M E s l inN X Cau Sup).μ (some (e, j) : Option (Ext.XState S.voc × ℕ)) σ t D =
      ((none : Option (Ext.XState S.voc × ℕ)), Gen.OnLoaded.visible M E l _ ∅, Gen.OnLoaded.visible M E l _ ∅) := by
  simp only [byNum, Gen.OnLoaded.Loop.ideal, h]
  try rfl
theorem num_mu1 (h : Ext.mu X e σ.len t (inN j ∪ fixedEvents X (false, σ.len, t)) = some (e1, Ce, Ne)) (hC : REv.InDB Ce Cau ∧ REv.InDB Ne Sup) :
    (byNum M E s l inN X Cau Sup).μ (some (e, j) : Option (Ext.XState S.voc × ℕ)) σ t D =
      ((some (e1, j + 1) : Option (Ext.XState S.voc × ℕ)), Gen.OnLoaded.visible M E l _ Ce, Gen.OnLoaded.visible M E l _ Ne) := by
  simp only [byNum, Gen.OnLoaded.Loop.ideal, h, if_pos hC]
  try rfl
theorem num_mu2 (h : Ext.mu X e σ.len t (inN j ∪ fixedEvents X (false, σ.len, t)) = some (e1, Ce, Ne)) (hC : ¬ (REv.InDB Ce Cau ∧ REv.InDB Ne Sup)) :
    (byNum M E s l inN X Cau Sup).μ (some (e, j) : Option (Ext.XState S.voc × ℕ)) σ t D =
      ((none : Option (Ext.XState S.voc × ℕ)), Gen.OnLoaded.visible M E l _ ∅, Gen.OnLoaded.visible M E l _ ∅) := by
  simp only [byNum, Gen.OnLoaded.Loop.ideal, h, if_neg hC]
  try rfl

theorem name_nu {o : Option (Set (Fact V))} (h : Ef.nu M s.items a σ.len t = some (a1, o)) :
    (efEnforcer M E s).ν (some a : Option (EState M)) σ t = ((some a1 : Option (EState M)), o.map (shown M E _)) := by
  simp only [efEnforcer, Option.bind_some, h]
theorem name_mu (h : Ef.mu M s.items a σ.len t ((fun ev => (ev.e.1.1, ev.args)) '' D) = some (a1, C, N)) :
    (efEnforcer M E s).μ (some a : Option (EState M)) σ t D = ((some a1 : Option (EState M)), shown M E _ C, shown M E _ N) := by
  simp only [efEnforcer, Option.bind_some, h]
end

include F H hn in
theorem Made.pro_ef (hS : List.Forall₂ (SecIn M S A (EvOf s l) s.items sf (readback S l prog kinds ws tpv)) (Ef.sections s.items)
      (readback S l prog kinds ws tpv).prog.sections) :
    ∀ (ts : List ℕ) (a : EState M) (e : Ext.XState S.voc) (j : ℕ) (σ : Trace (voc M E).toSignature) (b' : Ext.XState S.voc × ℕ)
      (σ' : Trace (voc M E).toSignature), StateIsN M S A (EvOf s l) s.items sf (readback S l prog kinds ws tpv) a e →
      (byNum M E s l inN (readback S l prog kinds ws tpv) Cau Sup).proLoop ts ((some (e, j) : Option (Ext.XState S.voc × ℕ)), σ) =
        some ((some b' : Option (Ext.XState S.voc × ℕ)), σ') →
      ∃ a', (efEnforcer M E s).proLoop ts ((some a : Option (EState M)), σ) = some ((some a' : Option (EState M)), σ') ∧
        StateIsN M S A (EvOf s l) s.items sf (readback S l prog kinds ws tpv) a' b'.1 := by
  intro ts
  induction ts with
  | nil =>
    intro a e j σ b' σ' h hr
    have hr : some ((some (e, j) : Option (Ext.XState S.voc × ℕ)), σ) = some (some b', σ') := hr
    cases hr; exact ⟨a, rfl, h⟩
  | cons t ts ih =>
    intro a e j σ b' σ' h hr
    have hev : EventsIs M S A (EvOf s l) sf (∅ ∪ {("_tp", [Vals.of (.int σ.len)])}) (fixedEvents (readback S l prog kinds ws tpv) (true, σ.len, t)) := by
      have := H.events_is (E := E) F hn (D := ∅) (De := ∅) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim) (true, σ.len, t)
      rw [Set.image_empty] at this
      exact (congrArg (EventsIs M S A (EvOf s l) sf _) (Set.empty_union (fixedEvents (readback S l prog kinds ws tpv) (true, σ.len, t)))).mp this
    have hnu := H.nu_rel (n := σ.len) (τ := t) rfl hS h hev
    cases h2 : Ext.nu (readback S l prog kinds ws tpv) e σ.len t (fixedEvents (readback S l prog kinds ws tpv) (true, σ.len, t)) with
    | none => rw [pro_none (num_nu0 h2)] at hr; cases byNum_none _ _ _ _ hr
    | some y =>
      cases h1 : Ef.nu M s.items a σ.len t with
      | none => rw [h1, h2] at hnu; cases hnu
      | some x =>
        rw [h1, h2] at hnu
        obtain ⟨a1, C⟩ := x
        obtain ⟨e1, C2⟩ := y
        cases hnu with
        | some hxy =>
        obtain ⟨h3, h4⟩ := hxy
        cases C2 with
        | none =>
          cases C with
          | some => cases h4
          | none =>
            rw [pro_none (num_nu1 h2)] at hr
            obtain ⟨a', h5, h6⟩ := ih a1 e1 j σ b' σ' h3 hr
            exact ⟨a', by rw [pro_none (name_nu h1)]; exact h5, h6⟩
        | some C2 =>
          cases C with
          | none => cases h4
          | some C =>
            obtain ⟨Ce, Ne⟩ := C2
            cases h4 with
            | some hC =>
            by_cases hin : REv.InDB Ce Cau
            · rw [pro_some (num_nu2 h2 hin)] at hr
              obtain ⟨σ1, h7, h8⟩ := Option.bind_eq_some_iff.1 hr
              obtain ⟨a', h5, h6⟩ := ih a1 e1 j σ1 b' σ' h3 h8
              refine ⟨a', ?_, h6⟩
              rw [pro_some (name_nu h1), H.shown_eq hn hC rfl, h7]
              exact h5
            · rw [pro_none (num_nu3 h2 hin)] at hr; cases byNum_none _ _ _ _ hr

include F H hn in
/-- **Algorithm 1 gives the same trace by names and by numbers.** -/
theorem Made.run_ef (hS : List.Forall₂ (SecIn M S A (EvOf s l) s.items sf (readback S l prog kinds ws tpv)) (Ef.sections s.items)
      (readback S l prog kinds ws tpv).prog.sections) {ρ : Trace (voc M E).toSignature}
    (hρ : ∀ i, ∀ ev ∈ ρ.D i, IsEvent (sig s) ev.e.1.1 ev.e.1.2)
    (hin : ∀ i x, x ∈ inN i → ∃ ev ∈ ρ.D i, Gen.OnLoaded.Is M E l ev x)
    (hrd : ∀ i, ∀ ev ∈ ρ.D i, ∀ x, Gen.OnLoaded.Is M E l ev x → Gen.rd l ev.e.1.1 → x ∈ inN i)
    (hrun : ∀ k, ∃ xs σ, (byNum M E s l inN (readback S l prog kinds ws tpv) Cau Sup).run ρ k =
      some ((some (xs, k) : Option (Ext.XState S.voc × ℕ)), σ)) :
    ∀ (k : ℕ) (xs : Ext.XState S.voc) (σ : Trace (voc M E).toSignature),
      (byNum M E s l inN (readback S l prog kinds ws tpv) Cau Sup).run ρ k = some ((some (xs, k) : Option (Ext.XState S.voc × ℕ)), σ) →
      ∃ a : EState M, (efEnforcer M E s).run ρ k = some ((some a : Option (EState M)), σ) ∧
        StateIsN M S A (EvOf s l) s.items sf (readback S l prog kinds ws tpv) a xs := by
  intro k
  induction k with
  | zero =>
    intro xs σ h
    have h : some ((some ((⟨fun _ => ∅, ∅⟩ : Ext.XState S.voc), 0) : Option (Ext.XState S.voc × ℕ)), Trace.empty) = some (some (xs, 0), σ) := h
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨(fun _ => ∅, ∅), rfl, ?_⟩
    first
      | exact ⟨fun _ _ _ _ _ _ _ => rfl, fun _ h => h.elim, fun _ h => h.elim⟩
      | exact ⟨fun _ _ _ _ _ _ _ => rfl, ⟨fun _ h => h.elim, fun _ h => h.elim⟩⟩
  | succ k ih =>
    intro xs σ h
    obtain ⟨xs0, σ0, h0⟩ := hrun k
    obtain ⟨a0, h1, h2⟩ := ih xs0 σ0 h0
    rw [Enforcer.run, h0] at h
    replace h : (byNum M E s l inN (readback S l prog kinds ws tpv) Cau Sup).iter ρ k
      ((some (xs0, k) : Option (Ext.XState S.voc × ℕ)), σ0) = some ((some (xs, k + 1) : Option (Ext.XState S.voc × ℕ)), σ) := h
    have hs : (efEnforcer M E s).run ρ (k + 1) = (efEnforcer M E s).iter ρ k ((some a0 : Option (EState M)), σ0) := by
      rw [Enforcer.run, h1]; rfl
    rw [hs]
    have hmu := H.mu_rel (n := σ0.len) (τ := ρ.τ k) rfl hS h2 (H.events_is F hn (hρ k) (hin k) (hrd k) σ0.len)
    cases h4 : Ext.mu (readback S l prog kinds ws tpv) xs0 σ0.len (ρ.τ k) (inN k ∪ fixedEvents (readback S l prog kinds ws tpv) (false, σ0.len, (ρ.τ k))) with
    | none =>
      rw [iter_mu (num_mu0 h4)] at h
      obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
      cases byNum_none _ _ _ _ h
    | some y =>
      cases h3 : Ef.mu M s.items a0 σ0.len (ρ.τ k) ((fun ev => (ev.e.1.1, ev.args)) '' ρ.D k) with
      | none => rw [h3] at hmu; erw [h4] at hmu; cases hmu
      | some x =>
        rw [h3] at hmu; erw [h4] at hmu
        obtain ⟨a1, C1, N1⟩ := x
        obtain ⟨e1, C2, N2⟩ := y
        cases hmu with
        | some hxy =>
        by_cases hdb : REv.InDB C2 Cau ∧ REv.InDB N2 Sup
        · rw [iter_mu (num_mu1 h4 hdb)] at h
          obtain ⟨σ1, h5, h6⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨a', h7, h8⟩ := H.pro_ef F hn hS _ a1 e1 (k + 1) σ1 _ σ hxy.state h6
          refine ⟨a', ?_, h8⟩
          rw [iter_mu (name_mu h3), H.shown_eq hn hxy.caused rfl, H.shown_eq hn hxy.suppressed rfl, h5]
          exact h7
        · rw [iter_mu (num_mu2 h4 hdb)] at h
          obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
          cases byNum_none _ _ _ _ h

end

end EnfflashVerified.Gen.Ef.EfProof
