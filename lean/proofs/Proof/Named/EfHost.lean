/-
  **The functions and the numbers of a file**: what the numbers of the program stand for (`efNum`), that the functions of the
  host compute them (`efLawful`), and that `_tp` has one column (`outTp_unary`).
-/
import Proof.Named.EfMade
import Proof.Named.EfSig
import Proof.Named.IdealHost

namespace EnfflashVerified.Gen.Ef.EfProof
open Named Efc.EF.Src Efc.EfLoad EfRead Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore LoadProof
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
def efNum (sg : Efc.Sig) (l : Efc.Core.Loaded) : Gen.OnLoaded.Numbers where
  fn k := (l.calls.getD k "", ((l.calls[k]?).bind (Efc.Arity.sigArity sg)).getD 0)
  op k := opAr l k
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
    simp only [efNum, opAr, hn]; rfl

theorem efLawful {M : Meaning V} {sg : Efc.Sig} {l : Efc.Core.Loaded} {H : Gen.Host V} (h : Gen.OnLoaded.Ideal.Behaves M H l (efNum sg l)) :
    Lawful H.calls H.funs (efSem M sg l) where
  call f args hf := h.call _ _ hf
  check f args hf := by
    obtain ⟨b, hb, hiff⟩ := h.check f args hf
    rw [hb]; congr 1
    classical
    refine Bool.eq_iff_iff.2 (hiff.trans (Iff.trans ?_ (@decide_eq_true_iff _ _).symm))
    show _ ↔ ∃ op, l.tests[f.val]? = some op ∧ ∃ x y, args.val = [x, y] ∧ M.fn (opFn op) [x, y] = Vals.of (.int 1)
    constructor
    · rintro ⟨op, x, y, h1, h2, h3⟩; exact ⟨op, h1, x, y, h2, h3⟩
    · rintro ⟨op, h1, x, y, h2, h3⟩; exact ⟨op, x, y, h1, h2, h3⟩
  aggregate f rows hf hr := by
    refine ((h.returns f rows hf).and (may_of_eq_ok (h.aggregate f rows hr))).mono fun out ⟨_, hout⟩ r => (hout r).trans ?_
    show _ ↔ r ∈ opVal M l f.val (opAr l f.val).2 _
    unfold opVal
    cases l.operators[f.val]? with
    | none => simp
    | some op =>
      simp only [Option.some.injEq, exists_eq_left', Finset.mem_filter]
      exact Iff.rfl
  width f X _ w hw := by
    have hw : w ∈ opVal M l f.val (opAr l f.val).2 X := hw
    unfold opVal at hw
    split at hw
    · exact (Finset.mem_filter.1 hw).2
    · cases hw

theorem efTyped (M : Meaning V) (sg : Efc.Sig) (l : Efc.Core.Loaded) : Typed (efSem M sg l) l := fun p w h => by
  show (Efc.Check.width l.rels p.val).getD 0 = w
  rw [h]; rfl

/-- The functions declared stable are stable. -/
theorem efStable {M : Meaning V} {sg : Efc.Sig} (hM : M.Ok sg) (l : Efc.Core.Loaded) :
    ∃ O : Paper.StabOrder (efSem M sg l).voc, ∀ f ∈ stabOf (Efc.Check.stableOf sg l), Paper.Stable O f := by
  obtain ⟨le, htr, hfin, hst⟩ := hM.strict
  refine ⟨⟨le, htr, hfin⟩, fun f hf a ha => ?_⟩
  simp only [stabOf, Set.mem_setOf_eq, Efc.Check.stableOf] at hf
  split at hf
  · rename_i g hg
    split at hf
    · rename_i fn hfn
      have har : (efSem M sg l).ιF f = fn.arity := by
        show ((l.calls[f.val]?).bind _).getD 0 = _
        rw [hg]; simp [Efc.Arity.sigArity, hfn]
      obtain ⟨x, hx, hle⟩ := hst g fn hfn hf a (ha.trans har)
      refine ⟨x, hx, ?_⟩
      show le (M.fn (l.calls.getD f.val "") a) x
      rw [List.getD_eq_getElem?_getD, hg]; exact hle
    · cases hf
  · cases hf

end EnfflashVerified.Gen.Ef.EfProof
