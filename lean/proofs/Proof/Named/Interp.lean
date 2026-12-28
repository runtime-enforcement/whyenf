/-
  **The user's functions, by name and by number** (lemma 2 of the plan): the interpretation
  `interpOf M l` and the numbers `numOf` give the program the semantics that `Meaning` says
  (`semOf`), with the properties that the end theorem asks (`interpOk`), computed by functions that
  behave as `Ideal.Behaves` says (`lawful_of`).
-/
import Proof.Named.Translate
import Proof.Named.IdealHost
import Proof.NamesOf

namespace EnfflashVerified.Gen.OnLoaded
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer Str)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Named Aeneas Aeneas.Std EnfflashCore Efc
open EnfflashVerified.EfNew (Trace runA proLoop proRange iter)

variable {V : Type} [Vals V]

/-- The interpretation of the names that `M` gives. -/
def interpOf (M : Meaning V) : Interp V where
  fn := M.fn
  cmp op x y := M.fn (opFn op) [x, y] = Vals.of (.int 1)
  agg := M.agg

/-- What the numbers of the program stand for. -/
def numOf (sg : Sig) (f0 : TyFormula) (o : Fragment.Out) : Numbers where
  fn k := (Arity.fnName sg o.sf k, Arity.fnOf sg f0 o.sf o.l k)
  op k := opArity o.l o.l.operators[k]?
  dom := ⟨(· < o.l.calls.length), (· < o.l.tests.length), (· < o.l.operators.length)⟩

section
variable {sg : Sig} {f0 : TyFormula} {o : Fragment.Out} {M : Meaning V} {E : Finset (String × ℕ)}

/-- The operator `op` of the program gives what `M` gives. -/
theorem agg_voc {k : U32} {op : Core.Operator} {a : ℕ × ℕ} (hk : o.l.operators[k.val]? = some op)
    (ha : (semOf sg f0 o (interpOf M)).ι' k = a) (m : ℕ) (X : Multiset (List V)) (y : List V) :
    y ∈ (voc M E).ωhat (op, a) m X ↔ y ∈ (semOf sg f0 o (interpOf M)).ωhat k m X := by
  subst ha
  show _ ∈ (M.agg op (opArity o.l o.l.operators[k.val]?).1 m X).filter _ ↔ _ ∈ opMeaning o.l (interpOf M) o.l.operators[k.val]? m X
  rw [hk]; rfl

/-- **What the end theorem asks of the interpretation.** -/
theorem interpOk (hM : M.Ok sg) : InterpOk sg (interpOf M) where
  eq := hM.eq
  cmp _ _ _ := Iff.rfl
  stable := hM.strict

/-- Unbounded numbers of time-points are ordered. -/
theorem tpOrd_int {M : Meaning V} (hM : M.Geq) {Voc : Vocabulary} {X : EnfflashCore.Ext.XProgram Voc} {Cau Sup : Set Voc.ℰ}
    {Adm : Trace Voc.toSignature → Prop} :
    TpOrd X Cau Sup (fun a => Vals.of (EF.domToEf (.int a.2.1))) (fun x y => M.fn "geq" [x, y] = Vals.of (.int 1)) Adm := by
  intro ρ hρ _ hall a b _ h
  have ha := (Trace.tabs_at X Cau Sup hρ hall a).2
  have hb := (Trace.tabs_at X Cau Sup hρ hall b).2
  have := hM _ _ h
  have ha' : (Trace.plI X Cau Sup hρ hall a).2.1 = a := ha
  have hb' : (Trace.plI X Cau Sup hρ hall b).2.1 = b := hb
  omega

theorem num_ofOk (hP : FnParts sg f0 o) (hM : M.Ok sg) (hcalls : Sizes.callsOk sg o.l = true) :
    (numOf sg f0 o).Of M o.l where
  fn k n hk := by
    have hk' := hk
    rw [hP.calls] at hk
    have hnum := hP.nums n k (List.mk_mem_zipIdx_iff_getElem?.2 hk)
    unfold Sizes.callsOk at hcalls
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hcalls n (List.mem_of_getElem? hk'))
    obtain ⟨fn, hfn, rfl⟩ := sigArity_some ha
    have hg := (mem_sigFuns hfn).1
    show (Arity.fnName sg o.sf k, Arity.fnOf sg f0 o.sf o.l k) = _
    rw [← hnum, fnName_fnNum hg, hP.fn (sig_claim hg ha), hM.arity n fn hfn]
  opOf k op h := by
    show opArity o.l o.l.operators[k]? = _
    rw [h]; rfl
  op p k args groups vars c hd := by
    have hlt := hP.aggs p k args groups vars c hd
    show opArity o.l o.l.operators[k]? = _
    rw [List.getElem?_eq_getElem hlt]
    apply opArity_some hP
    unfold Arity.opClaims
    exact List.mem_filterMap.2 ⟨_, hd, by simp [List.getElem?_eq_getElem hlt]⟩

/-- **The functions are lawful.** -/
theorem lawful_of {H : Host V} (h : Ideal.Behaves M H o.l (numOf sg f0 o)) :
    Lawful H.calls H.funs (semOf sg f0 o (interpOf M)) where
  call f args hd := h.call _ _ hd
  check f args hd := by
    obtain ⟨b, hb, hiff⟩ := h.check f args hd
    rw [hb]; congr 1
    classical
    refine Bool.eq_iff_iff.2 (hiff.trans (Iff.trans ?_ (@decide_eq_true_iff _ _).symm))
    show _ ↔ ∃ op, o.l.tests[f.val]? = some op ∧ ∃ x y, args.val = [x, y] ∧ M.fn (opFn op) [x, y] = Vals.of (.int 1)
    constructor
    · rintro ⟨op, x, y, h1, h2, h3⟩; exact ⟨op, h1, x, y, h2, h3⟩
    · rintro ⟨op, h1, x, y, h2, h3⟩; exact ⟨op, x, y, h1, h2, h3⟩
  aggregate f rows hd hX := by
    refine ((h.returns f rows hd).and (may_of_eq_ok (h.aggregate f rows hX))).mono fun out ⟨_, hout⟩ r => (hout r).trans ?_
    show (∃ op, o.l.operators[f.val]? = some op ∧ r ∈ M.agg op (opArity o.l o.l.operators[f.val]?).1 (opArity o.l o.l.operators[f.val]?).2 _ ∧
      r.length = (opArity o.l o.l.operators[f.val]?).2) ↔ r ∈ opMeaning o.l (interpOf M) o.l.operators[f.val]? (opArity o.l o.l.operators[f.val]?).2 _
    cases o.l.operators[f.val]? with
    | none => simp [opMeaning]
    | some op => simp [opMeaning, interpOf, opArity]
  width f X _ w hw := by
    change w ∈ opMeaning o.l (interpOf M) o.l.operators[f.val]? (opArity o.l o.l.operators[f.val]?).2 X at hw
    show w.length = (opArity o.l o.l.operators[f.val]?).2
    revert hw
    cases o.l.operators[f.val]? with
    | none => simp [opMeaning]
    | some op => exact fun hw => (Finset.mem_filter.1 hw).2

/-- **The numbering of the formula's names gives them their meaning.** -/
theorem numOk_of {N : Names String V} (hN : NamesOk sg f0 o (interpOf M) N) (hM : M.Ok sg)
    (hlet : ∀ q ∈ F.letArs f0, (semOf sg f0 o (interpOf M)).ι (N.ev q.1) = q.2)
    (hE : ∀ e n, (.ev e n ∈ items f0 ∨ .letd e n ∈ items f0) → (e, n) ∈ E) :
    NumOk M E (semOf sg f0 o (interpOf M)) N (items f0) where
  dom := hN.dom
  ev e n h := hE e n (.inl h)
  letd e n h := ⟨hE e n (.inr h), hlet (e, n) (items_known f0 _ h).2⟩
  fn g h := by
    obtain ⟨fn, hfn, h1, h2⟩ := hN.fn g (items_known f0 _ h)
    exact ⟨by rw [hM.arity g fn hfn]; exact h1, h2⟩
  agg op h := by
    obtain ⟨h1, h2⟩ := hN.agg op (items_known f0 _ h)
    exact fun X _ y => agg_voc h1 h2 _ X y
  top op n m h := by
    obtain ⟨h1, h2⟩ := hN.top op n m (items_known f0 _ h)
    exact fun X _ y => agg_voc h1 h2 _ X y

end

end EnfflashVerified.Gen.OnLoaded
