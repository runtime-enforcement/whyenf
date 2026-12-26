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
open Named Paper Aeneas Aeneas.Std EnfflashCore Efc

variable {V : Type} [Vals V]

open Classical in
/-- The interpretation of the names that `M` gives, with the arities of the operators in `l`. -/
noncomputable def interpOf (M : Meaning V) (l : Core.Loaded) : Interp V where
  fn := M.fn
  cmp op x y := M.fn (opFn op) [x, y] = Vals.of (.int 1)
  agg op L := if h : ∃ X : Multiset (Fin (Arity.opOf l op).1 → V), X.map List.ofFn = L then
    (M.agg op _ (Arity.opOf l op).2 h.choose).image List.ofFn else ∅

/-- What the numbers of the program stand for. -/
def numOf (sg : Sig) (f0 : TyFormula) (o : Fragment.Out) : Numbers where
  fn k := (Arity.fnName sg o.sf k, Arity.fnOf sg f0 o.sf o.l k)
  op k := opArity o.l o.l.operators[k]?
  dom := ⟨(· < o.l.calls.length), (· < o.l.tests.length), (· < o.l.operators.length)⟩

theorem opMeaning_interp (M : Meaning V) (l : Core.Loaded) (op : Core.Operator) (X : Multiset (Fin (Arity.opOf l op).1 → V)) :
    opMeaning l (interpOf M l) (some op) X = M.agg op _ (Arity.opOf l op).2 X := by
  classical
  have h : ∃ Y : Multiset (Fin (Arity.opOf l op).1 → V), Y.map List.ofFn = X.map List.ofFn := ⟨X, rfl⟩
  have hc : h.choose = X := Multiset.map_injective List.ofFn_injective h.choose_spec
  have he : (interpOf M l).agg op (X.map List.ofFn) = (M.agg op _ (Arity.opOf l op).2 X).image List.ofFn := by
    show (if h : ∃ Y : Multiset (Fin (Arity.opOf l op).1 → V), Y.map List.ofFn = X.map List.ofFn then
      (M.agg op _ (Arity.opOf l op).2 h.choose).image List.ofFn else ∅) = _
    rw [dif_pos h, hc]
  show ((interpOf M l).agg op (X.map List.ofFn)).image _ = _
  rw [he, Finset.image_image]
  ext w
  simp only [Finset.mem_image, Function.comp_apply]
  have hg : ∀ u : Fin (Arity.opOf l op).2 → V, (fun i : Fin (Arity.opOf l op).2 => (List.ofFn u).getD i.val (Vals.of (.int 0))) = u := by
    intro u; funext i; simp [List.getD_eq_getElem?_getD]
  constructor
  · rintro ⟨u, hu, rfl⟩; rw [show (fun i : Fin (opArity l (some op)).2 => (List.ofFn u).getD i.val (Vals.of (.int 0))) = u from hg u]; exact hu
  · intro hw; exact ⟨w, hw, hg w⟩

theorem aggMeaning_iff (M : Meaning V) (l : Core.Loaded) (x : Option Core.Operator)
    (X : Multiset (Fin (opArity l x).1 → V)) (r : List V) :
    (∃ op, x = some op ∧ ∃ w ∈ M.agg op (opArity l x).1 (opArity l x).2 X, r = List.ofFn w) ↔
      ∃ w ∈ opMeaning l (interpOf M l) x X, r = List.ofFn w := by
  cases x with
  | none => simp [opMeaning]
  | some op =>
    rw [opMeaning_interp M l op X]
    constructor
    · rintro ⟨op', h, h'⟩; cases h; exact h'
    · intro h; exact ⟨op, rfl, h⟩

/-- `AggVal`, for a function. -/
def AV (n m : ℕ) (g : Multiset (Fin n → V) → Finset (Fin m → V)) (L : Multiset (Option (List V))) (y : Option (List V)) : Prop :=
  ∃ X : Multiset (Fin n → V), X.map some = L.map (fun r => r.bind (toVec _)) ∧ ∃ w, y.bind (toVec _) = some w ∧ w ∈ g X

section
variable {sg : Sig} {f0 : TyFormula} {o : Fragment.Out} {M : Meaning V} {E : Finset (String × ℕ)}

theorem aggVal_iff {k : U32} {op : Core.Operator} {a : ℕ × ℕ} (hk : o.l.operators[k.val]? = some op)
    (ha : (semOf sg f0 o (interpOf M o.l)).ι' k = a) (L : Multiset (Option (List V))) (y : Option (List V)) :
    AggVal (voc M E) (op, a) L y ↔ AggVal (semOf sg f0 o (interpOf M o.l)).voc k L y := by
  subst ha
  show AV _ _ (M.agg op (opArity o.l o.l.operators[k.val]?).1 (opArity o.l o.l.operators[k.val]?).2) L y ↔
    AV _ _ (opMeaning o.l (interpOf M o.l) o.l.operators[k.val]?) L y
  rw [hk]
  have : opMeaning o.l (interpOf M o.l) (some op) = M.agg op (opArity o.l (some op)).1 (opArity o.l (some op)).2 :=
    funext fun X => opMeaning_interp M o.l op X
  rw [this]

/-- **What the end theorem asks of the interpretation.** -/
theorem interpOk (hM : M.Ok sg) : InterpOk sg (interpOf M o.l) where
  eq := hM.eq
  cmp _ _ _ := Iff.rfl
  stable := hM.strict

/-- Unbounded numbers of time-points are ordered. -/
theorem tpOrd_int {M : Meaning V} (hM : M.Geq) {Voc : Vocabulary} {X : EnfflashCore.Ext.XProgram Voc} {Cau Sup : Set Voc.ℰ}
    {Adm : Paper.Trace Voc.toSignature → Prop} :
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
    Lawful H.calls H.funs (semOf sg f0 o (interpOf M o.l)) where
  call f args hd := by
    rw [h.call _ _ hd]
    congr 1
    have := toVec_map (Arity.fnOf sg f0 o.sf o.l f.val) (M.fn (Arity.fnName sg o.sf f.val)) args.val
    show (if args.val.length = Arity.fnOf sg f0 o.sf o.l f.val then some (M.fn (Arity.fnName sg o.sf f.val) args.val) else none) = _
    rw [← this]
    show _ = ((toVec (Arity.fnOf sg f0 o.sf o.l f.val) args.val).bind fun a =>
      some (M.fn (Arity.fnName sg o.sf f.val) (List.ofFn a)))
    cases toVec (Arity.fnOf sg f0 o.sf o.l f.val) args.val <;> rfl
  check f args hd := by
    obtain ⟨b, hb, hiff⟩ := h.check f args hd
    rw [hb]; congr 1
    classical
    refine Bool.eq_iff_iff.2 (hiff.trans (Iff.trans ?_ (@decide_eq_true_iff _ _).symm))
    show _ ↔ ∃ op, o.l.tests[f.val]? = some op ∧ ∃ x y, args.val = [x, y] ∧ M.fn (opFn op) [x, y] = Vals.of (.int 1)
    constructor
    · rintro ⟨op, x, y, h1, h2, h3⟩; exact ⟨op, h1, x, y, h2, h3⟩
    · rintro ⟨op, h1, x, y, h2, h3⟩; exact ⟨op, x, y, h1, h2, h3⟩
  aggregate f rows X hd hX := by
    refine ((h.returns f rows hd).and (may_of_eq_ok (h.aggregate f rows X hX))).mono fun out ⟨_, hout⟩ r => (hout r).trans ?_
    exact aggMeaning_iff M o.l o.l.operators[f.val]? X r

/-- **The numbering of the formula's names gives them their meaning.** -/
theorem numOk_of {N : Names String V} (hN : NamesOk sg f0 o (interpOf M o.l) N) (hM : M.Ok sg)
    (hlet : ∀ q ∈ F.letArs f0, (semOf sg f0 o (interpOf M o.l)).ι (N.ev q.1) = q.2)
    (hE : ∀ e n, (.ev e n ∈ items f0 ∨ .letd e n ∈ items f0) → (e, n) ∈ E) :
    NumOk M E (semOf sg f0 o (interpOf M o.l)) N (items f0) where
  dom := hN.dom
  ev e n h := hE e n (.inl h)
  letd e n h := ⟨hE e n (.inr h), hlet (e, n) (items_known f0 _ h).2⟩
  fn g h := by
    obtain ⟨fn, hfn, h1, h2⟩ := hN.fn g (items_known f0 _ h)
    exact ⟨by rw [hM.arity g fn hfn]; exact h1, h2⟩
  agg op h := by
    obtain ⟨h1, h2⟩ := hN.agg op (items_known f0 _ h)
    exact aggVal_iff h1 h2
  top op n m h := by
    obtain ⟨h1, h2⟩ := hN.top op n m (items_known f0 _ h)
    exact aggVal_iff h1 h2

end

end EnfflashVerified.Gen.OnLoaded
