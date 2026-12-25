/-
  **The hypotheses of the end-to-end theorem can hold together** (`hypotheses_hold`): for every
  program that `verifiedBuild` gives and that passes two checks more (`moreChecks`), and
  every reasonable input (`ticking` is one, with time-points that are exactly `tick()`), there
  are rows, functions and a meaning for them, tables, a program and windows for the engine, `Adm`
  and an infinite trace as the theorem asks. The hypothesis on Lean's floats (their type
  is opaque) is left out: it is not proved here.

  `InterpOk` cannot hold for a signature with a strict function without arguments
  (`not_interpOk_of_nullary`); the compiler's checks reject such a signature.
-/
import Spec.Verified
import Proof.ArityOf
import Proof.TextFront
import Proof.LiftExists

namespace EnfflashVerified.Nonvacuous
open Paper Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
open Classical

/-! ### Rows -/

/-- Some comparison, copy and hash functions (the statement asks nothing of them). -/
noncomputable def key (α : Type) : coll.Key α where
  corecloneCloneInst := { clone := fun x => .ok x }
  corecmpOrdInst :=
    { eqInst := { partialEqInst := { eq := fun x y => .ok (decide (x = y)) } }
      partialOrdInst :=
        { partialEqInst := { eq := fun x y => .ok (decide (x = y)) }
          partial_cmp := fun x y => .ok (if x = y then some .eq else none) }
      cmp := fun x y => .ok (if x = y then .eq else .lt) }
  corehashHashInst := { hash := fun _ _ s => .ok s }

/-- Rows that are vectors of values. -/
noncomputable def tuple (V : Type) : coll.Tuple (alloc.vec.Vec V) V where
  KeyInst := key _
  cells v := .ok v.deref
  make v := .ok v

theorem rowlike_vec (V : Type) : Rowlike (tuple V) (fun v : alloc.vec.Vec V => v.val) where
  rows r := ⟨r.deref, rfl, deref_val r⟩
  inj a b h := alloc.vec.Vec.ext a b h
  make v := ⟨v, rfl, rfl⟩

/-! ### Functions -/

/-- What `Lawful` asks of an aggregation's result. -/
def AggSpec {V : Type} (S : Sem V) (f : U32) (rows out : alloc.vec.Vec (alloc.vec.Vec V)) : Prop :=
  ∀ M : Multiset (Fin (S.ι' f).1 → V),
    M.map some = ((rows.val.map fun r => Paper.toVec (S.ι' f).1 r.val : List _) : Multiset _) →
    ∀ r, (∃ r' ∈ out.val, r'.val = r) ↔ ∃ w ∈ S.ωhat f M, r = List.ofFn w

/-- Functions that compute what `S` says; an aggregation fails if its result does not fit in a
    vector. -/
noncomputable def functions {V : Type} (S : Sem V) : coll.Functions Unit V where
  call _ f args := .ok (do let a ← Paper.toVec (S.ιF f) args.val; pure (S.fhat f a))
  check _ f args := .ok (decide (args.val ∈ S.test f))
  aggregate _ f rows := if h : ∃ out, AggSpec S f rows out then .ok h.choose else .fail .maximumSizeExceeded

theorem lawful_functions {V : Type} (S : Sem V) : Lawful (functions S) () S where
  call _ _ := rfl
  check _ _ := rfl
  aggregate f rows M hM := by
    show Ret (if h : ∃ out, AggSpec S f rows out then _ else _) _
    split
    · rename_i h; exact ret_ok.2 (h.choose_spec M hM)
    · exact ret_fail

/-! ### The meaning of the functions -/

def int? : V → Option ℤ
  | .int i => some i
  | _ => none

/-- `x < y`, for integers. -/
def ltV (x y : V) : Prop := ∃ i j, x = .int i ∧ y = .int j ∧ i < j

def cmpV : EF.Cmp → V → V → Prop
  | .eq, x, y => x = y
  | .neq, x, y => x ≠ y
  | .lt, x, y => ltV x y
  | .le, x, y => x = y ∨ ltV x y
  | .gt, x, y => ltV y x
  | .ge, x, y => x = y ∨ ltV y x

noncomputable def bit (p : Prop) : V := if p then .int 1 else .int 0

def negV : V → V
  | .int i => .int (-i)
  | v => v

noncomputable def fnV (f : String) : List V → V
  | [x, y] =>
    if f = "eq" then bit (cmpV .eq x y) else if f = "neq" then bit (cmpV .neq x y)
    else if f = "lt" then bit (cmpV .lt x y) else if f = "leq" then bit (cmpV .le x y)
    else if f = "gt" then bit (cmpV .gt x y) else if f = "geq" then bit (cmpV .ge x y)
    else .int 0
  | [x] => if f = "usub" then negV x else if f = "not" then bit (x = .int 0) else if f = "ufsub" then x else .int 0
  | _ => .int 0

/-- A meaning: comparisons (of integers; equality on all values), `usub` and `not` are the usual
    ones; aggregations have no result, and the other functions are `0`. -/
noncomputable def std : Interp where
  fn := fnV
  agg _ _ := ∅
  cmp := cmpV

/-- `-1`, `0` and `1` are below all values, and integers are ordered by absolute value. -/
def leV (a b : V) : Prop := a = b ∨ ∃ i, a = .int i ∧ (i.natAbs ≤ 1 ∨ ∃ j, b = .int j ∧ i.natAbs ≤ j.natAbs)

theorem leV_trans {a b c : V} (h : leV a b) (h' : leV b c) : leV a c := by
  rcases h with rfl | ⟨i, rfl, h⟩
  · exact h'
  · rcases h with h | ⟨j, rfl, h⟩
    · exact .inr ⟨i, rfl, .inl h⟩
    · rcases h' with rfl | ⟨j', hj, h'⟩
      · exact .inr ⟨i, rfl, .inr ⟨j, rfl, h⟩⟩
      · cases hj
        rcases h' with h' | ⟨k, rfl, h'⟩
        · exact .inr ⟨i, rfl, .inl (h.trans h')⟩
        · exact .inr ⟨i, rfl, .inr ⟨k, rfl, h.trans h'⟩⟩

theorem leV_finite (d : V) : {d' | leV d' d}.Finite := by
  have hf : ∀ n : ℕ, {d' : V | ∃ i : ℤ, d' = .int i ∧ i.natAbs ≤ n}.Finite := fun n =>
    ((Set.finite_Icc (-(n : ℤ)) n).image (fun i => (EF.Val.int i : V))).subset (by
      rintro _ ⟨i, rfl, h⟩
      exact ⟨i, by rw [Set.mem_Icc]; omega, rfl⟩)
  have hi : ∀ d : V, {d' : V | ∃ i j : ℤ, d' = .int i ∧ d = .int j ∧ i.natAbs ≤ j.natAbs}.Finite := by
    intro d
    cases d with
    | int j => exact (hf j.natAbs).subset (by rintro _ ⟨i, j', rfl, h, h'⟩; cases h; exact ⟨i, rfl, h'⟩)
    | _ => exact Set.finite_empty.subset (by rintro _ ⟨i, j', rfl, h, h'⟩; cases h)
  refine (((Set.finite_singleton d).union (hf 1)).union (hi d)).subset ?_
  rintro d' (rfl | ⟨i, rfl, h | ⟨j, rfl, h⟩⟩)
  · exact .inl (.inl rfl)
  · exact .inl (.inr ⟨i, rfl, h⟩)
  · exact .inr ⟨i, j, rfl, rfl, h⟩

theorem leV_bit (p : Prop) (x : V) : leV (bit p) x := by
  unfold bit; split
  · exact .inr ⟨1, rfl, .inl (by decide)⟩
  · exact .inr ⟨0, rfl, .inl (by decide)⟩

theorem leV_zero (x : V) : leV (.int 0) x := .inr ⟨0, rfl, .inl (by decide)⟩

theorem leV_neg (x : V) : leV (negV x) x := by
  cases x with
  | int i => exact .inr ⟨-i, rfl, .inr ⟨i, rfl, by omega⟩⟩
  | _ => exact .inl rfl

/-- The value of a function of `std` is below its first argument. -/
theorem fnV_le (f : String) (x : V) (xs : List V) : leV (fnV f (x :: xs)) x := by
  match xs with
  | [] =>
    show leV (if f = "usub" then negV x else if f = "not" then bit (x = .int 0) else if f = "ufsub" then x else .int 0) x
    split_ifs
    · exact leV_neg x
    · exact leV_bit _ x
    · exact .inl rfl
    · exact leV_zero x
  | [y] =>
    show leV (if f = "eq" then bit (cmpV .eq x y) else if f = "neq" then bit (cmpV .neq x y)
      else if f = "lt" then bit (cmpV .lt x y) else if f = "leq" then bit (cmpV .le x y)
      else if f = "gt" then bit (cmpV .gt x y) else if f = "geq" then bit (cmpV .ge x y)
      else .int 0) x
    split_ifs <;> first | exact leV_bit _ x | exact leV_zero x
  | _ :: _ :: _ => exact leV_zero x

/-- Every strict function of the signature has an argument. -/
def StrictArgs (sg : Sig) : Prop :=
  ∀ g fn, sg.find? g = some (.func fn) → fn.strict = true → fn.arity ≠ 0

theorem bit_eq_one (p : Prop) : bit p = EF.domToEf (.int 1) ↔ p := by
  unfold bit
  split
  · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h; exact ⟨fun e => (by cases e), fun hp => absurd hp h⟩

theorem interpOk_std {sg : Sig} (h : StrictArgs sg) : InterpOk sg std (fun n => EF.domToEf (.int n)) where
  eq _ _ := Iff.rfl
  cmp op x y := by
    cases op <;> simp only [std, opFn, fnV, String.reduceEq, if_true, if_false, bit_eq_one]
  tp a b hab := by
    rcases hab with hab | ⟨i, j, hi, hj, hab⟩
    · simp only [EF.domToEf, EF.Val.int.injEq] at hab; omega
    · simp only [EF.domToEf, EF.Val.int.injEq] at hi hj; omega
  stable := by
    refine ⟨leV, fun _ _ _ => leV_trans, leV_finite, fun g fn hg hs args hl => ?_⟩
    cases args with
    | nil => exact absurd hl.symm (h g fn hg hs)
    | cons x xs => exact ⟨x, List.mem_cons_self, fnV_le g x xs⟩

/-- **A strict function without arguments makes `InterpOk` false**, for every meaning. -/
theorem not_interpOk_of_nullary {sg : Sig} {g : String} {fn : Func} (hg : sg.find? g = some (.func fn))
    (hs : fn.strict = true) (ha : fn.arity = 0) (I : Interp) (tpv : ℕ → V) : ¬ InterpOk sg I tpv := by
  intro h
  obtain ⟨le, -, -, hst⟩ := h.stable
  obtain ⟨a, hm, -⟩ := hst g fn hg hs [] ha.symm
  cases hm

/-! ### Inputs -/

section
variable {S : Sem V} {l : Efc.Core.Loaded} {inp : ℕ → TimePoint}

theorem le_foldl_max : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a
  | [], a => ⟨le_refl a, fun _ h => absurd h List.not_mem_nil⟩
  | b :: l, a => by
    obtain ⟨h1, h2⟩ := le_foldl_max l (max a b)
    refine ⟨(le_max_left a b).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (le_max_right a x).trans h1
    · exact h2 x hx

theorem ts_le_nowAt {m n : ℕ} (h : m ≤ n) : (inp m).ts ≤ nowAt inp n :=
  (le_foldl_max _ 0).2 _ (List.mem_map.2 ⟨m, List.mem_range.2 (by omega), rfl⟩)

theorem nowAt_succ (n : ℕ) : nowAt inp (n + 1) = max (nowAt inp n) (inp (n + 1)).ts := by
  unfold nowAt
  rw [List.range_succ (n := n + 1), List.map_append, List.foldl_append]; rfl

theorem nowAt_mono : Monotone (nowAt inp) :=
  monotone_nat_of_le_succ fun n => by rw [nowAt_succ]; exact le_max_left _ _

/-- **Every input whose timestamps have no bound, with infinitely many time-points that are not
    `tick()`, and whose events have their arities is seen as an infinite trace.** Its timestamps
    need not be in order, and it may have time-points that are exactly `tick()`. -/
theorem trace_of_input (hinf : ∀ n, ∃ m ≥ n, isTick (inp m) = false) (hp : ∀ t, ∃ i, t < (inp i).ts)
    (ha : ∀ n, isTick (inp n) = false → ∀ x ∈ numbered l (inp n) ++ tpTs l n (nowAt inp n), x.2.length = S.ι x.1) :
    ∃ ρ : Paper.Trace S.voc.toSignature, ρ.length = ⊤ ∧ Sees l inp ρ := by
  have hI : (setOf fun n => isTick (inp n) = false).Infinite :=
    Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ => by
      obtain ⟨m, hm, h⟩ := hinf (b + 1)
      have := hb h; omega
  let ν : ℕ → ℕ := Nat.nth fun n => isTick (inp n) = false
  have hν : StrictMono ν := Nat.nth_strictMono hI
  have hνt : ∀ j, isTick (inp (ν j)) = false := fun j => Nat.nth_mem_of_infinite hI j
  let L : ℕ → List (U32 × List V) := fun j => numbered l (inp (ν j)) ++ tpTs l (ν j) (nowAt inp (ν j))
  let D : ℕ → Paper.DB S.voc.toSignature := fun j => {ev | Paper.Event.raw ev ∈ L j}
  have hfin : ∀ j, (D j).Finite := by
    intro j
    refine Set.Finite.of_finite_image (f := Paper.Event.raw) ((List.finite_toSet (L j)).subset ?_) ?_
    · rintro _ ⟨ev, h, rfl⟩; exact h
    · rintro ⟨e, a, h⟩ - ⟨e', a', h'⟩ - he
      cases he; rfl
  let ρ : Paper.Trace S.voc.toSignature :=
    { seq := .inf fun j => (nowAt inp (ν j), D j)
      finite := by rintro j p hp; cases hp; exact hfin j
      mono := by rintro j p q hp hq; cases hp; cases hq; exact nowAt_mono (hν.monotone (Nat.le_succ j))
      progress := by
        intro _ t
        obtain ⟨i, hi⟩ := hp t
        exact ⟨i, _, rfl, hi.trans_le (ts_le_nowAt (hν.id_le i))⟩ }
  refine ⟨ρ, rfl, ν, hν, fun n => ?_, fun j => ⟨rfl, ?_⟩⟩
  · constructor
    · intro h
      have : n ∈ Set.range ν := by rw [Nat.range_nth_of_infinite hI]; exact h
      exact this
    · rintro ⟨j, rfl⟩; exact hνt j
  · ext x
    constructor
    · rintro ⟨ev, h, rfl⟩; exact h
    · intro h; exact ⟨⟨x.1, x.2, ha (ν j) (hνt j) x h⟩, h, rfl⟩

/-- The traces with events of the signature only: the largest `Adm` that `AdmOk` allows. -/
def SigTraces (S : Sem V) (sg : Sig) (o : Fragment.Out) (ρ : Paper.Trace S.voc.toSignature) : Prop :=
  ∀ k, ∀ ev ∈ ρ.D k, SigEvent sg o ev.e

theorem admOk_sigTraces (S : Sem V) (sg : Sig) (o : Fragment.Out) : AdmOk S sg o (SigTraces S sg o) := ⟨fun _ h => h⟩

theorem sees_sigTraces {sg : Sig} {o : Fragment.Out} {ρ : Paper.Trace S.voc.toSignature}
    (hs : Sees o.l inp ρ) (he : ∀ n, isTick (inp n) = false →
      ∀ x ∈ numbered o.l (inp n) ++ tpTs o.l n (nowAt inp n), SigEvent sg o x.1) : SigTraces S sg o ρ := by
  obtain ⟨ν, -, hν, hs⟩ := hs
  intro k ev hev
  have := (hs k).2 ▸ Set.mem_image_of_mem Paper.Event.raw hev
  rw [(hs k).1] at this
  exact he (ν k) ((hν _).2 ⟨k, rfl⟩) _ this
end

/-! ### The checks that the compiler does not make -/

/-- The builtin event `n`, if the program reads it, is a unary event of the signature. -/
def builtinOk (sg : Sig) (l : Efc.Core.Loaded) (used : Bool) (n : String) : Bool :=
  !used || !decide (n ∈ l.names) || (Arity.isEvent sg n && Check.width l.rels (l.names.idxOf n) == some 1)

def builtinsOk (sg : Sig) (l : Efc.Core.Loaded) : Bool :=
  builtinOk sg l l.builtins.1 "tp" && builtinOk sg l l.builtins.2.1 "ts"

/-- **The missing checks.** -/
def moreChecks (sg : Sig) (l : Efc.Core.Loaded) : List (String × Bool) :=
  [ ("tp and ts are unary events of the signature", builtinsOk sg l),
    ("the program's lists and numbers fit the engine's types", LiftExists.sizesOk l) ]

/-! ### Together -/

theorem strictArgs_of {fs : Bool} {sg : Sig} {f : Efc.Formula} {f0 : TyFormula} {py : Option String}
    {t : Enf.TNFormula} {o : Fragment.Out} (h : verifiedBuild fs sg f f0 py t = .ok o) :
    StrictArgs sg ∧ Arity.ok sg f0 o.sf o.l o.pg o.tnf' o.lf = true ∧ Check.ok o.l = true := by
  obtain ⟨-, -, -, -, hin, hb, -, -⟩ := verifiedBuild_parts h
  unfold Fragment.inFragment at hin
  rw [hb] at hin
  simp only [List.all_eq_true] at hin
  have hS := hin ("no strict function of the signature is without arguments", _) (by simp [Fragment.checks]; rfl)
  have hA := hin ("each name of the program has one arity", _) (by simp [Fragment.checks]; rfl)
  have hC := hin ("the engine's checks", _) (by simp [Fragment.checks]; rfl)
  simp only [Bool.and_eq_true] at hC
  refine ⟨fun g fn hg hs ha => ?_, hA, hC.1.1.1⟩
  unfold Sig.find? at hg
  obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.1 hg
  have := List.all_eq_true.1 hS x (List.mem_of_find?_eq_some hx)
  obtain ⟨x1, x2⟩ := x
  simp only at he
  subst he
  simp [hs, ha] at this

/-- An event as the input gives it: its relation has as many columns as it has arguments, and
    it is one of the signature. -/
def EventOk (sg : Sig) (o : Fragment.Out) (x : U32 × List V) : Prop :=
  Check.width o.l.rels x.1.val = some x.2.length ∧ SigEvent sg o x.1

theorem builtin_event {sg : Sig} {o : Fragment.Out} {used : Bool} {n : String} (h : builtinOk sg o.l used n = true)
    (hu : used = true) {p : U32} (hp : number o.l n = some p) (v : V) : EventOk sg o (p, [v]) := by
  unfold number at hp
  split at hp
  · rename_i hm
    simp only [builtinOk, hu, hm, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
    have hv := (u32_some hp).1
    refine ⟨?_, n, ?_, h.1⟩
    · show Check.width o.l.rels p.val = _
      rw [hv]; exact h.2
    · show o.l.names[p.val]? = _
      rw [hv]; exact List.getElem?_idxOf hm
  · cases hp

theorem tpTs_ok {sg : Sig} {o : Fragment.Out} (h : builtinsOk sg o.l = true) (i τ : ℕ) :
    ∀ x ∈ tpTs o.l i τ, EventOk sg o x := by
  simp only [builtinsOk, Bool.and_eq_true] at h
  intro x hx
  unfold tpTs at hx
  rcases List.mem_append.1 hx with hx | hx <;> split at hx
  · rename_i hu
    rw [Option.mem_toList, Option.map_eq_some_iff] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact builtin_event h.1 hu hp _
  · cases hx
  · rename_i hu
    rw [Option.mem_toList, Option.map_eq_some_iff] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact builtin_event h.2 hu hp _
  · cases hx

/-- **The hypotheses of the end-to-end theorem hold together**, but the one on Lean's floats: for
    every program that `verifiedBuild` gives and that passes `moreChecks`, and every input whose
    timestamps have no bound, with infinitely many time-points that are not `tick()` and events
    of the signature with their arities. -/
theorem hypotheses_hold {fs : Bool} {sg : Sig} {f : Efc.Formula} {f0 : TyFormula} {py : Option String}
    {t : Enf.TNFormula} {o : Fragment.Out} (h : verifiedBuild fs sg f f0 py t = .ok o)
    (hmore : (moreChecks sg o.l).all (·.2) = true)
    {inp : ℕ → TimePoint} (hinf : ∀ n, ∃ m ≥ n, isTick (inp m) = false) (hp : ∀ t, ∃ i, t < (inp i).ts)
    (ha : ∀ n, isTick (inp n) = false → ∀ x ∈ numbered o.l (inp n), EventOk sg o x) :
    ∃ I : Interp, let S := semOf sg f0 o I
    ∃ (R F : Type) (_ : coll.Key V) (Tup : coll.Tuple R V) (J : coll.Functions F V) (cells : R → List V) (funs : F),
      Rowlike Tup cells ∧ Lawful J funs S ∧
    ∃ (table : ℕ → table.Table V R) (prog : engine.Program V) (kinds : List (eval.Relation V R))
      (ws : List (U32 × U64 × Option U64)), EngineOf table o.l prog kinds ws ∧
      (∀ p < o.l.rels.length, Blank cells (table p) ∧
        (table p).width.val = (Efc.Check.width o.l.rels p).getD 0) ∧
    ∃ (rels : alloc.vec.Vec (eval.Relation V R)) (windows : alloc.vec.Vec (U32 × U64 × Option U64)),
      (rels.val = kinds ∧ windows.val = ws) ∧
    ∃ (Adm : Paper.Trace S.voc.toSignature → Prop),
      InterpOk sg I (fun n => EF.domToEf (.int n)) ∧ AdmOk S sg o Adm ∧
    ∃ ρ : Paper.Trace S.voc.toSignature, ρ.length = ⊤ ∧ Adm ρ ∧ Sees o.l inp ρ := by
  simp only [moreChecks, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hmore
  obtain ⟨hbu, hsz⟩ := hmore
  obtain ⟨hstr, har, hok⟩ := strictArgs_of h
  have hev : ∀ n, isTick (inp n) = false → ∀ x ∈ numbered o.l (inp n) ++ tpTs o.l n (nowAt inp n), EventOk sg o x :=
    fun n hn x hx => (List.mem_append.1 hx).elim (ha n hn x) (tpTs_ok hbu _ _ x)
  have hι : ∀ x : U32 × List V, EventOk sg o x → x.2.length = (semOf sg f0 o std).ι x.1 := by
    intro x hx
    have hw := hx.1
    unfold Check.width at hw
    split at hw
    · rename_i w b hr
      cases hw
      exact (of_claim har (rel_claim har hr rfl)).symm
    · cases hw
  obtain ⟨table, prog, kinds, ws, hE, hB, hv⟩ := LiftExists.engineOf_exists (key V) (tuple V)
    (fun v : alloc.vec.Vec V => v.val) hok hsz
  obtain ⟨rels, windows, hrw⟩ := hv
  obtain ⟨ρ, hl, hs⟩ := trace_of_input (S := semOf sg f0 o std) (l := o.l) hinf hp
    fun n hn x hx => hι x (hev n hn x hx)
  exact ⟨std, _, _, key V, tuple V, functions _, _, (), rowlike_vec V, lawful_functions _, table, prog, kinds, ws,
    hE, hB, rels, windows, hrw, SigTraces _ sg o, interpOk_std hstr,
    admOk_sigTraces _ _ _, ρ, hl,
    sees_sigTraces hs fun n hn x hx => (hev n hn x hx).2, hs⟩

/-- An input with a time-point each second, those at odd times being exactly `tick()`, the others
    without events. -/
def ticking : ℕ → TimePoint := fun i => ⟨i, if i % 2 = 1 then [("tick", [])] else []⟩

theorem ticking_isTick (n : ℕ) : isTick (ticking n) = decide (n % 2 = 1) := by
  unfold isTick ticking
  by_cases h : n % 2 = 1 <;> simp [h]

/-- `hypotheses_hold`'s conditions on the input hold for `ticking`. -/
theorem ticking_ok (sg : Sig) (o : Fragment.Out) :
    (∀ n, ∃ m ≥ n, isTick (ticking m) = false) ∧ (∀ t, ∃ i, t < (ticking i).ts) ∧
    (∀ n, isTick (ticking n) = false → ∀ x ∈ numbered o.l (ticking n), EventOk sg o x) := by
  refine ⟨fun n => ⟨2 * n, by omega, by rw [ticking_isTick]; simp⟩, fun t => ⟨t + 1, Nat.lt_succ_self t⟩, fun n hn x hx => ?_⟩
  rw [ticking_isTick, decide_eq_false_iff_not] at hn
  simp [numbered, ticking, hn] at hx

end EnfflashVerified.Nonvacuous
