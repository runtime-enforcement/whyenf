/-
  **The functions that the theorems assume exist**: rows and functions as `Rowlike` and `Lawful` ask (`rowlike_vec`,
  `lawful_functions`), and for each signature of an accepted policy a meaning `std` of its functions as `InterpOk` asks
  (`interpOk_std`, `strictArgs_of`). `Proof/Named/Nonempty.lean` uses them for `RunsEF`.

  `InterpOk` cannot hold for a signature with a strict function without arguments (`not_interpOk_of_nullary`); the
  compiler's checks reject such a signature.
-/
import Spec.Engine
import Efc.Export
import Proof.ArityOf
import Proof.TextFront
import Proof.LiftExists
import Proof.Named.OfVal

namespace EnfflashVerified.Nonvacuous
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore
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
  ∀ r, (∃ r' ∈ out.val, r'.val = r) ↔ r ∈ S.ωhat f (S.ι' f).2 (rows.val.map (·.val) : List (List V))

/-- Functions that compute what `S` says; an aggregation fails if its result does not fit in a
    vector. -/
noncomputable def functions {V : Type} (S : Sem V) : coll.Functions Unit V where
  call _ f args := .ok (if args.val.length = S.ιF f then some (S.fhat f args.val) else none)
  check _ f args := .ok (decide (args.val ∈ S.test f))
  aggregate _ f rows := if h : ∃ out, AggSpec S f rows out then .ok h.choose else .fail .maximumSizeExceeded

/-- `hw`: the results of the aggregations of `S` have as many columns as `S` gives them. -/
theorem lawful_functions {V : Type} (S : Sem V)
    (hw : ∀ f M, S.odom f → ∀ w ∈ S.ωhat f (S.ι' f).2 M, w.length = (S.ι' f).2) : Lawful (functions S) () S where
  call _ _ _ := rfl
  check _ _ _ := rfl
  width := hw
  aggregate f rows _ _ := by
    show Ret (if h : ∃ out, AggSpec S f rows out then _ else _) _
    split
    · rename_i h; exact ret_ok.2 h.choose_spec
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
noncomputable def std : Interp V where
  fn := fnV
  agg _ _ _ _ := ∅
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

theorem std_ge (a b : ℕ) (hab : std.cmp .ge (EF.domToEf (.int a)) (EF.domToEf (.int b))) : b ≤ a := by
  rcases hab with hab | ⟨i, j, hi, hj, hab⟩
  · simp only [EF.domToEf, EF.Val.int.injEq] at hab; omega
  · simp only [EF.domToEf, EF.Val.int.injEq] at hi hj; omega

theorem interpOk_std {sg : Sig} (h : StrictArgs sg) : InterpOk sg std where
  eq _ _ := Iff.rfl
  cmp op x y := by
    cases op <;> simp only [std, opFn, fnV, String.reduceEq, if_true, if_false, of_val, bit_eq_one]
  stable := by
    refine ⟨leV, fun _ _ _ => leV_trans, leV_finite, fun g fn hg hs args hl => ?_⟩
    cases args with
    | nil => exact absurd hl.symm (h g fn hg hs)
    | cons x xs => exact ⟨x, List.mem_cons_self, fnV_le g x xs⟩

/-- **A strict function without arguments makes `InterpOk` false**, for every meaning. -/
theorem not_interpOk_of_nullary {sg : Sig} {g : String} {fn : Func} (hg : sg.find? g = some (.func fn))
    (hs : fn.strict = true) (ha : fn.arity = 0) (I : Interp V) : ¬ InterpOk sg I := by
  intro h
  obtain ⟨le, -, -, hst⟩ := h.stable
  obtain ⟨a, hm, -⟩ := hst g fn hg hs [] ha.symm
  cases hm

/-! ### For the signature of an accepted policy -/

theorem strictArgs_of {fs : Bool} {sg : Sig} {f : Efc.Formula} {f0 : TyFormula} {py : Option String}
    {t : Enf.TNFormula} {o : Fragment.Out} (h : verifiedBuild fs sg f f0 py t = .ok o) :
    StrictArgs sg ∧ Arity.ok sg f0 o.sf o.l o.pg o.tnf' o.lf = true ∧ Check.ok o.l = true := by
  obtain ⟨-, -, -, -, hin, hb, -, -⟩ := verifiedBuild_parts h
  unfold Fragment.inFragment at hin
  rw [hb] at hin
  simp only [List.all_eq_true] at hin
  have hS := hin ("no strict function of the signature is without arguments", _) (by
    unfold Fragment.checks; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hA := hin (Arity.orSize (Arity.ok sg f0 o.sf o.l o.pg o.tnf' o.lf) (Arity.fewNames sg f0 o.sf o.pg o.tnf')
    "each name of the program has one arity", _) (by
    unfold Fragment.checks; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  have hC := hin ("the engine's checks", _) (by
    unfold Fragment.checks; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
  simp only [Bool.and_eq_true] at hC
  refine ⟨fun g fn hg hs ha => ?_, hA, hC.1.1.1⟩
  unfold Sig.find? at hg
  obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.1 hg
  have := List.all_eq_true.1 hS x (List.mem_of_find?_eq_some hx)
  obtain ⟨x1, x2⟩ := x
  simp only at he
  subst he
  simp [hs, ha] at this

end EnfflashVerified.Nonvacuous
