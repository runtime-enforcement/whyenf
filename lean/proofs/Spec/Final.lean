/-
  **The end theorem's statement** (`EndToEnd`, proved in `Proof/EndFinal.lean`).

  For a typed formula `f0` with the signature `sg`, the functions `py` and the enforcement
  result `tnf`, that the compiler compiles (with `-fix-since` or not: `fixSince`) and loads
  into `o` (`Fragment.build`) and that is in
  the verified fragment (`Fragment.inFragment`, the only hypothesis on the compiler): the
  engine, given the loaded program (`EngineOf`), is a sound enforcer of the formula, for every
  meaning `I` of the functions, operators and comparisons (`semOf`) with the properties
  `InterpOk`, causable events of the signature and suppressable ones that cover the rules'
  (`CauSup`), and inputs with events of the signature only (`AdmOk`).
-/
import Spec.Env
import Proof.ExtEnforcer
import Proof.EnfLimit
import Efc.Fragment

namespace EnfflashVerified
open EfNew (Trace runA)
open Efc Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable {V : Type} [Vals V]

/-- The engine's input: the loaded program `l`, lifted. -/
structure EngineOf {R : Type} (table : ℕ → table.Table V R) (l : Core.Loaded) (prog : engine.Program V)
    (kinds : List (eval.Relation V R)) (ws : List (U32 × U64 × Option U64)) : Prop where
  prog : liftProgram l.prog = some prog
  rels : liftRels table l.rels = some kinds
  windows : l.windows.mapM liftWindow = some ws

/-- **The meaning of the functions, aggregation operators and comparisons**, by name. -/
structure Interp (V : Type) where
  /-- The function named `f` in the signature, applied to a list of arguments. -/
  fn : String → List V → V
  /-- The aggregation operator `op` (a builtin aggregation or a Python function), used with `n` arguments and `m` results:
      from the multiset of the argument rows, the set of the result rows. Only rows of `m` values count, as for
      `Meaning.agg` (`Tool.lean`). -/
  agg : Core.Operator → (n m : ℕ) → Multiset (List V) → Finset (List V)
  /-- The comparisons. -/
  cmp : EF.Cmp → V → V → Prop

/-- The arguments and results of the operator `op` in the program `l` (the compiler's). -/
def opArity (l : Core.Loaded) : Option Core.Operator → ℕ × ℕ
  | some op => Efc.Arity.opOf l op
  | none => (0, 0)

/-- `I.agg op`, for the numbers of arguments and results of `opArity`: the rows of `m` values. -/
def opMeaning (l : Core.Loaded) (I : Interp V) (x : Option Core.Operator) (m : ℕ) (M : Multiset (List V)) :
    Finset (List V) :=
  match x with
  | some op => (I.agg op (opArity l x).1 m M).filter (·.length = m)
  | none => ∅

/-- **The semantics of the program's numbers** from `I`: each event, function and operator number
    gets the arity the compiler gives it (`Efc.Arity`, checked to be one per number by
    `Fragment.inFragment`), each function number the function `I.fn` of its name, each operator
    number `I.agg` of its operator, and each test the comparison `I.cmp` it tests. -/
noncomputable def semOf (sg : Sig) (f0 : TyFormula) (o : Fragment.Out) (I : Interp V) : Sem V where
  ι p := Efc.Arity.of sg f0 o.sf o.l o.pg o.tnf' o.lf p.val
  ιF f := Efc.Arity.fnOf sg f0 o.sf o.l f.val
  ne := ⟨Vals.of (.int 0)⟩
  fhat f a := I.fn (Efc.Arity.fnName sg o.sf f.val) a
  ι' k := opArity o.l o.l.operators[k.val]?
  ωhat k := opMeaning o.l I o.l.operators[k.val]?
  test f := {ds | ∃ op, o.l.tests[f.val]? = some op ∧ ∃ x y, ds = [x, y] ∧ I.cmp op x y}
  fdom f := f.val < o.l.calls.length
  tdom f := f.val < o.l.tests.length
  odom f := f.val < o.l.operators.length

/-- **What the end theorem asks of `I`**: `==` is equality, each comparison holds where the
    function of its name (`eq`, `neq`, `lt`, `leq`, `gt`, `geq`) gives `1`, and some order with finite down-sets is decreased by the
    functions the signature declares strict (on their arguments). -/
structure InterpOk (sg : Sig) (I : Interp V) : Prop where
  eq : ∀ x y, I.cmp .eq x y ↔ x = y
  cmp : ∀ op x y, I.cmp op x y ↔ I.fn (opFn op) [x, y] = Vals.of (EF.domToEf (.int 1))
  stable : ∃ le : V → V → Prop, (∀ a b c, le a b → le b c → le a c) ∧ (∀ d, {d' | le d' d}.Finite) ∧
    ∀ g fn, sg.find? g = some (.func fn) → fn.strict = true → ∀ args : List V, args.length = fn.arity →
      ∃ a ∈ args, le (I.fn g args) a

/-- **The admissible inputs** have only events of the signature: each event's number is that of
    an event of `sg` in the program's table of names (the table the driver reads the input with). -/
def SigEvent (sg : Sig) (o : Fragment.Out) (p : U32) : Prop :=
  ∃ n, o.l.names[p.val]? = some n ∧ Efc.Arity.isEvent sg n = true

/-- `p` is the number of an obligation's event (`Cau_x` or `Sup_x`): the events, besides those
    of the signature, that a program may cause (Theorem 4.3 of the paper), and that the driver
    hides from its output (`is_internal`). -/
def Internal (o : Fragment.Out) (p : U32) : Prop :=
  ∃ n, o.l.names[p.val]? = some n ∧ Efc.Arity.isInternal n = true

structure AdmOk (S : Sem V) (sg : Sig) (o : Fragment.Out) (Adm : Trace S.voc.toSignature → Prop) : Prop where
  sig : ∀ ρ, Adm ρ → ∀ k, ∀ ev ∈ ρ.D k, SigEvent sg o ev.e

/-- **What the numbering `N` of the formula's names means**: distinct events of `f0` have
    distinct numbers, and the program's table of names (which the driver reads the input with) names
    each by its (sanitized) name; distinct variables have distinct numbers; each function is the
    signature's, of its arity, meaning `I.fn` of its name; each aggregation and table operator is
    the program's operator of its kind, of the arities it has in `f0`; constants are themselves. -/
structure NamesOk (sg : Sig) (f0 : TyFormula) (o : Fragment.Out) (I : Interp V) (N : Names String V) : Prop where
  ev : ∀ e ∈ fNames f0, ∀ e' ∈ fNames f0, N.ev e = N.ev e' → e = e'
  evName : ∀ e ∈ fNames f0, ∀ n, o.l.names[(N.ev e).val]? = some n → n = EF.san e
  /-- An event whose name is in the table has the number of its place there. -/
  evNum : ∀ e ∈ fNames f0, ∀ p : ℕ, o.l.names[p]? = some (EF.san e) → (N.ev e).val = p
  var : ∀ x ∈ F.allVars f0, ∀ y ∈ F.allVars f0, N.var x.1 = N.var y.1 → x.1 = y.1
  fn : ∀ f, Use.fn f ∈ F.uses f0 → ∃ fn, sg.find? f = some (.func fn) ∧
    (semOf sg f0 o I).ιF (N.fn f) = fn.arity ∧ ∀ a, (semOf sg f0 o I).fhat (N.fn f) a = I.fn f a
  agg : ∀ op, Use.agg op ∈ F.uses f0 →
    o.l.operators[(N.agg op).val]? = some (.builtin (EF.aggOpOf op)) ∧ (semOf sg f0 o I).ι' (N.agg op) = (1, 1)
  top : ∀ op n m, Use.top op n m ∈ F.uses f0 →
    o.l.operators[(N.op op).val]? = some (.python op) ∧ (semOf sg f0 o I).ι' (N.op op) = (n, m)
  dom : ∀ d, N.dom d = Vals.of (EF.domToEf d)
  /-- Each let of the formula has as many arguments as it has parameters. -/
  letAr : ∀ q ∈ F.letArs f0, (semOf sg f0 o I).ι (N.ev q.1) = q.2

/-- **What the end theorem asks of the numbers `tpv` of the time-points**: on each run on an input of `Adm`, `≥` (`ge`)
    orders the numbers of time-points with the same time. -/
def TpOrd {Voc : Draft.Vocabulary} (X : EnfflashCore.Ext.XProgram Voc) (Cau Sup : Set Voc.ℰ) (tpv : Ext.Place → V) (ge : V → V → Prop)
    (Adm : Trace Voc.toSignature → Prop) : Prop :=
  ∀ {ρ : Trace Voc.toSignature} (hρ : ρ.length = ⊤), Adm ρ →
    ∀ (hall : ∀ k, ∃ st σ, runA (enforcer X Cau Sup) ρ k = some (some st, σ)) a b,
    Trace.τI X Cau Sup hρ hall a = Trace.τI X Cau Sup hρ hall b →
      ge (tpv (Trace.plI X Cau Sup hρ hall a)) (tpv (Trace.plI X Cau Sup hρ hall b)) → b ≤ a

variable (V) in
/-- **The end theorem**, for values `V` where equal constants are equal (`ConstsOk`). -/
def EndToEnd : Prop :=
  ∀ (fixSince : Bool) (sg : Sig) (f0 : TyFormula) (py : Option String) (tnf : Enf.TNFormula)
    (o : Fragment.Out),
    Fragment.build fixSince sg f0 py tnf = .ok o → Fragment.inFragment fixSince sg f0 py tnf = true →
  ∀ (I : Interp V), let S := semOf sg f0 o I;
  ∃ N : Names String V, NamesOk sg f0 o I N ∧
  ∃ φ : UFormula S.voc, formula (Front.liftN N) f0 = some φ ∧ φ.fv = ∅ ∧
  ∀ {R : Type} (table : ℕ → table.Table V R) (prog : engine.Program V)
    (kinds : List (eval.Relation V R)) (ws : List (U32 × U64 × Option U64)) (tpv : Ext.Place → V),
    EngineOf table o.l prog kinds ws →
  ∀ (Cau Sup : Set U32) (Adm : Trace S.voc.toSignature → Prop),
    InterpOk sg I → AdmOk S sg o Adm → TpOrd (readback S o.l prog kinds ws tpv) Cau Sup tpv (I.cmp .ge) Adm → CauSup o.l Cau Sup → (∀ p ∈ Cau, SigEvent sg o p ∨ Internal o p) →
    ConstsOk V →
    SoundExt (readback S o.l prog kinds ws tpv) Cau Sup Adm φ

end EnfflashVerified
