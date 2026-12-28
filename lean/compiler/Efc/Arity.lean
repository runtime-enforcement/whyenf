import Efc.StaticCheck
import Efc.Check

/-! # The arities of the program's names

The arities the proofs give the numbers of the program's names (`claims`): the widths of its
relations, the arguments of its tests, two for a check, the parameters of the lets (kept, pulled
or dropped), and for an obligation `Cau_x`/`Sup_x` that of `x`. The check `ok` asks that no number
gets two arities, that every number is below `2³²`, and that each obligation has the arity of its
let. The end theorem (`../proofs/Spec/Final.lean`) gives the semantics these arities
(`Arity.of`), so that the user need not. -/

namespace Efc.Arity

/-- The number of a name: the one `find` gives, else `off`'s. -/
def numOfF (find : String → Option Nat) (off : String → Nat) (s : String) : Nat :=
  match find s with
  | some k => k
  | none => off s

variable (sg : Sig) (f0 : TyFormula) (sf : Load.St) (l : Core.Loaded) (pg : EF.Program)
  (tnf' : Enf.TNFormula) (lf : LFormula TVar)

/-- The number of the event or let `s`, the names the loader does not know being numbered after
    its own in the order of `D` (`StaticCheck.relD`). -/
def evNumD (D : List String) (s : String) : Nat :=
  numOfF sf.numbers.find (fun n => sf.names.size + D.idxOf n) (EF.san s)

/-- The number of the event or let `s` (`StaticCheck.staticOff` for the names the loader does not
    know). -/
def evNum (s : String) : Nat := evNumD sf (StaticCheck.relD sf sg tnf' pg f0) s

/-- The arity of the relation number `i`: its width, its test's arguments, or two for a check. -/
def relClaim (r : Core.Rel) (i : Nat) : Option (Nat × Nat) :=
  match r with
  | .rows w _ => some (i, w)
  | .test args _ => some (i, args.length)
  | .check _ => some (i, 2)

/-- The arity of each relation of the loaded program. -/
def relClaims : List (Nat × Nat) := (l.rels.zipIdx).filterMap fun x => relClaim x.1 x.2

/-- The lets dropped in compression, with their parameters. -/
def droppedClaimsD (D : List String) : List (Nat × Nat) :=
  match EF.compileStages sg tnf' with
  | .ok (items, _, _) =>
    let kept := pg.items.map EF.Item.defName
    items.filterMap fun
      | .let_ a => if kept.contains a.name then none else some (sf.names.size + D.idxOf a.name, a.params.length)
      | _ => none
  | .error _ => []

/-- The claims of the relations and of the lets kept, pulled (`frontLets`) and dropped. -/
def baseClaimsD (D : List String) : List (Nat × Nat) :=
  relClaims l ++ lf.lets.map (fun d => (evNumD sf D d.name, d.args.length)) ++
    (frontLets false f0 (sg.usedNames f0)).map (fun p => (evNumD sf D p.1, p.2)) ++ droppedClaimsD sg sf pg tnf' D

/-- The claims, with the obligations `Cau_x`/`Sup_x` of the arity of their let `x`. -/
@[noinline] def claimsD (D : List String) : List (Nat × Nat) :=
  let B := baseClaimsD sg f0 sf l pg tnf' lf D
  B ++ tnf'.letNames.flatMap fun x => [true, false].filterMap fun b =>
    (B.lookup (evNumD sf D x)).map fun a => (evNumD sf D ((if b then "Cau_" else "Sup_") ++ x), a)

/-- **The claims**. -/
def claims : List (Nat × Nat) := claimsD sg f0 sf l pg tnf' lf (StaticCheck.relD sf sg tnf' pg f0)

/-- The arity of the number `p`: its first claim's, `0` if none. -/
def of (p : Nat) : Nat := ((claims sg f0 sf l pg tnf' lf).lookup p).getD 0

/-- No number has two arities. -/
def functional (L : List (Nat × Nat)) : Bool :=
  L.all fun (p, a) => L.all fun (q, b) => p != q || a == b

/-- The check, with `D` computed once. -/
@[noinline] def okD (D : List String) : Bool :=
  let L := claimsD sg f0 sf l pg tnf' lf D
  functional L && L.all (fun p => p.1 < 4294967296) &&
    tnf'.letNames.all fun x => [true, false].all fun b =>
      L.lookup (evNumD sf D ((if b then "Cau_" else "Sup_") ++ x)) == L.lookup (evNumD sf D x) &&
        evNumD sf D ((if b then "Cau_" else "Sup_") ++ x) < 4294967296 && evNumD sf D x < 4294967296

/-- **The check**: one arity per number, numbers below `2³²`, and obligations of their lets'
    arities. -/
def ok : Bool := okD sg f0 sf l pg tnf' lf (StaticCheck.relD sf sg tnf' pg f0)

/-- All numbers that `evNumD` gives are below `2³²`: those of the loader's names and those after them (of lets that were
    inlined or dropped). -/
def fewNames : Bool := decide (sf.names.size + (StaticCheck.relD sf sg tnf' pg f0).length < 4294967296)

/-- The message of a check that fails: `why`, or that the numbers do not fit, if they are not `few`. -/
@[macro_inline] def orSize (good few : Bool) (why : String) : String :=
  if good || few then why else "the program's lists and numbers fit the engine's types"

/-! ### The names of the input -/

/-- `n` is an event of the signature. -/
def isEvent (sg : Sig) (n : String) : Bool :=
  match sg.find? n with
  | some (.pred _) => true
  | _ => false

/-- The numbers of the program's own names: its lets (kept and pulled), their obligations, its
    checks and `_tp`. -/
def ownNumsD (D : List String) : List Nat :=
  lf.lets.map (fun d => evNumD sf D d.name) ++ (frontLets false f0 (sg.usedNames f0)).map (fun p => evNumD sf D p.1) ++
    tnf'.letNames.flatMap (fun x => [evNumD sf D ("Cau_" ++ x), evNumD sf D ("Sup_" ++ x)]) ++
    ((l.rels.zipIdx).filterMap fun x => match x.1 with | .check _ => some x.2 | _ => none) ++
    [numOfF sf.numbers.find (fun n => sf.names.size + D.idxOf n) "_tp"]

/-- The program's own names are below `2³²` and none is named, in the program's table of names,
    by an event of the signature. -/
@[noinline] def ownOkD (D : List String) : Bool :=
  (ownNumsD sg f0 sf l tnf' lf D).all fun k =>
    k < 4294967296 && match l.names[k]? with
      | some n => !isEvent sg n
      | none => true

/-- The name is one the driver hides from its output (`is_internal` in `lean/trusted/Program/Rust/output.rs`):
    an obligation's. -/
def isInternal (n : String) : Bool := n.startsWith "Cau_" || n.startsWith "Sup_"

/-- No let of the program and no event of the signature has an obligation's name. -/
@[noinline] def internalOkD (D : List String) : Bool :=
  (lf.lets.map (fun d => evNumD sf D d.name) ++ (frontLets false f0 (sg.usedNames f0)).map (fun p => evNumD sf D p.1)).all
    (fun k => match l.names[k]? with
      | some n => !isInternal n
      | none => true) &&
  sg.all fun (n, _) => !(isEvent sg n && isInternal n)

def internalOk : Bool := internalOkD sg f0 sf l lf (StaticCheck.relD sf sg tnf' pg f0)

/-- `n` is an event of the signature whose enforcement type `ok` accepts. -/
def sigEvWith (sg : Sig) (n : String) (ok : Enftype → Bool) : Bool :=
  match sg.find? n with
  | some (.pred p) => ok p.enftype
  | _ => false

/-- Every event a rule causes is a causable event of the signature or an obligation, every event a
    rule suppresses a suppressable event of the signature. -/
def effectsOk (sg : Sig) (l : Core.Loaded) : Bool :=
  (Check.rules l.prog).all fun r => match l.names[r.event]? with
    | some n => if r.cause then sigEvWith sg n Enftype.isCausable || isInternal n
                else sigEvWith sg n Enftype.isSuppressable
    | none => false

/-- No event of the signature that the formula names is renamed by sanitizing. -/
def namesKept (sg : Sig) (f0 : TyFormula) : Bool :=
  (fNames f0).all fun e => !isEvent sg e || EF.san e == e

/-- **The check of the input's names**. -/
def ownOk : Bool := ownOkD sg f0 sf l tnf' lf (StaticCheck.relD sf sg tnf' pg f0)

/-- Each name of the table of names has the number of its place: the names are distinct. -/
def namesApart (sf : Load.St) : Bool :=
  sf.names.toList.zipIdx.all fun (n, p) => sf.numbers.find n == some p

/-! ### Functions and operators -/

/-- The functions of the signature (the builtins among them), in order. -/
def sigFuns (sg : Sig) : List String := sg.filterMap fun (n, e) => match e with | .func _ => some n | _ => none

/-- The arity the signature gives the function `f`. -/
def sigArity (sg : Sig) (f : String) : Option Nat :=
  match sg.find? f with
  | some (.func fn) => some fn.arity
  | _ => none

/-- The number of the function `f`: the loader's, else after them in the order of the signature's
    functions. -/
def fnNum (sg : Sig) (sf : Load.St) (f : String) : Nat :=
  (sf.calls.findIdx? (· == f)).getD (sf.calls.size + (sigFuns sg).idxOf f)

/-- The function of the number `k` (`fnNum`'s inverse). -/
def fnName (sg : Sig) (sf : Load.St) (k : Nat) : String :=
  match sf.calls[k]? with
  | some f => f
  | none => (sigFuns sg).getD (k - sf.calls.size) ""

mutual
/-- The applications in a term of the engine, with their numbers of arguments. -/
def termApps : Core.Term → List (Nat × Nat)
  | .var _ | .const _ => []
  | .app f ts => (f, ts.length) :: termsApps ts
def termsApps : List Core.Term → List (Nat × Nat)
  | [] => []
  | t :: ts => termApps t ++ termsApps ts
end

/-- The arities of the functions: the signature's, and those of their applications in the rules
    and in the instances the front end inlines. -/
def fnClaims : List (Nat × Nat) :=
  (sigFuns sg).filterMap (fun f => (sigArity sg f).map (fnNum sg sf f, ·)) ++
    (Check.rules l.prog).flatMap (fun r => termsApps r.args) ++
    (frontFuns false f0 (sg.usedNames f0)).map (fun p => (fnNum sg sf p.1, p.2))

/-- The arity of the function number `k`. -/
def fnOf (k : Nat) : Nat := ((fnClaims sg f0 sf l).lookup k).getD 0

/-- The arities of the aggregation operators: the arguments and results of their aggregations. -/
def opClaims : List (Core.Operator × Nat × Nat) :=
  l.prog.defs.filterMap fun
    | .agg p f args groups _ _ => (l.operators[f]?).map fun op =>
        (op, args.length, (Check.width l.rels p).getD 0 - groups.length)
    | _ => none

/-- The arity of the operator `op`. -/
def opOf (op : Core.Operator) : Nat × Nat := ((opClaims l).lookup op).getD (0, 0)

/-- **The check of the functions and operators**: one arity each, function numbers below `2³²`,
    the functions of the instances and the comparisons named in the signature, and every
    aggregation's operator in the table, and the functions in its arguments called with their arity. -/
def fnOk : Bool :=
  let L := fnClaims sg f0 sf l
  functional L && L.all (fun p => p.1 < 4294967296) &&
    l.calls == sf.calls.toList && sf.calls.toList.zipIdx.all (fun (g, k) => fnNum sg sf g == k) &&
    (frontFuns false f0 (sg.usedNames f0)).all (fun p => (sigFuns sg).contains p.1) &&
    ["eq", "neq", "lt", "leq", "gt", "geq"].all (fun f => (sigFuns sg).contains f && sigArity sg f == some 2) &&
    (let O := opClaims l
     O.all fun (p, a) => O.all fun (q, b) => p != q || a == b) &&
    l.prog.defs.all fun
      | .agg _ f args _ _ _ => f < l.operators.length && (termsApps args).all fun q => L.lookup q.1 == some q.2
      | _ => true

/-- **The check of the formula's names**: the engine's table of names is the loader's, the
    formula's functions are the signature's, and its aggregations and table operators are among the
    program's operators, with the arities they have in the formula. -/
def usesOk : Bool :=
  l.names == sf.names.toList && decide (l.operators.length < 4294967296) &&
    (F.uses f0).all fun
      | .fn f => (sigArity sg f).isSome
      | .agg op => l.operators.contains (.builtin (EF.aggOpOf op)) && opOf l (.builtin (EF.aggOpOf op)) == (1, 1)
      | .top op n m => l.operators.contains (.python op) && opOf l (.python op) == (n, m)

end Efc.Arity
