import Efc.StaticCheck

/-! # The arities of the program's names

The arities the proofs give the numbers of the program's names (`claims`): the widths of its
relations, the arguments of its tests, two for a check, the parameters of the lets (kept, pulled
or dropped), and for an obligation `Cau_x`/`Sup_x` that of `x`. The check `ok` asks that no number
gets two arities, that every number is below `2³²`, and that each obligation has the arity of its
let. The end theorem (`../lean-verified/Spec/Final.lean`) gives the semantics these arities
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
    (frontLets false f0).map (fun p => (evNumD sf D p.1, p.2)) ++ droppedClaimsD sg sf pg tnf' D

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

/-! ### The names of the input -/

/-- `n` is an event of the signature. -/
def isEvent (sg : Sig) (n : String) : Bool :=
  match sg.find? n with
  | some (.pred _) => true
  | _ => false

/-- The numbers of the program's own names: its lets (kept and pulled), their obligations, its
    checks and `_tp`. -/
def ownNumsD (D : List String) : List Nat :=
  lf.lets.map (fun d => evNumD sf D d.name) ++ (frontLets false f0).map (fun p => evNumD sf D p.1) ++
    tnf'.letNames.flatMap (fun x => [evNumD sf D ("Cau_" ++ x), evNumD sf D ("Sup_" ++ x)]) ++
    ((l.rels.zipIdx).filterMap fun x => match x.1 with | .check _ => some x.2 | _ => none) ++
    [numOfF sf.numbers.find (fun n => sf.names.size + D.idxOf n) "_tp"]

/-- The program's own names are below `2³²` and none is named, in the program's table of names,
    by an event of the signature. -/
@[noinline] def ownOkD (D : List String) : Bool :=
  (ownNumsD f0 sf l tnf' lf D).all fun k =>
    k < 4294967296 && match l.names[k]? with
      | some n => !isEvent sg n
      | none => true

/-- **The check of the input's names**. -/
def ownOk : Bool := ownOkD sg f0 sf l tnf' lf (StaticCheck.relD sf sg tnf' pg f0)

end Efc.Arity
