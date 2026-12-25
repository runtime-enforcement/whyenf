import Efc.Syntax

/-! MFOTL formulas (`MFOTL/MFOTL.ml`, `MFOTL/term.ml`, `src/term.ml`, `src/formula.ml`). -/

namespace Efc

/-- Finite maps, as association lists (only lookups and updates are needed). -/
abbrev AMap (α : Type) := List (String × α)

def AMap.find {α} (m : AMap α) (k : String) : Option α := (List.find? (·.1 == k) m).map (·.2)
def AMap.set {α} (m : AMap α) (k : String) (a : α) : AMap α := (k, a) :: m.filter (·.1 != k)

/-! ### Values, terms -/

/-- `Dom.t`. -/
inductive Dom where
  | int : Int → Dom
  | str : String → Dom
  | float : Float → Dom
  deriving Inhabited

/-- Equality of constants. Floats compare by their bits, so that equal constants are the same
    value (OCaml's polymorphic equality, which compares them as IEEE numbers, has `0. = -0.`;
    no test formula has both). -/
def Dom.beq : Dom → Dom → Bool
  | .int a, .int b => a == b
  | .str a, .str b => a == b
  | .float a, .float b => a.toBits == b.toBits
  | _, _ => false

instance : BEq Dom := ⟨Dom.beq⟩

instance : ToSexp Dom where
  toSexp
    | .int i => .ctor "Int" [toSexp i]
    | .str s => .ctor "Str" [.atom s]
    | .float f => .ctor "Float" [.atom (FloatFmt.sexpFloat f)]

def unitSexp : Sexp := .list []

/-- What variables must support: `Var.ident`, the order of `Set`, and printing. -/
class VarLike (ν : Type) extends BEq ν, ToSexp ν where
  ident : ν → String
  lt : ν → ν → Bool
  /-- `Var.of_ident`. -/
  ofIdent : String → ν
  /-- `Var.replace z x`: the name of `z`, with what else `x` carries. -/
  replace : ν → ν → ν

instance : VarLike String where
  ident := id
  lt a b := a < b
  ofIdent := id
  replace z _ := z

/-- Finite maps keyed by variables (`Map.t` over `Var`), as association lists. -/
abbrev VMap (ν α : Type) := List (ν × α)

namespace VMap
variable {ν α : Type} [BEq ν]
def find (m : VMap ν α) (k : ν) : Option α := (List.find? (·.1 == k) m).map (·.2)
def set (m : VMap ν α) (k : ν) (a : α) : VMap ν α := (k, a) :: m.filter (·.1 != k)
def remove (m : VMap ν α) (k : ν) : VMap ν α := m.filter (·.1 != k)
/-- `Map.of_alist_exn`. -/
def ofListExn (kvs : List (ν × α)) : Except String (VMap ν α) :=
  kvs.foldlM (fun m (k, a) => if (m.find k).isSome then .error "Map.of_alist_exn: duplicate key" else .ok (m.set k a)) []
end VMap

/-- Terms with trivial information (`Term.Make(Var)(Dom)(NoOp)(NoOp)(TrivialInfo)`). -/
inductive Term (ν : Type) where
  | var : ν → Term ν
  | const : Dom → Term ν
  | app : String → List (Term ν) → Term ν
  deriving Inhabited

namespace Term
variable {ν : Type} [VarLike ν]

mutual
def beq : Term ν → Term ν → Bool
  | var x, var y => x == y
  | const a, const b => a == b
  | app f ts, app g us => f == g && beqList ts us
  | _, _ => false

/-- Pairwise equality of two lists of the same length. -/
def beqList : List (Term ν) → List (Term ν) → Bool
  | [], [] => true
  | t :: ts, u :: us => beq t u && beqList ts us
  | _, _ => false
end

instance : BEq (Term ν) := ⟨beq⟩

partial def toSexp : Term ν → Sexp
  | var x => .list [.list [.atom "trm", .ctor "Var" [ToSexp.toSexp x]], .list [.atom "info", unitSexp]]
  | const d => .list [.list [.atom "trm", .ctor "Const" [ToSexp.toSexp d]], .list [.atom "info", unitSexp]]
  | app f ts => .list [.list [.atom "trm", .ctor "App" [.atom f, .list (ts.map toSexp)]],
      .list [.atom "info", unitSexp]]

instance : ToSexp (Term ν) := ⟨toSexp⟩

/-- `fv_list`: with repetitions, in order. -/
def fvList : List (Term ν) → List ν
  | [] => []
  | t :: ts => (match t with
    | const _ => []
    | var x => [x]
    | app _ us => fvList us) ++ fvList ts

end Term

namespace Term
/-- `src/term.ml`: `init`. -/
partial def init : SFormula → Except String (Term String)
  | .const (.bool true) => .ok (const (.int 1))
  | .const (.bool false) => .ok (const (.int 0))
  | .const (.int i) => .ok (const (.int i))
  | .const (.float f) => .ok (const (.float f))
  | .const (.str s) => .ok (const (.str s))
  | .app f ts => app f <$> ts.mapM init
  | .var s => .ok (var s)
  | .bop none t b u => do
    let f ← match b with
      | .add => pure "add" | .sub => pure "sub" | .mul => pure "mul" | .div => pure "div"
      | .pow => pure "pow" | .fadd => pure "fadd" | .fsub => pure "fsub" | .fmul => pure "fmul"
      | .fdiv => pure "fdiv" | .fpow => pure "fpow" | .eq => pure "eq" | .neq => pure "neq"
      | .lt => pure "lt" | .leq => pure "leq" | .gt => pure "gt" | .geq => pure "geq"
      | .conc => pure "conc"
      | _ => throw "Operator is not valid in term"
    return app f [← init t, ← init u]
  | .uop u t => do
    let f := match u with | .usub => "usub" | .ufsub => "ufsub" | .unot => "not"
    return app f [← init t]
  | _ => throw "Expression is not a valid term"

end Term

/-! ### Formulas -/

/-- `Aggregation.op`. -/
inductive AggOp where
  | sum | avg | med | cnt | min | max | std | assign
  deriving DecidableEq, Inhabited, Repr

instance : ToSexp AggOp where
  toSexp a := .atom <| match a with
    | .sum => "ASum" | .avg => "AAvg" | .med => "AMed" | .cnt => "ACnt"
    | .min => "AMin" | .max => "AMax" | .std => "AStd" | .assign => "AAssign"

def AggOp.ofAop : Aop → AggOp
  | .sum => .sum | .avg => .avg | .med => .med | .cnt => .cnt | .min => .min | .max => .max | .std => .std

instance : BEq Sup := ⟨fun a b => reprStr a == reprStr b⟩
instance : BEq Cau := ⟨fun a b => reprStr a == reprStr b⟩

mutual
/-- `_core_t`. -/
inductive Form (ν ι : Type) where
  | TT | FF
  | eqConst : Term ν → Dom → Form ν ι
  | pred : String → List (Term ν) → Form ν ι
  | pred' : String → List (Term ν) → F ν ι → Form ν ι
  | flet : String → Enftype → List (ν × Option Ty) → F ν ι → F ν ι → Form ν ι
  | flet' : String → Enftype → List (ν × Option Ty) → F ν ι → F ν ι → Form ν ι
  | agg : ν → AggOp → Term ν → List ν → F ν ι → Form ν ι
  | top : List ν → String → List (Term ν) → List ν → F ν ι → Form ν ι
  | neg : F ν ι → Form ν ι
  | and : Side → List (F ν ι) → Form ν ι
  | or : Side → List (F ν ι) → Form ν ι
  | imp : Side → F ν ι → F ν ι → Form ν ι
  | «exists» : ν → F ν ι → Form ν ι
  | «forall» : ν → F ν ι → Form ν ι
  | prev : Interval → F ν ι → Form ν ι
  | next : Interval → F ν ι → Form ν ι
  | once : Interval → F ν ι → Form ν ι
  | eventually : Interval → F ν ι → Form ν ι
  | historically : Interval → F ν ι → Form ν ι
  | always : Interval → F ν ι → Form ν ι
  | since : Side → Interval → F ν ι → F ν ι → Form ν ι
  | until : Side → Interval → F ν ι → F ν ι → Form ν ι
  | type : F ν ι → Enftype → Form ν ι
  | label : String → F ν ι → Form ν ι

/-- `_t`: a formula and its information. -/
inductive F (ν ι : Type) where
  | mk : Form ν ι → ι → F ν ι
end

instance {ν ι} : Inhabited (Form ν ι) := ⟨.TT⟩
instance {ν ι} [Inhabited ι] : Inhabited (F ν ι) := ⟨.mk .TT default⟩

namespace F
variable {ν ι : Type}
def form : F ν ι → Form ν ι | mk f _ => f
def info : F ν ι → ι | mk _ i => i
end F

/-- `Formula.t`: formulas with trivial information. -/
abbrev Formula := F String Unit

def mk {ν} (f : Form ν Unit) : F ν Unit := .mk f ()

section
variable {ν ι : Type} [VarLike ν] [ToSexp ι]

mutual
partial def Form.toSexp : Form ν ι → Sexp
  | .TT => .atom "TT"
  | .FF => .atom "FF"
  | .eqConst t d => .ctor "EqConst" [ToSexp.toSexp t, ToSexp.toSexp d]
  | .pred p ts => .ctor "Predicate" [.atom p, ToSexp.toSexp ts]
  | .pred' p ts f => .ctor "Predicate'" [.atom p, ToSexp.toSexp ts, F.toSexp f]
  | .flet r ty vs f g => .ctor "Let" [.atom r, ToSexp.toSexp ty, ToSexp.toSexp vs, F.toSexp f, F.toSexp g]
  | .flet' r ty vs f g => .ctor "Let'" [.atom r, ToSexp.toSexp ty, ToSexp.toSexp vs, F.toSexp f, F.toSexp g]
  | .agg s op x y f => .ctor "Agg" [ToSexp.toSexp s, ToSexp.toSexp op, ToSexp.toSexp x, ToSexp.toSexp y, F.toSexp f]
  | .top s op x y f => .ctor "Top" [ToSexp.toSexp s, .atom op, ToSexp.toSexp x, ToSexp.toSexp y, F.toSexp f]
  | .neg f => .ctor "Neg" [F.toSexp f]
  | .and s fs => .ctor "And" [ToSexp.toSexp s, .list (fs.map F.toSexp)]
  | .or s fs => .ctor "Or" [ToSexp.toSexp s, .list (fs.map F.toSexp)]
  | .imp s f g => .ctor "Imp" [ToSexp.toSexp s, F.toSexp f, F.toSexp g]
  | .exists x f => .ctor "Exists" [ToSexp.toSexp x, F.toSexp f]
  | .forall x f => .ctor "Forall" [ToSexp.toSexp x, F.toSexp f]
  | .prev i f => .ctor "Prev" [ToSexp.toSexp i, F.toSexp f]
  | .next i f => .ctor "Next" [ToSexp.toSexp i, F.toSexp f]
  | .once i f => .ctor "Once" [ToSexp.toSexp i, F.toSexp f]
  | .eventually i f => .ctor "Eventually" [ToSexp.toSexp i, F.toSexp f]
  | .historically i f => .ctor "Historically" [ToSexp.toSexp i, F.toSexp f]
  | .always i f => .ctor "Always" [ToSexp.toSexp i, F.toSexp f]
  | .since s i f g => .ctor "Since" [ToSexp.toSexp s, ToSexp.toSexp i, F.toSexp f, F.toSexp g]
  | .until s i f g => .ctor "Until" [ToSexp.toSexp s, ToSexp.toSexp i, F.toSexp f, F.toSexp g]
  | .type f ty => .ctor "Type" [F.toSexp f, ToSexp.toSexp ty]
  | .label s f => .ctor "Label" [.atom s, F.toSexp f]

partial def F.toSexp : F ν ι → Sexp
  | .mk f i => .list [.list [.atom "form", Form.toSexp f], .list [.atom "info", ToSexp.toSexp i]]
end

instance : ToSexp (F ν ι) := ⟨F.toSexp⟩
end

instance : ToSexp Unit := ⟨fun _ => unitSexp⟩

/-! ### Equality (`Poly.equal`) -/


section
variable {ν ι : Type} [VarLike ν] [BEq ι]

mutual
def Form.beq : Form ν ι → Form ν ι → Bool
  | .TT, .TT | .FF, .FF => true
  | .eqConst t d, .eqConst t' d' => t == t' && d == d'
  | .pred p ts, .pred p' ts' => p == p' && ts == ts'
  | .pred' p ts f, .pred' p' ts' f' => p == p' && ts == ts' && F.beq f f'
  | .flet r ty vs f g, .flet r' ty' vs' f' g' | .flet' r ty vs f g, .flet' r' ty' vs' f' g' =>
    r == r' && ty == ty' && vs == vs' && F.beq f f' && F.beq g g'
  | .agg s op x y f, .agg s' op' x' y' f' => s == s' && op == op' && x == x' && y == y' && F.beq f f'
  | .top s op x y f, .top s' op' x' y' f' => s == s' && op == op' && x == x' && y == y' && F.beq f f'
  | .neg f, .neg f' => F.beq f f'
  | .and s fs, .and s' fs' | .or s fs, .or s' fs' => s == s' && listBeq fs fs'
  | .imp s f g, .imp s' f' g' => s == s' && F.beq f f' && F.beq g g'
  | .exists x f, .exists x' f' | .forall x f, .forall x' f' => x == x' && F.beq f f'
  | .prev i f, .prev i' f' | .next i f, .next i' f' | .once i f, .once i' f'
  | .eventually i f, .eventually i' f' | .historically i f, .historically i' f'
  | .always i f, .always i' f' => i == i' && F.beq f f'
  | .since s i f g, .since s' i' f' g' | .until s i f g, .until s' i' f' g' =>
    s == s' && i == i' && F.beq f f' && F.beq g g'
  | .type f ty, .type f' ty' => F.beq f f' && ty == ty'
  | .label s f, .label s' f' => s == s' && F.beq f f'
  | _, _ => false

def F.beq : F ν ι → F ν ι → Bool
  | .mk f i, .mk f' i' => Form.beq f f' && i == i'

def listBeq : List (F ν ι) → List (F ν ι) → Bool
  | [], [] => true
  | f :: fs, g :: gs => F.beq f g && listBeq fs gs
  | _, _ => false
end

instance : BEq (F ν ι) := ⟨F.beq⟩
end

/-! ### Free variables -/

/-- Sets of variables, as sorted lists without duplicates (`Set.elements` order). -/
def setOfList {ν} [VarLike ν] (xs : List ν) : List ν :=
  (xs.mergeSort (fun a b => !VarLike.lt b a)).eraseDups

def setUnion {ν} [VarLike ν] (a b : List ν) : List ν := setOfList (a ++ b)

section
variable {ν ι : Type} [VarLike ν]

mutual
def fv : F ν ι → List ν
  | .mk form _ => fvForm form

def fvForm : Form ν ι → List ν
  | .TT | .FF => []
  | .eqConst t _ => setOfList (Term.fvList [t])
  | .pred _ ts => setOfList (Term.fvList ts)
  | .pred' _ ts f => setUnion (Term.fvList ts) (fv f)
  | .flet _ _ _ _ f | .flet' _ _ _ _ f | .neg f | .prev _ f | .once _ f | .historically _ f
  | .eventually _ f | .always _ f | .next _ f | .type f _ | .label _ f => fv f
  | .agg s _ _ y _ => setOfList (s :: y)
  | .top s _ _ y _ => setOfList (s ++ y)
  | .exists x f | .forall x f => (fv f).filter (fun y => VarLike.ident y != VarLike.ident x)
  | .and _ fs | .or _ fs => setOfList (fvs fs)
  | .imp _ f g | .since _ _ f g | .until _ _ f g => setUnion (fv f) (fv g)

/-- `fs.flatMap fv`. -/
def fvs : List (F ν ι) → List ν
  | [] => []
  | f :: fs => fv f ++ fvs fs
end

mutual
/-- The names of events and lets a formula reads or binds. -/
def fNames : F ν ι → List String
  | .mk form _ => formNames form

def formNames : Form ν ι → List String
  | .TT | .FF | .eqConst .. => []
  | .pred e _ => [e]
  | .pred' e _ f => e :: fNames f
  | .flet e _ _ f g | .flet' e _ _ f g => e :: (fNames f ++ fNames g)
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f
  | .once _ f | .eventually _ f | .historically _ f | .always _ f | .type f _ | .label _ f => fNames f
  | .and _ fs | .or _ fs => fNamesL fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => fNames f ++ fNames g

def fNamesL : List (F ν ι) → List String
  | [] => []
  | f :: fs => fNames f ++ fNamesL fs
end

end

/-! ### Intervals of a fixed length in seconds -/

/-- The length of a span in seconds, if it has one: for days, months and years, their
    `minSeconds` if positive (`seconds` in `../lean-verified/Spec/Formula.lean`). -/
def Span.secs? : Span → Option Nat
  | .second u => if 0 ≤ u then some u.toNat else none
  | .minute u o => if 0 ≤ u * 60 + o then some (u * 60 + o).toNat else none
  | .hour u o => if 0 ≤ u * 3600 + o then some (u * 3600 + o).toNat else none
  | .day u o => if 0 < u * 86400 - 3600 + o then some (u * 86400 - 3600 + o).toNat else none
  | .month u o => if 0 < u * 86400 * 28 - 3600 + o then some (u * 86400 * 28 - 3600 + o).toNat else none
  | .year u o => if 0 < u * 86400 * 365 - 3600 + o then some (u * 86400 * 365 - 3600 + o).toNat else none

/-- The interval has bounds in seconds and is not empty. -/
def Interval.secsOk : Interval → Bool
  | .B a b => match a.secs?, b.secs? with
    | some a, some b => decide (a ≤ b)
    | _, _ => false
  | .U a => a.secs?.isSome

section
variable {ν ι : Type}
mutual
/-- Every interval of the formula is in seconds and not empty. -/
def F.secsOk : F ν ι → Bool
  | .mk form _ => Form.secsOk form

def Form.secsOk : Form ν ι → Bool
  | .TT | .FF | .eqConst .. | .pred .. | .pred' .. => true
  | .flet _ _ _ f g | .flet' _ _ _ f g => F.secsOk f && F.secsOk g
  | .agg _ _ _ _ f | .top _ _ _ _ f | .neg f | .exists _ f | .forall _ f | .type f _ | .label _ f => F.secsOk f
  | .prev i f | .next i f | .once i f | .eventually i f | .historically i f | .always i f =>
    i.secsOk && F.secsOk f
  | .and _ fs | .or _ fs => F.secsOkL fs
  | .imp _ f g => F.secsOk f && F.secsOk g
  | .since _ i f g | .until _ i f g => i.secsOk && F.secsOk f && F.secsOk g

def F.secsOkL : List (F ν ι) → Bool
  | [] => true
  | f :: fs => F.secsOk f && F.secsOkL fs
end
end

/-! ### Plain formulas: no aggregation, table operator or let inside -/

mutual
def F.plain {ν ι : Type} : F ν ι → Bool
  | .mk form _ => Form.plain form

def Form.plain {ν ι : Type} : Form ν ι → Bool
  | .TT | .FF | .eqConst .. | .pred .. => true
  | .pred' .. | .agg .. | .top .. | .flet .. | .flet' .. => false
  | .neg f | .exists _ f | .forall _ f | .prev _ f | .next _ f | .once _ f | .eventually _ f
  | .historically _ f | .always _ f | .type f _ | .label _ f => F.plain f
  | .and _ fs | .or _ fs => F.plainList fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => F.plain f && F.plain g

def F.plainList {ν ι : Type} : List (F ν ι) → Bool
  | [] => true
  | f :: fs => F.plain f && F.plainList fs
end

/-! ### All the variables of a formula (free or bound), for the proof -/

mutual
def Term.allVars {ν : Type} : Term ν → List ν
  | .var x => [x]
  | .const _ => []
  | .app _ ts => Term.allVarsL ts
def Term.allVarsL {ν : Type} : List (Term ν) → List ν
  | [] => []
  | t :: ts => Term.allVars t ++ Term.allVarsL ts
end

mutual
def Form.allVars {ν ι : Type} : Form ν ι → List ν
  | .TT | .FF => []
  | .eqConst t _ => Term.allVars t
  | .pred _ ts => Term.allVarsL ts
  | .pred' _ ts f => Term.allVarsL ts ++ F.allVars f
  | .flet _ _ ps f g | .flet' _ _ ps f g => ps.map (·.1) ++ F.allVars f ++ F.allVars g
  | .agg s _ t ys f => s :: Term.allVars t ++ ys ++ F.allVars f
  | .top ss _ ts ys f => ss ++ Term.allVarsL ts ++ ys ++ F.allVars f
  | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f
  | .always _ f | .type f _ | .label _ f => F.allVars f
  | .and _ fs | .or _ fs => F.allVarsL fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => F.allVars f ++ F.allVars g
  | .exists x f | .forall x f => x :: F.allVars f
def F.allVars {ν ι : Type} : F ν ι → List ν
  | .mk f _ => Form.allVars f
def F.allVarsL {ν ι : Type} : List (F ν ι) → List ν
  | [] => []
  | f :: fs => F.allVars f ++ F.allVarsL fs
end

/-! ### AC simplification (`ac_simplify`) -/

def Interval.isFull : Interval → Bool
  | .B _ _ => false
  | .U a => a.isZero

def Interval.hasZero : Interval → Bool
  | .B i _ => i.isZero
  | .U i => i.isZero

section
variable {ν ι : Type} [VarLike ν] [BEq ι]

/-- `stable_dedup`. -/
def stableDedup (fs : List (F ν ι)) : List (F ν ι) :=
  (fs.foldl (fun acc f => if acc.contains f then acc else f :: acc) []).reverse

/-- `remove_subsumed`. -/
def removeSubsumed (partsOf : F ν ι → List (F ν ι)) (fs : List (F ν ι)) : List (F ν ι) :=
  let ifs := fs.zipIdx
  ifs.filterMap fun (f, i) =>
    let fp := partsOf f
    -- `g` comes before `f` in the order of (length, position), which is well founded, so that
    -- the formulas kept imply those removed
    if ifs.any (fun (g, j) => j != i && (partsOf g).all (fun c => fp.contains c) &&
        ((partsOf g).length < fp.length || ((partsOf g).length == fp.length && j < i))) then none else some f

def unpr' (f : F ν ι) : Form ν ι := match f.form with
  | .pred' _ _ g => g.form
  | x => x

def isTT : Form ν ι → Bool | .TT => true | _ => false
def isFF : Form ν ι → Bool | .FF => true | _ => false

/-- Flattening a conjunction: the conjuncts of `f'` on the same side, none if it is `⊤`. -/
def andStep (s : Side) (fs : List (F ν ι)) (f' : F ν ι) : List (F ν ι) :=
  match unpr' f' with
  | .and s' fs' => if s == s' then fs ++ fs' else fs ++ [f']
  | .TT => fs
  | _ => fs ++ [f']

def orStep (s : Side) (fs : List (F ν ι)) (f' : F ν ι) : List (F ν ι) :=
  match unpr' f' with
  | .or s' fs' => if s == s' then fs ++ fs' else fs ++ [f']
  | .FF => fs
  | _ => fs ++ [f']

def disjunctsOf (f' : F ν ι) : List (F ν ι) := match unpr' f' with | .or _ gs => gs | _ => [f']
def conjunctsOf (f' : F ν ι) : List (F ν ι) := match unpr' f' with | .and _ gs => gs | _ => [f']

def finishAnd (s : Side) (fs : List (F ν ι)) : Form ν ι :=
  if fs.any (fun f' => isFF (unpr' f')) then .FF
  else match fs with
    | [] => .TT
    | [f] => f.form
    | _ => .and s fs

def finishOr (s : Side) (fs : List (F ν ι)) : Form ν ι :=
  if fs.any (fun f' => isTT (unpr' f')) then .TT
  else match fs with
    | [] => .FF
    | [f] => f.form
    | _ => .or s fs

/-- The simplified body `f'` of an aggregation, if it has the free variables of `f` (and no
    variable that `f` has not): an aggregation reads the rows of all the free variables of its
    body, so a body with fewer has another meaning. Otherwise `f`. -/
def keepVars (f f' : F ν ι) : F ν ι :=
  if (fv f).all (fv f').contains && (F.allVars f').all (F.allVars f).eraseDups.contains then f' else f

mutual
def acSimplifyCore : Form ν ι → Form ν ι
  | .TT => .TT
  | .FF => .FF
  | .eqConst x v => .eqConst x v
  | .pred e t => .pred e t
  | .pred' e t f => .pred' e t (acSimplify f)
  | .flet r e vs f g => .flet r e vs (acSimplify f) (acSimplify g)
  | .flet' r e vs f g => .flet' r e vs (acSimplify f) (acSimplify g)
  | .agg s op x y f => .agg s op x y (keepVars f (acSimplify f))
  | .top s op x y f => .top s op x y (keepVars f (acSimplify f))
  | .neg (.mk (.neg f) _) => (acSimplify f).form
  | .neg f =>
    let f := acSimplify f
    match unpr' f with | .TT => .FF | .FF => .TT | _ => .neg f
  | .and s fs => finishAnd s (removeSubsumed disjunctsOf (stableDedup ((acSimplifyList fs).foldl (andStep s) [])))
  | .or s fs => finishOr s (removeSubsumed conjunctsOf (stableDedup ((acSimplifyList fs).foldl (orStep s) [])))
  | .imp s f g =>
    let f := acSimplify f
    let g := acSimplify g
    match unpr' f, unpr' g with
    | .FF, _ | _, .TT => .TT
    | .TT, .FF => .FF
    | .TT, _ => g.form
    | _, .FF => .neg f
    | _, _ => .imp s f g
  | .exists x f =>
    let f := acSimplify f
    match unpr' f with | .TT => .TT | .FF => .FF | _ => .exists x f
  | .forall x f =>
    let f := acSimplify f
    match unpr' f with | .TT => .TT | .FF => .FF | _ => .forall x f
  | .prev i f => .prev i (acSimplify f)
  | .next i f => .next i (acSimplify f)
  | .once i f =>
    let f := acSimplify f
    match unpr' f with
    | .FF => .FF
    | .TT => if i.hasZero then .TT else .once i f
    | _ => .once i f
  | .eventually i f =>
    let f := acSimplify f
    match unpr' f with
    | .FF => .FF
    | .TT => if i.hasZero then .TT else .eventually i f
    | _ => .eventually i f
  | .historically i f =>
    let f := acSimplify f
    match unpr' f with
    | .FF => if i.hasZero then .FF else .historically i f
    | .TT => .TT
    | _ => .historically i f
  | .always i f =>
    let f := acSimplify f
    match unpr' f with
    | .FF => if i.hasZero then .FF else .always i f
    | .TT => .TT
    | _ => .always i f
  | .since s i f g =>
    let f := acSimplify f
    let g := acSimplify g
    match unpr' f, unpr' g with
    | _, .FF => .FF
    | .FF, g' => if i.hasZero then g' else .FF  -- `⊥ S_I g` holds iff `g` does now and `0 ∈ I`
    | .TT, .TT => if i.hasZero then .TT else .once i g
    | .TT, _ => .once i g
    | _, _ => .since s i f g
  | .until s i f g =>
    let f := acSimplify f
    let g := acSimplify g
    match unpr' f, unpr' g with
    | _, .FF => .FF
    | .FF, g' => if i.hasZero then g' else .FF
    | .TT, .TT => if i.hasZero then .TT else .eventually i g
    | .TT, _ => .eventually i g
    | _, _ => .until s i f g
  | .type f ty =>
    let f := acSimplify f
    match unpr' f with | .FF => .FF | .TT => .TT | _ => .type f ty
  | .label s f =>
    let f := acSimplify f
    match unpr' f with | .FF => .FF | .TT => .TT | _ => .label s f

def acSimplify : F ν ι → F ν ι
  | .mk f i => .mk (acSimplifyCore f) i

def acSimplifyList : List (F ν ι) → List (F ν ι)
  | [] => []
  | f :: fs => acSimplify f :: acSimplifyList fs
end
end

/-! ### `Formula.init` -/

def Bop.isRelational : Bop → Bool
  | .eq | .neq | .lt | .leq | .gt | .geq => true
  | _ => false

def Const.toDom : Const → Dom
  | .bool true => .int 1 | .bool false => .int 0
  | .int i => .int i | .float f => .float f | .str s => .str s

namespace Formula

partial def initForm : SFormula → Except String Formula
  | sf => do
    let side (s : Option Side) := s.getD .N
    let form : Form Unit ← match sf with
      | .const (.bool true) => pure .TT
      | .const (.bool false) => pure .FF
      | .bop none t .eq (.const c) => pure (.eqConst (← Term.init t) c.toDom)
      | .agg s a x y t => pure (.agg s (.ofAop a) (← Term.init x) y (← initForm t))
      | .top s op x y t => pure (.top s op (← x.mapM Term.init) y (← initForm t))
      | .assign t s x => do
        let f ← initForm t
        pure (.agg s .assign (← Term.init x) (fv f) f)
      | .app p ts => pure (.pred p (← ts.mapM Term.init))
      | .slet x e y t u => pure (.flet x (e.getD Enftype.obs) y (← initForm t) (← initForm u))
      | .sexists xs t => do
        let b ← initForm t
        pure (xs.foldr (fun x f => mk (.exists x f)) b).form
      | .sforall xs t => do
        let b ← initForm t
        pure (xs.foldr (fun x f => mk (.forall x f)) b).form
      | .uop .unot t => pure (.neg (← initForm t))
      | .utop i .prev t => pure (.prev i (← initForm t))
      | .utop i .next t => pure (.next i (← initForm t))
      | .utop i .always t => pure (.always i (← initForm t))
      | .utop i .historically t => pure (.historically i (← initForm t))
      | .utop i .once t => pure (.once i (← initForm t))
      | .utop i .eventually t => pure (.eventually i (← initForm t))
      | .bop s t .and u => pure (.and (side s) [← initForm t, ← initForm u])
      | .bop s t .or u => pure (.or (side s) [← initForm t, ← initForm u])
      | .bop s t .imp u => pure (.imp (side s) (← initForm t) (← initForm u))
      | e@(.bop none _ b _) =>
        if b.isRelational then pure (.eqConst (← Term.init e) (.int 1))
        else throw "Expression is not a valid MFOTL formula"
      | .bop2 s t u => do
        let (s1, s2) := s.getD (.N, .N)
        let f ← initForm t
        let g ← initForm u
        pure (.and .N [mk (.imp s1 f g), mk (.imp s2 g f)])
      | .btop s i t .since u => pure (.since (side s) i (← initForm t) (← initForm u))
      | .btop s i t .until u => pure (.until (side s) i (← initForm t) (← initForm u))
      | .btop s i t .release u => do
        let f ← initForm t
        let g ← initForm u
        pure (.neg (mk (.until (side s) i (mk (.neg f)) (mk (.neg g)))))
      | .btop s i t .trigger u => do
        let f ← initForm t
        let g ← initForm u
        pure (.neg (mk (.since (side s) i (mk (.neg f)) (mk (.neg g)))))
      | .label s t => pure (.label s (← initForm t))
      | _ => throw "Expression is not a valid MFOTL formula"
    return mk form

/-- `Formula.init`. -/
def init (sf : SFormula) : Except String Formula := initForm sf

end Formula

/-! ### The functions and operators a formula uses -/

/-- A function, an aggregation or a table operator. -/
inductive Use where
  | fn (f : String)
  | agg (op : AggOp)
  | top (op : String) (nArgs nRes : Nat)
  deriving BEq

mutual
def Term.uses {ν : Type} : Term ν → List Use
  | .var _ | .const _ => []
  | .app f ts => .fn f :: Term.usesL ts
def Term.usesL {ν : Type} : List (Term ν) → List Use
  | [] => []
  | t :: ts => Term.uses t ++ Term.usesL ts
end

mutual
def Form.uses {ν ι : Type} : Form ν ι → List Use
  | .TT | .FF => []
  | .eqConst t _ => Term.uses t
  | .pred _ ts => Term.usesL ts
  | .pred' _ ts f => Term.usesL ts ++ F.uses f
  | .flet _ _ _ f g | .flet' _ _ _ f g => F.uses f ++ F.uses g
  | .agg _ op t _ f => .agg op :: Term.uses t ++ F.uses f
  | .top ys op ts _ f => .top op ts.length ys.length :: Term.usesL ts ++ F.uses f
  | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f
  | .always _ f | .type f _ | .label _ f => F.uses f
  | .and _ fs | .or _ fs => F.usesL fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => F.uses f ++ F.uses g
  | .exists _ f | .forall _ f => F.uses f
def F.uses {ν ι : Type} : F ν ι → List Use
  | .mk f _ => Form.uses f
def F.usesL {ν ι : Type} : List (F ν ι) → List Use
  | [] => []
  | f :: fs => F.uses f ++ F.usesL fs
end


end Efc
