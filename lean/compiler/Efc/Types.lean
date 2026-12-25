/-
  **The types block**: what enfflash needs only for its error messages, which no theorem uses. The
  types of the functions (the built-ins of `Sig.builtins`, then the user's functions), of the
  events of the signature, and of the columns of the table functions. enfflash stops on a function called or returning against these types, and
  refuses a log entry with an argument of another type, before the engine sees it.
-/
import Efc.Export

namespace Efc.Types

/-- `0` int, `1` string, `2` float, `3` any (a type variable: the comparisons). -/
def ty : TTT → UInt8
  | .const .int => 0 | .const .str => 1 | .const .float => 2 | _ => 3

def efTy : Ty → UInt8
  | .int => 0 | .str => 1 | .float => 2

/-- The names applied in `f`: its predicates and functions. -/
partial def applied : SFormula → List String
  | .app n ts => n :: ts.flatMap applied
  | .slet _ _ _ f g | .bop _ f _ g | .bop2 _ f g | .btop _ _ f _ g => applied f ++ applied g
  | .agg _ _ t _ f | .assign f _ t => applied t ++ applied f
  | .top _ _ ts _ f => ts.flatMap applied ++ applied f
  | .uop _ f | .sexists _ f | .sforall _ f | .utop _ _ f | .label _ f => applied f
  | .const _ | .var _ => []

/-- Each function with its parameters' types, its result's, and whether it is a built-in; each
    declared event with its arguments' types and whether the policy (`used`, the names applied in
    the formula) mentions it; each table function of the signature `sg` with the
    types of its columns. -/
def block (x : Export) (sg : Sig) (used : List String) : List UInt8 :=
  let tables := sg.filterMap fun (n, e) => match e with
    | .func f => if f.kind == .Table then some (n, f.retTtts.map ty) else none
    | _ => none
  let builtins := Sig.builtins.filterMap fun (n, e) => match e with
    | .func f => some (n, f.argTtts.map (ty ·.2), (match f.retTtts with | [t] => ty t | _ => 3), true)
    | _ => none
  let own := (x.funs.filter fun f => (builtins.find? (·.1 == f.name)).isNone).map fun f =>
    (f.name, f.paramTypes.map efTy, efTy f.ret, false)
  Bytes.list (fun (n, ps, r, b) => Bytes.str n ++ (Bytes.list (fun t => [t]) ps ++ ([r] ++ Bytes.bool b)))
      (builtins ++ own) ++
    (Bytes.list (fun (d : EF.EventDecl) => Bytes.str d.name ++ (Bytes.list (fun t => [efTy t]) d.types ++
        Bytes.bool (used.contains d.name))) x.declared ++
    Bytes.list (fun (n, ts) => Bytes.str n ++ Bytes.list (fun t => [t]) ts) tables)

end Efc.Types
