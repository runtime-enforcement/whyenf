/-
  **From the parser's syntax tree to the policy**: `Formula.init`. It writes `IFF`, `RELEASE` and `TRIGGER` with the other
  operators, and tells terms from formulas.
-/
import trusted.Program.Compiler.Syntax

namespace Efc

/-! ### Variables: `VarLike` (its part `ToSexp`, for printing, has no meaning here) -/

inductive Sexp where
  | atom : String → Sexp
  | list : List Sexp → Sexp
  deriving Inhabited, BEq, Repr

/-- Types that print as Base's `sexp_of_t`. -/
class ToSexp (α : Type) where
  toSexp : α → Sexp

export ToSexp (toSexp)

instance : ToSexp String := ⟨.atom⟩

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

/-! ### Terms -/

namespace Term
variable {ν : Type} [VarLike ν]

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

def AggOp.ofAop : Aop → AggOp
  | .sum => .sum | .avg => .avg | .med => .med | .cnt => .cnt | .min => .min | .max => .max | .std => .std

instance {ν ι} : Inhabited (Form ν ι) := ⟨.TT⟩
instance {ν ι} [Inhabited ι] : Inhabited (F ν ι) := ⟨.mk .TT default⟩

namespace F
variable {ν ι : Type}

def form : F ν ι → Form ν ι | mk f _ => f

end F

def mk {ν} (f : Form ν Unit) : F ν Unit := .mk f ()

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

end Efc
