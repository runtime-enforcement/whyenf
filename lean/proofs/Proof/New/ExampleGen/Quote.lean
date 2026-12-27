import Proof.New.Example.Eq
import Lean
/-! The compiler's data as expressions. -/
namespace EnfflashVerified.New.Example
open Efc Lean
set_option linter.unusedVariables false

instance : ToExpr Float := ⟨fun f => .app (.const ``Float.ofBits []) (toExpr f.toBits), .const ``Float []⟩
deriving instance ToExpr for SigParse.Tok
deriving instance ToExpr for Efc.Ty
deriving instance ToExpr for Efc.Span
deriving instance ToExpr for Efc.Interval
deriving instance ToExpr for Efc.Side
deriving instance ToExpr for Efc.AggOp
deriving instance ToExpr for Efc.TTT
deriving instance ToExpr for Efc.PredKind
deriving instance ToExpr for Efc.Sup
deriving instance ToExpr for Efc.Cau
deriving instance ToExpr for Efc.FunKind
deriving instance ToExpr for Efc.Pred
deriving instance ToExpr for Efc.Func
deriving instance ToExpr for Efc.SigEntry
deriving instance ToExpr for Efc.Dom
deriving instance ToExpr for Efc.Root
deriving instance ToExpr for Efc.UEntry
/-- Only the empty map occurs in the example. -/
instance : ToExpr Efc.UF :=
  ⟨fun u => if u.map.isEmpty then mkApp2 (.const ``Inhabited.default [1]) (.const ``Efc.UF []) (.const ``Efc.instInhabitedUF [])
    else panic! "a union-find map that is not empty", .const ``Efc.UF []⟩
deriving instance ToExpr for Efc.Ctxt
def lst (t : Expr) (l : List Expr) : Expr := l.foldr (fun a b => mkApp3 (.const ``List.cons [0]) t a b) (.app (.const ``List.nil [0]) t)
partial def eX : Efc.Sexp → Expr
  | .atom a0 => mkAppN (.const (``Efc.Sexp ++ `atom) []) (#[] ++ #[toExpr a0])
  | .list a0 => mkAppN (.const (``Efc.Sexp ++ `list) []) (#[] ++ #[lst (mkAppN (.const ``Efc.Sexp []) #[]) (a0.map eX)])
instance : ToExpr (Efc.Sexp) := ⟨eX, mkAppN (.const ``Efc.Sexp []) #[]⟩
partial def eT {ν : Type} [ToExpr ν] : Efc.Term ν → Expr
  | .var a0 => mkAppN (.const (``Efc.Term ++ `var) []) (#[toTypeExpr ν] ++ #[toExpr a0])
  | .const a0 => mkAppN (.const (``Efc.Term ++ `const) []) (#[toTypeExpr ν] ++ #[toExpr a0])
  | .app a0 a1 => mkAppN (.const (``Efc.Term ++ `app) []) (#[toTypeExpr ν] ++ #[toExpr a0, lst (mkAppN (.const ``Efc.Term []) #[toTypeExpr ν]) (a1.map eT)])
instance {ν : Type} [ToExpr ν] : ToExpr (Efc.Term ν) := ⟨eT, mkAppN (.const ``Efc.Term []) #[toTypeExpr ν]⟩
partial def eC : Efc.Enf.Constr → Expr
  | .TT  => mkAppN (.const (``Efc.Enf.Constr ++ `TT) []) (#[] ++ #[])
  | .FF  => mkAppN (.const (``Efc.Enf.Constr ++ `FF) []) (#[] ++ #[])
  | .geq a0 a1 => mkAppN (.const (``Efc.Enf.Constr ++ `geq) []) (#[] ++ #[toExpr a0, toExpr a1])
  | .leq a0 a1 => mkAppN (.const (``Efc.Enf.Constr ++ `leq) []) (#[] ++ #[toExpr a0, toExpr a1])
  | .conj a0 => mkAppN (.const (``Efc.Enf.Constr ++ `conj) []) (#[] ++ #[lst (mkAppN (.const ``Efc.Enf.Constr []) #[]) (a0.map eC)])
  | .disj a0 => mkAppN (.const (``Efc.Enf.Constr ++ `disj) []) (#[] ++ #[lst (mkAppN (.const ``Efc.Enf.Constr []) #[]) (a0.map eC)])
instance : ToExpr (Efc.Enf.Constr) := ⟨eC, mkAppN (.const ``Efc.Enf.Constr []) #[]⟩
mutual
partial def eF {ν : Type} {ι : Type} [ToExpr ν] [ToExpr ι] : Efc.Form ν ι → Expr
  | .TT  => mkAppN (.const (``Efc.Form ++ `TT) []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[])
  | .FF  => mkAppN (.const (``Efc.Form ++ `FF) []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[])
  | .eqConst a0 a1 => mkAppN (.const (``Efc.Form ++ `eqConst) []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[toExpr a0, toExpr a1])
  | .pred a0 a1 => mkAppN (.const (``Efc.Form ++ `pred) []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[toExpr a0, toExpr a1])
  | .pred' a0 a1 a2 => mkAppN (.const (``Efc.Form ++ `pred') []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[toExpr a0, toExpr a1, eFm a2])
  | .flet a0 a1 a2 a3 a4 => mkAppN (.const (``Efc.Form ++ `flet) []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[toExpr a0, toExpr a1, toExpr a2, eFm a3, eFm a4])
  | .flet' a0 a1 a2 a3 a4 => mkAppN (.const (``Efc.Form ++ `flet') []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[toExpr a0, toExpr a1, toExpr a2, eFm a3, eFm a4])
  | .agg a0 a1 a2 a3 a4 => mkAppN (.const (``Efc.Form ++ `agg) []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[toExpr a0, toExpr a1, toExpr a2, toExpr a3, eFm a4])
  | .top a0 a1 a2 a3 a4 => mkAppN (.const (``Efc.Form ++ `top) []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[toExpr a0, toExpr a1, toExpr a2, toExpr a3, eFm a4])
  | .neg a0 => mkAppN (.const (``Efc.Form ++ `neg) []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[eFm a0])
  | .and a0 a1 => mkAppN (.const (``Efc.Form ++ `and) []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[toExpr a0, lst (mkAppN (.const ``Efc.F []) #[toTypeExpr ν, toTypeExpr ι]) (a1.map eFm)])
  | .or a0 a1 => mkAppN (.const (``Efc.Form ++ `or) []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[toExpr a0, lst (mkAppN (.const ``Efc.F []) #[toTypeExpr ν, toTypeExpr ι]) (a1.map eFm)])
  | .imp a0 a1 a2 => mkAppN (.const (``Efc.Form ++ `imp) []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[toExpr a0, eFm a1, eFm a2])
  | .«exists» a0 a1 => mkAppN (.const (``Efc.Form ++ `exists) []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[toExpr a0, eFm a1])
  | .«forall» a0 a1 => mkAppN (.const (``Efc.Form ++ `forall) []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[toExpr a0, eFm a1])
  | .prev a0 a1 => mkAppN (.const (``Efc.Form ++ `prev) []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[toExpr a0, eFm a1])
  | .next a0 a1 => mkAppN (.const (``Efc.Form ++ `next) []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[toExpr a0, eFm a1])
  | .once a0 a1 => mkAppN (.const (``Efc.Form ++ `once) []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[toExpr a0, eFm a1])
  | .eventually a0 a1 => mkAppN (.const (``Efc.Form ++ `eventually) []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[toExpr a0, eFm a1])
  | .historically a0 a1 => mkAppN (.const (``Efc.Form ++ `historically) []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[toExpr a0, eFm a1])
  | .always a0 a1 => mkAppN (.const (``Efc.Form ++ `always) []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[toExpr a0, eFm a1])
  | .since a0 a1 a2 a3 => mkAppN (.const (``Efc.Form ++ `since) []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[toExpr a0, toExpr a1, eFm a2, eFm a3])
  | .until a0 a1 a2 a3 => mkAppN (.const (``Efc.Form ++ `until) []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[toExpr a0, toExpr a1, eFm a2, eFm a3])
  | .type a0 a1 => mkAppN (.const (``Efc.Form ++ `type) []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[eFm a0, toExpr a1])
  | .label a0 a1 => mkAppN (.const (``Efc.Form ++ `label) []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[toExpr a0, eFm a1])
partial def eFm {ν : Type} {ι : Type} [ToExpr ν] [ToExpr ι] : Efc.F ν ι → Expr
  | .mk f i => mkAppN (.const ``Efc.F.mk []) (#[toTypeExpr ν, toTypeExpr ι] ++ #[eF f, toExpr i])
end
instance {ν : Type} {ι : Type} [ToExpr ν] [ToExpr ι] : ToExpr (Efc.F ν ι) := ⟨eFm, mkAppN (.const ``Efc.F []) #[toTypeExpr ν, toTypeExpr ι]⟩
partial def eE : Efc.Enf.Err → Expr
  | .cast a0 a1 a2 => mkAppN (.const (``Efc.Enf.Err ++ `cast) []) (#[] ++ #[toExpr a0, toExpr a1, toExpr a2])
  | .formula a0 a1 a2 => mkAppN (.const (``Efc.Enf.Err ++ `formula) []) (#[] ++ #[toExpr a0, toExpr a1, toExpr a2])
  | .conj a0 => mkAppN (.const (``Efc.Enf.Err ++ `conj) []) (#[] ++ #[lst (mkAppN (.const ``Efc.Enf.Err []) #[]) (a0.map eE)])
  | .disj a0 => mkAppN (.const (``Efc.Enf.Err ++ `disj) []) (#[] ++ #[lst (mkAppN (.const ``Efc.Enf.Err []) #[]) (a0.map eE)])
  | .rule a0 => mkAppN (.const (``Efc.Enf.Err ++ `rule) []) (#[] ++ #[toExpr a0])
instance : ToExpr (Efc.Enf.Err) := ⟨eE, mkAppN (.const ``Efc.Enf.Err []) #[]⟩
deriving instance ToExpr for Enf.Trigger
deriving instance ToExpr for Enf.Held
deriving instance ToExpr for Enf.Effect
deriving instance ToExpr for Enf.Clause
partial def eD : Efc.Enf.Deriv → Expr
  | .leaf  => mkAppN (.const (``Efc.Enf.Deriv ++ `leaf) []) (#[] ++ #[])
  | .one a0 => mkAppN (.const (``Efc.Enf.Deriv ++ `one) []) (#[] ++ #[eD a0])
  | .all a0 => mkAppN (.const (``Efc.Enf.Deriv ++ `all) []) (#[] ++ #[lst (mkAppN (.const ``Efc.Enf.Deriv []) #[]) (a0.map eD)])
  | .pick a0 a1 => mkAppN (.const (``Efc.Enf.Deriv ++ `pick) []) (#[] ++ #[toExpr a0, eD a1])
  | .ev a0 a1 => mkAppN (.const (``Efc.Enf.Deriv ++ `ev) []) (#[] ++ #[toExpr a0, eD a1])
instance : ToExpr (Efc.Enf.Deriv) := ⟨eD, mkAppN (.const ``Efc.Enf.Deriv []) #[]⟩
deriving instance ToExpr for Enf.Verdict
deriving instance ToExpr for Enf.AggInfo
deriving instance ToExpr for Enf.TopInfo
deriving instance ToExpr for Enf.Switch
deriving instance ToExpr for Enf.LetD
deriving instance ToExpr for Enf.LetPart
deriving instance ToExpr for Enf.LetRecipe
deriving instance ToExpr for Enf.Ctx
deriving instance ToExpr for Enf.St
deriving instance ToExpr for EF.EventDecl
deriving instance ToExpr for Convert.St
deriving instance ToExpr for Except
end EnfflashVerified.New.Example
