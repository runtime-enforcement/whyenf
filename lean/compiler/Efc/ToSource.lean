/-
  `toSource`: the program that the trusted reader gives (Figure 3, `trusted/Ef/ReadEF.lean`) as the loader's `Source`, or
  `none` if it has something that `Source` cannot hold. Not trusted: the statement speaks about the reader's program, and
  the proof shows that `toSource` loses nothing (`EfRead.toSource_di`).
-/
import trusted.Ef.ReadEF
import trusted.Ef.Source

namespace EfRead
open EnfflashVerified (Const ToolNames)
open Draft Efc.EF.Src
open Efc.EF (Val Cmp)

abbrev N := ToolNames

/-! ## `toSource` -/

/-- A constant as a value of the compiler; a float only if its bits come back (as `Pol.lean` checks for policies). -/
def toVal : Const → Option Val
  | .Int i => some (.int i.toInt)
  | .Bool b => some (.bool b)
  | .Str s => some (.str s)
  | .Float b => if (Float.ofBits b).toBits == b then some (.float (Float.ofBits b)) else none

mutual
def tTe : Term N → Option TE
  | .var x => some (.var x)
  | .const c => (toVal c).map .lit
  | .app f ts => (tTes ts).map (.app f)
def tTes : List (Term N) → Option (List TE)
  | [] => some []
  | t :: ts => do return (← tTe t) :: (← tTes ts)
end

def opOf : String → Option Cmp
  | "eq" => some .eq | "neq" => some .neq | "lt" => some .lt | "leq" => some .le | "gt" => some .gt
  | "geq" => some .ge | _ => none

/-- `t == c` is a comparison only as `f(l, r) == 1`. -/
def tEq : Term N → Const → Option FE
  | .app f [l, r], .Int k => if k == 1 then do let op ← opOf f; return .cmp (← tTe l) op (← tTe r) else none
  | _, _ => none

def tFe : Filter N → Option FE
  | .tt => some (.bool true)
  | .ff => some (.bool false)
  | .pred p ts => (tTes ts).map (.lookup p)
  | .eq t c => tEq t c
  | .and a b => do return .and (← tFe a) (← tFe b)
  | .or a b => do return .or (← tFe a) (← tFe b)
  | .not a => (tFe a).map .not

def tGa : GArg N → Option PA
  | .var x => some (.var x)
  | .val c => (toVal c).map .lit

def tAt : Atom N → Option GP
  | .pred p args => (args.mapM tGa).map (.event p)
  | .eq x c => (toVal c).map (.eqConst x)

def tK (κ : EGuard N) : Option (List GP) := (κ.head :: κ.tail).mapM tAt

def tCl : Clause N → Option EClause
  | .filter φ => (tFe φ).map (⟨[], ·⟩)
  | .guarded π (some φ) => do return ⟨← (π.head :: π.tail).mapM tK, ← tFe φ⟩
  | .guarded _ none => none

def tTy : Draft.Ty → Option Efc.Ty
  | .int => some .int | .str => some .str | .float => some .float | .bool => none

def tCol (c : Col N) : Option (String × Efc.Ty) := (tTy c.ty).map (c.var, ·)

def tOp : String → Efc.Core.Operator
  | "SUM" => .builtin .sum | "AVG" => .builtin .avg | "MED" => .builtin .med | "CNT" => .builtin .cnt
  | "MIN" => .builtin .min | "MAX" => .builtin .max | "STD" => .builtin .std
  | ω => .python ω

def tOptCl : Option (Clause N) → Option (Option EClause)
  | none => some none
  | some c => (tCl c).map some

def tIt : Item N → Option SrcItem
  | .table none lagged p cols w a r => do
      return .table lagged p (← cols.mapM tCol) w (← tCl a) (← tOptCl r)
  | .let_ none filter p cols c => do return .let_ filter p (← cols.mapM tCol) (← tCl c)
  | .agg none p cols ω ts gs rs c => do return .agg p (← cols.mapM tCol) (tOp ω) (← tTes ts) gs rs (← tCl c)
  | .rule none sign p ts delay next c φ => do
      return .rule (sign matches .plus) p (← tTes ts) delay next (← tCl c) (← tFe φ)
  | .sec k => some (.sec (k matches .fixpoint))
  | _ => none

/-- **From the reader's program to the compiler's `Source`.** The Python code (`pyinit`, the bodies) is not in
    `Source`; the loader gets it next to it, as before. -/
def toSource (P : Program N) : Option Source := do
  let events ← P.evdecls.mapM fun (p, tys) => do return (p, ← tys.mapM tTy)
  let funs ← P.funs.mapM fun (f, cols, r, _) => do return (f, ← cols.mapM (tTy ·.ty), ← tTy r)
  let items ← P.items.mapM tIt
  return ⟨events, funs, (P.funs.filter (·.2.2.2)).map (·.1), items⟩

end EfRead
