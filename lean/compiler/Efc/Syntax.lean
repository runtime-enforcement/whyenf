import Efc.Sexp
import trusted.Program.Compiler.Syntax
import Efc.FloatFmt

/-! What the compiler adds to the syntax of policies (`../../trusted/Program/Compiler/Syntax.lean`), mostly for printing. -/

namespace Efc

namespace EF

/-- The operator of an aggregation of the formulas. -/
def aggOpOf : Efc.AggOp → AggOp
  | .sum => .sum | .avg => .avg | .med => .med | .cnt => .cnt
  | .min | .assign => .min | .max => .max | .std => .std

/-- The value of a constant. -/
def domToEf : Dom → Val
  | .int i => .int i | .str s => .str s | .float f => .float f

end EF

namespace Span

/-- The span is zero: in seconds for spans of a fixed length (so that `minute 1 (-60)`, which no
    input gives, is zero, as its length is), in both fields for the others. -/
def isZero : Span → Bool
  | second u => u == 0 | minute u o => u * 60 + o == 0 | hour u o => u * 3600 + o == 0
  | day u o | month u o | year u o => u == 0 && o == 0

instance : ToSexp Span where
  toSexp
    | second u => .ctor "Second" [toSexp u]
    | minute u o => .ctor "Minute" [toSexp (u, o)]
    | hour u o => .ctor "Hour" [toSexp (u, o)]
    | day u o => .ctor "Day" [toSexp (u, o)]
    | month u o => .ctor "Month" [toSexp (u, o)]
    | year u o => .ctor "Year" [toSexp (u, o)]

end Span

namespace Interval

instance : ToSexp Interval where
  toSexp
    | B i j => .ctor "B" [toSexp (i, j)]
    | U i => .ctor "U" [toSexp i]

end Interval

instance : ToSexp Const where
  toSexp
    | .bool b => .ctor "CBool" [toSexp b]
    | .int i => .ctor "CInt" [toSexp i]
    | .float f => .ctor "CFloat" [.atom (FloatFmt.sexpFloat f)]
    | .str s => .ctor "CStr" [toSexp s]

instance : ToSexp Aop where
  toSexp a := .atom <| match a with
    | .sum => "ASum" | .avg => "AAvg" | .med => "AMed" | .cnt => "ACnt"
    | .min => "AMin" | .max => "AMax" | .std => "AStd"

instance : ToSexp Bop where
  toSexp b := .atom <| match b with
    | .and => "BAnd" | .or => "BOr" | .imp => "BImp"
    | .add => "BAdd" | .sub => "BSub" | .mul => "BMul" | .div => "BDiv" | .pow => "BPow"
    | .fadd => "BFAdd" | .fsub => "BFSub" | .fmul => "BFMul" | .fdiv => "BFDiv" | .fpow => "BFPow"
    | .eq => "BEq" | .neq => "BNeq" | .lt => "BLt" | .leq => "BLeq" | .gt => "BGt" | .geq => "BGeq"
    | .conc => "BConc"

instance : ToSexp Uop where
  toSexp u := .atom <| match u with | .usub => "USub" | .ufsub => "UFSub" | .unot => "UNot"

instance : ToSexp Btop where
  toSexp b := .atom <| match b with
    | .since => "BSince" | .until => "BUntil" | .release => "BRelease" | .trigger => "BTrigger"

instance : ToSexp Utop where
  toSexp u := .atom <| match u with
    | .next => "UNext" | .prev => "UPrev" | .always => "UAlways"
    | .historically => "UHistorically" | .eventually => "UEventually" | .once => "UOnce"

instance : ToSexp Side where
  toSexp s := .atom <| match s with | .N => "N" | .L => "L" | .R => "R" | .LR => "LR"

instance : ToSexp Ty where
  toSexp t := .atom <| match t with | .int => "TInt" | .str => "TStr" | .float => "TFloat"

instance : ToSexp Sup where
  toSexp s := .atom <| match s with
    | .Abs => "Abs" | .Itl => "Itl" | .TSup => "TSup" | .Sup => "Sup" | .Obs => "Obs" | .NonObs => "NonObs"

instance : ToSexp Cau where
  toSexp c := .atom <| match c with
    | .Itl => "Itl" | .TCau => "TCau" | .Cau => "Cau" | .NonCau => "NonCau"

partial def SFormula.toSexp : SFormula → Sexp
  | .const c => .ctor "SConst" [ToSexp.toSexp c]
  | .var x => .ctor "SVar" [.atom x]
  | .app f ts => .ctor "SApp" [.atom f, .list (ts.map toSexp)]
  | .slet r ty ps f g => .ctor "SLet" [.atom r, ToSexp.toSexp ty, ToSexp.toSexp ps, toSexp f, toSexp g]
  | .agg s a t gs f => .ctor "SAgg" [.atom s, ToSexp.toSexp a, toSexp t, ToSexp.toSexp gs, toSexp f]
  | .top xs op ts gs f =>
    .ctor "STop" [ToSexp.toSexp xs, .atom op, .list (ts.map toSexp), ToSexp.toSexp gs, toSexp f]
  | .assign f x t => .ctor "SAssign" [toSexp f, .atom x, toSexp t]
  | .bop s f b g => .ctor "SBop" [ToSexp.toSexp s, toSexp f, ToSexp.toSexp b, toSexp g]
  | .bop2 s f g => .ctor "SBop2" [ToSexp.toSexp s, toSexp f, .atom "BIff", toSexp g]
  | .uop u f => .ctor "SUop" [ToSexp.toSexp u, toSexp f]
  | .sexists xs f => .ctor "SExists" [ToSexp.toSexp xs, toSexp f]
  | .sforall xs f => .ctor "SForall" [ToSexp.toSexp xs, toSexp f]
  | .btop s i f b g => .ctor "SBtop" [ToSexp.toSexp s, ToSexp.toSexp i, toSexp f, ToSexp.toSexp b, toSexp g]
  | .utop i u f => .ctor "SUtop" [ToSexp.toSexp i, ToSexp.toSexp u, toSexp f]
  | .label l f => .ctor "SLabel" [.atom l, toSexp f]

instance : ToSexp SFormula := ⟨SFormula.toSexp⟩

end Efc
