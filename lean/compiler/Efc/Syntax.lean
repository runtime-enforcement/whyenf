import Efc.Sexp
import trusted.Ef.Program
import Efc.FloatFmt

/-! The surface syntax of MFOTL formulas (`Sformula`, `MFOTL/interval.ml`, `MFOTL/time.ml`). -/

namespace Efc

/-! ### The syntax tree of a policy. The parsers make it from the text (`Parser.lean`). -/

/-- A duration in a unit; the units other than seconds carry extra seconds (`Offset`). -/
inductive Span where
  | second : Int → Span
  | minute : Int → Int → Span
  | hour : Int → Int → Span
  | day : Int → Int → Span
  | month : Int → Int → Span
  | year : Int → Int → Span
  deriving DecidableEq, Inhabited, Repr

/-- `B (i, j)` is `[i, j]`, and `U i` is `[i, ∞)`. -/
inductive Interval where
  | B : Span → Span → Interval
  | U : Span → Interval
  deriving DecidableEq, Inhabited, Repr

/-- A side: which part of a formula the compiler enforces. It has no meaning in the logic. -/
inductive Side where
  | N | L | R | LR
  deriving DecidableEq, Inhabited, Repr

/-- Constants. -/
inductive Dom where
  | int : Int → Dom
  | str : String → Dom
  | float : Float → Dom
  deriving Inhabited

/-- Terms, over variables `ν`. -/
inductive Term (ν : Type) where
  | var : ν → Term ν
  | const : Dom → Term ν
  | app : String → List (Term ν) → Term ν
  deriving Inhabited

/-- Aggregation operators. -/
inductive AggOp where
  | sum | avg | med | cnt | min | max | std | assign
  deriving DecidableEq, Inhabited, Repr

mutual
/-- Formulas. `pred'` and `flet'` are variants of `pred` and `flet` that the compiler makes; `top` is an
    aggregation by a Python function on tables; `type` and `label` are annotations. -/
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

/-- A formula with some information `ι`. -/
inductive F (ν ι : Type) where
  | mk : Form ν ι → ι → F ν ι
end

/-- The policy: variables are names, and there is no information. -/
abbrev Formula := F String Unit

namespace EF

/-- The operator of an aggregation of the formulas. -/
def aggOpOf : Efc.AggOp → AggOp
  | .sum => .sum | .avg => .avg | .med => .med | .cnt => .cnt
  | .min | .assign => .min | .max => .max | .std => .std

/-- The value of a constant. -/
def domToEf : Dom → Val
  | .int i => .int i | .str s => .str s | .float f => .float f

end EF

/-! ### Time spans and intervals (`Time.Span`, `Interval`) -/

namespace Span

def make (i : Int) : String → Except String Span
  | "" | "s" => .ok (.second i)
  | "m" => .ok (.minute i 0)
  | "h" => .ok (.hour i 0)
  | "d" => .ok (.day i 0)
  | "M" => .ok (.month i 0)
  | "y" => .ok (.year i 0)
  | u => .error s!"Invalid time unit: {u}"

def inc : Span → Span
  | second u => second (u + 1) | minute u o => minute u (o + 1) | hour u o => hour u (o + 1)
  | day u o => day u (o + 1) | month u o => month u (o + 1) | year u o => year u (o + 1)

def dec : Span → Span
  | second u => second (u - 1) | minute u o => minute u (o - 1) | hour u o => hour u (o - 1)
  | day u o => day u (o - 1) | month u o => month u (o - 1) | year u o => year u (o - 1)

/-- The span is zero: in seconds for spans of a fixed length (so that `minute 1 (-60)`, which no
    input gives, is zero, as its length is), in both fields for the others. -/
def isZero : Span → Bool
  | second u => u == 0 | minute u o => u * 60 + o == 0 | hour u o => u * 3600 + o == 0
  | day u o | month u o | year u o => u == 0 && o == 0

/-- Bounds in seconds, as `min_seconds` and `max_seconds`. -/
def minSeconds : Span → Int
  | second u => u | minute u o => u * 60 + o | hour u o => u * 3600 + o
  | day u o => u * 86400 - 3600 + o | month u o => u * 86400 * 28 - 3600 + o
  | year u o => u * 86400 * 365 - 3600 + o

def maxSeconds : Span → Int
  | second u => u | minute u o => u * 60 + o | hour u o => u * 3600 + o
  | day u o => u * 86400 + 3600 + o | month u o => u * 86400 * 31 + 3600 + o
  | year u o => u * 86400 * 365 + (u.tdiv 4 + 1) * 86400 + 3600 + o

def leq (a b : Span) : Bool := a.maxSeconds ≤ b.minSeconds

def zero : Span := .second 0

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

def full : Interval := .U Span.zero

def bounded (i j : Span) : Except String Interval :=
  if i.leq j then .ok (.B i j) else .error "empty interval"

/-- `Interval.lex`: the brackets, the bounds and their units. -/
def lex (l : Char) (i : Int) (u : String) (j : String) (v : String) (r : Char) :
    Except String Interval := do
  let a ← Span.make i u
  if j == "INFINITY" || j == "∞" || j == "*" then
    match l with
    | '[' => return .U a
    | '(' => return .U a.inc
    | _ => throw "interval lexing did not succeed"
  else
    let b ← Span.make j.toInt! v
    match l, r with
    | '[', ']' => bounded a b
    | '(', ']' => bounded a.inc b
    | '[', ')' => bounded a b.dec
    | '(', ')' => bounded a.inc b.dec
    | _, _ => throw "interval lexing did not succeed"

instance : ToSexp Interval where
  toSexp
    | B i j => .ctor "B" [toSexp (i, j)]
    | U i => .ctor "U" [toSexp i]

end Interval

/-! ### Constants, operators, sides, types -/

inductive Const where
  | bool : Bool → Const
  | int : Int → Const
  | float : Float → Const
  | str : String → Const
  deriving Inhabited

instance : ToSexp Const where
  toSexp
    | .bool b => .ctor "CBool" [toSexp b]
    | .int i => .ctor "CInt" [toSexp i]
    | .float f => .ctor "CFloat" [.atom (FloatFmt.sexpFloat f)]
    | .str s => .ctor "CStr" [toSexp s]

inductive Aop where
  | sum | avg | med | cnt | min | max | std
  deriving BEq, Inhabited, Repr

instance : ToSexp Aop where
  toSexp a := .atom <| match a with
    | .sum => "ASum" | .avg => "AAvg" | .med => "AMed" | .cnt => "ACnt"
    | .min => "AMin" | .max => "AMax" | .std => "AStd"

inductive Bop where
  | and | or | imp
  | add | sub | mul | div | pow
  | fadd | fsub | fmul | fdiv | fpow
  | eq | neq | lt | leq | gt | geq
  | conc
  deriving BEq, Inhabited, Repr

instance : ToSexp Bop where
  toSexp b := .atom <| match b with
    | .and => "BAnd" | .or => "BOr" | .imp => "BImp"
    | .add => "BAdd" | .sub => "BSub" | .mul => "BMul" | .div => "BDiv" | .pow => "BPow"
    | .fadd => "BFAdd" | .fsub => "BFSub" | .fmul => "BFMul" | .fdiv => "BFDiv" | .fpow => "BFPow"
    | .eq => "BEq" | .neq => "BNeq" | .lt => "BLt" | .leq => "BLeq" | .gt => "BGt" | .geq => "BGeq"
    | .conc => "BConc"

inductive Uop where
  | usub | ufsub | unot
  deriving BEq, Inhabited, Repr

instance : ToSexp Uop where
  toSexp u := .atom <| match u with | .usub => "USub" | .ufsub => "UFSub" | .unot => "UNot"

inductive Btop where
  | since | until | release | trigger
  deriving BEq, Inhabited, Repr

instance : ToSexp Btop where
  toSexp b := .atom <| match b with
    | .since => "BSince" | .until => "BUntil" | .release => "BRelease" | .trigger => "BTrigger"

inductive Utop where
  | next | prev | always | historically | eventually | once
  deriving BEq, Inhabited, Repr

instance : ToSexp Utop where
  toSexp u := .atom <| match u with
    | .next => "UNext" | .prev => "UPrev" | .always => "UAlways"
    | .historically => "UHistorically" | .eventually => "UEventually" | .once => "UOnce"

def Side.ofString : String → Except String Side
  | "N" => .ok .N | "L" => .ok .L | "R" => .ok .R | "LR" => .ok .LR
  | s => .error s!"invalid input for side: {s}"

instance : ToSexp Side where
  toSexp s := .atom <| match s with | .N => "N" | .L => "L" | .R => "R" | .LR => "LR"

def Ty.ofString : String → Except String Ty
  | "int" => .ok .int | "string" => .ok .str | "float" => .ok .float
  | t => .error s!"type {t} is not supported"

instance : ToSexp Ty where
  toSexp t := .atom <| match t with | .int => "TInt" | .str => "TStr" | .float => "TFloat"

instance : ToSexp Sup where
  toSexp s := .atom <| match s with
    | .Abs => "Abs" | .Itl => "Itl" | .TSup => "TSup" | .Sup => "Sup" | .Obs => "Obs" | .NonObs => "NonObs"

instance : ToSexp Cau where
  toSexp c := .atom <| match c with
    | .Itl => "Itl" | .TCau => "TCau" | .Cau => "Cau" | .NonCau => "NonCau"

namespace Enftype
def bot : Enftype := (.NonObs, .NonCau)
def cau : Enftype := (.Obs, .Cau)
def sup : Enftype := (.Sup, .NonCau)
def causup : Enftype := (.Sup, .Cau)
def obs : Enftype := (.Obs, .NonCau)
end Enftype

/-! ### Formulas -/

/-- `Sformula.t`. -/
inductive SFormula where
  | const : Const → SFormula
  | var : String → SFormula
  | app : String → List SFormula → SFormula
  | slet : String → Option Enftype → List (String × Option Ty) → SFormula → SFormula → SFormula
  | agg : String → Aop → SFormula → List String → SFormula → SFormula
  | top : List String → String → List SFormula → List String → SFormula → SFormula
  | assign : SFormula → String → SFormula → SFormula
  | bop : Option Side → SFormula → Bop → SFormula → SFormula
  | bop2 : Option (Side × Side) → SFormula → SFormula → SFormula
  | uop : Uop → SFormula → SFormula
  | sexists : List String → SFormula → SFormula
  | sforall : List String → SFormula → SFormula
  | btop : Option Side → Interval → SFormula → Btop → SFormula → SFormula
  | utop : Interval → Utop → SFormula → SFormula
  | label : String → SFormula → SFormula
  deriving Inhabited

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
