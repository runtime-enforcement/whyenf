/-
  **The syntax tree of a policy, and the signature.** The parsers, which are trusted and not here,
  make them from the texts (`lean/compiler/Efc/Parser.lean`, `Sig.lean`).
-/
namespace Efc

/-! ## Policies -/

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

/-- Types of values. -/
inductive Ty where
  | int | str | float
  deriving DecidableEq, Inhabited, Repr

/-- How far an event can be suppressed. -/
inductive Sup where
  | Abs | Itl | TSup | Sup | Obs | NonObs
  deriving BEq, Inhabited, Repr

/-- How far an event can be caused. -/
inductive Cau where
  | Itl | TCau | Cau | NonCau
  deriving BEq, Inhabited, Repr

/-- Enforcement types. -/
abbrev Enftype := Sup × Cau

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

/-! ## Signatures -/

/-- The type of an argument. -/
inductive TTT where
  | const : Ty → TTT
  | named : String → TTT
  | tvar : String → TTT
  deriving BEq, Inhabited, Repr

inductive PredKind where
  | Trace | Predicate | External | Builtin | Let
  deriving BEq, Inhabited, Repr

/-- An event (or a predicate). -/
structure Pred where
  arity : Nat
  argTtts : List (String × TTT)
  enftype : Enftype
  rank : Nat
  kind : PredKind
  deriving Inhabited

inductive FunKind where
  | Builtin | Table | External
  deriving BEq, Inhabited, Repr

/-- A function of the user. `strict`: declared to have the property in `Meaning.Ok`. -/
structure Func where
  arity : Nat
  argTtts : List (String × TTT)
  retTtts : List TTT
  kind : FunKind
  strict : Bool
  deriving Inhabited

inductive SigEntry where
  | pred : Pred → SigEntry
  | func : Func → SigEntry
  deriving Inhabited

/-- The signature, in the order of declaration. -/
abbrev Sig := List (String × SigEntry)

def Sig.find? (s : Sig) (k : String) : Option SigEntry := (List.find? (·.1 == k) s).map (·.2)

def Sup.value : Efc.Sup → Nat
  | .NonObs => 0 | .Obs => 1 | .Sup => 2 | .TSup => 3 | .Itl => 4 | .Abs => 5

def Cau.value : Efc.Cau → Nat
  | .NonCau => 0 | .Cau => 1 | .TCau => 2 | .Itl => 3

def Enftype.isCausable (a : Enftype) : Bool := Cau.value a.2 ≥ Cau.value .Cau

def Enftype.isSuppressable (a : Enftype) : Bool := Sup.value a.1 ≥ Sup.value .Sup

end Efc
