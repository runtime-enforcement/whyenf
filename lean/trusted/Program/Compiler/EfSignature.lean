/-
  **The signature**: the events and the functions, with their types.
-/
namespace Efc

/-- Types of values. -/
inductive Ty where
  | int | str | float
  deriving DecidableEq, Inhabited, Repr

/-- The values of the engine. -/
inductive EF.Val where
  | int (i : Int) | str (s : String) | float (f : Float) | bool (b : Bool)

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
