/-
  **The program that the compiler gives the engine** (`Core.Loaded`). Relations, variables, functions
  and tests are numbers. The types have the shapes of the engine's own types, and `Engine.lean` copies
  one into the other.
-/
import trusted.Syntax

namespace Efc

namespace EF

/-- The values of the engine. -/
inductive Val where
  | int (i : Int) | str (s : String) | float (f : Float) | bool (b : Bool)

/-- Comparisons. -/
inductive Cmp | eq | neq | lt | le | gt | ge deriving BEq

/-- The aggregation operators of the engine. -/
inductive AggOp | sum | avg | med | cnt | min | max | std
  deriving DecidableEq

/-- The operator of an aggregation of the formulas. -/
def aggOpOf : Efc.AggOp → AggOp
  | .sum => .sum | .avg => .avg | .med => .med | .cnt => .cnt
  | .min | .assign => .min | .max => .max | .std => .std

/-- The value of a constant. -/
def domToEf : Dom → Val
  | .int i => .int i | .str s => .str s | .float f => .float f

end EF

namespace Core

inductive Term where
  | var (x : Nat)
  | const (v : EF.Val)
  | app (f : Nat) (args : List Term)
  deriving Inhabited

inductive Arg where
  | var (x : Nat)
  | val (v : EF.Val)
  deriving Inhabited

inductive Atom where
  | pred (p : Nat) (args : List Arg)
  | eq (x : Nat) (v : EF.Val)
  deriving Inhabited

inductive Filter where
  | tt
  | ff
  | pred (p : Nat) (args : List Term)
  | and (a b : Filter)
  | or (a b : Filter)
  | not (a : Filter)
  deriving Inhabited

/-- `guards` is a disjunction of conjunctions; no guards means only the filter. -/
structure Clause where
  guards : List (List Atom)
  filter : Filter
  deriving Inhabited

/-- When the effect of a rule happens; the second number is its excuse. -/
inductive When where
  | now
  | delay (n : Nat) (excuse : Nat)
  | next (n : Nat) (excuse : Nat)
  deriving Inhabited

structure Rule where
  cause : Bool
  event : Nat
  args : List Term
  when : When
  trigger : Clause
  deriving Inhabited

structure Section where
  fixpoint : Bool
  rules : List Rule
  deriving Inhabited

inductive Def where
  | table (p : Nat) (cols : List Nat) (add : Clause) (remove : Option Clause)
  | lagged (p : Nat) (cols : List Nat) (a : Nat) (b : Option Nat) (add : Clause)
  | let_ (p : Nat) (cols : List Nat) (body : Clause)
  | agg (p : Nat) (f : Nat) (args : List Term) (groups vars : List Nat) (body : Clause)
  deriving Inhabited

structure Program where
  defs : List Def
  sections : List Section
  /-- For each relation, the definitions that read it, directly or through filter lets. -/
  readers : List (List Nat)
  /-- The excuses of deferred effects: number 0 has none. -/
  excuses : List (List Clause)
  deriving Inhabited

/-- What a relation is: rows of `width` columns (events, tables, lets and aggregations;
    `sparse` for events), a filter let, or a test decided by a function. -/
inductive Rel where
  | rows (width : Nat) (sparse : Bool)
  | test (args : List Arg) (c : Clause)
  | check (f : Nat)
  deriving Inhabited

/-- An aggregation operator: one of EF, or a Python table function. -/
inductive Operator where
  | builtin (op : EF.AggOp)
  | python (fn : String)
  deriving DecidableEq

/-- Everything the engine needs, and the names of its numbers. -/
structure Loaded where
  prog : Program
  rels : List Rel
  /-- The windows of the tables without lag: relation, `a`, `b`. -/
  windows : List (Nat × Nat × Option Nat)
  /-- The name of each relation. -/
  names : List String
  /-- The function of each number of function. -/
  calls : List String
  /-- The comparison of each number of test. -/
  tests : List EF.Cmp
  operators : List Operator
  /-- Whether a clause reads `tp`, `ts` and `_tp`. -/
  builtins : Bool × Bool × Bool

end Core

/-- The number of columns of the relation `p`, if it has rows. -/
def Check.width (rels : List Core.Rel) (p : Nat) : Option Nat :=
  match rels[p]? with
  | some (.rows w _) => some w
  | _ => none

end Efc
