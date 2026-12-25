/-
  **What the compiler gives the tool** (`Core.Compiled`): the program as bytes, and what its numbers stand for.
  Relations, functions, tests and operators are numbers in the program.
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

/-- An aggregation operator: one of EF, or a Python table function. -/
inductive Operator where
  | builtin (op : EF.AggOp)
  | python (fn : String)
  deriving DecidableEq

/-- What the compiler makes of a policy. The tool reads only `program` and `tables`, which are bytes; the other
    fields say what the numbers in the program stand for (`Enforces` says that the bytes `tables` say the same). -/
structure Compiled where
  program : List UInt8
  tables : List UInt8
  /-- The name of each relation. -/
  names : List String
  /-- Each function, with its number of arguments. -/
  calls : List (String × Nat)
  /-- The comparison of each number of test. -/
  tests : List EF.Cmp
  /-- Each aggregation operator, with the numbers of columns that it takes and gives. -/
  operators : List (Operator × Nat × Nat)
  /-- Whether the program reads `tp`, `ts` and `_tp`. -/
  builtins : Bool × Bool × Bool
  /-- The events that the log may contain, with their numbers of arguments. -/
  declared : List (String × Nat)

end Core

end Efc
