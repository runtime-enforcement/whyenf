/-
  # Policies: what the parser makes and the compiler reads

  The compiler and the theorems use these same definitions. Terms and formulas are those of `Mfotl.lean`. What they mean
  is in `Tool.lean`.
-/
import trusted.Spec.Mfotl

namespace EnfflashVerified

/-- A constant: a 64-bit integer, a truth value, a float (its bits), or a string. -/
inductive Const where
  | Int (i : Int64)
  | Bool (b : Bool)
  | Float (bits : UInt64)
  | Str (s : String)

/-- What policies are written with: events, variables, functions and aggregations are strings. -/
abbrev ToolNames : Draft.Names := ⟨String, String, String, String, Const⟩

/-- Terms (`Draft.Term`): variables, constants, and functions by name. -/
abbrev Term := Draft.Term ToolNames

/-- `[lo, hi]`, in seconds; `[lo, ∞)` if `hi` is `none`. -/
abbrev Interval := Draft.Interval

/-- **Formulas**: those of the paper's definition (`Draft.Formula`). All other operators are definitions, there (`bot`, `or`,
    `imp`, `iff`, `all`, `once`, `eventually`, `always`) and below. -/
abbrev MFOTL := Draft.Formula ToolNames

/-! ## The other operators

The parser makes each operator of a policy with these definitions. -/

namespace MFOTL
open Draft.Formula

def historically (I : Interval) (φ : MFOTL) : MFOTL := neg (once I (neg φ))
def release (I : Interval) (φ ψ : MFOTL) : MFOTL := neg («until» I (neg φ) (neg ψ))
def trigger (I : Interval) (φ ψ : MFOTL) : MFOTL := neg (since I (neg φ) (neg ψ))
/-- A term as a condition (`f(x)`, `x < y`): its value is `1`. -/
def holds (t : Term) : MFOTL := eq t (.Int 1)
/-- `φ ; y <- t` (`gs`: the free variables of `φ`): `y` is the value of `t`, as the minimum of this one value. -/
def assign (y : String) (t : Term) (gs : List String) (φ : MFOTL) : MFOTL := agg [y] "MIN" [t] gs φ

end MFOTL

/-- The units of intervals, in seconds. CHOICE: a day is one hour shorter than 24 hours, a month has 28 days and a year
    365, also less one hour. So it is today. -/
def minutes (n : Nat) : Nat := 60 * n
def hours (n : Nat) : Nat := 3600 * n
def days (n : Nat) : Nat := 86400 * n - 3600
def months (n : Nat) : Nat := 28 * 86400 * n - 3600
def years (n : Nat) : Nat := 365 * 86400 * n - 3600

/-- An event that the signature declares, and whether the tool may cause and suppress it. -/
structure EventDecl where
  event : String
  arity : Nat
  causable : Bool
  suppressable : Bool

/-- The signature: the events, and its text, for the compiler only. -/
structure Sig where
  events : List EventDecl
  text : String

end EnfflashVerified
