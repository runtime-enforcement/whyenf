/-
  # Policies: what the parser makes and the compiler reads (draft 11)

  The compiler and the theorems use these same definitions. What they mean is in `Tool.lean`.
-/
namespace EnfflashVerified

/-- A constant: a 64-bit integer, a truth value, a float (its bits), or a string. -/
inductive Const where
  | Int (i : Int64)
  | Bool (b : Bool)
  | Float (bits : UInt64)
  | Str (s : String)

/-- Terms: variables, constants, and functions by name. -/
inductive Term where
  | var (x : String)
  | const (c : Const)
  | app (f : String) (ts : List Term)

/-- `[lo, hi]`, in seconds; `[lo, ∞)` if `hi` is `none`. -/
structure Interval where
  lo : Nat
  hi : Option Nat

/-- **Formulas.** All other operators are definitions (below). -/
inductive MFOTL where
  | top
  | pred (e : String) (ts : List Term)
  | neg (φ : MFOTL)
  | and (φ ψ : MFOTL)
  | ex (x : String) (φ : MFOTL)
  | next (I : Interval) (φ : MFOTL)
  | prev (I : Interval) (φ : MFOTL)
  | since (I : Interval) (φ ψ : MFOTL)
  | «until» (I : Interval) (φ ψ : MFOTL)
  /-- `LET e(xs) = φ IN ψ` -/
  | letin (e : String) (xs : List String) (φ ψ : MFOTL)
  /-- `[ys] ← op(ts; gs; φ)`: `op` of the values of `ts` over all solutions of `φ`, for each value of `gs`. -/
  | agg (ys : List String) (op : String) (ts : List Term) (gs : List String) (φ : MFOTL)
  /-- `t = c`. The comparison `x < y` is `lt(x, y) = 1`. -/
  | eq (t : Term) (c : Const)
  /-- `φ`, with a hint for the compiler that has no meaning: a label, a type, or how the formula was written. -/
  | note (hint : String) (φ : MFOTL)

/-! ## The other operators

The parser makes each operator of a policy with these definitions. -/

namespace MFOTL

def bot : MFOTL := neg top
def or (φ ψ : MFOTL) : MFOTL := neg (and (neg φ) (neg ψ))
def imp (φ ψ : MFOTL) : MFOTL := neg (and φ (neg ψ))
/-- `IFF` -/
def iff (φ ψ : MFOTL) : MFOTL := and (imp φ ψ) (imp ψ φ)
/-- `FORALL` -/
def all (x : String) (φ : MFOTL) : MFOTL := neg (ex x (neg φ))
def once (I : Interval) (φ : MFOTL) : MFOTL := since I top φ
def historically (I : Interval) (φ : MFOTL) : MFOTL := neg (once I (neg φ))
def eventually (I : Interval) (φ : MFOTL) : MFOTL := «until» I top φ
def always (I : Interval) (φ : MFOTL) : MFOTL := neg (eventually I (neg φ))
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
