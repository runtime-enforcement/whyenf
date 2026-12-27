/-
  **What the functions mean** (`Meaning`), and the vocabulary of the logic by names (`voc`): an event is its name with its
  number of arguments, and variables and functions are their names.
-/
import trusted.Ef.Terms
import trusted.Ef.Program

namespace EnfflashVerified
open Paper

/-- The values of the engine are those of the compiler. -/
abbrev V := Efc.EF.Val

/-- The function of the formulas that a comparison stands for. -/
def opFn : Efc.EF.Cmp → String
  | .eq => "eq" | .neq => "neq" | .lt => "lt" | .le => "leq" | .gt => "gt" | .ge => "geq"

namespace Named

/-- The functions and aggregations, built-in or the user's, as mathematical functions. A comparison is a
    function whose value is `1` where it holds. `Meaning.Ok` says what is assumed of them, which is little. -/
structure Meaning where
  arity : String → ℕ
  fn : String → List V → V
  agg : Efc.Core.Operator → (n m : ℕ) → Multiset (Fin n → V) → Finset (Fin m → V)

/-- The vocabulary, for a finite set `E` of events. -/
@[reducible] def voc (M : Meaning) (E : Finset (String × ℕ)) : Vocabulary where
  𝔻 := V
  ℰ := {e // e ∈ E}
  ι e := e.1.2
  𝕍 := String
  𝔽 := String
  ιF := M.arity
  fhat f a := M.fn f (List.ofFn a)
  Ω := Efc.Core.Operator × ℕ × ℕ
  ι' ω := ω.2
  ωhat ω := M.agg ω.1 ω.2.1 ω.2.2

end Named

end EnfflashVerified
