/-
  **Which formula of MFOTL a policy stands for** (`formula`), by names: an event is its name with its
  number of arguments, and variables and functions are their names. Types and labels are ignored.

  Intervals are in seconds. Days, months and years are not calendar units: they have the fixed lengths
  that the compiler gives the bounds of intervals, a day 86400 s minus one hour, a month 28 days minus
  one hour, a year 365 days minus one hour, plus the offset that `(` and `)` add. So a bound on the past
  such as `ONCE[1M,∞)` may hold a few days before a calendar month has passed. A span of days, months or
  years of length 0 or less (such as `0d`, which measures minus one hour) has no translation (`none`),
  nor has a negative span or an empty interval.
-/
import trusted.MFOTL
import trusted.Program

namespace EnfflashVerified
open Paper

/-- The values of the engine are those of the compiler. -/
abbrev V := Efc.EF.Val

/-- The function of the formulas that a comparison stands for. -/
def opFn : Efc.EF.Cmp → String
  | .eq => "eq" | .neq => "neq" | .lt => "lt" | .le => "leq" | .gt => "gt" | .ge => "geq"

/-- The length of a span in seconds, if it has one. -/
def seconds : Efc.Span → Option ℕ
  | .second u => if 0 ≤ u then some u.toNat else none
  | .minute u o => if 0 ≤ u * 60 + o then some (u * 60 + o).toNat else none
  | .hour u o => if 0 ≤ u * 3600 + o then some (u * 3600 + o).toNat else none
  | .day u o => if 0 < u * 86400 - 3600 + o then some (u * 86400 - 3600 + o).toNat else none
  | .month u o => if 0 < u * 86400 * 28 - 3600 + o then some (u * 86400 * 28 - 3600 + o).toNat else none
  | .year u o => if 0 < u * 86400 * 365 - 3600 + o then some (u * 86400 * 365 - 3600 + o).toNat else none

/-- `[a, b]` or `[a, ∞)` in seconds. -/
def interval : Efc.Interval → Option Interval
  | .B a b => do
    let a ← seconds a
    let b ← seconds b
    if h : a ≤ b then some (Interval.icc a b (by exact_mod_cast h)) else none
  | .U a => do
    let a ← seconds a
    some (Interval.icc a ⊤ le_top)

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

variable (M : Meaning) (E : Finset (String × ℕ))

mutual
def term : Efc.Term String → Term (voc M E)
  | .var x => .var x
  | .const d => .const (Efc.EF.domToEf d)
  | .app f ts => .app f (terms ts)
def terms : List (Efc.Term String) → List (Term (voc M E))
  | [] => []
  | t :: ts => term t :: terms ts
end

/-- The event `e` with `n` arguments, if it is in `E`. -/
def event (e : String) (n : ℕ) : Option {e // e ∈ E} := if h : (e, n) ∈ E then some ⟨_, h⟩ else none

variable {M E} in
/-- `φ ∨ ψ = ¬(¬φ ∧ ¬ψ)`. -/
def or (φ ψ : UFormula (voc M E)) : UFormula (voc M E) := .neg (.and (.neg φ) (.neg ψ))

mutual
/-- The formula that the policy `f` stands for (`none`: an interval without a length in seconds, or
    an event not in `E`). -/
def formula : Efc.F String Unit → Option (UFormula (voc M E))
  | .mk f _ => form f

def form : Efc.Form String Unit → Option (UFormula (voc M E))
  | .TT => some .top
  | .FF => some (.neg .top)
  | .eqConst t d => some (.eq (term M E t) (Efc.EF.domToEf d))
  | .pred e ts | .pred' e ts _ => do some (.pred (← event E e ts.length) (terms M E ts))
  | .flet e _ ps φ ψ | .flet' e _ ps φ ψ => do
    some (.letin (← event E e ps.length) (ps.map (·.1)) (← formula φ) (← formula ψ))
  | .agg y op t gs φ => do
    some (.agg [y] (.builtin (Efc.EF.aggOpOf op), 1, 1) [term M E t] gs (← formula φ))
  | .top ys op ts gs φ => do
    some (.agg ys (.python op, ts.length, ys.length) (terms M E ts) gs (← formula φ))
  | .neg φ => do some (.neg (← formula φ))
  | .and _ φs => conj φs
  | .or _ φs => disj φs
  | .imp _ φ ψ => do some (.neg (.and (← formula φ) (.neg (← formula ψ))))
  | .exists x φ => do some (.ex x (← formula φ))
  | .forall x φ => do some (.neg (.ex x (.neg (← formula φ))))
  | .prev i φ => do some (.prev (← interval i) (← formula φ))
  | .next i φ => do some (.next (← interval i) (← formula φ))
  | .once i φ => do some (.since (← interval i) .top (← formula φ))
  | .historically i φ => do some (.neg (.since (← interval i) .top (.neg (← formula φ))))
  | .eventually i φ => do some (.«until» (← interval i) .top (← formula φ))
  | .always i φ => do some (.neg (.«until» (← interval i) .top (.neg (← formula φ))))
  | .since _ i φ ψ => do some (.since (← interval i) (← formula φ) (← formula ψ))
  | .until _ i φ ψ => do some (.«until» (← interval i) (← formula φ) (← formula ψ))
  | .type φ _ | .label _ φ => formula φ

/-- `φ₁ ∧ … ∧ φₙ`. -/
def conj : List (Efc.F String Unit) → Option (UFormula (voc M E))
  | [] => some .top
  | [φ] => formula φ
  | φ :: φs => do some (.and (← formula φ) (← conj φs))

/-- `φ₁ ∨ … ∨ φₙ`. -/
def disj : List (Efc.F String Unit) → Option (UFormula (voc M E))
  | [] => some (.neg .top)
  | [φ] => formula φ
  | φ :: φs => do some (or (← formula φ) (← disj φs))
end

end Named

end EnfflashVerified
