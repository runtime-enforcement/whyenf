/-
  **The formulas of the proofs are OneEF's** (`../../trusted/Spec/Semantics.lean`), with their free variables, their meaning
  (`Draft.Formula.sat`) and, on infinite traces, `Draft.Formula.satTr` (`Paper/MFOTL.lean`). They have `until`, which the
  compiler accepts, and `t = c` for any term `t`. `UFormula Voc` is only a shorter way to write the type. The formula
  that a policy stands for is `Gen.formula` (`Tool.lean`). Here only the intervals, in seconds.
-/
import Paper.MFOTL
import Efc.Syntax

namespace EnfflashVerified

/-- The formulas over the names of `Voc`. -/
abbrev UFormula (Voc : Draft.Vocabulary) := Draft.Formula Voc.toNames

/-! ## Intervals, in seconds -/

/-- The length of a span in seconds, if it has one. -/
def seconds : Efc.Span → Option ℕ
  | .second u => if 0 ≤ u then some u.toNat else none
  | .minute u o => if 0 ≤ u * 60 + o then some (u * 60 + o).toNat else none
  | .hour u o => if 0 ≤ u * 3600 + o then some (u * 3600 + o).toNat else none
  | .day u o => if 0 < u * 86400 - 3600 + o then some (u * 86400 - 3600 + o).toNat else none
  | .month u o => if 0 < u * 86400 * 28 - 3600 + o then some (u * 86400 * 28 - 3600 + o).toNat else none
  | .year u o => if 0 < u * 86400 * 365 - 3600 + o then some (u * 86400 * 365 - 3600 + o).toNat else none

/-- `[a, b]` or `[a, ∞)` in seconds (`none` if it is empty). -/
def interval : Efc.Interval → Option Draft.Interval
  | .B a b => do
    let a ← seconds a
    let b ← seconds b
    if a ≤ b then some ⟨a, some b⟩ else none
  | .U a => do
    let a ← seconds a
    some ⟨a, none⟩

end EnfflashVerified
