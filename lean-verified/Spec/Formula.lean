/-
  The meaning of the compiler's formulas (`Efc.F`, `../lean-compiler/Efc/Formula.lean`): their
  translation into MFOTL with `until` (`Spec/MFOTL.lean`), given the numbers of the names of
  events, functions and aggregation operators, of the variables, and the value of each constant.

  The other operators are the usual abbreviations: `⊥ = ¬⊤`, `φ ∨ ψ = ¬(¬φ ∧ ¬ψ)`,
  `φ → ψ = ¬(φ ∧ ¬ψ)`, `∀x. φ = ¬∃x. ¬φ`, `◆_I φ = ⊤ S_I φ`, `■_I φ = ¬◆_I ¬φ`,
  `◇_I φ = ⊤ U_I φ`, `□_I φ = ¬◇_I ¬φ`.  A filter let is a let; `ȳ ← op(t̄; ḡ) φ` (a Python
  table operator) and `y ← agg(t; ḡ) φ` are aggregations.  Types and labels are ignored.

  Intervals are in seconds.  Days, months and years are not calendar units here: they have the
  fixed lengths the compiler gives the bounds of intervals (`Span.minSeconds`), a day 86400 s
  minus one hour, a month 28 days minus one hour, a year 365 days minus one hour, plus the offset
  that `(` and `)` add.  The guarantee is about these lengths, so a bound on the past such as
  `ONCE[1M,∞)` may hold a few days before a calendar month has passed.  A span of days, months or
  years of length 0 or less (such as `0d`, which measures minus one hour) has no translation
  (`none`), nor has a negative span or an empty interval.
-/
import Spec.MFOTL
import Efc.Formula

namespace EnfflashVerified
open Paper Aeneas.Std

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

/-- The numbers of the names, and the values of the constants. -/
structure Names (ν V : Type) where
  /-- Events and lets. -/
  ev : String → U32
  fn : String → U32
  agg : Efc.AggOp → U32
  /-- Python table operators. -/
  op : String → U32
  var : ν → U32
  dom : Efc.Dom → V

variable {ν V : Type} {S : EnfflashCore.Sem V} (N : Names ν V)

mutual
def term : Efc.Term ν → Term S.voc
  | .var x => .var (N.var x)
  | .const d => .const (N.dom d)
  | .app f ts => .app (N.fn f) (terms ts)

def terms : List (Efc.Term ν) → List (Term S.voc)
  | [] => []
  | t :: ts => term t :: terms ts
end

namespace UFormula
def bot : UFormula S.voc := .neg .top
def or (φ ψ : UFormula S.voc) : UFormula S.voc := .neg (.and (.neg φ) (.neg ψ))
def imp (φ ψ : UFormula S.voc) : UFormula S.voc := .neg (.and φ (.neg ψ))
def all (x : U32) (φ : UFormula S.voc) : UFormula S.voc := .neg (.ex x (.neg φ))
def once (I : Interval) (φ : UFormula S.voc) : UFormula S.voc := .since I .top φ
def historically (I : Interval) (φ : UFormula S.voc) : UFormula S.voc := .neg (once I (.neg φ))
def alwaysI (I : Interval) (φ : UFormula S.voc) : UFormula S.voc := .neg (eventually I (.neg φ))
end UFormula

mutual
/-- The formula that `f` stands for. -/
def formula : Efc.F ν Unit → Option (UFormula S.voc)
  | .mk f _ => form f

def form : Efc.Form ν Unit → Option (UFormula S.voc)
  | .TT => some .top
  | .FF => some UFormula.bot
  | .eqConst t d => some (.eq (term N t) (N.dom d))
  | .pred e ts => some (.pred (N.ev e) (terms N ts))
  | .pred' e ts _ => some (.pred (N.ev e) (terms N ts))
  | .flet e _ ps φ ψ | .flet' e _ ps φ ψ => do
    some (.letin (N.ev e) (ps.map fun p => N.var p.1) (← formula φ) (← formula ψ))
  | .agg y op t gs φ => do
    some (.agg [N.var y] (N.agg op) [term N t] (gs.map N.var) (← formula φ))
  | .top ys op ts gs φ => do
    some (.agg (ys.map N.var) (N.op op) (terms N ts) (gs.map N.var) (← formula φ))
  | .neg φ => do some (.neg (← formula φ))
  | .and _ φs => conj φs
  | .or _ φs => disj φs
  | .imp _ φ ψ => do some (UFormula.imp (← formula φ) (← formula ψ))
  | .exists x φ => do some (.ex (N.var x) (← formula φ))
  | .forall x φ => do some (UFormula.all (N.var x) (← formula φ))
  | .prev i φ => do some (.prev (← interval i) (← formula φ))
  | .next i φ => do some (.next (← interval i) (← formula φ))
  | .once i φ => do some (UFormula.once (← interval i) (← formula φ))
  | .eventually i φ => do some (UFormula.eventually (← interval i) (← formula φ))
  | .historically i φ => do some (UFormula.historically (← interval i) (← formula φ))
  | .always i φ => do some (UFormula.alwaysI (← interval i) (← formula φ))
  | .since _ i φ ψ => do some (.since (← interval i) (← formula φ) (← formula ψ))
  | .until _ i φ ψ => do some (.«until» (← interval i) (← formula φ) (← formula ψ))
  | .type φ _ => formula φ
  | .label _ φ => formula φ

/-- `φ₁ ∧ … ∧ φₙ`, `⊤` if `n = 0`. -/
def conj : List (Efc.F ν Unit) → Option (UFormula S.voc)
  | [] => some .top
  | [φ] => formula φ
  | φ :: φs => do some (.and (← formula φ) (← conj φs))

/-- `φ₁ ∨ … ∨ φₙ`, `⊥` if `n = 0`. -/
def disj : List (Efc.F ν Unit) → Option (UFormula S.voc)
  | [] => some UFormula.bot
  | [φ] => formula φ
  | φ :: φs => do some (UFormula.or (← formula φ) (← disj φs))
end

end EnfflashVerified
