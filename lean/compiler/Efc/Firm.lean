import Efc.Choose

/-!
  **Constants in LETs** (`firm`), for the further attempts. If a part `TRUE` or `FALSE` settles the formula of a LET, as in
  `LET e(x) = h(x) AND FALSE IN …`, the simplification takes `x` or an aggregation from it, and the policy is refused: the
  type of `x`, or the aggregation's operator, is missing. Here `TRUE` becomes `0 = 0` and `FALSE` becomes `NOT 0 = 0`,
  which the simplification leaves as they are.
-/
namespace Efc.Pol
open EnfflashVerified (MFOTL)

def zeroEq : MFOTL := .note (words ["eq"]) (.eq (.const (.Int 0)) (.Int 0))

/-- `b`: in the formula of a LET. -/
def firms : Bool → MFOTL → MFOTL
  | b, .note h .top => if b then zeroEq else .note h .top
  | b, .note h (.neg .top) => if b then .note (words ["neg"]) (.neg zeroEq) else .note h (.neg .top)
  | _, .top => .top
  | _, .pred e ts => .pred e ts
  | _, .eq t d => .eq t d
  | b, .note h φ => .note h (firms b φ)
  | b, .neg φ => .neg (firms b φ)
  | b, .ex x φ => .ex x (firms b φ)
  | b, .prev i φ => .prev i (firms b φ)
  | b, .next i φ => .next i (firms b φ)
  | b, .agg zs op ts gs φ => .agg zs op ts gs (firms b φ)
  | b, .and φ ψ => .and (firms b φ) (firms b ψ)
  | b, .since i φ ψ => .since i (firms b φ) (firms b ψ)
  | b, .«until» i φ ψ => .«until» i (firms b φ) (firms b ψ)
  | b, .letin f xs φ ψ => .letin f xs (firms true φ) (firms b ψ)

/-- `φ` with equations for the constants in its LETs, if that changes something. -/
def firm (φ : MFOTL) : Option MFOTL :=
  let φ' := firms false φ
  if (fvL φ).isEmpty && φ' != φ then some φ' else none

end Efc.Pol
