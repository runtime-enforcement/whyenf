import Efc.LetMore

/-!
  **Arguments of conditions** (`flatten`), for the further attempts. The switch of a LET, a table or an aggregation must be
  exact where its rows cause or suppress. A guard `r(f(x), x)` is not a pattern: the compiler makes it exact only for the
  switch of a LET with one conjunction of guards. Here it becomes `EXISTS y. (y = f(x) AND r(y, x))`, which means the same
  since `eq` is equality (`Meaning.Ok`; `Proof/New/Flat`). Only conditions are changed: with the EXISTS, an event could not be
  caused or suppressed.
-/
namespace Efc.Pol
open EnfflashVerified (MFOTL)

/-- `c`: this place is a condition. `ys`: the fresh variables. `keep`: the events that stay as they are. -/
def flats (ys : List String) (keep : String → Bool) : Bool → MFOTL → MFOTL
  | c, .note h (.pred e ts) =>
    if c && !keep e && !(ts.all plainArg) && ys.all (!(Term.varsLs ts).contains ·) then flatA ys e ts else .note h (.pred e ts)
  | _, .pred e ts => .pred e ts
  | _, .top => .top
  | _, .eq t d => .eq t d
  | c, .note h φ => .note h (flats ys keep c φ)
  | c, .neg φ => .neg (flats ys keep (!c) φ)
  | c, .ex x φ => .ex x (flats ys keep c φ)
  | _, .prev i φ => .prev i (flats ys keep true φ)
  | c, .next i φ => .next i (flats ys keep c φ)
  | _, .agg zs op ts gs φ => .agg zs op ts gs (flats ys keep true φ)
  | c, .and φ ψ => .and (flats ys keep c φ) (flats ys keep c ψ)
  | _, .since i φ ψ => .since i (flats ys keep true φ) (flats ys keep true ψ)
  | c, .«until» i φ ψ => .«until» i (flats ys keep c φ) (flats ys keep c ψ)
  | c, .letin f xs φ ψ => .letin f xs (flats ys keep true φ) (flats ys keep c ψ)

/-- The largest number of arguments. -/
def arity : MFOTL → Nat
  | .pred _ ts => ts.length
  | .top | .eq .. => 0
  | .note _ φ | .neg φ | .ex _ φ | .prev _ φ | .next _ φ | .agg _ _ _ _ φ => arity φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ | .letin _ _ φ ψ => max (arity φ) (arity ψ)

/-- `φ` with plain arguments in its conditions, if that changes something. -/
def flatten (keep : String → Bool) (φ : MFOTL) : Option MFOTL :=
  let ys := freshNames (varsAll φ) "y" (List.range (arity φ))
  let φ' := flats ys keep false φ
  if (fvL φ).isEmpty && decide ys.Nodup && φ' != φ then some φ' else none

/-- First without the events that can be caused or suppressed: such a condition can be made false by suppressing the event. -/
def flattens (can : List (String × Bool × Bool)) (φ : MFOTL) : List MFOTL :=
  (flatten (fun e => can.any fun d => d.1 == e && (d.2.1 || d.2.2)) φ).toList ++ (flatten (fun _ => false) φ).toList

end Efc.Pol
