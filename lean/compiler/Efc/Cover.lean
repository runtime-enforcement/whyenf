import Efc.Choose
import Efc.LetNames

/-!
  **`EXISTS y. φ` where nothing binds `y`**, as a condition (`cover`): `(EXISTS y. NOT h(y)) IMPLIES q()` needs all values
  of `y`. In `φ`, the values of `y` matter only in the parts that bind `y`, such as `h(y)`: the guards. For all other values
  these parts are false. So `EXISTS y. φ` becomes `φ₀ OR EXISTS y. (guards AND φ)`, where `φ₀` is `φ` with `FALSE` for the
  guards: here `NOT FALSE OR …`, which is `TRUE`.

  `EXISTS y. φ` implies the new formula, on every trace, and the new policy implies the old one (`Proof/New/Cover`).
  The two formulas mean the same if some value of `y` is in no guard at this time-point (`weak_iff`). This is so whenever `y`
  has more values than there are rows; then the tool enforces the policy itself, not a stronger one.

  There is no such formula if `y` is in a function outside the guards, as in `EXISTS y. (NOT h(y) AND y < 3)`: refused.
-/
namespace Efc.Pol
open EnfflashVerified (MFOTL)

/-- `φ` without `y`, for the values of `y` that are in no guard; and the guards. -/
def far (y : String) (φ : MFOTL) : Option (MFOTL × List MFOTL) :=
  if !(fvL φ).contains y && aggOk φ then some (φ, [])
  else if binds y true φ then some (ff, [φ])
  else match φ with
  | .note h φ => (far y φ).map fun (φ, gs) => (.note h φ, gs)
  | .neg φ => (far y φ).map fun (φ, gs) => (.neg φ, gs)
  | .and φ ψ => (far y φ).bind fun (φ, gs) => (far y ψ).map fun (ψ, ks) => (.and φ ψ, gs ++ ks)
  | .ex z φ =>
    if z = y then none else (far y φ).map fun (φ, gs) => (.ex z φ, gs.map fun g => .note (words ["ex"]) (.ex z g))
  | .prev I φ => (far y φ).map fun (φ, gs) => (.prev I φ, gs.map (prev ⟨0, none⟩))
  | .since I φ ψ => (far y φ).bind fun (φ, gs) => (far y ψ).map fun (ψ, ks) => (.since I φ ψ, (gs ++ ks).map (once ⟨0, I.hi⟩))
  | _ => none

/-- `EXISTS y. φ` as `φ₀ OR EXISTS y. (guards AND φ)`. This writes `φ₀` and the guards a second time, so none of them may
    have a let, whose name would then occur twice. -/
def weak : Weak := fun y φ => (far y φ).bind fun (φ₀, gs) =>
  if gs.isEmpty then some φ₀ else if (φ₀ :: gs).any (fun g => !(lets g).isEmpty) then none else
    some (join false [φ₀, .note (words ["ex"]) (.ex y (join true [join false gs.eraseDups, φ]))])

/-! ## The lets

`LET e(x) = NOT h(x)`: the body of `e` does not bind `x`, so `e(x)` is no guard. Such a body is written where `e` is used. -/

def args : List String → List PTerm → MFOTL → Option MFOTL
  | [], [], φ => some φ
  | x :: xs, t :: ts, φ => (sub x t φ).bind (args xs ts)
  | _, _, _ => none

/-- A new name for each of the variables. -/
def newVars (vs : List String) : List String → List String
  | [] => []
  | x :: xs => let y := newVar vs x; y :: newVars (y :: vs) xs

structure Body where
  nm : String
  xs : List String
  φ : MFOTL

/-- The body for `e(ts)`: `φ` with `ts` for the parameters. -/
def Body.at (b : Body) (ts : List PTerm) : Option MFOTL :=
  let φ := (uniq (b.xs ++ Term.varsLs ts) b.φ).1
  let ys := newVars (b.xs ++ varsAll φ ++ Term.varsLs ts) b.xs
  if ys.all (fun y => !b.xs.contains y && !(Term.varsLs ts).contains y) && decide ys.Nodup then
    (args b.xs (ys.map .var) φ).bind (args ys ts)
  else none

/-- Is the body of a let to be copied: it does not bind some parameter, and has no let (whose name would then occur twice). `Γ`: the names of the events and of the lets around it. -/
def copied (Γ : List String) (e : String) (xs : List String) (φ : MFOTL) : Bool :=
  okName e && !Γ.contains e && !(names φ).contains e && decide xs.Nodup && (fvL φ).all xs.contains && aggOk φ &&
    xs.any (!binds · true φ) && decide ((names φ).length ≤ 64) && (lets φ).isEmpty

def use (Δ : List Body) (e : String) (ts : List PTerm) : Option MFOTL := (Δ.find? (·.nm == e)).bind (·.at ts)

/-- `φ` with the bodies `Δ` for their lets. Aggregations stay as they are. -/
def copy (Γ : List String) (Δ : List Body) : MFOTL → MFOTL
  | .pred e ts => (use Δ e ts).getD (.pred e ts)
  | .letin e xs φ ψ =>
    let φ := copy Γ Δ φ
    let Δ := Δ.filter fun b => b.nm != e && !(names b.φ).contains e
    .letin e xs φ (copy (e :: Γ) (if copied Γ e xs φ then ⟨e, xs, φ⟩ :: Δ else Δ) ψ)
  | .note h φ => match φ with
    | .pred e ts => (use Δ e ts).getD (.note h (.pred e ts))
    | φ => .note h (copy Γ Δ φ)
  | .neg φ => .neg (copy Γ Δ φ)
  | .ex x φ => .ex x (copy Γ Δ φ)
  | .prev i φ => .prev i (copy Γ Δ φ)
  | .next i φ => .next i (copy Γ Δ φ)
  | .and φ ψ => .and (copy Γ Δ φ) (copy Γ Δ ψ)
  | .since i φ ψ => .since i (copy Γ Δ φ) (copy Γ Δ ψ)
  | .«until» i φ ψ => .«until» i (copy Γ Δ φ) (copy Γ Δ ψ)
  | φ => φ

/-- **A policy that implies `φ`**, where no `EXISTS` that is a condition needs all values of its variable, if there is one.
    `evs`: the names of events. -/
def cover (evs : List String) (φ : MFOTL) : Option MFOTL :=
  let ψ := copy evs [] φ
  let ω := chosen (fun _ _ _ => none) weak [] [] ψ
  if !(fvL φ).isEmpty || ω == ψ then none else some ((simple ω).getD (prune ω))

/-! ## The message -/

/-- A variable of which `φ` (to be true (`p`) or false) needs all values, in a function. -/
def allOf : Bool → MFOTL → Option String
  | p, .ex y φ => (allOf p φ).or (if !p && !binds y true φ && (far y φ).isNone then some y else none)
  | p, .neg φ => allOf (!p) φ
  | p, .note _ φ | p, .prev _ φ | p, .next _ φ => allOf p φ
  | p, .and φ ψ | p, .since _ φ ψ | p, .«until» _ φ ψ => (allOf p φ).or (allOf p ψ)
  | p, .letin e _ φ ψ => (allOf p ψ).or ((way e p ψ).bind fun q => allOf q φ)
  | _, .top | _, .eq .. | _, .pred .. | _, .agg .. => none

/-- What to add to the message of a refused policy. -/
def whyAll (evs : List String) (φ : MFOTL) : String := match allOf true (copy evs [] φ) with
  | some y => s!"; the policy asks for all values of the variable {y}, which the tool can do only if {y} is in no function there"
  | none => ""
end Efc.Pol
