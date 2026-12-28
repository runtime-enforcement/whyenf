import Efc.Sharpen
import Efc.LetNames

/-!
  **Quantifiers pulled out of the parts with the future** (`pull`): `a(x) IMPLIES (FORALL y. (r(x,y) IMPLIES NEXT g(x,y)))`
  becomes `NOT (EXISTS x, y. (a(x) AND r(x,y) AND NOT NEXT g(x,y)))`. The compiler gives a name to an inner quantifier, and
  a name for a part with the future is not proved for. The new policy means the same.
-/
namespace Efc.Pol
open EnfflashVerified (MFOTL)

/-! ## Each variable bound once -/

mutual
def Term.ren (x y : String) : PTerm → PTerm
  | .var z => .var (if z = x then y else z)
  | .const c => .const c
  | .app f ts => .app f (Term.rens x y ts)
def Term.rens (x y : String) : List PTerm → List PTerm
  | [] => []
  | t :: ts => Term.ren x y t :: Term.rens x y ts
end

/-- `φ` with `y` for the free variable `x`; `y` is not in `φ`. -/
def ren (x y : String) : MFOTL → MFOTL
  | .top => .top
  | .pred e ts => .pred e (Term.rens x y ts)
  | .eq t c => .eq (Term.ren x y t) c
  | .neg φ => .neg (ren x y φ)
  | .and φ ψ => .and (ren x y φ) (ren x y ψ)
  | .ex z φ => if z = x then .ex z φ else .ex z (ren x y φ)
  | .prev i φ => .prev i (ren x y φ)
  | .next i φ => .next i (ren x y φ)
  | .since i φ ψ => .since i (ren x y φ) (ren x y ψ)
  | .«until» i φ ψ => .«until» i (ren x y φ) (ren x y ψ)
  | .letin e zs φ ψ => .letin e zs φ (ren x y ψ)
  | .note h φ => .note h (ren x y φ)
  | .agg ys op ts gs φ =>
    if gs.contains x || !(fvL φ).contains x then .agg (ys.map fun z => if z = x then y else z) op (Term.rens x y ts) (gs.map fun z => if z = x then y else z) (ren x y φ)
    else .agg (ys.map fun z => if z = x then y else z) op ts gs φ

/-- All variables of `φ`, bound ones too. -/
def varsAll : MFOTL → List String
  | .top => []
  | .pred _ ts => Term.varsLs ts
  | .eq t _ => Term.varsL t
  | .neg φ | .prev _ φ | .next _ φ | .note _ φ => varsAll φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => varsAll φ ++ varsAll ψ
  | .ex x φ => x :: varsAll φ
  | .letin _ xs φ ψ => xs ++ varsAll φ ++ varsAll ψ
  | .agg ys _ ts gs φ => ys ++ gs ++ Term.varsLs ts ++ varsAll φ

/-- `x` with a number, not in `vs`. -/
def newVar (vs : List String) (x : String) : String :=
  (((List.range (vs.length + 1)).find? fun k => !vs.contains (x ++ toString (k + 1))).map fun k => x ++ toString (k + 1)).getD x

/-- `vs` with those of `xs` that it does not have. -/
def also (xs vs : List String) : List String := xs.foldl (fun vs x => if vs.contains x then vs else x :: vs) vs

/-- The quantifiers bind different variables, none of `vs`; with the variables used. -/
def uniq (vs : List String) : MFOTL → MFOTL × List String
  | .ex x φ =>
    let (φ, us) := uniq (x :: vs) φ
    if !vs.contains x then (.ex x φ, us) else
    let y := newVar (us ++ varsAll φ) x
    if (x :: varsAll φ).contains y || !aggOk φ then (.ex x φ, us) else (.ex y (ren x y φ), y :: us)
  | .neg φ => let (φ, us) := uniq vs φ; (.neg φ, us)
  | .note h φ => let (φ, us) := uniq vs φ; (.note h φ, us)
  | .prev i φ => let (φ, us) := uniq vs φ; (.prev i φ, us)
  | .next i φ => let (φ, us) := uniq vs φ; (.next i φ, us)
  | .and φ ψ => let (φ, us) := uniq vs φ; let (ψ, us) := uniq us ψ; (.and φ ψ, us)
  | .since i φ ψ => let (φ, us) := uniq vs φ; let (ψ, us) := uniq us ψ; (.since i φ ψ, us)
  | .«until» i φ ψ => let (φ, us) := uniq vs φ; let (ψ, us) := uniq us ψ; (.«until» i φ ψ, us)
  | .letin e xs φ ψ => let (ψ, us) := uniq (also (xs ++ varsAll φ) vs) ψ; (.letin e xs φ ψ, us)
  | φ => (φ, also (varsAll φ) vs)

/-! ## The parts -/

def nt (φ : MFOTL) : MFOTL := .note (words ["neg"]) (.neg φ)

/-- `∃xs. ⋀φs` -/
abbrev Case := List String × List MFOTL

/-- No part of the cases has a LET. -/
def noLets (cs : List Case) : Bool := cs.all fun c => c.2.all fun φ => (lets φ).isEmpty

/-- All pairs of cases; nothing if an `EXISTS` variable of the one is free in the other, or a LET would be copied. -/
def pairs (as bs : List Case) : Option (List Case) :=
  if as.length * bs.length ≤ 64 && (bs.length ≤ 1 || noLets as) && (as.length ≤ 1 || noLets bs) &&
      as.all fun a => bs.all fun b => (a.2 ++ b.2).all aggOk &&
      !(b.2.flatMap fvL).any a.1.contains && !(a.2.flatMap fvL).any b.1.contains then
    some (as.flatMap fun a => bs.map fun b => (a.1 ++ b.1, a.2 ++ b.2))
  else none

/-- `φ` (`p`), or `NOT φ`, as a disjunction of cases. A part without the future stays as it is. -/
def split (p : Bool) : MFOTL → List Case
  | .note h φ =>
    let leaf := [([], [if p then .note h φ else nt (.note h φ)])]
    if noFuture φ then leaf else
    match φ with
    | .neg (.note k ψ) => split (!p) (.note k ψ)
    | .neg (.ex x (.neg ψ)) => if p then leaf else (split false ψ).map fun c => (x :: c.1, c.2)
    | .ex x ψ => if p then (split true ψ).map fun c => (x :: c.1, c.2) else leaf
    | .neg (.and a (.neg b)) => if p then split false a ++ split true b else (pairs (split true a) (split false b)).getD leaf
    | .and a b => if p then (pairs (split true a) (split true b)).getD leaf else split false a ++ split false b
    | _ => leaf
  | .neg (.and a (.neg b)) =>
    if p then split false a ++ split true b else (pairs (split true a) (split false b)).getD [([], [.and a (.neg b)])]
  | .neg (.note k ψ) => split (!p) (.note k ψ)
  | .and a b => if p then (pairs (split true a) (split true b)).getD [([], [.and a b])] else split false a ++ split false b
  | φ => [([], [if p then φ else nt φ])]

def conjN : List MFOTL → MFOTL
  | [φ] => φ
  | φs => .note (words ["and", "N", toString φs.length]) (conj φs)

/-- `NOT (∃xs. ⋀φs)` -/
def never (c : Case) : MFOTL := nt (c.1.foldr (fun x φ => .note (words ["ex"]) (.ex x φ)) (conjN c.2))

/-- **The policy as a conjunction of `NOT (EXISTS xs. (… AND …))`**, inside `ALWAYS` and `LET … IN`. -/
def pullIn : MFOTL → Option MFOTL
  | .note h (.neg (.«until» ⟨0, none⟩ .top (.neg φ))) => (pullIn φ).map fun φ => .note h (.neg (.«until» ⟨0, none⟩ .top (.neg φ)))
  | .note h (.letin e xs φ ψ) => (pullIn ψ).map fun ψ => .note h (.letin e xs φ ψ)
  | φ => if noFuture φ then none else some (conjN ((split false φ).map never))

def pull (φ : MFOTL) : Option MFOTL := if (fvL φ).isEmpty then pullIn (uniq [] φ).1 else none
end Efc.Pol
