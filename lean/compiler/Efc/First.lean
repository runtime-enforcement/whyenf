/-
  **The first pass of the verified compiler** (`simpFirst`): `acSimplify` on the formula as parsed.
  The result is used only if no name, function or operator has gone (`p(x) ∧ ⊥` is left as it is);
  the formula is typed next, so its variables have a type here that nothing reads.
  Proof: `Proof/Front/First.lean`.
-/
import Efc.Rename
import Efc.Normalize

namespace Efc

deriving instance DecidableEq for Use

/-- What the meaning of a formula reads of its names: the events with their numbers of arguments,
    the lets with their numbers of parameters, the functions and operators. -/
inductive Item where
  | ev (e : String) (n : Nat)
  | letd (e : String) (n : Nat)
  | use (u : Use)
  deriving DecidableEq

mutual
def items {ν ι : Type} : F ν ι → List Item
  | .mk f _ => itemsF f
def itemsF {ν ι : Type} : Form ν ι → List Item
  | .TT | .FF => []
  | .eqConst t _ => (Term.uses t).map .use
  | .pred e ts | .pred' e ts _ => .ev e ts.length :: (Term.usesL ts).map .use
  | .flet e _ ps f g | .flet' e _ ps f g => .letd e ps.length :: (items f ++ items g)
  | .agg _ op t _ f => .use (.agg op) :: ((Term.uses t).map .use ++ items f)
  | .top ys op ts _ f => .use (.top op ts.length ys.length) :: ((Term.usesL ts).map .use ++ items f)
  | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f
  | .always _ f | .type f _ | .label _ f | .exists _ f | .forall _ f => items f
  | .and _ fs | .or _ fs => itemsL fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => items f ++ items g
def itemsL {ν ι : Type} : List (F ν ι) → List Item
  | [] => []
  | f :: fs => items f ++ itemsL fs
end

/-- The formula with the type `int` for every variable. -/
def untyped (f : Formula) : TyFormula := F.mapV (fun x => (x, Ty.int)) f

/-- `g` can stand for `f`: it has all that `f` reads, and no variable that `f` has not. -/
def firstOk (f g : Formula) : Bool :=
  let is := (items g).eraseDups
  let xs := (F.allVars f).eraseDups
  !F.hasPrime (untyped f) && (items f).all (fun i => decide (i ∈ is)) && (F.allVars g).all fun x => decide (x ∈ xs)

/-- **The first pass**: the formula simplified, if `firstOk`. -/
def simpFirst (f : Formula) : Formula :=
  let g := erase (acSimplify (untyped f))
  if firstOk f g then g else f

/-- The parts of `g` as a disjunction: `b → c` has `¬b` and `c`. -/
def alts {ν : Type} : G ν → List (G ν)
  | .mk (.imp .N b c) _ => [.mk (.neg b) (), c]
  | .mk (.or .N (c :: cs)) _ => c :: cs
  | g => [g]

/-- `g → h`, where `h` is an implication or a disjunction, as one disjunction. -/
def mergeImp {ν : Type} (g h : G ν) : Form ν Unit :=
  match alts h with
  | b :: c :: cs => .or .N (.mk (.neg g) () :: b :: c :: cs)
  | _ => .imp .N g h

/-- The parts of `¬g` as a disjunction. -/
def negAlts {ν : Type} : G ν → List (G ν)
  | .mk (.neg g) _ => alts g
  | g => [.mk (.neg g) ()]

def isNeg {ν : Type} : G ν → Bool
  | .mk (.neg _) _ => true
  | _ => false

/-- `¬g`; if `g` is a conjunction with a negated part, as in `¬(a ∧ ¬b)`, as one disjunction. -/
def mergeNeg {ν : Type} (g : G ν) : Form ν Unit :=
  match g with
  | .mk (.and .N gs) _ => if gs.any isNeg then .or .N (gs.flatMap negAlts) else .neg g
  | g => .neg g

/-- `eq(x, d) = 1` as `x = d ∧ eq(x, d) = 1`, for an integer or a string `d`: the enforcement takes `x = d`
    as a guard of `x`. -/
def addEq {ν : Type} (t : Term ν) (c : Dom) : Form ν Unit :=
  match t, c with
  | .app "eq" [.var x, .const (.int d)], .int 1 | .app "eq" [.const (.int d), .var x], .int 1 =>
    .and .N [.mk (.eqConst (.var x) (.int d)) (), .mk (.eqConst t c) ()]
  | .app "eq" [.var x, .const (.str d)], .int 1 | .app "eq" [.const (.str d), .var x], .int 1 =>
    .and .N [.mk (.eqConst (.var x) (.str d)) (), .mk (.eqConst t c) ()]
  | _, _ => .eqConst t c

mutual
/-- Nested implications merged: `a → (b → c)`, `a → (¬b ∨ c)`, `¬a ∨ (b → c)` and `¬(a ∧ ¬(b → c))` become
    `¬a ∨ ¬b ∨ c`. So `pushQuants` does not
    move a quantifier to the inner part, where the variables of `a` would have no guard. -/
def mergeImps {ν : Type} : G ν → G ν
  | .mk f u => .mk (mergeImpsF f) u
def mergeImpsF {ν : Type} : Form ν Unit → Form ν Unit
  | .eqConst t d => addEq t d
  | .imp .N g h => mergeImp (mergeImps g) (mergeImps h)
  | .imp s g h => .imp s (mergeImps g) (mergeImps h)
  | .flet r e vs g h => .flet r e vs (mergeImps g) (mergeImps h)
  | .agg s op x y g => .agg s op x y (mergeImps g)
  | .top s op x y g => .top s op x y (mergeImps g)
  | .neg g => mergeNeg (mergeImps g)
  | .and s fs => .and s (mergeImpsL fs)
  | .or .N fs => .or .N ((mergeImpsL fs).flatMap alts)
  | .or s fs => .or s (mergeImpsL fs)
  | .exists x g => .exists x (mergeImps g)
  | .forall x g => .forall x (mergeImps g)
  | .prev i g => .prev i (mergeImps g)
  | .next i g => .next i (mergeImps g)
  | .once i g => .once i (mergeImps g)
  | .eventually i g => .eventually i (mergeImps g)
  | .historically i g => .historically i (mergeImps g)
  | .always i g => .always i (mergeImps g)
  | .since s i g h => .since s i (mergeImps g) (mergeImps h)
  | .until s i g h => .until s i (mergeImps g) (mergeImps h)
  | .type g ty => .type (mergeImps g) ty
  | .label l g => .label l (mergeImps g)
  | f => f
def mergeImpsL {ν : Type} : List (G ν) → List (G ν)
  | [] => []
  | f :: fs => mergeImps f :: mergeImpsL fs
end

/-- The first pass, on `f` or (`merge`) on `f` with its implications merged. -/
def firstPass (merge : Bool) (f : Formula) : Formula :=
  let g := mergeImps f
  simpFirst (if merge && firstOk f g then g else f)

end Efc
