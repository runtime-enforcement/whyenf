/-
  Helpers for the proof of `pullLetsF`: what `allExists`, `allForall` and the `∀`-to-`∃` rewriting
  keep.
-/
import Proof.Front.PullInv

namespace EnfflashVerified.Front
open Efc

set_option linter.unusedSectionVars false

variable {ν : Type} [VarLike ν]

theorem getLast!_one {α : Type} [Inhabited α] (a : α) : [a].getLast! = a := by
  rw [List.getLast!_cons_eq_getLastD]; rfl

theorem getLast!_cons' {α : Type} [Inhabited α] (a : α) : ∀ {l : List α}, l ≠ [] → (a :: l).getLast! = l.getLast!
  | [], h => absurd rfl h
  | b :: l, _ => by
    rw [List.getLast!_cons_eq_getLastD, List.getLast!_cons_eq_getLastD]
    cases l with
    | nil => rfl
    | cons c l => simp [List.getLastD, List.getLast?_cons]

/-- The number of user's lets. -/
def ucount (lets : List (LetDef ν)) : Nat := (lets.filter (·.enftype.isSome)).length

theorem ucount_append (a b : List (LetDef ν)) : ucount (a ++ b) = ucount a + ucount b := by
  simp [ucount, List.filter_append]

theorem ucount_lift (p : String) (i : Nat) (fvs : List ν) (body : Form ν Unit) (o : G ν) :
    ucount [liftDef p i fvs body o] = 0 := by simp [ucount, liftDef]

theorem ucount_exists (i : Nat) (form b' : G ν) : ucount [existsDef i form b'] = 0 := by
  simp [ucount, existsDef]

/-- A property of formulas that `∃` does not change holds of the body of an `∃` chain. -/
theorem allExists_inv {α : Type} (P : G ν → α) (hP : ∀ x g i, P (.mk (.exists x g) i) = P g) :
    ∀ (h : G ν), (allExists h).2 ≠ [] → P (allExists h).2.getLast! = P h
  | .mk (.exists x g) i, _ => by
    simp only [allExists]
    by_cases hg : (allExists g).2 = []
    · simp only [hg, getLast!_one]; exact (hP x g i).symm
    · rw [getLast!_cons' _ hg, allExists_inv P hP g hg]; exact (hP x g i).symm
  | .mk (.TT) _, h | .mk .FF _, h | .mk (.eqConst ..) _, h | .mk (.pred ..) _, h | .mk (.pred' ..) _, h
  | .mk (.flet ..) _, h | .mk (.flet' ..) _, h | .mk (.agg ..) _, h | .mk (.top ..) _, h | .mk (.neg ..) _, h
  | .mk (.and ..) _, h | .mk (.or ..) _, h | .mk (.imp ..) _, h | .mk (.forall ..) _, h | .mk (.prev ..) _, h
  | .mk (.next ..) _, h | .mk (.once ..) _, h | .mk (.eventually ..) _, h | .mk (.historically ..) _, h
  | .mk (.always ..) _, h | .mk (.since ..) _, h | .mk (.until ..) _, h | .mk (.type ..) _, h
  | .mk (.label ..) _, h => by simp [allExists] at h

/-- A property of formulas that `∀` does not change holds of the body of a `∀` chain. -/
theorem allForall_inv {α : Type} (P : G ν → α) (hP : ∀ x g i, P (.mk (.forall x g) i) = P g) :
    ∀ (h : G ν), P (allForall h).2 = P h
  | .mk (.forall x g) i => by
    simp only [allForall]; rw [allForall_inv P hP g]; exact (hP x g i).symm
  | .mk (.TT) _ | .mk .FF _ | .mk (.eqConst ..) _ | .mk (.pred ..) _ | .mk (.pred' ..) _
  | .mk (.flet ..) _ | .mk (.flet' ..) _ | .mk (.agg ..) _ | .mk (.top ..) _ | .mk (.neg ..) _
  | .mk (.and ..) _ | .mk (.or ..) _ | .mk (.imp ..) _ | .mk (.exists ..) _ | .mk (.prev ..) _
  | .mk (.next ..) _ | .mk (.once ..) _ | .mk (.eventually ..) _ | .mk (.historically ..) _
  | .mk (.always ..) _ | .mk (.since ..) _ | .mk (.until ..) _ | .mk (.type ..) _
  | .mk (.label ..) _ => by simp [allForall]

theorem foldr_exists_inv {α : Type} (P : G ν → α) (hP : ∀ x g, P (dummy (.exists x g)) = P g) :
    ∀ (ys : List ν) (b : G ν), P (ys.foldr (fun y g => dummy (.exists y g)) b) = P b
  | [], _ => rfl
  | y :: ys, b => by simp only [List.foldr_cons]; rw [hP, foldr_exists_inv P hP ys b]

/-- The formula `pullLets` gives for a `∀` (`¬∃ȳ. ¬body`). -/
def forallForm (x : ν) (f : G ν) : G ν :=
  dummy (.neg ((allForall (dummy (.forall x f))).1.foldr (fun y g => dummy (.exists y g))
    (dummy (.neg (allForall (dummy (.forall x f))).2))))

/-- A property that `∀`, `∃` and `¬` do not change holds of `forallForm`. -/
theorem forallForm_inv {α : Type} (P : G ν → α) (hA : ∀ x g i, P (.mk (.forall x g) i) = P g)
    (hE : ∀ x g i, P (.mk (.exists x g) i) = P g) (hN : ∀ g i, P (.mk (.neg g) i) = P g) (x : ν) (f : G ν)
    (i : Unit) : P (forallForm x f) = P (.mk (.forall x f) i) := by
  have hN' : ∀ g, P (dummy (.neg g)) = P g := fun g => hN g ()
  have hA' : ∀ g, P (dummy (.forall x g)) = P g := fun g => hA x g ()
  unfold forallForm
  rw [hN', foldr_exists_inv P (fun x g => hE x g ()), hN', allForall_inv P hA, hA', hA]

end EnfflashVerified.Front
