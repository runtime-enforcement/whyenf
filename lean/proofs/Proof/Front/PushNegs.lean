/-
  **`pushNegs` keeps the meaning** (`formula_push`): the formula of `pushNegs p f` is equivalent
  to that of `f` if `p`, to its negation otherwise.
-/
import Proof.Front.Equiv
import Proof.Compiler.FormVars
import Efc.Normalize

namespace EnfflashVerified.Front
open Draft (Vocabulary Term Formula Str Interval)

variable {V : Type} {S : EnfflashCore.Sem V} {ν : Type} [Efc.VarLike ν] {N : Names ν V}

/-- `φ` if `p`, `¬φ` otherwise. -/
def sgnF {Voc : Vocabulary} (p : Bool) (φ : UFormula Voc) : UFormula Voc := if p then φ else .neg φ

theorem letin_neg {Voc : Vocabulary} (e : Voc.ℰ) (xs : List Voc.𝕍) (a b : UFormula Voc) :
    Equiv (.letin e xs a (.neg b)) (.neg (.letin e xs a b)) := ⟨rfl, fun _ _ _ => Iff.rfl⟩

theorem formula_mk (g : Efc.G ν) : formula (S := S) N (.mk g.form ()) = formula N g := by
  cases g; rfl

theorem sgn_neg {Voc : Vocabulary} (p : Bool) {ψ φ : UFormula Voc} (h : Equiv ψ (sgnF (!p) φ)) :
    Equiv ψ (sgnF p (.neg φ)) := by
  cases p
  · exact h.trans (neg_neg φ).symm
  · exact h

theorem sgn_congr {Voc : Vocabulary} (p : Bool) {φ ψ : UFormula Voc} (h : Equiv φ ψ) :
    Equiv (sgnF p φ) (sgnF p ψ) := by
  cases p
  · exact h.neg
  · exact h

mutual
theorem form_push : ∀ (f : Efc.Form ν Unit) (p : Bool) {φ : UFormula S.voc}, form N f = some φ →
    ∃ ψ, formula N (Efc.pushNegs p (.mk f ())) = some ψ ∧ Equiv ψ (sgnF p φ)
  | .TT, p, φ, h => by
    simp only [form, Option.some.injEq] at h; subst h
    cases p
    · exact ⟨_, rfl, Equiv.refl _⟩
    · exact ⟨_, rfl, Equiv.refl _⟩
  | .FF, p, φ, h => by
    simp only [form, Option.some.injEq] at h; subst h
    cases p
    · exact ⟨_, rfl, (neg_neg _).symm⟩
    · exact ⟨_, rfl, Equiv.refl _⟩
  | .eqConst t d, p, φ, h | .pred t d, p, φ, h | .pred' t d _, p, φ, h => by
    simp only [form, Option.some.injEq] at h; subst h
    cases p
    · exact ⟨_, rfl, Equiv.refl _⟩
    · exact ⟨_, rfl, Equiv.refl _⟩
  | .flet r e vs a b, p, φ, h | .flet' r e vs a b, p, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_push a true hx
    obtain ⟨z', hz', ez⟩ := formula_push b p hz
    refine ⟨_, by simp only [Efc.pushNegs, formula, form, hx', hz']; rfl, ?_⟩
    cases p
    · exact (Equiv.letin _ _ ex ez).trans (letin_neg _ _ _ _)
    · exact Equiv.letin _ _ ex ez
  | .agg y op t gs a, p, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_push a true hx
    cases p
    · refine ⟨_, by simp only [Efc.pushNegs, Bool.false_eq_true, if_false, formula, form, hx']; rfl, ?_⟩
      exact (Equiv.agg _ _ _ _ ex).neg
    · refine ⟨_, by simp only [Efc.pushNegs, if_true, formula, form, hx']; rfl, ?_⟩
      exact Equiv.agg _ _ _ _ ex
  | .top ys op ts gs a, p, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_push a true hx
    cases p
    · refine ⟨_, by simp only [Efc.pushNegs, Bool.false_eq_true, if_false, formula, form, hx']; rfl, ?_⟩
      exact (Equiv.agg _ _ _ _ ex).neg
    · refine ⟨_, by simp only [Efc.pushNegs, if_true, formula, form, hx']; rfl, ?_⟩
      exact Equiv.agg _ _ _ _ ex
  | .neg a, p, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_push a (!p) hx
    refine ⟨x', ?_, sgn_neg p ex⟩
    simp only [Efc.pushNegs]; rw [formula_mk]; exact hx'
  | .and sd fs, p, φ, h => by
    simp only [form] at h
    cases p
    · obtain ⟨x', hx', ex⟩ := conj_push_neg fs h
      exact ⟨x', by simp only [Efc.pushNegs, Bool.false_eq_true, if_false, formula, form]; exact hx', ex⟩
    · obtain ⟨x', hx', ex⟩ := conj_push fs h
      exact ⟨x', by simp only [Efc.pushNegs, if_true, formula, form]; exact hx', ex⟩
  | .or sd fs, p, φ, h => by
    simp only [form] at h
    cases p
    · obtain ⟨x', hx', ex⟩ := disj_push_neg fs h
      exact ⟨x', by simp only [Efc.pushNegs, Bool.false_eq_true, if_false, formula, form]; exact hx', ex⟩
    · obtain ⟨x', hx', ex⟩ := disj_push fs h
      exact ⟨x', by simp only [Efc.pushNegs, if_true, formula, form]; exact hx', ex⟩
  | .imp sd a b, p, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_push a true hx
    cases p
    · obtain ⟨z', hz', ez⟩ := formula_push b false hz
      refine ⟨_, by simp only [Efc.pushNegs, Bool.false_eq_true, if_false, formula, form, conj, hx', hz']; rfl, ?_⟩
      exact (Equiv.and ex ez).trans (neg_neg _).symm
    · obtain ⟨z', hz', ez⟩ := formula_push b true hz
      refine ⟨_, by simp only [Efc.pushNegs, if_true, formula, form, hx', hz']; rfl, ?_⟩
      exact (Equiv.and ex ez.neg).neg
  | .exists y a, p, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_push a true hx
    cases p
    · exact ⟨_, by simp only [Efc.pushNegs, Bool.false_eq_true, if_false, formula, form, hx']; rfl,
        (Equiv.ex _ ex).neg⟩
    · exact ⟨_, by simp only [Efc.pushNegs, if_true, formula, form, hx']; rfl, Equiv.ex _ ex⟩
  | .forall y a, p, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_push a true hx
    cases p
    · exact ⟨_, by simp only [Efc.pushNegs, Bool.false_eq_true, if_false, formula, form, hx']; rfl,
        (Equiv.ex _ ex.neg).neg.neg⟩
    · exact ⟨_, by simp only [Efc.pushNegs, if_true, formula, form, hx']; rfl, (Equiv.ex _ ex.neg).neg⟩
  | .prev i a, p, φ, h | .next i a, p, φ, h | .once i a, p, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_push a true hx
    cases p
    · refine ⟨_, by simp only [Efc.pushNegs, Bool.false_eq_true, if_false, formula, form, hx', hI]; rfl, ?_⟩
      first
        | exact (Equiv.prev _ ex).neg
        | exact (Equiv.next _ ex).neg
        | exact (Equiv.since _ (Equiv.refl _) ex).neg
    · refine ⟨_, by simp only [Efc.pushNegs, if_true, formula, form, hx', hI]; rfl, ?_⟩
      first
        | exact Equiv.prev _ ex
        | exact Equiv.next _ ex
        | exact Equiv.since _ (Equiv.refl _) ex
  | .eventually i a, p, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    cases p
    · obtain ⟨x', hx', ex⟩ := formula_push a false hx
      refine ⟨_, by simp only [Efc.pushNegs, Bool.false_eq_true, if_false, formula, form, hx', hI]; rfl, ?_⟩
      exact (Equiv.until _ (Equiv.refl _) (ex.neg.trans (neg_neg _))).neg
    · obtain ⟨x', hx', ex⟩ := formula_push a true hx
      refine ⟨_, by simp only [Efc.pushNegs, if_true, formula, form, hx', hI]; rfl, ?_⟩
      exact Equiv.until _ (Equiv.refl _) ex
  | .historically i a, p, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    cases p
    · obtain ⟨x', hx', ex⟩ := formula_push a false hx
      refine ⟨_, by simp only [Efc.pushNegs, Bool.false_eq_true, if_false, formula, form, hx', hI]; rfl, ?_⟩
      exact (Equiv.since _ (Equiv.refl _) ex).trans (neg_neg _).symm
    · -- `historically i a` is `¬once i ¬a`
      obtain ⟨x', hx', ex⟩ := formula_push a false hx
      refine ⟨_, by simp only [Efc.pushNegs, if_true, formula, form, hx', hI]; rfl, ?_⟩
      exact (Equiv.since _ (Equiv.refl _) ex).neg
  | .always i a, p, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    cases p
    · obtain ⟨x', hx', ex⟩ := formula_push a false hx
      refine ⟨_, by simp only [Efc.pushNegs, Bool.false_eq_true, if_false, formula, form, hx', hI]; rfl, ?_⟩
      exact (Equiv.until _ (Equiv.refl _) ex).trans (neg_neg _).symm
    · obtain ⟨x', hx', ex⟩ := formula_push a true hx
      refine ⟨_, by simp only [Efc.pushNegs, if_true, formula, form, hx', hI]; rfl, ?_⟩
      exact (Equiv.until _ (Equiv.refl _) ex.neg).neg
  | .since sd i a b, p, φ, h | .until sd i a b, p, φ, h => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_push a true hx
    obtain ⟨z', hz', ez⟩ := formula_push b true hz
    cases p
    · refine ⟨_, by simp only [Efc.pushNegs, Bool.false_eq_true, if_false, formula, form, hx', hz', hI]; rfl, ?_⟩
      first
        | exact (Equiv.since _ ex ez).neg
        | exact (Equiv.until _ ex ez).neg
    · refine ⟨_, by simp only [Efc.pushNegs, if_true, formula, form, hx', hz', hI]; rfl, ?_⟩
      first
        | exact Equiv.since _ ex ez
        | exact Equiv.until _ ex ez
  | .type a ty, p, φ, h => by
    simp only [form] at h
    cases p
    · obtain ⟨x', hx', ex⟩ := formula_push a false h
      exact ⟨x', by simp only [Efc.pushNegs, Bool.false_eq_true, if_false, formula, form]; exact hx', ex⟩
    · obtain ⟨x', hx', ex⟩ := formula_push a true h
      exact ⟨x', by simp only [Efc.pushNegs, if_true, formula, form]; exact hx', ex⟩
  | .label sd a, p, φ, h => by
    simp only [form] at h
    obtain ⟨x', hx', ex⟩ := formula_push a p h
    exact ⟨x', by simp only [Efc.pushNegs, formula, form]; exact hx', ex⟩

theorem formula_push : ∀ (f : Efc.G ν) (p : Bool) {φ : UFormula S.voc}, formula N f = some φ →
    ∃ ψ, formula N (Efc.pushNegs p f) = some ψ ∧ Equiv ψ (sgnF p φ)
  | .mk f (), p, φ, h => form_push f p h

theorem conj_push : ∀ (fs : List (Efc.G ν)) {φ : UFormula S.voc}, conj N fs = some φ →
    ∃ ψ, conj N (Efc.pushNegsList true fs) = some ψ ∧ Equiv ψ φ
  | [], φ, h => by simp only [conj, Option.some.injEq] at h; subst h; exact ⟨_, rfl, Equiv.refl _⟩
  | [f], φ, h => by
    obtain ⟨x', hx', ex⟩ := formula_push f true h
    exact ⟨x', by simp only [Efc.pushNegsList, conj]; exact hx', ex⟩
  | f :: g :: fs, φ, h => by
    simp only [conj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_push f true hx
    obtain ⟨z', hz', ez⟩ := conj_push (g :: fs) hz
    refine ⟨_, ?_, Equiv.and ex ez⟩
    simp only [Efc.pushNegsList] at hz' ⊢
    simp only [conj, hx', hz']; rfl

theorem disj_push : ∀ (fs : List (Efc.G ν)) {φ : UFormula S.voc}, disj N fs = some φ →
    ∃ ψ, disj N (Efc.pushNegsList true fs) = some ψ ∧ Equiv ψ φ
  | [], φ, h => by simp only [disj, Option.some.injEq] at h; subst h; exact ⟨_, rfl, Equiv.refl _⟩
  | [f], φ, h => by
    obtain ⟨x', hx', ex⟩ := formula_push f true h
    exact ⟨x', by simp only [Efc.pushNegsList, disj]; exact hx', ex⟩
  | f :: g :: fs, φ, h => by
    simp only [disj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_push f true hx
    obtain ⟨z', hz', ez⟩ := disj_push (g :: fs) hz
    refine ⟨_, ?_, (Equiv.and ex.neg ez.neg).neg⟩
    simp only [Efc.pushNegsList] at hz' ⊢
    simp only [disj, hx', hz']; rfl

theorem conj_push_neg : ∀ (fs : List (Efc.G ν)) {φ : UFormula S.voc}, conj N fs = some φ →
    ∃ ψ, disj N (Efc.pushNegsList false fs) = some ψ ∧ Equiv ψ (.neg φ)
  | [], φ, h => by simp only [conj, Option.some.injEq] at h; subst h; exact ⟨_, rfl, Equiv.refl _⟩
  | [f], φ, h => by
    obtain ⟨x', hx', ex⟩ := formula_push f false h
    exact ⟨x', by simp only [Efc.pushNegsList, disj]; exact hx', ex⟩
  | f :: g :: fs, φ, h => by
    simp only [conj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_push f false hx
    obtain ⟨z', hz', ez⟩ := conj_push_neg (g :: fs) hz
    refine ⟨_, ?_, (Equiv.and (ex.neg.trans (neg_neg _)) (ez.neg.trans (neg_neg _))).neg⟩
    simp only [Efc.pushNegsList] at hz' ⊢
    simp only [disj, hx', hz']; rfl

theorem disj_push_neg : ∀ (fs : List (Efc.G ν)) {φ : UFormula S.voc}, disj N fs = some φ →
    ∃ ψ, conj N (Efc.pushNegsList false fs) = some ψ ∧ Equiv ψ (.neg φ)
  | [], φ, h => by
    simp only [disj, Option.some.injEq] at h; subst h; exact ⟨_, rfl, (neg_neg _).symm⟩
  | [f], φ, h => by
    obtain ⟨x', hx', ex⟩ := formula_push f false h
    exact ⟨x', by simp only [Efc.pushNegsList, conj]; exact hx', ex⟩
  | f :: g :: fs, φ, h => by
    simp only [disj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨x', hx', ex⟩ := formula_push f false hx
    obtain ⟨z', hz', ez⟩ := disj_push_neg (g :: fs) hz
    refine ⟨_, ?_, (Equiv.and ex ez).trans (neg_neg _).symm⟩
    simp only [Efc.pushNegsList] at hz' ⊢
    simp only [conj, hx', hz']; rfl
end

end EnfflashVerified.Front
