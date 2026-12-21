/-
  Termination of `fixpoint` sections, part 1: the values that guards bind.

  The values at a position `(q, i)` (relation `q`, column `i`) of a relation that guards may
  read lie in `W (lvl (q, i))`, where `W` are the paper's value bounds by level (`Wb`): then
  the values that a guard binds to a variable lie in the bound of a position where the
  variable is an argument, or are constants of the guard.
-/
import Proof.Finite
import Paper.Proof.Bound
import Paper.Proof.Levels

namespace EnfflashVerified.Fin
open Paper EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

/-- The values of `R` at the names `N` are bounded by levels. -/
def RBound (N : Set Voc.ℰ) (W : ℕ → Set Voc.𝔻) (lvl : Voc.ℰ × ℕ → ℕ) (R : Interpretation Voc) :
    Prop :=
  ∀ q ∈ N, ∀ row ∈ R q, ∀ i a, row[i]? = some a → a ∈ W (lvl (q, i))

/-- `x` is the argument at `(q, i)` of an atom of `κ`. -/
def At (κ : EGuard Voc) (x : Voc.𝕍) (q : Voc.ℰ) (i : ℕ) : Prop :=
  ∃ args, Atom.pred q args ∈ κ.toList ∧ args[i]? = some (GArg.var x)

/-- The constants of a guard. -/
def guardConsts (κ : EGuard Voc) : Set Voc.𝔻 :=
  {a | ∃ γ ∈ κ.toList, (∃ q args, γ = .pred q args ∧ GArg.val a ∈ args) ∨ ∃ x, γ = .eq x a}

/-- The atoms of `κ` read names in `N`. -/
def GuardIn (N : Set Voc.ℰ) (κ : EGuard Voc) : Prop :=
  ∀ γ ∈ κ.toList, ∀ q args, γ = Atom.pred q args → q ∈ N

theorem join_prop {Q : Voc.𝕍 → Voc.𝔻 → Prop} {A B : Set (Val Voc)}
    (hA : ∀ v ∈ A, ∀ x a, v x = some a → Q x a) (hB : ∀ v ∈ B, ∀ x a, v x = some a → Q x a) :
    ∀ u ∈ join A B, ∀ x a, u x = some a → Q x a := by
  rintro u ⟨v, hv, w, hw, _, rfl⟩ x a h
  simp only [Val.union] at h
  rcases hvx : v x with _ | b
  · rw [hvx] at h; exact hB w hw x a h
  · rw [hvx] at h
    simp only [Option.some_or, Option.some.injEq] at h
    subst h
    exact hA v hv x _ hvx

theorem join_dom {A B : Set (Val Voc)} {X Y : Set Voc.𝕍} (hA : ∀ v ∈ A, v.dom = X)
    (hB : ∀ v ∈ B, v.dom = Y) : ∀ u ∈ join A B, u.dom = X ∪ Y := by
  rintro u ⟨v, hv, w, hw, _, rfl⟩
  ext x
  simp only [Val.dom, Val.union, Set.mem_setOf_eq, Set.mem_union, ← hA v hv, ← hB w hw]
  cases v x <;> simp

theorem atom_prop {N : Set Voc.ℰ} {W : ℕ → Set Voc.𝔻} {lvl : Voc.ℰ × ℕ → ℕ}
    {R : Interpretation Voc} (hR : RBound N W lvl R) (κ : EGuard Voc) (hN : GuardIn N κ)
    (γ : Atom Voc) (hγ : γ ∈ κ.toList) :
    ∀ v ∈ γ.sem R, ∀ x a, v x = some a →
      (∃ q i, At κ x q i ∧ a ∈ W (lvl (q, i))) ∨ a ∈ guardConsts κ := by
  cases γ with
  | pred q args =>
    rintro v ⟨hdom, ds, hds, hrow⟩ x a hx
    have hxd : x ∈ v.dom := by simp [Val.dom, hx]
    rw [hdom] at hxd
    obtain ⟨g, hg, hxg⟩ := hxd
    cases g with
    | val _ => cases hxg
    | var y =>
      cases hxg
      obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hg
      have hdi : ds[i]? = some a := by
        rcases forall₂_getElem? (EnfflashVerified.mapM_some hds) i with ⟨h1, _⟩ | ⟨g', d, h1, h2, h3⟩
        · rw [List.getElem?_eq_getElem hi] at h1; cases h1
        · rw [List.getElem?_eq_getElem hi, hgi] at h1
          cases h1
          simp only [GArg.eval, hx, Option.some.injEq] at h3
          rw [h2, h3]
      left
      exact ⟨q, i, ⟨args, hγ, by rw [List.getElem?_eq_getElem hi, hgi]⟩,
        hR q (hN _ hγ q args rfl) ds hrow i a hdi⟩
  | eq y c =>
    rintro v hv x a hx
    simp only [Atom.sem, Set.mem_singleton_iff] at hv
    subst hv
    right
    by_cases hxy : x = y
    · subst hxy
      simp only [Val.upd, Function.update_self, Option.some.injEq] at hx
      exact ⟨_, hγ, Or.inr ⟨x, by rw [hx]⟩⟩
    · simp [Val.upd, Function.update_of_ne hxy, Val.empty] at hx

/-- The values that a guard binds. -/
theorem guard_prop {N : Set Voc.ℰ} {W : ℕ → Set Voc.𝔻} {lvl : Voc.ℰ × ℕ → ℕ}
    {R : Interpretation Voc} (hR : RBound N W lvl R) (κ : EGuard Voc) (hN : GuardIn N κ) :
    ∀ v ∈ κ.sem R, ∀ x a, v x = some a →
      (∃ q i, At κ x q i ∧ a ∈ W (lvl (q, i))) ∨ a ∈ guardConsts κ := by
  have h : ∀ (l : List (Atom Voc)) (A : Set (Val Voc)), (∀ γ ∈ l, γ ∈ κ.toList) →
      (∀ v ∈ A, ∀ x a, v x = some a → (∃ q i, At κ x q i ∧ a ∈ W (lvl (q, i))) ∨ a ∈ guardConsts κ) →
      ∀ v ∈ l.foldl (fun A γ => join A (γ.sem R)) A, ∀ x a, v x = some a →
        (∃ q i, At κ x q i ∧ a ∈ W (lvl (q, i))) ∨ a ∈ guardConsts κ := by
    intro l
    induction l with
    | nil => intro A _ hA; exact hA
    | cons γ l ih =>
      intro A hl hA
      exact ih _ (fun γ' h' => hl γ' (List.mem_cons_of_mem _ h'))
        (join_prop hA (atom_prop hR κ hN γ (hl γ List.mem_cons_self)))
  refine h κ.tail _ (fun γ hγ => ?_) (atom_prop hR κ hN κ.head ?_)
  · simp [NList.toList, hγ]
  · simp [NList.toList]

end EnfflashVerified.Fin
