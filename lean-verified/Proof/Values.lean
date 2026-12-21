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

/-! ## New values: the paper's `Φ` for a program of the engine -/

namespace EnfflashVerified.Fin
open Paper EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

/-- The values of the terms `tms` for valuations with values in `X`. -/
def TermΦ (tms : List (Term Voc)) (X : Set Voc.𝔻) : Set Voc.𝔻 :=
  {d | ∃ t ∈ tms, ∃ v ∈ ValsIn t.vars X, t.eval v = some d}

/-- The results of the aggregations `ags` over finite sets of valuations with values in `X` and
    a domain among `doms`. -/
def AggΦ (ags : List (Voc.Ω × List (Term Voc))) (doms : List (Set Voc.𝕍)) (X : Set Voc.𝔻) :
    Set Voc.𝔻 :=
  {d | ∃ a ∈ ags, ∃ G : Finset (Val Voc), (∀ v ∈ G, ∃ F ∈ doms, v ∈ ValsIn F X) ∧ d ∈ Setup.AggOf a.1 a.2 G}

def Φ (tms : List (Term Voc)) (ags : List (Voc.Ω × List (Term Voc))) (doms : List (Set Voc.𝕍))
    (X : Set Voc.𝔻) : Set Voc.𝔻 :=
  TermΦ tms X ∪ AggΦ ags doms X

theorem Φ_finite (tms : List (Term Voc)) (ags : List (Voc.Ω × List (Term Voc)))
    (doms : List (Set Voc.𝕍)) (hdoms : ∀ F ∈ doms, F.Finite) {X : Set Voc.𝔻} (hX : X.Finite) :
    (Φ tms ags doms X).Finite := by
  refine Set.Finite.union ?_ ?_
  · refine ((List.finite_toSet tms).biUnion fun t _ =>
      (ValsIn_finite (Term.vars_finite t) hX).biUnion fun v _ =>
        (Set.Subsingleton.finite (s := {d | t.eval v = some d})
          fun d hd d' hd' => Option.some.inj (hd.symm.trans hd'))).subset ?_
    rintro d ⟨t, ht, v, hv, he⟩
    exact Set.mem_biUnion (x := t) ht (Set.mem_biUnion hv he)
  · have hV : (⋃ F ∈ doms, ValsIn F X).Finite :=
      (List.finite_toSet doms).biUnion fun F hF => ValsIn_finite (hdoms F hF) hX
    refine ((List.finite_toSet ags).biUnion fun a _ =>
      (Setup.finsets_sub_finite hV).biUnion fun G _ => Setup.AggOf_finite a.1 a.2 G).subset ?_
    rintro d ⟨a, ha, G, hG, hd⟩
    refine Set.mem_biUnion (x := a) ha (Set.mem_biUnion (x := G) ?_ hd)
    intro v hv
    obtain ⟨F, hF, hvF⟩ := hG v hv
    exact Set.mem_biUnion (x := F) hF hvF

end EnfflashVerified.Fin

namespace EnfflashVerified.Fin
open Paper EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

open Classical in
/-- A flow from the term `t` of a clause with the guard `κ` into the position `(p, j)`: the
    levels of the positions of its variables are at most that of `(p, j)`, and smaller if `t`
    applies a function not in `stab`. -/
def FlowOk (stab : Set Voc.𝔽) (lvl : Voc.ℰ × ℕ → ℕ) (κ : EGuard Voc) (t : Term Voc) (p : Voc.ℰ)
    (j : ℕ) : Prop :=
  ∀ x ∈ t.vars, ∀ q i, At κ x q i → lvl (q, i) + (if t.funs ⊆ stab then 0 else 1) ≤ lvl (p, j)

section
variable (O : StabOrder Voc) (stab : Set Voc.𝔽) (hstab : ∀ f ∈ stab, Stable O f)
  (tms : List (Term Voc)) (ags : List (Voc.Ω × List (Term Voc))) (doms : List (Set Voc.𝕍))
  (B₀ : Set Voc.𝔻)

/-- The bounds: `W 0` has the base values `B₀` and their new values. -/
noncomputable def W : ℕ → Set Voc.𝔻 := Wb O (B₀ ∪ Φ tms ags doms B₀) (Φ tms ags doms)

theorem base_W (n : ℕ) : B₀ ⊆ W O tms ags doms B₀ n :=
  Set.subset_union_left.trans (Wb_base O _ _ n)

include hstab in
/-- **The value of a term is bounded by the level of the position it flows into.** -/
theorem term_val {N : Set Voc.ℰ} {lvl : Voc.ℰ × ℕ → ℕ} {R : Interpretation Voc}
    (hR : RBound N (W O tms ags doms B₀) lvl R) (κ : EGuard Voc) (hN : GuardIn N κ)
    (hκc : guardConsts κ ⊆ B₀) (t : Term Voc) (ht : t ∈ tms) (htc : t.consts ⊆ B₀) {p : Voc.ℰ}
    {j : ℕ} (hf : FlowOk stab lvl κ t p j) (v : Val Voc) (hv : v ∈ κ.sem R) (d : Voc.𝔻)
    (he : t.eval v = some d) : d ∈ W O tms ags doms B₀ (lvl (p, j)) := by
  have hcov := Term.eval_covers v t (by rw [he]; rfl)
  have hvar := guard_prop hR κ hN v hv
  by_cases hs : t.funs ⊆ stab
  · -- a stable term: below the value of a variable or a constant
    have hvx : ∀ x ∈ t.vars, ∀ a, v x = some a → a ∈ W O tms ags doms B₀ (lvl (p, j)) := by
      intro x hx a hxa
      rcases hvar x a hxa with ⟨q, i, hat, ha⟩ | hc
      · have := hf x hx q i hat
        rw [if_pos hs] at this
        exact Wb_mono O _ _ (by omega) ha
      · exact base_W O tms ags doms B₀ _ (hκc hc)
    rcases stable_eval O v t (fun f hf' => hstab f (hs hf')) d he with ⟨x, hx, a, hxa, hd⟩ | ⟨c, hc, hd⟩
    · rcases hd with rfl | hd
      · exact hvx x hx d hxa
      · exact Wb_down O _ _ (hvx x hx a hxa) hd
    · rcases hd with rfl | hd
      · exact base_W O tms ags doms B₀ _ (htc hc)
      · exact Wb_down O _ _ (base_W O tms ags doms B₀ _ (htc hc)) hd
  · -- a new value, from values one level below
    set X := if lvl (p, j) = 0 then B₀ else W O tms ags doms B₀ (lvl (p, j) - 1) with hX
    have hvx : ∀ x ∈ t.vars, ∃ a, v x = some a ∧ a ∈ X := by
      intro x hx
      obtain ⟨a, hxa⟩ := Option.isSome_iff_exists.1 (hcov x hx)
      refine ⟨a, hxa, ?_⟩
      rcases hvar x a hxa with ⟨q, i, hat, ha⟩ | hc
      · have := hf x hx q i hat
        rw [if_neg hs] at this
        rw [hX, if_neg (by omega)]
        exact Wb_mono O _ _ (by omega) ha
      · rw [hX]; split
        · exact hκc hc
        · exact base_W O tms ags doms B₀ _ (hκc hc)
    have hd : d ∈ Φ tms ags doms X := by
      refine Or.inl ⟨t, ht, v.restrict t.vars, ⟨Val.restrict_dom hcov, fun x hx => ?_⟩, ?_⟩
      · obtain ⟨a, hxa, ha⟩ := hvx x hx
        exact ⟨a, ha, by rw [Val.restrict_agree v t.vars x hx, hxa]⟩
      · rw [Term.eval_congr _ v t (fun x hx => Val.restrict_agree v t.vars x hx), he]
    unfold W
    rw [hX] at hd
    split at hd
    · next h0 =>
      rw [h0]
      exact sub_Dn O _ (Or.inr hd)
    · next h0 =>
      have := Wb_Φ O (B₀ ∪ Φ tms ags doms B₀) (Φ tms ags doms) (lvl (p, j) - 1) hd
      rwa [show lvl (p, j) - 1 + 1 = lvl (p, j) by omega] at this

end

end EnfflashVerified.Fin
