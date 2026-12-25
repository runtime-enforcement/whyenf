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

namespace EnfflashVerified.Fin
open Paper EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

/-- The variables of a guard. -/
def guardVars (κ : EGuard Voc) : Set Voc.𝕍 := {x | ∃ γ ∈ κ.toList, x ∈ γ.vars}

theorem guard_dom (R : Interpretation Voc) (κ : EGuard Voc) : ∀ v ∈ κ.sem R, v.dom = guardVars κ := by
  have hatom : ∀ γ : Atom Voc, ∀ v ∈ γ.sem R, v.dom = γ.vars := by
    intro γ v hv
    cases γ with
    | pred q args => exact hv.1
    | eq x c =>
      simp only [Atom.sem, Set.mem_singleton_iff] at hv
      subst hv
      ext y
      by_cases h : y = x
      · subst h; simp [Val.dom, Val.upd, Atom.vars]
      · simp [Val.dom, Val.upd, Function.update_of_ne h, Val.empty, Atom.vars, h]
  have h : ∀ (l : List (Atom Voc)) (A : Set (Val Voc)) (X : Set Voc.𝕍), (∀ v ∈ A, v.dom = X) →
      ∀ v ∈ l.foldl (fun A γ => join A (γ.sem R)) A, v.dom = X ∪ {x | ∃ γ ∈ l, x ∈ γ.vars} := by
    intro l
    induction l with
    | nil => intro A X hA v hv; simpa using hA v hv
    | cons γ l ih =>
      intro A X hA v hv
      have := ih _ _ (join_dom hA (hatom γ)) v hv
      rw [this]
      ext x
      simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_cons, exists_eq_or_imp]
      tauto
  intro v hv
  rw [h κ.tail _ _ (hatom κ.head) v hv]
  ext x
  simp only [guardVars, NList.toList, Set.mem_union, Set.mem_setOf_eq, List.mem_cons, exists_eq_or_imp]

section
variable (O : StabOrder Voc) (tms : List (Term Voc)) (ags : List (Voc.Ω × List (Term Voc)))
  (doms : List (Set Voc.𝕍)) (B₀ : Set Voc.𝔻)

/-- The values from which those of level `n` are made. -/
noncomputable def below (n : ℕ) : Set Voc.𝔻 := if n = 0 then B₀ else W O tms ags doms B₀ (n - 1)

theorem Φ_below (n : ℕ) : Φ tms ags doms (below O tms ags doms B₀ n) ⊆ W O tms ags doms B₀ n := by
  unfold below
  split
  · next h0 => subst h0; exact fun d hd => sub_Dn O _ (Or.inr hd)
  · next h0 =>
    have := Wb_Φ O (B₀ ∪ Φ tms ags doms B₀) (Φ tms ags doms) (n - 1)
    rwa [show n - 1 + 1 = n by omega] at this

theorem W_below {m n : ℕ} (h : m + 1 ≤ n) : W O tms ags doms B₀ m ⊆ below O tms ags doms B₀ n := by
  unfold below
  rw [if_neg (by omega)]
  exact Wb_mono O _ _ (by omega)

theorem base_below (n : ℕ) : B₀ ⊆ below O tms ags doms B₀ n := by
  unfold below
  split
  · exact le_rfl
  · exact base_W O tms ags doms B₀ _

theorem closed_val (t : Term Voc) (ht : t ∈ tms) (hvars : t.vars = ∅) (v : Val Voc) (d : Voc.𝔻)
    (he : t.eval v = some d) (n : ℕ) : d ∈ W O tms ags doms B₀ n := by
  refine Wb_base O _ _ n (Or.inr (Or.inl ⟨t, ht, v.restrict t.vars, ⟨?_, ?_⟩, ?_⟩))
  · exact Val.restrict_dom (by rw [hvars]; intro x hx; cases hx)
  · rw [hvars]; intro x hx; cases hx
  · rw [Term.eval_congr _ v t (fun x hx => Val.restrict_agree v t.vars x hx), he]

end

end EnfflashVerified.Fin

namespace EnfflashVerified.Fin
open Paper EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

/-- A clause gives the columns of `p` the values of the terms `ts`: its guards read `N` and
    every term flows into its column; without guards, the terms have no variable. -/
def ClauseFlows (N : Set Voc.ℰ) (stab : Set Voc.𝔽) (lvl : Voc.ℰ × ℕ → ℕ) (c : Clause Voc)
    (p : Voc.ℰ) (ts : List (Term Voc)) : Prop :=
  match c with
  | .guarded π _ => ∀ κ ∈ π.toList, GuardIn N κ ∧ ∀ j t, ts[j]? = some t → FlowOk stab lvl κ t p j
  | .filter _ => ∀ t ∈ ts, t.vars = ∅

/-- The constants of a clause's guards are in `B₀`. -/
def ConstsIn (B₀ : Set Voc.𝔻) : Clause Voc → Prop
  | .guarded π _ => ∀ κ ∈ π.toList, guardConsts κ ⊆ B₀
  | .filter _ => True

theorem evalList_get {v : Val Voc} : ∀ {ts : List (Term Voc)} {a : List Voc.𝔻},
    Term.evalList v ts = some a → ∀ (j : ℕ) (d : Voc.𝔻), a[j]? = some d → ∃ t : Term Voc, ts[j]? = some t ∧ t.eval v = some d
  | [], a, h, j, d, hd => by simp [Term.evalList] at h; subst h; simp at hd
  | t :: ts, a, h, j, d, hd => by
    simp only [Term.evalList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    cases j with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hd; subst hd; exact ⟨t, rfl, hb⟩
    | succ j => simpa using evalList_get hbs j d (by simpa using hd)

theorem evalList_length {v : Val Voc} : ∀ {ts : List (Term Voc)} {a : List Voc.𝔻},
    Term.evalList v ts = some a → a.length = ts.length
  | [], a, h => by simp [Term.evalList] at h; subst h; rfl
  | t :: ts, a, h => by
    simp only [Term.evalList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, _, bs, hbs, rfl⟩ := h
    simp [evalList_length hbs]

theorem proj_eval (v : Val Voc) : ∀ xs : List Voc.𝕍, v.proj xs = Term.evalList v (xs.map Term.var)
  | [] => rfl
  | x :: xs => by
    simp only [Val.proj, List.mapM_cons, List.map_cons, Term.evalList, Term.eval] at *
    rw [← proj_eval v xs]; rfl

section
variable (O : StabOrder Voc) (stab : Set Voc.𝔽) (hstab : ∀ f ∈ stab, Stable O f)
  (tms : List (Term Voc)) (ags : List (Voc.Ω × List (Term Voc))) (doms : List (Set Voc.𝕍))
  (B₀ : Set Voc.𝔻)

include hstab in
/-- **The values that a clause gives the columns of `p` are bounded by their levels.** -/
theorem clause_vals {N : Set Voc.ℰ} {lvl : Voc.ℰ × ℕ → ℕ} {R : Interpretation Voc}
    (hR : RBound N (W O tms ags doms B₀) lvl R) (c : Clause Voc) (p : Voc.ℰ) (ts : List (Term Voc))
    (hc : ClauseFlows N stab lvl c p ts) (hcc : ConstsIn B₀ c) (hts : ∀ t ∈ ts, t ∈ tms ∧ t.consts ⊆ B₀)
    (v : Val Voc) (hv : v ∈ c.sem R) (a : List Voc.𝔻) (ha : Term.evalList v ts = some a) :
    ∀ j d, a[j]? = some d → d ∈ W O tms ags doms B₀ (lvl (p, j)) := by
  intro j d hd
  obtain ⟨t, htj, he⟩ := evalList_get ha j d hd
  have htm := hts t (List.mem_of_getElem? htj)
  cases c with
  | guarded π φs =>
    obtain ⟨⟨κ, hκ, hvκ⟩, _⟩ := hv
    obtain ⟨hN, hfl⟩ := hc κ hκ
    exact term_val O stab hstab tms ags doms B₀ hR κ hN (hcc κ hκ) t htm.1 htm.2 (hfl j t htj) v hvκ d he
  | filter φ =>
    exact closed_val O tms ags doms B₀ t htm.1 (hc t (List.mem_of_getElem? htj)) v d he _

end

end EnfflashVerified.Fin

namespace EnfflashVerified.Fin
open Paper EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

/-- An aggregation over `c` gives the columns of `p` new values from those of its guards: the
    guards read `N`, and every position of a guard has a smaller level than every column. -/
def AggFlows (N : Set Voc.ℰ) (lvl : Voc.ℰ × ℕ → ℕ) (c : Clause Voc) (p : Voc.ℰ) (n : ℕ) : Prop :=
  match c with
  | .guarded π _ => ∀ κ ∈ π.toList, GuardIn N κ ∧ ∀ x q i, At κ x q i → ∀ j < n, lvl (q, i) + 1 ≤ lvl (p, j)
  | .filter _ => False

section
variable (O : StabOrder Voc) (tms : List (Term Voc)) (ags : List (Voc.Ω × List (Term Voc)))
  (doms : List (Set Voc.𝕍)) (B₀ : Set Voc.𝔻)

theorem agg_vals {N : Set Voc.ℰ} {lvl : Voc.ℰ × ℕ → ℕ} {R : Interpretation Voc}
    (hR : RBound N (W O tms ags doms B₀) lvl R) (ℓ : Option Label) (p : Voc.ℰ) (cols : List (Col Voc))
    (g : Voc.Ω) (ss : List (Term Voc)) (gs : List Voc.𝕍) (c : Clause Voc) (T : Tables Voc) (τ : ℕ)
    (hc : AggFlows N lvl c p (gs.length + (Voc.ι' g).2)) (hcc : ConstsIn B₀ c) (hag : (g, ss) ∈ ags)
    (hdoms : ∀ π φs, c = .guarded π φs → ∀ κ ∈ π.toList, guardVars κ ∈ doms) :
    ∀ row ∈ Eval (.agg ℓ p cols g ss gs c) R T τ, ∀ j d, row[j]? = some d →
      d ∈ W O tms ags doms B₀ (lvl (p, j)) := by
  cases c with
  | filter φ => exact hc.elim
  | guarded π φs =>
  rintro row ⟨vb, hvb, gv, hgv, hfin, M, hM, w, hw, rfl⟩ j d hd
  have hgl : gv.length = gs.length := by
    rw [proj_eval] at hgv
    have := evalList_length hgv
    simpa using this
  have hjn : j < gs.length + (Voc.ι' g).2 := by
    have := (List.getElem?_eq_some_iff.1 hd).1
    simpa [hgl] using this
  -- every value of a valuation of the clause is one level below every column
  have hval : ∀ v ∈ Clause.sem R (.guarded π φs), ∀ x a, v x = some a →
      a ∈ below O tms ags doms B₀ (lvl (p, j)) := by
    rintro v ⟨⟨κ, hκ, hvκ⟩, _⟩ x a hxa
    obtain ⟨hN, hlv⟩ := hc κ hκ
    rcases guard_prop hR κ hN v hvκ x a hxa with ⟨q, i, hat, ha⟩ | hca
    · exact W_below O tms ags doms B₀ (hlv x q i hat j hjn) ha
    · exact base_below O tms ags doms B₀ _ (hcc κ hκ hca)
  rcases Nat.lt_or_ge j gv.length with hj | hj
  · -- a group column
    rw [List.getElem?_append_left hj] at hd
    rw [proj_eval] at hgv
    obtain ⟨t, ht, he⟩ := evalList_get hgv j d hd
    simp only [List.getElem?_map, Option.map_eq_some_iff] at ht
    obtain ⟨x, _, rfl⟩ := ht
    have hb := hval vb hvb x d he
    unfold below at hb
    split at hb
    · exact base_W O tms ags doms B₀ _ hb
    · exact Wb_mono O _ _ (by omega) hb
  · -- a result column
    rw [List.getElem?_append_right hj] at hd
    have hdw : d ∈ List.ofFn w := List.mem_of_getElem? hd
    refine Φ_below O tms ags doms B₀ _ (Or.inr ⟨(g, ss), hag, hfin.toFinset, ?_, M, hM, w, hw, hdw⟩)
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv
    obtain ⟨⟨⟨κ, hκ, hvκ⟩, hφ⟩, _⟩ := hv
    refine ⟨guardVars κ, hdoms π φs rfl κ hκ, guard_dom R κ v hvκ, fun x hx => ?_⟩
    rw [← guard_dom R κ v hvκ] at hx
    obtain ⟨a, hxa⟩ := Option.isSome_iff_exists.1 hx
    exact ⟨a, hval v ⟨⟨κ, hκ, hvκ⟩, hφ⟩ x a hxa, hxa⟩

end

end EnfflashVerified.Fin

namespace EnfflashVerified.Fin
open Paper EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

/-- The variables of columns, as terms. -/
def colTerms (cols : List (Col Voc)) : List (Term Voc) := (cols.map Col.name).map Term.var

/-- What a definition requires: its rows flow from its guards into its columns. -/
def DefFlows (N : Set Voc.ℰ) (stab : Set Voc.𝔽) (lvl : Voc.ℰ × ℕ → ℕ) (B₀ : Set Voc.𝔻)
    (tms : List (Term Voc)) (ags : List (Voc.Ω × List (Term Voc))) (doms : List (Set Voc.𝕍)) :
    Item Voc → Prop
  | .let_ _ false p cols c =>
    ClauseFlows N stab lvl c p (colTerms cols) ∧ ConstsIn B₀ c ∧ ∀ t ∈ colTerms cols, t ∈ tms
  | .let_ _ true p _ _ => p ∉ N
  | .table _ false p cols _ a _ =>
    ClauseFlows N stab lvl a p (colTerms cols) ∧ ConstsIn B₀ a ∧ ∀ t ∈ colTerms cols, t ∈ tms
  | .agg _ p _ g ss gs c => AggFlows N lvl c p (gs.length + (Voc.ι' g).2) ∧ ConstsIn B₀ c ∧ (g, ss) ∈ ags ∧
      ∀ π φs, c = .guarded π φs → ∀ κ ∈ π.toList, guardVars κ ∈ doms
  | _ => True

theorem colTerms_consts (cols : List (Col Voc)) : ∀ t ∈ colTerms cols, t.consts = ∅ := by
  intro t ht
  simp only [colTerms, List.map_map, List.mem_map, Function.comp] at ht
  obtain ⟨_, _, rfl⟩ := ht
  rfl

theorem defs_name {P : Program Voc} {q : Voc.ℰ} {d : Item Voc} (h : (q, d) ∈ P.defs) :
    d.defName? = some q := by
  simp only [Program.defs, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨d', _, q', hq', rfl, rfl⟩ := h
  exact hq'

section
variable (P : XProgram Voc) (O : StabOrder Voc) (stab : Set Voc.𝔽) (hstab : ∀ f ∈ stab, Stable O f)
  (tms : List (Term Voc)) (ags : List (Voc.Ω × List (Term Voc))) (doms : List (Set Voc.𝕍))
  (B₀ : Set Voc.𝔻)

open Classical in
include hstab in
/-- **The interpretation that the rules see is bounded by levels**, if the events given (at
    the names `N`), the tables and the events caused or suppressed so far are. -/
theorem xinterp_bound {N : Set Voc.ℰ} {lvl : Voc.ℰ × ℕ → ℕ} (T : Tables Voc) (τ : ℕ)
    (D C S : Set (REv Voc)) (hD : ∀ e ∈ D, e.1 ∈ N → ∀ d ∈ e.2, d ∈ B₀)
    (hT : ∀ q t row, (t, row) ∈ T q → ∀ d ∈ row, d ∈ B₀)
    (hC : ∀ e ∈ C, ∀ j d, e.2[j]? = some d → d ∈ W O tms ags doms B₀ (lvl (e.1, j)))
    (hdefs : ∀ d ∈ P.prog.defs, DefFlows N stab lvl B₀ tms ags doms d.2) :
    RBound N (W O tms ags doms B₀) lvl (XInterp P.prog ⟨T, τ, D, C, S⟩) := by
  have hwin : ∀ p n b row, row ∈ window (T p) τ n b → ∀ j d, row[j]? = some d →
      d ∈ W O tms ags doms B₀ (lvl (p, j)) := by
    rintro p n b row ⟨t, ht, _⟩ j d hd
    exact base_W O tms ags doms B₀ _ (hT p t row ht d (List.mem_of_getElem? hd))
  have hrows : ∀ {R : Interpretation Voc}, RBound N (W O tms ags doms B₀) lvl R →
      ∀ (c : Clause Voc) p cols, ClauseFlows N stab lvl c p (colTerms cols) → ConstsIn B₀ c →
        (∀ t ∈ colTerms cols, t ∈ tms) → ∀ row ∈ rows R c (cols.map Col.name), ∀ j d,
          row[j]? = some d → d ∈ W O tms ags doms B₀ (lvl (p, j)) := by
    rintro R hR c p cols hc hcc htm row ⟨v, hv, hproj⟩ j d hd
    rw [proj_eval] at hproj
    exact clause_vals O stab hstab tms ags doms B₀ hR c p _ hc hcc
      (fun t ht => ⟨htm t ht, by rw [colTerms_consts cols t ht]; exact Set.empty_subset _⟩) v hv _ hproj j d hd
  rw [Keep.xinterp_eq P]
  have hgen : ∀ (ds : List (Voc.ℰ × Item Voc)), (∀ d ∈ ds, d ∈ P.prog.defs) →
      ∀ R : Interpretation Voc, RBound N (W O tms ags doms B₀) lvl R →
        RBound N (W O tms ags doms B₀) lvl (ds.foldl (Keep.step T τ) R) := by
    intro ds
    induction ds with
    | nil => intro _ R hR; exact hR
    | cons d ds ih =>
      intro hds R hR
      refine ih (fun d' h' => hds d' (List.mem_cons_of_mem _ h')) _ ?_
      obtain ⟨q', it⟩ := d
      have hmem := hds _ List.mem_cons_self
      have hname := defs_name hmem
      have hfl := hdefs _ hmem
      intro q hq row hrow i a hia
      simp only [Keep.step] at hrow
      by_cases hqq : q = q'
      · subst q
        rw [Function.update_self] at hrow
        cases it with
        | let_ ℓ filt p cols c =>
          simp only [Item.defName?, Option.some.injEq] at hname
          subst p
          cases filt with
          | false => exact hrows hR c q' cols hfl.1 hfl.2.1 hfl.2.2 row hrow i a hia
          | true => exact absurd hq hfl
        | table ℓ lag p cols w ad rm =>
          simp only [Item.defName?, Option.some.injEq] at hname
          subst p
          cases lag with
          | false =>
            simp only [XEval, Eval] at hrow
            rcases hrow with ⟨hw, _⟩ | hadd
            · exact hwin q' _ _ row hw i a hia
            · split at hadd
              · exact hrows hR ad q' cols hfl.1 hfl.2.1 hfl.2.2 row hadd i a hia
              · cases hadd
          | true =>
            simp only [XEval, Eval] at hrow
            exact hwin q' _ _ row hrow i a hia
        | agg ℓ p cols g ss gs c =>
          simp only [Item.defName?, Option.some.injEq] at hname
          subst p
          exact agg_vals O tms ags doms B₀ hR ℓ q' cols g ss gs c T τ hfl.1 hfl.2.1 hfl.2.2.1 hfl.2.2.2
            row hrow i a hia
        | _ => simp [Item.defName?] at hname
      · rw [Function.update_of_ne hqq] at hrow
        exact hR q hq row hrow i a hia
  refine hgen _ (fun d h => h) _ ?_
  rintro q hq row hrow i a hia
  rcases hrow with ⟨hd, _⟩ | hc
  · exact base_W O tms ags doms B₀ _ (hD _ hd hq a (List.mem_of_getElem? hia))
  · exact hC _ hc i a hia

end

end EnfflashVerified.Fin
