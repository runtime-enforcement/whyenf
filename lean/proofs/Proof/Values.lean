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
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace runA)
open Paper (StabOrder Stable ValsIn ValsIn_mono ValsIn_finite Wb Wb_base Wb_mono Wb_down Wb_Φ sub_Dn stable_eval Setup.AggOf)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

/-- The values of `R` at the names `N` are bounded by levels. -/
def RBound (N : Set Voc.ℰ) (W : ℕ → Set Voc.𝔻) (lvl : Voc.ℰ × ℕ → ℕ) (R : Interpretation Voc) :
    Prop :=
  ∀ q ∈ N, ∀ row ∈ R q, ∀ i a, row[i]? = some a → a ∈ W (lvl (q, i))

/-- `x` is the argument at `(q, i)` of an atom of `κ`. -/
def At (κ : EGuard Voc.toNames) (x : Voc.𝕍) (q : Voc.ℰ) (i : ℕ) : Prop :=
  ∃ args, Atom.pred q args ∈ κ.toList ∧ args[i]? = some (Draft.GArg.var x)

/-- The constants of a guard. -/
def guardConsts (κ : EGuard Voc.toNames) : Set Voc.𝔻 :=
  {a | ∃ γ ∈ κ.toList, (∃ q args c, γ = .pred q args ∧ Draft.GArg.val c ∈ args ∧ a = Voc.val c) ∨
    ∃ x c, γ = .eq x c ∧ a = Voc.val c}

/-- The variables of a guard. -/
def guardVars (κ : EGuard Voc.toNames) : Set Voc.𝕍 := {x | ∃ γ ∈ κ.toList, x ∈ γ.vars}

/-- The atoms of `κ` read names in `N`. -/
def GuardIn (N : Set Voc.ℰ) (κ : EGuard Voc.toNames) : Prop :=
  ∀ γ ∈ κ.toList, ∀ q args, γ = Atom.pred q args → q ∈ N

/-- The values of the arguments of an atom. -/
theorem args_get {v : Val Voc} {args : List (Draft.GArg Voc.toNames)} {r : List Voc.𝔻}
    (h : evalList? v (args.map Draft.GArg.term) = some r) {i : ℕ} {x : Voc.𝕍} (hi : args[i]? = some (.var x)) {a : Voc.𝔻}
    (hx : v x = some a) : r[i]? = some a := by
  have h := (Paper.mapM_eq_some _ _ _).1 h
  have h1 := congrArg (fun l : List (Option Voc.𝔻) => l[i]?) h
  simp only [List.map_map, List.getElem?_map, hi, Option.map_some, Function.comp_apply, Draft.GArg.term, eval?_var, hx] at h1
  cases hr : r[i]? with
  | none => rw [hr] at h1; cases h1
  | some b => rw [hr] at h1; simp only [Option.map_some, Option.some.injEq] at h1; rw [h1]

/-- **The values that a guard binds.** -/
theorem guard_prop {N : Set Voc.ℰ} {W : ℕ → Set Voc.𝔻} {lvl : Voc.ℰ × ℕ → ℕ}
    {R : Interpretation Voc} (hR : RBound N W lvl R) (κ : EGuard Voc.toNames) (hN : GuardIn N κ) (v : Val Voc)
    (hv : ∀ γ ∈ κ.toList, γ.holds R v) : ∀ x ∈ guardVars κ, ∀ a, v x = some a →
      (∃ q i, At κ x q i ∧ a ∈ W (lvl (q, i))) ∨ a ∈ guardConsts κ := by
  rintro x ⟨γ, hγ, hxγ⟩ a hx
  have h := hv γ hγ
  cases γ with
  | pred q args =>
    obtain ⟨r, hr, he⟩ := h
    obtain ⟨g, hg, hxg⟩ := hxγ
    cases g with
    | val _ => simp [Draft.GArg.term, Term.vars] at hxg
    | var y =>
      simp only [Draft.GArg.term, Term.vars, Set.mem_singleton_iff] at hxg
      subst hxg
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hg
      exact .inl ⟨q, i, ⟨args, hγ, hi⟩, hR q (hN _ hγ q args rfl) r hr i a (args_get he hi hx)⟩
  | eq y c =>
    have hxy : x = y := hxγ
    subst hxy
    have h : v x = some (Voc.val c) := h
    rw [hx] at h
    exact .inr ⟨_, hγ, .inr ⟨x, c, rfl, Option.some.inj h⟩⟩

/-- The domain of the valuations of a clause whose filter has no other variables than its guards. -/
theorem sem_dom {R : Interpretation Voc} {π : Draft.EGuards Voc.toNames} {φ : Option (Filter Voc.toNames)} {v : Val Voc}
    (hv : v ∈ (Clause.guarded π φ).sem R ∅) (hb : ∀ κ ∈ π.toList, ∀ f ∈ φ, f.fv ⊆ guardVars κ) :
    ∃ κ ∈ π.toList, v.dom = guardVars κ ∧ ∀ γ ∈ κ.toList, γ.holds R v := by
  obtain ⟨κ, hκ, hd, hg, _⟩ := hv
  refine ⟨κ, hκ, hd.trans ?_, hg⟩
  rw [Set.union_empty]
  refine Set.union_eq_left.2 ?_
  rintro x ⟨f, hf, hx⟩
  exact hb κ hκ f hf hx

end EnfflashVerified.Fin

/-! ## New values: the paper's `Φ` for a program of the engine -/

namespace EnfflashVerified.Fin
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace runA)
open Paper (StabOrder Stable ValsIn ValsIn_mono ValsIn_finite Wb Wb_base Wb_mono Wb_down Wb_Φ sub_Dn stable_eval Setup.AggOf)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

/-- The values of the terms `tms` for valuations with values in `X`. -/
def TermΦ (tms : List (Term Voc.toNames)) (X : Set Voc.𝔻) : Set Voc.𝔻 :=
  {d | ∃ t ∈ tms, ∃ v ∈ ValsIn t.vars X, Term.eval? v t = some d}

/-- The results of the aggregations `ags` (operator, number of results, arguments) over finite sets of valuations with values in `X` and
    a domain among `doms`. -/
def AggΦ (ags : List (Voc.Ω × ℕ × List (Term Voc.toNames))) (doms : List (Set Voc.𝕍)) (X : Set Voc.𝔻) :
    Set Voc.𝔻 :=
  {d | ∃ a ∈ ags, ∃ G : Finset (Val Voc), (∀ v ∈ G, ∃ F ∈ doms, v ∈ ValsIn F X) ∧ d ∈ Setup.AggOf a.1 a.2.1 a.2.2 G}

def Φ (tms : List (Term Voc.toNames)) (ags : List (Voc.Ω × ℕ × List (Term Voc.toNames))) (doms : List (Set Voc.𝕍))
    (X : Set Voc.𝔻) : Set Voc.𝔻 :=
  TermΦ tms X ∪ AggΦ ags doms X

theorem Φ_finite (tms : List (Term Voc.toNames)) (ags : List (Voc.Ω × ℕ × List (Term Voc.toNames)))
    (doms : List (Set Voc.𝕍)) (hdoms : ∀ F ∈ doms, F.Finite) {X : Set Voc.𝔻} (hX : X.Finite) :
    (Φ tms ags doms X).Finite := by
  refine Set.Finite.union ?_ ?_
  · refine ((List.finite_toSet tms).biUnion fun t _ =>
      (ValsIn_finite (Term.vars_finite t) hX).biUnion fun v _ =>
        (Set.Subsingleton.finite (s := {d | Term.eval? v t = some d})
          fun d hd d' hd' => Option.some.inj (hd.symm.trans hd'))).subset ?_
    rintro d ⟨t, ht, v, hv, he⟩
    exact Set.mem_biUnion (x := t) ht (Set.mem_biUnion hv he)
  · have hV : (⋃ F ∈ doms, ValsIn F X).Finite :=
      (List.finite_toSet doms).biUnion fun F hF => ValsIn_finite (hdoms F hF) hX
    refine ((List.finite_toSet ags).biUnion fun a _ =>
      (Paper.Setup.finsets_sub_finite hV).biUnion fun G _ => Paper.Setup.AggOf_finite a.1 a.2.1 a.2.2 G).subset ?_
    rintro d ⟨a, ha, G, hG, hd⟩
    refine Set.mem_biUnion (x := a) ha (Set.mem_biUnion (x := G) ?_ hd)
    intro v hv
    obtain ⟨F, hF, hvF⟩ := hG v hv
    exact Set.mem_biUnion (x := F) hF hvF

end EnfflashVerified.Fin

namespace EnfflashVerified.Fin
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace runA)
open Paper (StabOrder Stable ValsIn ValsIn_mono ValsIn_finite Wb Wb_base Wb_mono Wb_down Wb_Φ sub_Dn stable_eval Setup.AggOf)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

open Classical in
/-- A flow from the term `t` of a clause with the guard `κ` into the position `(p, j)`: the
    levels of the positions of its variables are at most that of `(p, j)`, and smaller if `t`
    applies a function not in `stab`. -/
def FlowOk (stab : Set Voc.𝔽) (lvl : Voc.ℰ × ℕ → ℕ) (κ : EGuard Voc.toNames) (t : Term Voc.toNames) (p : Voc.ℰ)
    (j : ℕ) : Prop :=
  ∀ x ∈ t.vars Voc, ∀ q i, At κ x q i → lvl (q, i) + (if t.funs ⊆ stab then 0 else 1) ≤ lvl (p, j)

section
variable (O : StabOrder Voc) (stab : Set Voc.𝔽) (hstab : ∀ f ∈ stab, Stable O f)
  (tms : List (Term Voc.toNames)) (ags : List (Voc.Ω × ℕ × List (Term Voc.toNames))) (doms : List (Set Voc.𝕍))
  (B₀ : Set Voc.𝔻)

/-- The bounds: `W 0` has the base values `B₀` and their new values. -/
noncomputable def W : ℕ → Set Voc.𝔻 := Wb O (B₀ ∪ Φ tms ags doms B₀) (Φ tms ags doms)

theorem base_W (n : ℕ) : B₀ ⊆ W O tms ags doms B₀ n :=
  Set.subset_union_left.trans (Wb_base O _ _ n)

include hstab in
/-- **The value of a term is bounded by the level of the position it flows into.** -/
theorem term_val {N : Set Voc.ℰ} {lvl : Voc.ℰ × ℕ → ℕ} {R : Interpretation Voc}
    (hR : RBound N (W O tms ags doms B₀) lvl R) (κ : EGuard Voc.toNames) (hN : GuardIn N κ)
    (hκc : guardConsts κ ⊆ B₀) (t : Term Voc.toNames) (ht : t ∈ tms) (htc : t.consts ⊆ B₀)
    (har : t.ArityOK Voc) {p : Voc.ℰ}
    {j : ℕ} (hf : FlowOk stab lvl κ t p j) (v : Val Voc) (hv : ∀ γ ∈ κ.toList, γ.holds R v)
    (hd : v.dom = guardVars κ) (d : Voc.𝔻) (he : Term.eval? v t = some d) : d ∈ W O tms ags doms B₀ (lvl (p, j)) := by
  have hcov : v.Covers (t.vars Voc) := by
    have : t.vars Voc ⊆ v.dom := by
      by_contra hc; simp only [Term.eval?, if_neg hc] at he; cases he
    exact fun x hx => this hx
  have hvar : ∀ x a, v x = some a → (∃ q i, At κ x q i ∧ a ∈ W O tms ags doms B₀ (lvl (q, i))) ∨ a ∈ guardConsts κ :=
    fun x a hx => guard_prop hR κ hN v hv x (hd ▸ show (v x).isSome by rw [hx]; rfl) a hx
  by_cases hs : t.funs ⊆ stab
  · -- a stable term: below the value of a variable or a constant
    have hvx : ∀ x ∈ t.vars Voc, ∀ a, v x = some a → a ∈ W O tms ags doms B₀ (lvl (p, j)) := by
      intro x hx a hxa
      rcases hvar x a hxa with ⟨q, i, hat, ha⟩ | hc
      · have := hf x hx q i hat
        rw [if_pos hs] at this
        exact Wb_mono O _ _ (by omega) ha
      · exact base_W O tms ags doms B₀ _ (hκc hc)
    rcases stable_eval O v t har (fun f hf' => hstab f (hs hf')) d he with ⟨x, hx, a, hxa, hd⟩ | ⟨c, hc, hd⟩
    · rcases hd with rfl | hd
      · exact hvx x hx d hxa
      · exact Wb_down O _ _ (hvx x hx a hxa) hd
    · rcases hd with rfl | hd
      · exact base_W O tms ags doms B₀ _ (htc hc)
      · exact Wb_down O _ _ (base_W O tms ags doms B₀ _ (htc hc)) hd
  · -- a new value, from values one level below
    set X := if lvl (p, j) = 0 then B₀ else W O tms ags doms B₀ (lvl (p, j) - 1) with hX
    have hvx : ∀ x ∈ t.vars Voc, ∃ a, v x = some a ∧ a ∈ X := by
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
    have hdΦ : d ∈ Φ tms ags doms X := by
      refine Or.inl ⟨t, ht, v.restrict (t.vars Voc), ⟨Val.restrict_dom hcov, fun x hx => ?_⟩, ?_⟩
      · obtain ⟨a, hxa, ha⟩ := hvx x hx
        exact ⟨a, ha, by rw [Val.restrict_agree v t.vars x hx, hxa]⟩
      · rw [Term.eval?_congr _ v t (fun x hx => Val.restrict_agree v t.vars x hx), he]
    unfold W
    rw [hX] at hdΦ
    split at hdΦ
    · next h0 =>
      rw [h0]
      exact sub_Dn O _ (Or.inr hdΦ)
    · next h0 =>
      have := Wb_Φ O (B₀ ∪ Φ tms ags doms B₀) (Φ tms ags doms) (lvl (p, j) - 1) hdΦ
      rwa [show lvl (p, j) - 1 + 1 = lvl (p, j) by omega] at this

end

end EnfflashVerified.Fin

namespace EnfflashVerified.Fin
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace runA)
open Paper (StabOrder Stable ValsIn ValsIn_mono ValsIn_finite Wb Wb_base Wb_mono Wb_down Wb_Φ sub_Dn stable_eval Setup.AggOf)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

section
variable (O : StabOrder Voc) (tms : List (Term Voc.toNames)) (ags : List (Voc.Ω × ℕ × List (Term Voc.toNames)))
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

theorem closed_val (t : Term Voc.toNames) (ht : t ∈ tms) (hvars : t.vars = ∅) (v : Val Voc) (d : Voc.𝔻)
    (he : Term.eval? v t = some d) (n : ℕ) : d ∈ W O tms ags doms B₀ n := by
  refine Wb_base O _ _ n (Or.inr (Or.inl ⟨t, ht, v.restrict (t.vars Voc), ⟨?_, ?_⟩, ?_⟩))
  · exact Val.restrict_dom fun x hx => by rw [hvars] at hx; cases hx
  · rw [hvars]; intro x hx; cases hx
  · rw [Term.eval?_congr _ v t (fun x hx => Val.restrict_agree v t.vars x hx), he]

end

end EnfflashVerified.Fin

namespace EnfflashVerified.Fin
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace runA)
open Paper (StabOrder Stable ValsIn ValsIn_mono ValsIn_finite Wb Wb_base Wb_mono Wb_down Wb_Φ sub_Dn stable_eval Setup.AggOf)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

/-- A clause gives the columns of `p` the values of the terms `ts`: its guards read `N` and
    every term flows into its column; the filter reads only variables of the guards; without guards, the terms have no
    variable. -/
def ClauseFlows (N : Set Voc.ℰ) (stab : Set Voc.𝔽) (lvl : Voc.ℰ × ℕ → ℕ) (c : Clause Voc.toNames)
    (p : Voc.ℰ) (ts : List (Term Voc.toNames)) : Prop :=
  match c with
  | .guarded π φ => ∀ κ ∈ π.toList, GuardIn N κ ∧ (∀ j t, ts[j]? = some t → FlowOk stab lvl κ t p j) ∧
      ∀ f ∈ φ, f.fv ⊆ guardVars κ
  | .filter _ => ∀ t ∈ ts, t.vars = ∅

/-- The constants of a clause's guards are in `B₀`. -/
def ConstsIn (B₀ : Set Voc.𝔻) : Clause Voc.toNames → Prop
  | .guarded π _ => ∀ κ ∈ π.toList, guardConsts κ ⊆ B₀
  | .filter _ => True

theorem evalList_get {v : Val Voc} {ts : List (Term Voc.toNames)} {a : List Voc.𝔻} (h : evalList? v ts = some a)
    (j : ℕ) (d : Voc.𝔻) (hd : a[j]? = some d) : ∃ t : Term Voc.toNames, ts[j]? = some t ∧ Term.eval? v t = some d := by
  have h := (Paper.mapM_eq_some _ _ _).1 h
  have h1 := congrArg (fun l : List (Option Voc.𝔻) => l[j]?) h
  simp only [List.getElem?_map, hd, Option.map_some] at h1
  obtain ⟨t, ht, he⟩ := Option.map_eq_some_iff.1 h1
  exact ⟨t, ht, he⟩

theorem evalList_length {v : Val Voc} {ts : List (Term Voc.toNames)} {a : List Voc.𝔻} (h : evalList? v ts = some a) :
    a.length = ts.length := by
  have h := congrArg List.length ((Paper.mapM_eq_some _ _ _).1 h)
  simpa using h.symm

theorem proj_eval (v : Val Voc) : ∀ xs : List Voc.𝕍, xs.mapM v = evalList? v (xs.map Term.var)
  | [] => rfl
  | x :: xs => by
    rw [List.mapM_cons, List.map_cons, evalList?_cons, eval?_var, proj_eval v xs]
    cases v x <;> [rfl; (cases evalList? v (xs.map Term.var) <;> rfl)]

section
variable (O : StabOrder Voc) (stab : Set Voc.𝔽) (hstab : ∀ f ∈ stab, Stable O f)
  (tms : List (Term Voc.toNames)) (ags : List (Voc.Ω × ℕ × List (Term Voc.toNames))) (doms : List (Set Voc.𝕍))
  (B₀ : Set Voc.𝔻)

include hstab in
/-- **The values that a clause gives the columns of `p` are bounded by their levels.** -/
theorem clause_vals {N : Set Voc.ℰ} {lvl : Voc.ℰ × ℕ → ℕ} {R : Interpretation Voc}
    (hR : RBound N (W O tms ags doms B₀) lvl R) (c : Clause Voc.toNames) (p : Voc.ℰ) (ts : List (Term Voc.toNames))
    (hc : ClauseFlows N stab lvl c p ts) (hcc : ConstsIn B₀ c) (hts : ∀ t ∈ ts, t ∈ tms ∧ t.consts ⊆ B₀ ∧ t.ArityOK Voc)
    (v : Val Voc) (hv : v ∈ c.sem R ∅) (a : List Voc.𝔻) (ha : evalList? v ts = some a) :
    ∀ j d, a[j]? = some d → d ∈ W O tms ags doms B₀ (lvl (p, j)) := by
  intro j d hd
  obtain ⟨t, htj, he⟩ := evalList_get ha j d hd
  have htm := hts t (List.mem_of_getElem? htj)
  cases c with
  | guarded π φs =>
    obtain ⟨κ, hκ, hdom, hvκ⟩ := sem_dom hv fun κ hκ => (hc κ hκ).2.2
    obtain ⟨hN, hfl, _⟩ := hc κ hκ
    exact term_val O stab hstab tms ags doms B₀ hR κ hN (hcc κ hκ) t htm.1 htm.2.1 htm.2.2 (hfl j t htj) v hvκ hdom d he
  | filter φ =>
    exact closed_val O tms ags doms B₀ t htm.1 (hc t (List.mem_of_getElem? htj)) v d he _

end

end EnfflashVerified.Fin

namespace EnfflashVerified.Fin
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace runA)
open Paper (StabOrder Stable ValsIn ValsIn_mono ValsIn_finite Wb Wb_base Wb_mono Wb_down Wb_Φ sub_Dn stable_eval Setup.AggOf)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {x : α} {b : β}, l.lookup x = some b → (x, b) ∈ l
  | [], _, _, h => by cases h
  | (y, c) :: l, x, b, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hxy; cases h; rw [beq_iff_eq.1 hxy]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

/-- An aggregation over `c` gives the columns of `p` the values of the variables `gs` that it groups by, then new values from
    those of its guards: the guards read `N`, every position of a guard has a smaller level than every column of results, the
    positions of a variable of `gs` have no greater level than its column, and the filter reads only variables of the
    guards. -/
def AggFlows (N : Set Voc.ℰ) (lvl : Voc.ℰ × ℕ → ℕ) (c : Clause Voc.toNames) (p : Voc.ℰ) (gs : List Voc.𝕍) (n : ℕ) : Prop :=
  match c with
  | .guarded π φ => ∀ κ ∈ π.toList, GuardIn N κ ∧
      (∀ x q i, At κ x q i → ∀ j < n, gs.length ≤ j → lvl (q, i) + 1 ≤ lvl (p, j)) ∧
      (∀ x q i, At κ x q i → ∀ j, gs[j]? = some x → lvl (q, i) ≤ lvl (p, j)) ∧
      ∀ f ∈ φ, f.fv ⊆ guardVars κ
  | .filter _ => False

section
variable (O : StabOrder Voc) (tms : List (Term Voc.toNames)) (ags : List (Voc.Ω × ℕ × List (Term Voc.toNames)))
  (doms : List (Set Voc.𝕍)) (B₀ : Set Voc.𝔻)

theorem agg_vals {N : Set Voc.ℰ} {lvl : Voc.ℰ × ℕ → ℕ} {R : Interpretation Voc}
    (hR : RBound N (W O tms ags doms B₀) lvl R) (ℓ : Option Draft.Label) (p : Voc.ℰ) (cols : List (Col Voc.toNames))
    (g : Voc.Ω) (ss : List (Term Voc.toNames)) (gs ys : List Voc.𝕍) (c : Clause Voc.toNames) (T : Tables Voc) (τ : ℕ)
    (hc : AggFlows N lvl c p gs cols.length) (hcols : cols.map Col.var = gs ++ ys) (hcc : ConstsIn B₀ c) (hag : (g, ys.length, ss) ∈ ags)
    (hdoms : ∀ π φs, c = .guarded π φs → ∀ κ ∈ π.toList, guardVars κ ∈ doms) :
    ∀ row ∈ Eval (.agg ℓ p cols g ss gs ys c) R T τ, ∀ j d, row[j]? = some d →
      d ∈ W O tms ags doms B₀ (lvl (p, j)) := by
  cases c with
  | filter φ => exact hc.elim
  | guarded π φs =>
  rintro row ⟨u, hu, hfin, M, hM, w, hw, hrow⟩ j d hd
  have hrow := (Paper.mapM_eq_some _ _ _).1 hrow
  have h1 := congrArg (fun l : List (Option Voc.𝔻) => l[j]?) hrow
  simp only [List.getElem?_map, hd, Option.map_some] at h1
  obtain ⟨x, hx, hxd⟩ := Option.map_eq_some_iff.1 h1
  have hjn : j < cols.length := by
    obtain ⟨c, hc, _⟩ := Option.map_eq_some_iff.1 hx
    exact (List.getElem?_eq_some_iff.1 hc).1
  by_cases hjg : j < gs.length
  · -- a variable that it groups by
    have hgx : gs[j]? = some x := by
      rw [← hx, ← List.getElem?_map, hcols, List.getElem?_append_left hjg]
    rw [if_pos (List.mem_of_getElem? hgx)] at hxd
    obtain ⟨κ, hκ, hdom, hvκ⟩ := sem_dom hu fun κ hκ => (hc κ hκ).2.2.2
    obtain ⟨hN, -, hlv, _⟩ := hc κ hκ
    rcases guard_prop hR κ hN u hvκ x (hdom ▸ show (u x).isSome by rw [hxd]; rfl) d hxd with ⟨q, i, hat, ha⟩ | hca
    · exact Wb_mono O _ _ (hlv x q i hat j hgx) ha
    · exact base_W O tms ags doms B₀ _ (hcc κ hκ hca)
  -- every value of a valuation of the clause is one level below every column of results
  have hval : ∀ v ∈ Clause.sem R ∅ (.guarded π φs), ∃ κ ∈ π.toList, v.dom = guardVars κ ∧ ∀ x a, v x = some a →
      a ∈ below O tms ags doms B₀ (lvl (p, j)) := by
    intro v hv
    obtain ⟨κ, hκ, hdom, hvκ⟩ := sem_dom hv fun κ hκ => (hc κ hκ).2.2.2
    refine ⟨κ, hκ, hdom, fun x a hxa => ?_⟩
    obtain ⟨hN, hlv, _⟩ := hc κ hκ
    rcases guard_prop hR κ hN v hvκ x (hdom ▸ show (v x).isSome by rw [hxa]; rfl) a hxa with ⟨q, i, hat, ha⟩ | hca
    · exact W_below O tms ags doms B₀ (hlv x q i hat j hjn (not_lt.1 hjg)) ha
    · exact base_below O tms ags doms B₀ _ (hcc κ hκ hca)
  split at hxd
  · -- a group column
    obtain ⟨_, _, _, h⟩ := hval u hu
    have hb := h x d hxd
    unfold below at hb
    split at hb
    · exact base_W O tms ags doms B₀ _ hb
    · exact Wb_mono O _ _ (by omega) hb
  · -- a result column
    have hdw : d ∈ w := (List.of_mem_zip (lookup_mem hxd)).2
    refine Φ_below O tms ags doms B₀ _ (Or.inr ⟨(g, ys.length, ss), hag, hfin.toFinset, ?_, M, hM, w, hw, hdw⟩)
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv
    obtain ⟨κ, hκ, hdom, h⟩ := hval v hv.1
    refine ⟨guardVars κ, hdoms π φs rfl κ hκ, hdom, fun x hx => ?_⟩
    rw [← hdom] at hx
    obtain ⟨a, hxa⟩ := Option.isSome_iff_exists.1 hx
    exact ⟨a, h x a hxa, hxa⟩

end

end EnfflashVerified.Fin

namespace EnfflashVerified.Fin
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace runA)
open Paper (StabOrder Stable ValsIn ValsIn_mono ValsIn_finite Wb Wb_base Wb_mono Wb_down Wb_Φ sub_Dn stable_eval Setup.AggOf)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

/-- The variables of columns, as terms. -/
def colTerms (cols : List (Col Voc.toNames)) : List (Term Voc.toNames) := (cols.map Col.var).map Term.var

/-- What a definition requires: its rows flow from its guards into its columns. -/
def DefFlows (N : Set Voc.ℰ) (stab : Set Voc.𝔽) (lvl : Voc.ℰ × ℕ → ℕ) (B₀ : Set Voc.𝔻)
    (tms : List (Term Voc.toNames)) (ags : List (Voc.Ω × ℕ × List (Term Voc.toNames))) (doms : List (Set Voc.𝕍)) :
    Item Voc.toNames → Prop
  | .let_ _ false p cols c =>
    ClauseFlows N stab lvl c p (colTerms cols) ∧ ConstsIn B₀ c ∧ ∀ t ∈ colTerms cols, t ∈ tms
  | .let_ _ true p _ _ => p ∉ N
  | .table _ false p cols _ a _ =>
    ClauseFlows N stab lvl a p (colTerms cols) ∧ ConstsIn B₀ a ∧ ∀ t ∈ colTerms cols, t ∈ tms
  | .agg _ p cols g ss gs ys c => (AggFlows N lvl c p gs cols.length ∧ cols.map Col.var = gs ++ ys) ∧ ConstsIn B₀ c ∧ (g, ys.length, ss) ∈ ags ∧
      ∀ π φs, c = .guarded π φs → ∀ κ ∈ π.toList, guardVars κ ∈ doms
  | _ => True

theorem colTerms_consts (cols : List (Col Voc.toNames)) : ∀ t ∈ colTerms cols, t.consts = ∅ := by
  intro t ht
  simp only [colTerms, List.map_map, List.mem_map, Function.comp] at ht
  obtain ⟨_, _, rfl⟩ := ht
  simp [Term.consts]

theorem colTerms_arity (cols : List (Col Voc.toNames)) : ∀ t ∈ colTerms cols, t.ArityOK Voc := by
  intro t ht
  simp only [colTerms, List.map_map, List.mem_map, Function.comp] at ht
  obtain ⟨_, _, rfl⟩ := ht
  simp [Term.ArityOK]

theorem defs_name {P : Program Voc.toNames} {q : Voc.ℰ} {d : Item Voc.toNames} (h : (q, d) ∈ defsOf P) :
    d.defName? = some q := by
  simp only [defsOf, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨d', _, q', hq', rfl, rfl⟩ := h
  exact hq'

section
variable (P : XProgram Voc) (O : StabOrder Voc) (stab : Set Voc.𝔽) (hstab : ∀ f ∈ stab, Stable O f)
  (tms : List (Term Voc.toNames)) (ags : List (Voc.Ω × ℕ × List (Term Voc.toNames))) (doms : List (Set Voc.𝕍))
  (B₀ : Set Voc.𝔻)

open Classical in
include hstab in
/-- **The interpretation that the rules see is bounded by levels**, if the events given (at
    the names `N`), the tables and the events caused or suppressed so far are. -/
theorem interp_bound {N : Set Voc.ℰ} {lvl : Voc.ℰ × ℕ → ℕ} (T : Tables Voc) (τ : ℕ)
    (D C S : Set (REv Voc)) (hD : ∀ e ∈ D, e.1 ∈ N → ∀ d ∈ e.2, d ∈ B₀)
    (hT : ∀ q t row, (t, row) ∈ T q → ∀ d ∈ row, d ∈ B₀)
    (hC : ∀ e ∈ C, ∀ j d, e.2[j]? = some d → d ∈ W O tms ags doms B₀ (lvl (e.1, j)))
    (hdefs : ∀ d ∈ (defsOf P.prog), DefFlows N stab lvl B₀ tms ags doms d.2) :
    RBound N (W O tms ags doms B₀) lvl (Interp P.prog ⟨T, τ, D, C, S⟩) := by
  have hwin : ∀ p w row, row ∈ window (T p) τ w → ∀ j d, row[j]? = some d →
      d ∈ W O tms ags doms B₀ (lvl (p, j)) := by
    rintro p w row ⟨t, _, ht, _⟩ j d hd
    exact base_W O tms ags doms B₀ _ (hT p t row ht d (List.mem_of_getElem? hd))
  have hrows : ∀ {R : Interpretation Voc}, RBound N (W O tms ags doms B₀) lvl R →
      ∀ (c : Clause Voc.toNames) p cols, ClauseFlows N stab lvl c p (colTerms cols) → ConstsIn B₀ c →
        (∀ t ∈ colTerms cols, t ∈ tms) → ∀ row ∈ rows R c (cols.map Col.var), ∀ j d,
          row[j]? = some d → d ∈ W O tms ags doms B₀ (lvl (p, j)) := by
    rintro R hR c p cols hc hcc htm row ⟨v, hv, hproj⟩ j d hd
    rw [proj_eval] at hproj
    exact clause_vals O stab hstab tms ags doms B₀ hR c p _ hc hcc
      (fun t ht => ⟨htm t ht, by rw [colTerms_consts cols t ht]; exact Set.empty_subset _,
        colTerms_arity cols t ht⟩) v hv _ hproj j d hd
  rw [Keep.interp_eq P]
  have hgen : ∀ (ds : List (Voc.ℰ × Item Voc.toNames)), (∀ d ∈ ds, d ∈ (defsOf P.prog)) →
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
            simp only [Eval] at hrow
            rcases hrow with ⟨hw, _⟩ | hadd
            · exact hwin q' _ row hw i a hia
            · exact hrows hR ad q' cols hfl.1 hfl.2.1 hfl.2.2 row hadd.2 i a hia
          | true =>
            simp only [Eval] at hrow
            exact hwin q' _ row hrow i a hia
        | agg ℓ p cols g ss gs ys c =>
          simp only [Item.defName?, Option.some.injEq] at hname
          subst p
          exact agg_vals O tms ags doms B₀ hR ℓ q' cols g ss gs ys c T τ hfl.1.1 hfl.1.2 hfl.2.1 hfl.2.2.1 hfl.2.2.2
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
