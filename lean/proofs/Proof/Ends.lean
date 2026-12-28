/-
  Termination of `fixpoint` sections, part 2: a section's iterates only add events and duties
  from finite sets, so that `repeat … until unchanged` succeeds.
-/
import Proof.Values

namespace EnfflashVerified.Fin
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace runA)
open Paper (StabOrder Stable ValsIn ValsIn_mono ValsIn_finite Wb Wb_base Wb_mono Wb_down Wb_Φ Wb_finite)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

/-- What a rule of a `fixpoint` section requires: its values flow from its guards into its
    effect; a trigger without guards has no variables. -/
def RuleFlows (N : Set Voc.ℰ) (stab : Set Voc.𝔽) (lvl : Voc.ℰ × ℕ → ℕ) (B₀ : Set Voc.𝔻)
    (tms : List (Term Voc.toNames)) : Item Voc.toNames → Prop
  | .rule _ _ p ts _ _ c _ => ClauseFlows N stab lvl c p ts ∧ ConstsIn B₀ c ∧
      (∀ t ∈ ts, t ∈ tms ∧ t.consts ⊆ B₀ ∧ t.ArityOK Voc) ∧ (∀ φ, c = .filter φ → φ.fv = ∅)
  | _ => True

/-- The valuations that a trigger may have, when values are in `X`. -/
def Vfin (X : Set Voc.𝔻) : Clause Voc.toNames → Set (Val Voc)
  | .guarded π _ => {v | ∃ κ ∈ π.toList, v ∈ ValsIn (guardVars κ) X}
  | .filter _ => {v | v.dom = ∅}

theorem guardVars_finite (κ : EGuard Voc.toNames) : (guardVars κ).Finite := by
  refine ((List.finite_toSet κ.toList).biUnion fun γ _ => ?_).subset fun x ⟨γ, hγ, hx⟩ =>
    Set.mem_biUnion hγ hx
  cases γ with
  | pred q args =>
    refine ((List.finite_toSet args).biUnion fun g _ => ?_).subset fun x ⟨g, hg, hx⟩ =>
      Set.mem_biUnion hg hx
    cases g <;> simp [GArg.term, Term.vars]
  | eq x c => exact Set.finite_singleton x

theorem Vfin_finite (X : Set Voc.𝔻) (hX : X.Finite) (c : Clause Voc.toNames) : (Vfin X c).Finite := by
  cases c with
  | guarded π φs =>
    refine ((List.finite_toSet π.toList).biUnion fun κ _ =>
      ValsIn_finite (F := guardVars κ) (guardVars_finite κ) hX).subset ?_
    rintro v ⟨κ, hκ, hv⟩; exact Set.mem_biUnion hκ hv
  | filter φ =>
    refine Set.Subsingleton.finite fun v hv w hw => ?_
    funext x
    have h1 : x ∉ v.dom := by rw [hv]; exact id
    have h2 : x ∉ w.dom := by rw [hw]; exact id
    simp only [Val.dom, Set.mem_setOf_eq, Option.not_isSome_iff_eq_none] at h1 h2
    rw [h1, h2]

section
variable (O : StabOrder Voc) (stab : Set Voc.𝔽) (hstab : ∀ f ∈ stab, Stable O f)
  (tms : List (Term Voc.toNames)) (ags : List (Voc.Ω × ℕ × List (Term Voc.toNames))) (doms : List (Set Voc.𝕍))
  (B₀ : Set Voc.𝔻)

/-- The valuations of a trigger lie in `Vfin`, if the levels of its guards are at most `M`. -/
theorem sem_Vfin {N : Set Voc.ℰ} {lvl : Voc.ℰ × ℕ → ℕ} {R : Interpretation Voc}
    (hR : RBound N (W O tms ags doms B₀) lvl R) (c : Clause Voc.toNames) (p : Voc.ℰ) (ts : List (Term Voc.toNames))
    (hc : ClauseFlows N stab lvl c p ts) (hcc : ConstsIn B₀ c) (hfv : ∀ φ, c = .filter φ → φ.fv = ∅)
    (M : ℕ) (hM : ∀ π φs, c = .guarded π φs → ∀ κ ∈ π.toList, ∀ x q i, At κ x q i → lvl (q, i) ≤ M) :
    ∀ v ∈ c.sem R ∅, v ∈ Vfin (W O tms ags doms B₀ M) c := by
  intro v hv
  cases c with
  | guarded π φs =>
    obtain ⟨κ, hκ, hdom, hvκ⟩ := sem_dom hv fun κ hκ => (hc κ hκ).2.2
    refine ⟨κ, hκ, hdom, fun x hxg => ?_⟩
    have hx : (v x).isSome := by rw [← hdom] at hxg; exact hxg
    obtain ⟨a, hxa⟩ := Option.isSome_iff_exists.1 hx
    refine ⟨a, ?_, hxa⟩
    rcases guard_prop hR κ (hc κ hκ).1 v hvκ x hxg a hxa with ⟨q, i, hat, ha⟩ | hca
    · exact Wb_mono O _ _ (hM π φs rfl κ hκ x q i hat) ha
    · exact base_W O tms ags doms B₀ M (hcc κ hκ hca)
  | filter φ =>
    obtain ⟨hdom, _⟩ := hv
    show v.dom = ∅
    rw [hdom, hfv φ rfl, Set.union_empty]

end

end EnfflashVerified.Fin

namespace EnfflashVerified.Fin
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace runA)
open Paper (StabOrder Stable ValsIn ValsIn_mono ValsIn_finite Wb Wb_base Wb_mono Wb_down Wb_Φ Wb_finite)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

/-- The effect of a rule for a valuation. -/
noncomputable def effOf : Item Voc.toNames → Val Voc → Option (REv Voc)
  | .rule _ _ p ts _ _ _ _, v => (evalList? v ts).map (p, ·)
  | _, _ => none

/-- When the duties of a rule are due. -/
def dueOf (len τ : ℕ) : Item Voc.toNames → Set (DKind × ℕ)
  | .rule _ _ _ _ dl nx _ _ => {k | (∃ N, dl = some N ∧ k = (.ts, τ + N)) ∨ (∃ N, nx = some N ∧ k = (.tp, len + N))}
  | _ => ∅

open Classical in
theorem dueOf_finite (len τ : ℕ) (r : Item Voc.toNames) : (dueOf len τ r).Finite := by
  cases r with
  | rule ℓ α p ts dl nx c vf =>
    refine (((dl.toFinset.image fun N => ((DKind.ts, τ + N) : DKind × ℕ)) ∪
      (nx.toFinset.image fun N => ((DKind.tp, len + N) : DKind × ℕ))).finite_toSet).subset ?_
    rintro k (⟨N, rfl, rfl⟩ | ⟨N, rfl, rfl⟩) <;> simp
  | _ => exact Set.finite_empty

section
variable (P : XProgram Voc) (rs : List (Item Voc.toNames)) (X : Set Voc.𝔻) (len τ : ℕ)

/-- The events that the rules `rs` may cause or suppress. -/
def Uev : Set (REv Voc) :=
  {e | ∃ r ∈ rs, ∃ c, Keep.trigger r = some c ∧ ∃ v ∈ Vfin X c, effOf r v = some e}

/-- The duties that the rules `rs` may create. -/
def Udut : Duties Voc :=
  {o | ∃ r ∈ rs, ∃ c, Keep.trigger r = some c ∧ ∃ v ∈ Vfin X c, ∃ e, effOf r v = some e ∧
    ∃ k ∈ dueOf len τ r, o = (⟨e, Keep.sign r, P.excuse r, v⟩, k)}

theorem Uev_finite (hX : X.Finite) : (Uev rs X).Finite := by
  refine ((List.finite_toSet rs).biUnion fun r _ => ((Set.Subsingleton.finite (s := {c | Keep.trigger r = some c})
    fun c hc c' hc' => Option.some.inj (hc.symm.trans hc')).biUnion fun c _ => (Vfin_finite X hX c).biUnion fun v _ =>
      Set.Subsingleton.finite (s := {e | effOf r v = some e})
        fun e he e' he' => Option.some.inj (he.symm.trans he'))).subset ?_
  rintro e ⟨r, hr, c, hc, v, hv, he⟩
  exact Set.mem_biUnion (x := r) hr (Set.mem_biUnion (x := c) hc (Set.mem_biUnion hv he))

theorem Udut_finite (hX : X.Finite) : (Udut P rs X len τ).Finite := by
  refine ((List.finite_toSet rs).biUnion fun r _ => ((Set.Subsingleton.finite (s := {c | Keep.trigger r = some c})
    fun c hc c' hc' => Option.some.inj (hc.symm.trans hc')).biUnion fun c _ => (Vfin_finite X hX c).biUnion fun v _ =>
      (Set.Subsingleton.finite (s := {e | effOf r v = some e})
        fun e he e' he' => Option.some.inj (he.symm.trans he')).biUnion fun e _ =>
          ((dueOf_finite len τ r).image fun k => ((⟨e, Keep.sign r, P.excuse r, v⟩ : Duty Voc), k)))).subset ?_
  rintro o ⟨r, hr, c, hc, v, hv, e, he, k, hk, rfl⟩
  exact Set.mem_biUnion (x := r) hr (Set.mem_biUnion (x := c) hc (Set.mem_biUnion hv
    (Set.mem_biUnion (x := e) he ⟨k, hk, rfl⟩)))

end

end EnfflashVerified.Fin

namespace EnfflashVerified.Fin
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace runA)
open Paper (StabOrder Stable ValsIn ValsIn_mono ValsIn_finite Wb Wb_base Wb_mono Wb_down Wb_Φ Wb_finite)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

/-- `y` adds to `x` only events of `U` and duties of `Ud`. -/
def Adds (U : Set (REv Voc)) (Ud : Duties Voc) (x y : Acts Voc) : Prop :=
  y.2.1 ⊆ x.2.1 ∪ U ∧ y.2.2 ⊆ x.2.2 ∪ U ∧ y.1 ⊆ x.1 ∪ Ud

theorem Adds.refl (U : Set (REv Voc)) (Ud : Duties Voc) (x : Acts Voc) : Adds U Ud x x :=
  ⟨Set.subset_union_left, Set.subset_union_left, Set.subset_union_left⟩

theorem Adds.trans {U : Set (REv Voc)} {Ud : Duties Voc} {x y z : Acts Voc} (h : Adds U Ud x y)
    (h' : Adds U Ud y z) : Adds U Ud x z := by
  refine ⟨fun e he => ?_, fun e he => ?_, fun o ho => ?_⟩
  · rcases h'.1 he with he | he
    · exact h.1 he
    · exact Or.inr he
  · rcases h'.2.1 he with he | he
    · exact h.2.1 he
    · exact Or.inr he
  · rcases h'.2.2 ho with ho | ho
    · exact h.2.2 ho
    · exact Or.inr ho

section
variable (P : XProgram Voc) (O : StabOrder Voc) (stab : Set Voc.𝔽) (hstab : ∀ f ∈ stab, Stable O f)
  (tms : List (Term Voc.toNames)) (ags : List (Voc.Ω × ℕ × List (Term Voc.toNames))) (doms : List (Set Voc.𝕍))
  (B₀ : Set Voc.𝔻) (N : Set Voc.ℰ) (lvl : Voc.ℰ × ℕ → ℕ)

/-- The events caused or suppressed are bounded by levels. -/
def Inv (x : Acts Voc) : Prop :=
  ∀ e ∈ x.2.1 ∪ x.2.2, ∀ j d, e.2[j]? = some d → d ∈ W O tms ags doms B₀ (lvl (e.1, j))

theorem happen_ok {U : Set (REv Voc)} (Ud : Duties Voc) (α : Sign) (A : Set (REv Voc)) (x : Acts Voc)
    (hAU : A ⊆ U) (hAb : ∀ e ∈ A, ∀ j d, e.2[j]? = some d → d ∈ W O tms ags doms B₀ (lvl (e.1, j)))
    (hx : Inv O tms ags doms B₀ lvl x) :
    Inv O tms ags doms B₀ lvl (happen α A x) ∧ Adds U Ud x (happen α A x) := by
  cases α
  · refine ⟨?_, ?_, Set.subset_union_left, Set.subset_union_left⟩
    · rintro e ((he | he) | he)
      · exact hx e (Or.inl he)
      · exact hAb e he
      · exact hx e (Or.inr he)
    · rintro e (he | he)
      · exact Or.inl he
      · exact Or.inr (hAU he)
  · refine ⟨?_, Set.subset_union_left, ?_, Set.subset_union_left⟩
    · rintro e (he | (he | he))
      · exact hx e (Or.inl he)
      · exact hx e (Or.inr he)
      · exact hAb e he
    · rintro e (he | he)
      · exact Or.inl he
      · exact Or.inr (hAU he)

theorem duties_ok (U : Set (REv Voc)) {Ud : Duties Voc} (D' : Duties Voc) (x : Acts Voc)
    (hD' : D' ⊆ Ud) (hx : Inv O tms ags doms B₀ lvl x) :
    Inv O tms ags doms B₀ lvl (x.1 ∪ D', x.2) ∧ Adds U Ud x (x.1 ∪ D', x.2) := by
  refine ⟨hx, Set.subset_union_left, Set.subset_union_left, ?_⟩
  rintro o (ho | ho)
  · exact Or.inl ho
  · exact Or.inr (hD' ho)

end

end EnfflashVerified.Fin

namespace EnfflashVerified.Fin
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace runA)
open Paper (StabOrder Stable ValsIn ValsIn_mono ValsIn_finite Wb Wb_base Wb_mono Wb_down Wb_Φ Wb_finite)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

section
variable (P : XProgram Voc) (O : StabOrder Voc) (stab : Set Voc.𝔽) (hstab : ∀ f ∈ stab, Stable O f)
  (tms : List (Term Voc.toNames)) (ags : List (Voc.Ω × ℕ × List (Term Voc.toNames))) (doms : List (Set Voc.𝕍))
  (B₀ : Set Voc.𝔻) (N : Set Voc.ℰ) (lvl : Voc.ℰ × ℕ → ℕ) (rs : List (Item Voc.toNames)) (M : ℕ)

/-- The levels of the guards of the rule `r` are at most `M`. -/
def GuardsBelow (r : Item Voc.toNames) : Prop :=
  ∀ c, Keep.trigger r = some c → ∀ π φs, c = .guarded π φs → ∀ κ ∈ π.toList, ∀ x q i,
    At κ x q i → lvl (q, i) ≤ M

include hstab in
/-- **One update keeps the invariant and adds only events and duties of the finite sets.** -/
theorem update_ok (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
    (hD : ∀ e ∈ D, e.1 ∈ N → ∀ d ∈ e.2, d ∈ B₀) (hT : ∀ q t row, (t, row) ∈ T q → ∀ d ∈ row, d ∈ B₀)
    (hdefs : ∀ d ∈ (defsOf P.prog), DefFlows N stab lvl B₀ tms ags doms d.2)
    (r : Item Voc.toNames) (hr : r ∈ rs) (hfl : RuleFlows N stab lvl B₀ tms r) (hM : GuardsBelow lvl M r)
    (x : Acts Voc) (hx : Inv O tms ags doms B₀ lvl x) :
    Inv O tms ags doms B₀ lvl (Update P last len T τ D r x) ∧
      Adds (Uev rs (W O tms ags doms B₀ M)) (Udut P rs (W O tms ags doms B₀ M) len τ) x
        (Update P last len T τ D r x) := by
  cases r with
  | rule ℓ α p ts dl nx c vf =>
    obtain ⟨hcf, hcc, hts, hfv⟩ := hfl
    have hR := interp_bound P O stab hstab tms ags doms B₀ T τ D x.2.1 x.2.2 hD hT
      (fun e he => hx e (Or.inl he)) hdefs
    have hV : ∀ v ∈ c.sem (Interp P.prog ⟨T, τ, D, x.2.1, x.2.2⟩) ∅, v ∈ Vfin (W O tms ags doms B₀ M) c :=
      sem_Vfin O stab tms ags doms B₀ hR c p ts hcf hcc hfv M (hM c rfl)
    have hAU : {e : REv Voc | ∃ v ∈ c.sem (Interp P.prog ⟨T, τ, D, x.2.1, x.2.2⟩) ∅, ∃ a,
        evalList? v ts = some a ∧ e = (p, a)} ⊆ Uev rs (W O tms ags doms B₀ M) := by
      rintro e ⟨v, hv, a, ha, rfl⟩
      exact ⟨_, hr, c, rfl, v, hV v hv, by simp [effOf, ha]⟩
    have hAb : ∀ e ∈ {e : REv Voc | ∃ v ∈ c.sem (Interp P.prog ⟨T, τ, D, x.2.1, x.2.2⟩) ∅, ∃ a,
        evalList? v ts = some a ∧ e = (p, a)}, ∀ j d, e.2[j]? = some d →
          d ∈ W O tms ags doms B₀ (lvl (e.1, j)) := by
      rintro e ⟨v, hv, a, ha, rfl⟩ j d hd
      exact clause_vals O stab hstab tms ags doms B₀ hR c p ts hcf hcc hts v hv a ha j d hd
    have hdut : ∀ k, (∀ N', k = (DKind.ts, τ + N') → dl = some N') →
        (∀ N', k = (DKind.tp, len + N') → nx = some N') →
        (∃ N', k = (DKind.ts, τ + N') ∨ k = (DKind.tp, len + N')) →
        {o | ∃ d ∈ {o : Duty Voc | ∃ v ∈ c.sem (Interp P.prog ⟨T, τ, D, x.2.1, x.2.2⟩) ∅, ∃ a,
          evalList? v ts = some a ∧ o = ⟨(p, a), α, P.excuse (.rule ℓ α p ts dl nx c vf), v⟩}, o = (d, k)} ⊆
        Udut P rs (W O tms ags doms B₀ M) len τ := by
      rintro k hk1 hk2 ⟨N', hN'⟩ o ⟨d, ⟨v, hv, a, ha, rfl⟩, rfl⟩
      refine ⟨_, hr, c, rfl, v, hV v hv, (p, a), by simp [effOf, ha], k, ?_, rfl⟩
      rcases hN' with h | h
      · exact Or.inl ⟨N', hk1 N' h, h⟩
      · exact Or.inr ⟨N', hk2 N' h, h⟩
    cases dl with
    | none =>
      cases nx with
      | none => exact happen_ok O tms ags doms B₀ lvl _ α _ x hAU hAb hx
      | some N' =>
        exact duties_ok O tms ags doms B₀ lvl _ _ x
          (hdut _ (fun _ h => by cases h) (fun _ h => by
            simp only [Prod.mk.injEq, true_and] at h; simp only [Option.some.injEq]; omega)
            ⟨N', Or.inr rfl⟩) hx
    | some N' =>
      simp only [Ext.Update]
      split
      · exact happen_ok O tms ags doms B₀ lvl _ α _ x hAU hAb hx
      · exact duties_ok O tms ags doms B₀ lvl _ _ x
          (hdut _ (fun _ h => by
            simp only [Prod.mk.injEq, true_and] at h; simp only [Option.some.injEq]; omega) (fun _ h => by cases h)
            ⟨N', Or.inl rfl⟩) hx
  | _ => exact ⟨hx, Adds.refl _ _ x⟩

end

end EnfflashVerified.Fin

namespace EnfflashVerified.Fin
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace runA)
open Paper (StabOrder Stable ValsIn ValsIn_mono ValsIn_finite Wb Wb_base Wb_mono Wb_down Wb_Φ Wb_finite)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

section
variable (P : XProgram Voc) (O : StabOrder Voc) (stab : Set Voc.𝔽) (hstab : ∀ f ∈ stab, Stable O f)
  (tms : List (Term Voc.toNames)) (ags : List (Voc.Ω × ℕ × List (Term Voc.toNames))) (doms : List (Set Voc.𝕍))
  (B₀ : Set Voc.𝔻) (N : Set Voc.ℰ) (lvl : Voc.ℰ × ℕ → ℕ) (rs : List (Item Voc.toNames)) (M : ℕ)
  (last : Bool) (len : ℕ) (T : Tables Voc) (τ : ℕ) (D : Set (REv Voc))
  (hD : ∀ e ∈ D, e.1 ∈ N → ∀ d ∈ e.2, d ∈ B₀) (hT : ∀ q t row, (t, row) ∈ T q → ∀ d ∈ row, d ∈ B₀)
  (hdefs : ∀ d ∈ (defsOf P.prog), DefFlows N stab lvl B₀ tms ags doms d.2)
  (hrs : ∀ r ∈ rs, RuleFlows N stab lvl B₀ tms r ∧ GuardsBelow lvl M r)

include hstab hD hT hdefs hrs in
theorem pass_ok : ∀ (rs' : List (Item Voc.toNames)), (∀ r ∈ rs', r ∈ rs) → ∀ x, Inv O tms ags doms B₀ lvl x →
    Inv O tms ags doms B₀ lvl (pass P last len rs' T τ D x) ∧
      Adds (Uev rs (W O tms ags doms B₀ M)) (Udut P rs (W O tms ags doms B₀ M) len τ) x
        (pass P last len rs' T τ D x)
  | [], _, x, hx => ⟨hx, Adds.refl _ _ x⟩
  | r :: rs', hsub, x, hx => by
    have hr := hsub r List.mem_cons_self
    obtain ⟨h1, h2⟩ := update_ok P O stab hstab tms ags doms B₀ N lvl rs M last len T τ D hD hT hdefs
      r hr (hrs r hr).1 (hrs r hr).2 x hx
    obtain ⟨h3, h4⟩ := pass_ok rs' (fun r' h' => hsub r' (List.mem_cons_of_mem _ h')) _ h1
    exact ⟨h3, h2.trans h4⟩

include hstab hD hT hdefs hrs in
/-- **A `fixpoint` section ends**, if its values flow with levels (`RuleFlows`, `DefFlows`),
    the base values `B₀` are finite and contain those of the events given, the tables and the
    events caused or suppressed so far (`Inv`), and the functions in `stab` are stable. -/
theorem section_ends (hB : B₀.Finite) (hdoms : ∀ F ∈ doms, F.Finite) (x : Acts Voc)
    (hx : Inv O tms ags doms B₀ lvl x) :
    (repeatUntilUnchanged (pass P last len rs T τ D) x).isSome := by
  have hW : (W O tms ags doms B₀ M).Finite :=
    Wb_finite O _ _ (hB.union (Φ_finite tms ags doms hdoms hB))
      (fun X hX => Φ_finite tms ags doms hdoms hX) M
  set U := Uev rs (W O tms ags doms B₀ M)
  set Ud := Udut P rs (W O tms ags doms B₀ M) len τ
  have hU : U.Finite := Uev_finite rs _ hW
  have hUd : Ud.Finite := Udut_finite P rs _ len τ hW
  -- the iterates
  have hit : ∀ k, Inv O tms ags doms B₀ lvl ((pass P last len rs T τ D)^[k] x) ∧
      Adds U Ud x ((pass P last len rs T τ D)^[k] x) := by
    intro k
    induction k with
    | zero => exact ⟨hx, Adds.refl _ _ x⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2⟩ := pass_ok P O stab hstab tms ags doms B₀ N lvl rs M last len T τ D hD hT hdefs hrs
        rs (fun r h => h) _ ih.1
      exact ⟨h1, ih.2.trans h2⟩
  -- they are among finitely many states
  let F : Set (Acts Voc) := (fun z : Duties Voc × Set (REv Voc) × Set (REv Voc) =>
      ((x.1 ∪ z.1, x.2.1 ∪ z.2.1, x.2.2 ∪ z.2.2) : Acts Voc)) ''
    (Ud.powerset ×ˢ (U.powerset ×ˢ U.powerset))
  have hF : F.Finite := ((hUd.powerset).prod ((hU.powerset).prod (hU.powerset))).image _
  refine repeat_some x F hF (fun y => pass_grows P last len T τ D rs y) fun k => ?_
  obtain ⟨-, hA⟩ := hit k
  have hg : Grows x ((pass P last len rs T τ D)^[k] x) := by
    clear hA
    induction k with
    | zero => exact Grows.refl x
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (pass_grows P last len T τ D rs _)
  set y := (pass P last len rs T τ D)^[k] x
  refine ⟨(y.1 \ x.1, y.2.1 \ x.2.1, y.2.2 \ x.2.2), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro o ⟨ho, hn⟩; exact (hA.2.2 ho).resolve_left hn
  · intro e ⟨he, hn⟩; exact (hA.1 he).resolve_left hn
  · intro e ⟨he, hn⟩; exact (hA.2.1 he).resolve_left hn
  · obtain ⟨y1, y2, y3⟩ := y
    obtain ⟨h1, h2, h3⟩ := hg
    simp only [Set.union_diff_self, Set.union_eq_right.2 h1, Set.union_eq_right.2 h2,
      Set.union_eq_right.2 h3]

end

end EnfflashVerified.Fin
