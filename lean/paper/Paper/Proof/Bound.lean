/-
  The value bounds for termination.
-/
import Paper.Proof.DFG

namespace Paper
open Draft (Signature Vocabulary Names Term Formula Interval Str Event DB DBOf Enforcer Val)
open EnfflashVerified.EfNew (Seq Trace runA)

open Classical

variable {Voc : Vocabulary}

mutual
/-- The constants of a term. -/
def _root_.Draft.Term.consts : Term Voc → Set Voc.𝔻
  | .var _ => ∅
  | .const c => {Voc.val c}
  | .app _ ts => Draft.Term.constsList ts
def _root_.Draft.Term.constsList : List (Term Voc) → Set Voc.𝔻
  | [] => ∅
  | t :: ts => Draft.Term.consts t ∪ Draft.Term.constsList ts
end

mutual
theorem termConsts_finite : ∀ t : Term Voc, t.consts.Finite
  | .var _ => Set.finite_empty
  | .const _ => Set.finite_singleton _
  | .app _ ts => termConstsList_finite ts
theorem termConstsList_finite : ∀ ts : List (Term Voc), (Term.constsList ts).Finite
  | [] => Set.finite_empty
  | t :: ts => (termConsts_finite t).union (termConstsList_finite ts)
end

theorem _root_.Draft.Term.consts_finite (t : Term Voc) : t.consts.Finite := termConsts_finite t

/-- The constants of the equations of a formula. -/
def _root_.Draft.Formula.eqConsts : Formula Voc → Set Voc.𝔻
  | .eq _ c => {Voc.val c}
  | .neg φ | .ex _ φ | .next _ φ | .prev _ φ | .note _ φ | .agg _ _ _ _ φ => φ.eqConsts
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ | .letin _ _ φ ψ => φ.eqConsts ∪ ψ.eqConsts
  | _ => ∅

theorem eqConsts_finite : ∀ φ : Formula Voc, φ.eqConsts.Finite
  | .eq _ _ => Set.finite_singleton _
  | .neg φ | .ex _ φ | .next _ φ | .prev _ φ | .note _ φ | .agg _ _ _ _ φ => eqConsts_finite φ
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ | .letin _ _ φ ψ => (eqConsts_finite φ).union (eqConsts_finite ψ)
  | .top | .pred .. => Set.finite_empty

/-- Valuations on `F` with values in `X`. -/
def ValsIn (F : Set Voc.𝕍) (X : Set Voc.𝔻) : Set (Val Voc) :=
  {v | v.dom = F ∧ ∀ x ∈ F, ∃ a ∈ X, v x = some a}

theorem ValsIn_mono {F : Set Voc.𝕍} {X Y : Set Voc.𝔻} (h : X ⊆ Y) : ValsIn F X ⊆ ValsIn F Y := by
  rintro v ⟨h1, h2⟩; exact ⟨h1, fun x hx => let ⟨a, ha, h3⟩ := h2 x hx; ⟨a, h ha, h3⟩⟩

theorem ValsIn_finite {F : Set Voc.𝕍} {X : Set Voc.𝔻} (hF : F.Finite) (hX : X.Finite) :
    (ValsIn F X).Finite := by
  haveI := hF.to_subtype
  refine Set.Finite.of_finite_image (f := fun v : Val Voc => fun x : F => v x) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ : F => some '' X) fun _ => hX.image _).subset ?_
    rintro g ⟨v, ⟨-, hv⟩, rfl⟩ x -
    obtain ⟨a, ha, h⟩ := hv x x.2; exact ⟨a, ha, h.symm⟩
  · rintro v ⟨hv1, -⟩ w ⟨hw1, -⟩ h
    funext x
    by_cases hx : x ∈ F
    · exact congrFun h ⟨x, hx⟩
    · have h1 : x ∉ v.dom := by rw [hv1]; exact hx
      have h2 : x ∉ w.dom := by rw [hw1]; exact hx
      simp only [Val.dom, Set.mem_setOf_eq, Option.not_isSome_iff_eq_none] at h1 h2
      rw [h1, h2]

theorem mem_constsList {ts : List (Term Voc)} {c : Voc.𝔻} : c ∈ Term.constsList ts ↔ ∃ t ∈ ts, c ∈ t.consts := by
  induction ts with
  | nil => simp [Term.constsList]
  | cons t ts ih => simp only [Term.constsList, Set.mem_union, ih, List.mem_cons, exists_eq_or_imp]

theorem mem_funsList {ts : List (Term Voc)} {f : Voc.𝔽} : f ∈ Term.funsList ts ↔ ∃ t ∈ ts, f ∈ t.funs := by
  induction ts with
  | nil => simp [Term.funsList]
  | cons t ts ih => simp only [Term.funsList, Set.mem_union, ih, List.mem_cons, exists_eq_or_imp]

/-- The stable part of a term's value; the function symbols must have as many arguments as their arities say. -/
theorem stable_eval_tot (O : StabOrder Voc) (w : Voc.𝕍 → Voc.𝔻) :
    ∀ t : Term Voc, t.ArityOK Voc → (∀ f ∈ t.funs, Stable O f) →
      (∃ x ∈ t.vars Voc, t.eval Voc w = w x ∨ O.le (t.eval Voc w) (w x)) ∨
        (∃ c ∈ t.consts, t.eval Voc w = c ∨ O.le (t.eval Voc w) c)
  | .var x, _, _ => Or.inl ⟨x, by simp [Term.vars], Or.inl (by simp only [Term.eval])⟩
  | .const c, _, _ => Or.inr ⟨Voc.val c, by simp [Term.consts], Or.inl (by simp only [Term.eval])⟩
  | .app f ts, har, hst => by
    simp only [Term.ArityOK] at har
    obtain ⟨d, hd, hle⟩ := hst f (by simp [Term.funs]) (ts.map (Term.eval Voc w)) (by rw [List.length_map]; exact har.1)
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hd
    have he : (Term.app f ts : Term Voc).eval Voc w = Voc.fhat f (ts.map (Term.eval Voc w)) := by simp only [Term.eval]
    rw [he]
    rcases stable_eval_tot O w t (har.2 t ht) (fun g hg => hst g (by
        simp only [Term.funs]; exact Or.inr (mem_funsList.2 ⟨t, ht, hg⟩))) with ⟨x, hx, h⟩ | ⟨c, hc, h⟩
    · refine Or.inl ⟨x, by rw [Term.vars_app]; exact ⟨t, ht, hx⟩, Or.inr ?_⟩
      rcases h with h | h
      · rw [← h]; exact hle
      · exact O.trans _ _ _ hle h
    · refine Or.inr ⟨c, by simp only [Term.consts]; exact mem_constsList.2 ⟨t, ht, hc⟩, Or.inr ?_⟩
      rcases h with h | h
      · rw [← h]; exact hle
      · exact O.trans _ _ _ hle h

/-- The stable part of a term's value under a partial valuation. -/
theorem stable_eval (O : StabOrder Voc) (v : Val Voc) (t : Term Voc) (har : t.ArityOK Voc)
    (hst : ∀ f ∈ t.funs, Stable O f) (d : Voc.𝔻) (h : Term.eval? v t = some d) :
    (∃ x ∈ t.vars Voc, ∃ a, v x = some a ∧ (d = a ∨ O.le d a)) ∨ (∃ c ∈ t.consts, d = c ∨ O.le d c) := by
  have hdom : t.vars Voc ⊆ v.dom := by
    by_contra hc; simp only [Term.eval?, if_neg hc] at h; cases h
  rw [Term.eval?_tot fun x hx => hdom hx] at h
  obtain rfl := Option.some.inj h
  rcases stable_eval_tot O v.tot t har hst with ⟨x, hx, h⟩ | h
  · exact Or.inl ⟨x, hx, v.tot x, Draft.Val.some_tot (hdom hx), h⟩
  · exact Or.inr h

namespace Setup
variable (U : Setup Voc)

/-- Values of terms over inputs in `X`. -/
def TermΦ (X : Set Voc.𝔻) : Set Voc.𝔻 :=
  {d | ∃ c ∈ U.R, ∃ t ∈ c.ε.args, ∃ v ∈ ValsIn (t.vars Voc) X, Term.eval? v t = some d}

/-- The aggregation of a valuation set, with `m` results per row. -/
def AggOf (ω : Voc.Ω) (m : ℕ) (ss : List (Term Voc)) (G : Finset (Val Voc)) : Set Voc.𝔻 :=
  {d | ∃ M : Multiset (List Voc.𝔻), M.map some = G.val.map (fun v => Draft.evalList? v ss) ∧
    ∃ w ∈ Voc.ωhat ω m M, d ∈ w}

/-- Aggregation results over inputs in `X`. -/
def AggΦ (X : Set Voc.𝔻) : Set Voc.𝔻 :=
  {d | ∃ dl ∈ U.L.lets, ∃ ys ω ss gs φ, dl.φ = .agg ys ω ss gs φ ∧
    ∃ G : Finset (Val Voc), ↑G ⊆ ValsIn φ.fv X ∧ d ∈ AggOf ω ys.length ss G}

/-- The productions over inputs in `X`. -/
def Φ (X : Set Voc.𝔻) : Set Voc.𝔻 := U.TermΦ X ∪ U.AggΦ X

theorem Φ_mono {X Y : Set Voc.𝔻} (h : X ⊆ Y) : U.Φ X ⊆ U.Φ Y := by
  rintro d (⟨c, hc, t, ht, v, hv, he⟩ | ⟨dl, hdl, ys, ω, ss, gs, φ, hφ, G, hG, hd⟩)
  · exact Or.inl ⟨c, hc, t, ht, v, ValsIn_mono h hv, he⟩
  · exact Or.inr ⟨dl, hdl, ys, ω, ss, gs, φ, hφ, G, hG.trans (ValsIn_mono h), hd⟩

theorem AggOf_finite (ω : Voc.Ω) (m : ℕ) (ss : List (Term Voc)) (G : Finset (Val Voc)) :
    (AggOf ω m ss G).Finite := by
  by_cases hM : ∃ M : Multiset (List Voc.𝔻), M.map some = G.val.map (fun v => Draft.evalList? v ss)
  · obtain ⟨M, hM⟩ := hM
    refine ((Voc.ωhat ω m M).finite_toSet.biUnion fun w _ => List.finite_toSet w).subset ?_
    rintro d ⟨M', hM', w, hw, hd⟩
    have : M' = M := Multiset.map_injective (Option.some_injective _) (hM'.trans hM.symm)
    subst this
    exact Set.mem_biUnion hw hd
  · exact Set.finite_empty.subset fun d ⟨M, hM', _⟩ => absurd ⟨M, hM'⟩ hM

theorem finsets_sub_finite {α : Type} {V : Set α} (hV : V.Finite) :
    {G : Finset α | ↑G ⊆ V}.Finite := by
  refine (hV.toFinset.powerset.finite_toSet).subset fun G hG => ?_
  simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
  intro x hx; simpa using hG hx

theorem Φ_finite {X : Set Voc.𝔻} (hX : X.Finite) : (U.Φ X).Finite := by
  refine Set.Finite.union ?_ ?_
  · refine (U.R_finite.biUnion fun c _ => (List.finite_toSet c.ε.args).biUnion fun t _ =>
      (ValsIn_finite (Term.vars_finite t) hX).biUnion fun v _ =>
        (Set.Subsingleton.finite (s := {d | Term.eval? v t = some d}) fun a ha b hb => by
          simp only [Set.mem_setOf_eq] at ha hb; rw [ha] at hb; exact Option.some.inj hb)).subset ?_
    rintro d ⟨c, hc, t, ht, v, hv, he⟩
    exact Set.mem_biUnion hc (Set.mem_biUnion ht (Set.mem_biUnion hv he))
  · have hdl : ∀ dl : LetDef Voc, {d | ∃ ys ω ss gs φ, dl.φ = .agg ys ω ss gs φ ∧
        ∃ G : Finset (Val Voc), ↑G ⊆ ValsIn φ.fv X ∧ d ∈ AggOf ω ys.length ss G}.Finite := by
      intro dl
      cases hφ : dl.φ with
      | agg ys ω ss gs φ =>
        refine ((finsets_sub_finite (ValsIn_finite (Formula.fv_finite φ) hX)).biUnion
          fun G _ => AggOf_finite ω ys.length ss G).subset ?_
        rintro d ⟨ys', ω', ss', gs', φ', he, G, hG, hd⟩
        simp only [Formula.agg.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
        exact Set.mem_biUnion hG hd
      | _ => exact Set.finite_empty.subset fun d ⟨_, _, _, _, _, he, _⟩ => by cases he
    refine ((List.finite_toSet U.L.lets).biUnion fun dl _ => hdl dl).subset ?_
    rintro d ⟨dl, hdlm, ys, ω, ss, gs, φ, hφ, G, hG, hd⟩
    exact Set.mem_biUnion hdlm ⟨ys, ω, ss, gs, φ, hφ, G, hG, hd⟩

/-- The constants of `R` and of the lets. -/
def Consts : Set Voc.𝔻 :=
  (⋃ c ∈ U.R, c.trig.eqConsts ∪ ⋃ t ∈ {t | t ∈ c.ε.args}, t.consts) ∪
    ⋃ dl ∈ {dl | dl ∈ U.L.lets}, dl.φ.eqConsts

theorem Consts_finite : U.Consts.Finite :=
  (U.R_finite.biUnion fun c _ => (eqConsts_finite _).union
    ((List.finite_toSet _).biUnion fun t _ => Term.consts_finite t)).union
    ((List.finite_toSet _).biUnion fun _ _ => eqConsts_finite _)

end Setup

end Paper
