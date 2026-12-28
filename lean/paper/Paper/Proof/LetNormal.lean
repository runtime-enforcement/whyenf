/-
  Proof of Theorem 4.1 (let-normal form), over a signature extended with
  fresh let names (NOTES.md, N7).
-/
import Paper.Claims
import Paper.Generate
import Paper.Proof.Guards

namespace Paper
open Draft (Signature Vocabulary Names Term Formula Interval Str Event DB DBOf Enforcer Val)
open EnfflashVerified.EfNew (Seq Trace runA)

variable {Voc : Vocabulary}

/-! ## Coincidence: only the free variables matter -/

theorem _root_.Draft.Term.vars_app (f : Voc.𝔽) (ts : List (Term Voc)) :
    (Draft.Term.app f ts : Term Voc).vars Voc = Term.varsList ts := by
  ext x; simp [Term.vars, Term.varsList]

theorem termEval_congr (v w : Voc.𝕍 → Voc.𝔻) :
    ∀ t : Term Voc, (∀ x ∈ t.vars Voc, v x = w x) → t.eval Voc v = t.eval Voc w
  | .var x, h => by simp only [Term.eval]; exact h x (by simp [Term.vars])
  | .const _, _ => by simp only [Term.eval]
  | .app f ts, h => by
    simp only [Term.eval]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    exact termEval_congr v w t fun x hx => h x (by rw [Term.vars_app]; exact ⟨t, ht, hx⟩)

theorem _root_.Draft.Term.eval_congr (v w : Voc.𝕍 → Voc.𝔻) (t : Term Voc) (h : ∀ x ∈ t.vars Voc, v x = w x) :
    t.eval Voc v = t.eval Voc w := termEval_congr v w t h

theorem _root_.Draft.Term.map_eval_congr (v w : Voc.𝕍 → Voc.𝔻) (ts : List (Term Voc))
    (h : ∀ x ∈ Term.varsList ts, v x = w x) : ts.map (Term.eval Voc v) = ts.map (Term.eval Voc w) :=
  List.map_congr_left fun t ht => t.eval_congr v w fun x hx => h x ⟨t, ht, hx⟩

/-! ### Partial valuations (Algorithm 2) -/

theorem _root_.Draft.Term.eval?_congr (v w : Val Voc) (t : Term Voc) (h : ∀ x ∈ t.vars Voc, v x = w x) :
    Term.eval? v t = Term.eval? w t := by
  have hd : t.vars Voc ⊆ Draft.Val.dom v ↔ t.vars Voc ⊆ Draft.Val.dom w :=
    forall₂_congr fun x hx => by simp only [Draft.Val.dom, Set.mem_setOf_eq, h x hx]
  simp only [Term.eval?]
  by_cases hc : t.vars Voc ⊆ Draft.Val.dom w
  · rw [if_pos (hd.2 hc), if_pos hc, Term.eval_congr _ _ t fun x hx => by rw [h x hx]]
  · rw [if_neg (mt hd.1 hc), if_neg hc]

theorem _root_.Draft.evalList?_congr (v w : Val Voc) (ts : List (Term Voc)) (h : ∀ x ∈ Term.varsList ts, v x = w x) :
    Draft.evalList? v ts = Draft.evalList? w ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [Draft.evalList?, List.mapM_cons] at ih ⊢
    rw [Term.eval?_congr v w t fun x hx => h x ⟨t, List.mem_cons_self .., hx⟩,
      ih fun x ⟨t', ht', hx⟩ => h x ⟨t', List.mem_cons_of_mem _ ht', hx⟩]

/-- If `w` gives the values of the partial `v` on `t`, and `v` is defined there, `⟦t⟧_v` is `⟦t⟧_w`. -/
theorem _root_.Draft.Term.eval?_eq (v : Val Voc) (w : Voc.𝕍 → Voc.𝔻) (t : Term Voc) (h : ∀ x ∈ t.vars Voc, v x = some (w x)) :
    Term.eval? v t = some (t.eval Voc w) := by
  have hd : t.vars Voc ⊆ Draft.Val.dom v := fun x hx => by simp [Draft.Val.dom, h x hx]
  simp only [Term.eval?, if_pos hd]
  rw [Term.eval_congr _ w t fun x hx => by rw [h x hx]; rfl]

theorem _root_.Draft.evalList?_eq (v : Val Voc) (w : Voc.𝕍 → Voc.𝔻) (ts : List (Term Voc))
    (h : ∀ x ∈ Term.varsList ts, v x = some (w x)) : Draft.evalList? v ts = some (ts.map (Term.eval Voc w)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [Draft.evalList?, List.mapM_cons] at ih ⊢
    rw [Term.eval?_eq v w t fun x hx => h x ⟨t, List.mem_cons_self .., hx⟩,
      ih fun x ⟨t', ht', hx⟩ => h x ⟨t', List.mem_cons_of_mem _ ht', hx⟩]
    rfl

/-! ### Formulas -/

theorem sat_agg_mono {ys : List Voc.𝕍} {ω : Voc.Ω} {ss : List (Term Voc)} {gs : List Voc.𝕍} {φ : Formula Voc}
    {σ : Str Voc} {i : ℕ} (ih : ∀ v w : Voc.𝕍 → Voc.𝔻, (∀ x ∈ φ.fv, v x = w x) → (φ.sat σ v i ↔ φ.sat σ w i))
    {v w : Voc.𝕍 → Voc.𝔻} (h : ∀ x ∈ (Draft.Formula.agg ys ω ss gs φ : Formula Voc).fv, v x = w x)
    (hs : (Draft.Formula.agg ys ω ss gs φ : Formula Voc).sat σ v i) :
    (Draft.Formula.agg ys ω ss gs φ : Formula Voc).sat σ w i := by
  classical
  simp only [Formula.sat] at hs ⊢
  obtain ⟨hg, ht, ⟨v₀, h₀⟩, fin, hmem⟩ := hs
  let r : (Voc.𝕍 → Voc.𝔻) → Voc.𝕍 → Voc.𝔻 := fun u x => if x ∈ φ.fv then u x else w x
  have hr : ∀ u, ∀ x ∈ φ.fv, r u x = u x := fun u x hx => if_pos hx
  have himg : {v' | φ.sat σ v' i ∧ (∀ x ∈ gs, v' x = w x) ∧ ∀ x ∉ φ.fv, v' x = w x} =
      r '' {v' | φ.sat σ v' i ∧ (∀ x ∈ gs, v' x = v x) ∧ ∀ x ∉ φ.fv, v' x = v x} := by
    ext u
    constructor
    · rintro ⟨hs, hgs, hout⟩
      refine ⟨fun x => if x ∈ φ.fv then u x else v x, ⟨(ih _ _ fun x hx => if_pos hx).2 hs, fun x hx => ?_, fun x hx => if_neg hx⟩, ?_⟩
      · exact (if_pos (hg x hx)).trans ((hgs x hx).trans (h x (Or.inl hx)).symm)
      · funext x
        by_cases hx : x ∈ φ.fv
        · exact (if_pos hx).trans (if_pos hx)
        · exact (if_neg hx).trans (hout x hx).symm
    · rintro ⟨u, ⟨hs, hgs, _⟩, rfl⟩
      exact ⟨(ih _ _ (hr u)).2 hs, fun x hx => (hr u x (hg x hx)).trans ((hgs x hx).trans (h x (Or.inl hx))),
        fun x hx => if_neg hx⟩
  have hinj : Set.InjOn r {v' | φ.sat σ v' i ∧ (∀ x ∈ gs, v' x = v x) ∧ ∀ x ∉ φ.fv, v' x = v x} := by
    rintro u ⟨-, -, hu⟩ u' ⟨-, -, hu'⟩ he
    funext x
    by_cases hx : x ∈ φ.fv
    · rw [← hr u x hx, ← hr u' x hx, he]
    · rw [hu x hx, hu' x hx]
  rw [himg]
  refine ⟨hg, ht, ⟨_, v₀, h₀, rfl⟩, fin.image r, ?_⟩
  have hval : (fin.image r).toFinset.val = fin.toFinset.val.map r := by
    have he : (fin.image r).toFinset = fin.toFinset.image r := by ext; simp
    rw [he, Finset.image_val_of_injOn]
    simpa using hinj
  have hys : ys.map w = ys.map v := List.map_congr_left fun x hx => (h x (Or.inr hx)).symm
  rw [hval, Multiset.map_map, hys]
  convert hmem using 2
  refine Multiset.map_congr rfl fun u _ => ?_
  exact Term.map_eval_congr _ _ ss fun x ⟨t, ht', hx⟩ => hr u x (ht t ht' hx)

theorem _root_.Draft.Formula.sat_congr (φ : Formula Voc) :
    ∀ (σ : Str Voc) (v w : Voc.𝕍 → Voc.𝔻) (i : ℕ), (∀ x ∈ φ.fv, v x = w x) →
      (φ.sat σ v i ↔ φ.sat σ w i) := by
  induction φ with
  | top => intros; rfl
  | pred e ts =>
    intro σ v w i h
    simp only [Formula.sat]; rw [Term.map_eval_congr v w ts h]
  | neg φ ih => intro σ v w i h; simp only [Formula.sat]; rw [ih σ v w i h]
  | and φ ψ ih₁ ih₂ =>
    intro σ v w i h; simp only [Formula.sat]
    rw [ih₁ σ v w i (fun x hx => h x (Or.inl hx)), ih₂ σ v w i (fun x hx => h x (Or.inr hx))]
  | ex x φ ih =>
    intro σ v w i h; simp only [Formula.sat]
    refine exists_congr fun d => ih σ _ _ i fun y hy => ?_
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [Function.update_of_ne hyx]; exact h y ⟨hy, hyx⟩
  | next I φ ih => intro σ v w i h; simp only [Formula.sat]; rw [ih σ v w _ h]
  | prev I φ ih => intro σ v w i h; simp only [Formula.sat]; rw [ih σ v w _ h]
  | since I φ ψ ih₁ ih₂ | «until» I φ ψ ih₁ ih₂ =>
    intro σ v w i h; simp only [Formula.sat]
    refine exists_congr fun j => ?_
    simp only [ih₁ σ v w _ (fun x hx => h x (Or.inl hx)), ih₂ σ v w _ (fun x hx => h x (Or.inr hx))]
  | letin e xs φ ψ _ ih₂ => intro σ v w i h; exact ih₂ _ v w i h
  | agg ys ω ss gs φ ih =>
    intro σ v w i h
    exact ⟨sat_agg_mono (fun a b => ih σ a b i) h, sat_agg_mono (fun a b => ih σ a b i) fun x hx => (h x hx).symm⟩
  | eq t c => intro σ v w i h; simp only [Formula.sat]; rw [Term.eval_congr v w t h]
  | note _ φ ih => intro σ v w i h; exact ih σ v w i h

/-! ## Locality: only the event names that occur matter -/

/-- The event names occurring in a formula (predicates and let names). -/
def _root_.Draft.Formula.names : Formula Voc → Set Voc.ℰ
  | .top => ∅
  | .pred e _ => {e}
  | .neg φ => φ.names
  | .and φ ψ => φ.names ∪ ψ.names
  | .ex _ φ => φ.names
  | .next _ φ => φ.names
  | .prev _ φ => φ.names
  | .since _ φ ψ | .«until» _ φ ψ => φ.names ∪ ψ.names
  | .letin e _ φ ψ => {e} ∪ φ.names ∪ ψ.names
  | .agg _ _ _ _ φ => φ.names
  | .eq _ _ => ∅
  | .note _ φ => φ.names

/-- Two structures agree on the names `N`. -/
def _root_.Draft.Str.Agree (S S' : Str Voc) (N : Set Voc.ℰ) : Prop :=
  S.τ = S'.τ ∧ ∀ j (ev : Voc.ℰ × List Voc.𝔻), ev.1 ∈ N → (ev ∈ S.D j ↔ ev ∈ S'.D j)

theorem _root_.Draft.Str.Agree.mono {S S' : Str Voc} {N N' : Set Voc.ℰ} (h : S.Agree S' N)
    (hN : N' ⊆ N) : S.Agree S' N' := ⟨h.1, fun j ev he => h.2 j ev (hN he)⟩

theorem _root_.Draft.Formula.sat_agree (φ : Formula Voc) :
    ∀ (S S' : Str Voc) (v : Voc.𝕍 → Voc.𝔻) (i : ℕ), S.Agree S' φ.names →
      (φ.sat S v i ↔ φ.sat S' v i) := by
  induction φ with
  | top => intros; rfl
  | pred e ts =>
    intro S S' v i h
    simp only [Formula.sat]
    exact h.2 i _ rfl
  | neg φ ih => intro S S' v i h; simp only [Formula.sat]; rw [ih S S' v i h]
  | and φ ψ ih₁ ih₂ =>
    intro S S' v i h; simp only [Formula.sat]
    rw [ih₁ S S' v i (h.mono fun _ hx => Or.inl hx), ih₂ S S' v i (h.mono fun _ hx => Or.inr hx)]
  | ex x φ ih => intro S S' v i h; simp only [Formula.sat]; exact exists_congr fun d => ih S S' _ i h
  | next I φ ih => intro S S' v i h; simp only [Formula.sat]; rw [ih S S' v _ h, h.1]
  | prev I φ ih => intro S S' v i h; simp only [Formula.sat]; rw [ih S S' v _ h, h.1]
  | since I φ ψ ih₁ ih₂ | «until» I φ ψ ih₁ ih₂ =>
    intro S S' v i h; simp only [Formula.sat]
    refine exists_congr fun j => ?_
    simp only [ih₁ S S' v _ (h.mono fun _ hx => Or.inl hx), ih₂ S S' v _ (h.mono fun _ hx => Or.inr hx), h.1]
  | letin e xs φ ψ ih₁ ih₂ =>
    intro S S' v i h
    simp only [Formula.sat]
    apply ih₂
    refine ⟨h.1, fun j ev hev => ?_⟩
    have hφ : ∀ v' j, φ.sat S v' j ↔ φ.sat S' v' j := fun v' j =>
      ih₁ S S' v' j (h.mono fun _ hx => Or.inl (Or.inr hx))
    simp only [Set.mem_union, Set.mem_setOf_eq, hφ]
    rw [h.2 j ev (Or.inr hev)]
  | agg ys ω ss gs φ ih =>
    intro S S' v i h
    have hG : ∀ v', φ.sat S v' i ↔ φ.sat S' v' i := fun v' => ih S S' v' i h
    simp only [Formula.sat, hG]
  | eq x c => intros; rfl
  | note _ φ ih => intro S S' v i h; exact ih S S' v i h


/-! ## Finiteness of free variables -/

theorem termVars_finite : ∀ t : Term Voc, (t.vars Voc).Finite
  | .var x => by rw [show (Draft.Term.var x : Term Voc).vars Voc = {x} by simp [Term.vars]]; exact Set.finite_singleton _
  | .const c => by rw [show (Draft.Term.const c : Term Voc).vars Voc = ∅ by simp [Term.vars]]; exact Set.finite_empty
  | .app f ts => by
    rw [Term.vars_app, show Term.varsList ts = ⋃ t ∈ {t | t ∈ ts}, t.vars Voc by ext; simp [Term.varsList]]
    exact (List.finite_toSet ts).biUnion fun t (ht : t ∈ ts) => termVars_finite t

theorem _root_.Draft.Term.vars_finite (t : Term Voc) : (t.vars Voc).Finite := termVars_finite t

theorem _root_.Draft.Term.varsList_finite (ts : List (Term Voc)) : (Term.varsList ts).Finite := by
  rw [show Term.varsList ts = ⋃ t ∈ {t | t ∈ ts}, t.vars Voc by ext; simp [Term.varsList]]
  exact (List.finite_toSet ts).biUnion fun t _ => Term.vars_finite t

theorem _root_.Draft.Formula.fv_finite (φ : Formula Voc) : φ.fv.Finite := by
  induction φ with
  | top => exact Set.finite_empty
  | pred _ ts => exact Term.varsList_finite ts
  | neg _ ih => exact ih
  | and _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | ex _ _ ih => exact ih.sdiff
  | next _ _ ih => exact ih
  | prev _ _ ih => exact ih
  | since _ _ _ ih₁ ih₂ | «until» _ _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | letin _ _ _ _ _ ih₂ => exact ih₂
  | agg ys _ _ gs _ _ => exact (List.finite_toSet gs).union (List.finite_toSet ys)
  | eq t _ => exact Term.vars_finite t
  | note _ _ ih => exact ih

/-- The free variables as a list (without duplicates). -/
noncomputable def _root_.Draft.Formula.fvList (φ : Formula Voc) : List Voc.𝕍 := φ.fv_finite.toFinset.toList

theorem _root_.Draft.Formula.mem_fvList {φ : Formula Voc} {x : Voc.𝕍} : x ∈ φ.fvList ↔ x ∈ φ.fv := by
  simp [Formula.fvList]

theorem _root_.Draft.Formula.length_fvList (φ : Formula Voc) : φ.fvList.length = φ.fv.ncard := by
  simp [Formula.fvList, Set.ncard_eq_toFinset_card _ φ.fv_finite]

/-! ## Embedding into the extended signature -/

section ext
variable {L : Type} [Finite L] {ιL : L → ℕ}

theorem _root_.Draft.Term.embedList_eq (ts : List (Term Voc)) :
    Term.embedList (L := L) (ιL := ιL) ts = ts.map Term.embed := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [Term.embedList, List.map_cons, ih]

theorem termEval_embed (v : Voc.𝕍 → Voc.𝔻) :
    ∀ t : Term Voc, Term.eval (Voc.ext L ιL) v (Term.embed t) = t.eval Voc v
  | .var _ => by simp only [Term.embed, Term.eval]
  | .const _ => by simp only [Term.embed, Term.eval]; rfl
  | .app f ts => by
    simp only [Term.embed, Term.eval, Term.embedList_eq, List.map_map]
    show Voc.fhat f _ = _
    congr 1
    exact List.map_congr_left fun t ht => termEval_embed v t

theorem _root_.Draft.Term.eval_embed (v : Voc.𝕍 → Voc.𝔻) (t : Term Voc) :
    Term.eval (Voc.ext L ιL) v (Term.embed t) = t.eval Voc v := termEval_embed v t

theorem _root_.Draft.Term.map_eval_embed (v : Voc.𝕍 → Voc.𝔻) (ts : List (Term Voc)) :
    (Term.embedList (L := L) (ιL := ιL) ts).map (Term.eval (Voc.ext L ιL) v) = ts.map (Term.eval Voc v) := by
  rw [Term.embedList_eq, List.map_map]
  exact List.map_congr_left fun t _ => Term.eval_embed v t

theorem termVars_embed :
    ∀ t : Term Voc, (Term.embed (L := L) (ιL := ιL) t).vars (Voc.ext L ιL) = t.vars Voc
  | .var _ => by simp only [Term.embed, Term.vars]; rfl
  | .const _ => by simp only [Term.embed, Term.vars]; rfl
  | .app f ts => by
    rw [Term.embed, Term.vars_app, Term.vars_app, Term.embedList_eq]
    ext x
    simp only [Term.varsList, List.mem_map, Set.mem_setOf_eq, exists_exists_and_eq_and]
    exact exists_congr fun t => and_congr_right fun ht => iff_of_eq (congrArg (x ∈ ·) (termVars_embed t))

theorem _root_.Draft.Term.vars_embed (t : Term Voc) :
    (Term.embed (L := L) (ιL := ιL) t).vars (Voc.ext L ιL) = t.vars Voc := termVars_embed t

theorem _root_.Draft.Term.varsList_embed (ts : List (Term Voc)) :
    Term.varsList (Term.embedList (L := L) (ιL := ιL) ts) = Term.varsList ts := by
  ext x
  simp only [Term.embedList_eq, Term.varsList, List.mem_map, Set.mem_setOf_eq, exists_exists_and_eq_and]
  exact exists_congr fun t => and_congr_right fun ht => iff_of_eq (congrArg (x ∈ ·) (termVars_embed t))

end ext

/-! ## The normalization -/

/-- Number of let-producing nodes (a bound on the number of lets). -/
def _root_.Draft.Formula.count : Formula Voc → ℕ
  | .top | .pred _ _ | .eq _ _ => 0
  | .neg φ | .next _ φ | .note _ φ => φ.count
  | .and φ ψ | .«until» _ φ ψ => φ.count + ψ.count
  | .ex _ φ | .prev _ φ | .agg _ _ _ _ φ => φ.count + 1
  | .since _ φ ψ | .letin _ _ φ ψ => φ.count + ψ.count + 1

/-- All free variables of all subformulas. -/
def _root_.Draft.Formula.allV : Formula Voc → Set Voc.𝕍
  | .top => ∅
  | .pred _ ts => Term.varsList ts
  | .eq t _ => t.vars Voc
  | .neg φ | .next _ φ | .prev _ φ | .note _ φ => φ.allV
  | .ex x φ => (φ.fv \ {x}) ∪ φ.allV
  | .and φ ψ | .since _ φ ψ | .«until» _ φ ψ => φ.allV ∪ ψ.allV
  | .agg ys _ _ gs φ => {x | x ∈ gs} ∪ {x | x ∈ ys} ∪ φ.allV
  | .letin _ _ φ ψ => φ.allV ∪ ψ.allV

theorem _root_.Draft.Formula.fv_sub_allV (φ : Formula Voc) : φ.fv ⊆ φ.allV := by
  induction φ with
  | top | pred | eq => exact le_rfl
  | neg _ ih | next _ _ ih | prev _ _ ih | note _ _ ih => exact ih
  | ex x φ _ => exact Set.subset_union_left
  | and _ _ ih₁ ih₂ | since _ _ _ ih₁ ih₂ | «until» _ _ _ ih₁ ih₂ => exact Set.union_subset_union ih₁ ih₂
  | agg => exact Set.subset_union_left
  | letin _ _ _ _ _ ih₂ => exact ih₂.trans Set.subset_union_right

theorem _root_.Draft.Formula.allV_finite (φ : Formula Voc) : φ.allV.Finite := by
  induction φ with
  | top => exact Set.finite_empty
  | pred _ ts => exact Term.varsList_finite ts
  | eq t _ => exact Term.vars_finite t
  | neg _ ih | next _ _ ih | prev _ _ ih | note _ _ ih => exact ih
  | ex x φ ih => exact (φ.fv_finite.sdiff).union ih
  | and _ _ ih₁ ih₂ | since _ _ _ ih₁ ih₂ | «until» _ _ _ ih₁ ih₂ | letin _ _ _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | agg ys _ _ gs _ ih => exact ((List.finite_toSet gs).union (List.finite_toSet ys)).union ih

section norm
open Classical
variable {L : Type} [Finite L] {ιL : L → ℕ} (nm : ℕ → ℕ → L)

/-- `⋁_{n ∈ ns} n(t̄)` -/
noncomputable def predDisj (ns : List (Voc.ext L ιL).ℰ) (ts : List (Term (Voc.ext L ιL))) :
    Formula (Voc.ext L ιL) :=
  ns.foldr (fun n φ => Formula.or (.pred n ts) φ) .bot

/-- Bind `β` to a fresh let `f(fv(β))` (the `k`-th let, `k = |Ls|`) and return
    the atom `f(fv(β))`. -/
noncomputable def emit (β : Formula (Voc.ext L ιL)) (Ls : List (LetDef (Voc.ext L ιL))) :
    Formula (Voc.ext L ιL) × List (LetDef (Voc.ext L ιL)) :=
  (.pred (Sum.inr (nm Ls.length β.fvList.length)) (β.fvList.map Term.var),
    Ls ++ [⟨Sum.inr (nm Ls.length β.fvList.length), β.fvList, β⟩])

/-- Let-normalization.  `ρ e` lists the fresh names of the source lets binding
    `e` in scope; an atom `e(t̄)` becomes `e(t̄) ∨ ⋁_{f ∈ ρ e} f(t̄)`, since
    `σ[e ↦ φ]` adds `e`-events (Figure 1). -/
noncomputable def norm : (Voc.ℰ → List L) → Formula Voc → List (LetDef (Voc.ext L ιL)) →
    Formula (Voc.ext L ιL) × List (LetDef (Voc.ext L ιL))
  | _, .top, Ls => (.top, Ls)
  | _, .eq t c, Ls => (.eq (Term.embed t) c, Ls)
  | ρ, .pred e ts, Ls => (predDisj (Sum.inl e :: (ρ e).map Sum.inr) (Term.embedList ts), Ls)
  | ρ, .neg φ, Ls => ((norm ρ φ Ls).1.neg, (norm ρ φ Ls).2)
  | ρ, .and φ ψ, Ls =>
    (.and (norm ρ φ Ls).1 (norm ρ ψ (norm ρ φ Ls).2).1, (norm ρ ψ (norm ρ φ Ls).2).2)
  | ρ, .next I φ, Ls => (.next I (norm ρ φ Ls).1, (norm ρ φ Ls).2)
  | ρ, .«until» I φ ψ, Ls =>
    (.«until» I (norm ρ φ Ls).1 (norm ρ ψ (norm ρ φ Ls).2).1, (norm ρ ψ (norm ρ φ Ls).2).2)
  | ρ, .note _ φ, Ls => norm ρ φ Ls
  | ρ, .ex x φ, Ls =>
    if (norm ρ φ Ls).1.HasFuture then (.ex x (norm ρ φ Ls).1, (norm ρ φ Ls).2)
    else emit nm (.ex x (norm ρ φ Ls).1) (norm ρ φ Ls).2
  | ρ, .prev I φ, Ls => emit nm (.prev I (norm ρ φ Ls).1) (norm ρ φ Ls).2
  | ρ, .since I φ ψ, Ls =>
    emit nm (.since I (norm ρ φ Ls).1 (norm ρ ψ (norm ρ φ Ls).2).1) (norm ρ ψ (norm ρ φ Ls).2).2
  | ρ, .agg ys ω ss gs φ, Ls =>
    emit nm (.agg ys ω (Term.embedList ss) gs (norm ρ φ Ls).1) (norm ρ φ Ls).2
  | ρ, .letin e xs φ ψ, Ls =>
    norm (Function.update ρ e (nm (norm ρ φ Ls).2.length xs.length :: ρ e)) ψ
      ((norm ρ φ Ls).2 ++ [⟨Sum.inr (nm (norm ρ φ Ls).2.length xs.length), xs, (norm ρ φ Ls).1⟩])


theorem varsList_map_var (xs : List (Voc.ext L ιL).𝕍) :
    Term.varsList (xs.map Term.var) = {x | x ∈ xs} := by
  ext y; simp [Term.varsList, Term.vars]; rfl

theorem predDisj_fv (ns : List (Voc.ext L ιL).ℰ) (ts : List (Term (Voc.ext L ιL))) (h : ns ≠ []) :
    (predDisj ns ts).fv = Term.varsList ts := by
  induction ns with
  | nil => exact absurd rfl h
  | cons n ns ih =>
    cases ns with
    | nil => simp [predDisj, Formula.or, Formula.bot, Formula.fv, Term.varsList]
    | cons m ms =>
      have := ih (by simp)
      simp only [predDisj, List.foldr_cons] at this ⊢
      simp only [Formula.or, Formula.fv] at this ⊢
      rw [this]; exact Set.union_self _

theorem predDisj_chi (ns : List (Voc.ext L ιL).ℰ) (ts : List (Term (Voc.ext L ιL))) :
    (predDisj ns ts).IsChi := by
  induction ns with
  | nil => trivial
  | cons n ns ih =>
    simp only [predDisj, List.foldr_cons, Formula.or, Formula.IsChi] at ih ⊢
    exact ⟨trivial, ih⟩

theorem emit_fst_fv (β : Formula (Voc.ext L ιL)) (Ls) : (emit nm β Ls).1.fv = β.fv := by
  show Term.varsList _ = _
  rw [varsList_map_var (L := L) (ιL := ιL)]
  ext x
  show x ∈ β.fvList ↔ x ∈ β.fv
  exact Formula.mem_fvList

theorem emit_spec (β : Formula (Voc.ext L ιL)) (Ls : List (LetDef (Voc.ext L ιL))) :
    ∃ d, (emit nm β Ls).2 = Ls ++ [d] := ⟨_, rfl⟩

theorem norm_prefix (φ : Formula Voc) : ∀ ρ (Ls : List (LetDef (Voc.ext L ιL))), ∃ new,
    (norm nm ρ φ Ls).2 = Ls ++ new ∧ new.length ≤ φ.count := by
  induction φ with
  | top | eq | pred => intro ρ Ls; exact ⟨[], by simp [norm], by simp⟩
  | neg φ ih | next _ φ ih | note _ φ ih =>
    intro ρ Ls; obtain ⟨n, h, hl⟩ := ih ρ Ls
    exact ⟨n, by simp only [norm]; exact h, by simpa [Formula.count] using hl⟩
  | and φ ψ ih₁ ih₂ | «until» _ φ ψ ih₁ ih₂ =>
    intro ρ Ls
    obtain ⟨n₁, h₁, l₁⟩ := ih₁ ρ Ls
    obtain ⟨n₂, h₂, l₂⟩ := ih₂ ρ (norm nm ρ φ Ls).2
    refine ⟨n₁ ++ n₂, ?_, by simp [Formula.count]; omega⟩
    simp only [norm]; rw [h₂, h₁, List.append_assoc]
  | ex x φ ih =>
    intro ρ Ls; obtain ⟨n, h, hl⟩ := ih ρ Ls
    simp only [norm]
    split_ifs
    · exact ⟨n, h, by simp [Formula.count]; omega⟩
    · obtain ⟨d, hd⟩ := emit_spec nm (.ex x (norm nm ρ φ Ls).1) (norm nm ρ φ Ls).2
      exact ⟨n ++ [d], by rw [hd, h, List.append_assoc], by simp [Formula.count]; omega⟩
  | prev I φ ih =>
    intro ρ Ls; obtain ⟨n, h, hl⟩ := ih ρ Ls
    obtain ⟨d, hd⟩ := emit_spec nm (.prev I (norm nm ρ φ Ls).1) (norm nm ρ φ Ls).2
    exact ⟨n ++ [d], by simp only [norm]; rw [hd, h, List.append_assoc], by simp [Formula.count]; omega⟩
  | agg ys ω ss gs φ ih =>
    intro ρ Ls; obtain ⟨n, h, hl⟩ := ih ρ Ls
    obtain ⟨d, hd⟩ := emit_spec nm (.agg ys ω (Term.embedList ss) gs (norm nm ρ φ Ls).1) (norm nm ρ φ Ls).2
    exact ⟨n ++ [d], by simp only [norm]; rw [hd, h, List.append_assoc], by simp [Formula.count]; omega⟩
  | since I φ ψ ih₁ ih₂ =>
    intro ρ Ls
    obtain ⟨n₁, h₁, l₁⟩ := ih₁ ρ Ls
    obtain ⟨n₂, h₂, l₂⟩ := ih₂ ρ (norm nm ρ φ Ls).2
    obtain ⟨d, hd⟩ := emit_spec nm (.since I (norm nm ρ φ Ls).1 (norm nm ρ ψ (norm nm ρ φ Ls).2).1)
      (norm nm ρ ψ (norm nm ρ φ Ls).2).2
    refine ⟨n₁ ++ n₂ ++ [d], ?_, by simp [Formula.count]; omega⟩
    simp only [norm]; rw [hd, h₂, h₁]; simp
  | letin e xs φ ψ ih₁ ih₂ =>
    intro ρ Ls
    obtain ⟨n₁, h₁, l₁⟩ := ih₁ ρ Ls
    obtain ⟨n₂, h₂, l₂⟩ := ih₂ (Function.update ρ e (nm (norm nm ρ φ Ls).2.length xs.length :: ρ e))
      ((norm nm ρ φ Ls).2 ++ [⟨Sum.inr (nm (norm nm ρ φ Ls).2.length xs.length), xs, (norm nm ρ φ Ls).1⟩])
    refine ⟨n₁ ++ [⟨Sum.inr (nm (norm nm ρ φ Ls).2.length xs.length), xs, (norm nm ρ φ Ls).1⟩] ++ n₂,
      ?_, by simp [Formula.count]; omega⟩
    simp only [norm]; rw [h₂]
    exact (congrArg (fun l => l ++ _ ++ n₂) h₁).trans (by simp)

theorem norm_fv (φ : Formula Voc) : ∀ ρ (Ls : List (LetDef (Voc.ext L ιL))), (norm nm ρ φ Ls).1.fv = φ.fv := by
  induction φ with
  | top => intro ρ Ls; rfl
  | eq t c => intro ρ Ls; exact Term.vars_embed t
  | pred e ts => intro ρ Ls; simp only [norm]; rw [predDisj_fv _ _ (by simp), Term.varsList_embed]; rfl
  | neg φ ih | next _ φ ih | note _ φ ih => intro ρ Ls; exact ih ρ Ls
  | and φ ψ ih₁ ih₂ | «until» _ φ ψ ih₁ ih₂ => intro ρ Ls; simp only [norm, Formula.fv, ih₁, ih₂]; rfl
  | ex x φ ih =>
    intro ρ Ls
    simp only [norm]
    split_ifs with hf
    · simp only [Formula.fv, ih]; rfl
    · rw [emit_fst_fv]; simp only [Formula.fv, ih]; rfl
  | prev I φ ih => intro ρ Ls; simp only [norm]; rw [emit_fst_fv]; simp only [Formula.fv, ih]
  | agg ys ω ss gs φ ih => intro ρ Ls; simp only [norm]; rw [emit_fst_fv]; rfl
  | since I φ ψ ih₁ ih₂ => intro ρ Ls; simp only [norm]; rw [emit_fst_fv]; simp only [Formula.fv, ih₁, ih₂]; rfl
  | letin e xs φ ψ ih₁ ih₂ => intro ρ Ls; exact ih₂ _ _

/-- For the paper's formulas; `U` with another left side than `⊤` is not in the paper's let-normal form. -/
theorem norm_isChi (φ : Formula Voc) : φ.IsMFOTL → ∀ ρ (Ls : List (LetDef (Voc.ext L ιL))), (norm nm ρ φ Ls).1.IsChi := by
  induction φ with
  | top | eq => intro _ ρ Ls; trivial
  | pred e ts => intro _ ρ Ls; exact predDisj_chi _ _
  | neg φ ih => intro h ρ Ls; exact ih h ρ Ls
  | next _ φ ih => intro h ρ Ls; exact ih h.2 ρ Ls
  | note _ φ ih => intro h; exact h.elim
  | and φ ψ ih₁ ih₂ => intro h ρ Ls; exact ⟨ih₁ h.1 ρ Ls, ih₂ h.2 ρ _⟩
  | «until» _ φ ψ ih₁ ih₂ =>
    rintro ⟨-, rfl, h⟩ ρ Ls
    exact ⟨rfl, ih₂ h ρ _⟩
  | ex x φ ih =>
    intro h ρ Ls
    simp only [norm]
    split_ifs with hf
    · exact ⟨hf, ih h ρ Ls⟩
    · trivial
  | prev | agg | since => intro _ ρ Ls; trivial
  | letin e xs φ ψ ih₁ ih₂ => intro h ρ Ls; exact ih₂ h.2 _ _

theorem norm_chi (φ : Formula Voc) (h : φ.IsMFOTL) (ρ) (Ls : List (LetDef (Voc.ext L ιL))) :
    (norm nm ρ φ Ls).1.IsChi ∧ (norm nm ρ φ Ls).1.fv = φ.fv := ⟨norm_isChi nm φ h ρ Ls, norm_fv nm φ ρ Ls⟩


/-- The names bound by a list of lets. -/
def LetNames (Ls : List (LetDef (Voc.ext L ιL))) : Set (Voc.ext L ιL).ℰ := {n | ∃ d ∈ Ls, d.e = n}

/-- The `k`-th let is a let body in let-normal form, mentions only base events
    and earlier lets, and is named `nm k a` for some `a`. -/
def LetsOK (Ls : List (LetDef (Voc.ext L ιL))) : Prop :=
  ∀ k (h : k < Ls.length), Ls[k].φ.IsLetBody ∧
    Ls[k].φ.names ⊆ Set.range Sum.inl ∪ LetNames (Ls.take k) ∧ ∃ a, Ls[k].e = Sum.inr (nm k a)

theorem LetsOK.snoc {Ls : List (LetDef (Voc.ext L ιL))} {d : LetDef (Voc.ext L ιL)}
    (h : LetsOK nm Ls) (h₁ : d.φ.IsLetBody) (h₂ : d.φ.names ⊆ Set.range Sum.inl ∪ LetNames Ls)
    (h₃ : ∃ a, d.e = Sum.inr (nm Ls.length a)) : LetsOK nm (Ls ++ [d]) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  by_cases hkl : k < Ls.length
  · rw [List.getElem_append_left hkl, List.take_append_of_le_length hkl.le]
    exact h k hkl
  · have hk' : k = Ls.length := by omega
    subst hk'
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton,
      List.take_left]
    exact ⟨h₁, h₂, h₃⟩

theorem LetNames_mono {Ls new : List (LetDef (Voc.ext L ιL))} : LetNames Ls ⊆ LetNames (Ls ++ new) :=
  fun _ ⟨d, hd, he⟩ => ⟨d, List.mem_append_left _ hd, he⟩

theorem predDisj_names (ns : List (Voc.ext L ιL).ℰ) (ts : List (Term (Voc.ext L ιL))) :
    (predDisj ns ts).names = {n | n ∈ ns} := by
  induction ns with
  | nil => simp [predDisj, Formula.bot, Formula.names]
  | cons n ns ih =>
    simp only [predDisj, List.foldr_cons, Formula.or, Formula.names] at ih ⊢
    rw [ih]; ext m; simp [eq_comm]

theorem emit_scope (β : Formula (Voc.ext L ιL)) (Ls : List (LetDef (Voc.ext L ιL)))
    (hL : LetsOK nm Ls) (hβ : β.IsLetBody) (hn : β.names ⊆ Set.range Sum.inl ∪ LetNames Ls) :
    LetsOK nm (emit nm β Ls).2 ∧
      (emit nm β Ls).1.names ⊆ Set.range Sum.inl ∪ LetNames (emit nm β Ls).2 := by
  refine ⟨hL.snoc nm hβ hn ⟨_, rfl⟩, ?_⟩
  intro n hn'
  simp only [emit, Formula.names, Set.mem_singleton_iff] at hn'
  subst hn'
  exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩

theorem norm_scope (φ : Formula Voc) : φ.IsMFOTL → ∀ ρ (Ls : List (LetDef (Voc.ext L ιL))),
    (∀ e f, f ∈ ρ e → Sum.inr f ∈ LetNames Ls) → LetsOK nm Ls →
    LetsOK nm (norm nm ρ φ Ls).2 ∧
      (norm nm ρ φ Ls).1.names ⊆ Set.range Sum.inl ∪ LetNames (norm nm ρ φ Ls).2 := by
  induction φ with
  | top => intro _ ρ Ls _ hL; exact ⟨hL, by simp [norm, Formula.names]⟩
  | eq => intro _ ρ Ls _ hL; exact ⟨hL, by simp [norm, Formula.names]⟩
  | pred e ts =>
    intro _ ρ Ls hρ hL
    refine ⟨hL, ?_⟩
    simp only [norm]; rw [predDisj_names]
    intro n hn
    simp only [Set.mem_setOf_eq, List.mem_cons, List.mem_map] at hn
    rcases hn with rfl | ⟨f, hf, rfl⟩
    · exact Or.inl ⟨e, rfl⟩
    · exact Or.inr (hρ e f hf)
  | neg φ ih => intro hm ρ Ls hρ hL; exact ih hm ρ Ls hρ hL
  | next _ φ ih => intro hm ρ Ls hρ hL; exact ih hm.2 ρ Ls hρ hL
  | note _ φ ih => intro hm; exact hm.elim
  | «until» _ φ ψ ih₁ ih₂ =>
    rintro ⟨-, rfl, hm⟩ ρ Ls hρ hL
    obtain ⟨L₂, n₂⟩ := ih₂ hm ρ Ls hρ hL
    exact ⟨L₂, Set.union_subset (Set.empty_subset _) n₂⟩
  | and φ ψ ih₁ ih₂ =>
    intro hm ρ Ls hρ hL
    obtain ⟨L₁, n₁⟩ := ih₁ hm.1 ρ Ls hρ hL
    obtain ⟨new, hnew, _⟩ := norm_prefix nm φ ρ Ls
    obtain ⟨new₂, hnew₂, _⟩ := norm_prefix nm ψ ρ (norm nm ρ φ Ls).2
    obtain ⟨L₂, n₂⟩ := ih₂ hm.2 ρ (norm nm ρ φ Ls).2
      (fun e f hf => by rw [hnew]; exact LetNames_mono (hρ e f hf)) L₁
    refine ⟨L₂, ?_⟩
    simp only [norm, Formula.names]
    refine Set.union_subset (n₁.trans ?_) n₂
    rw [hnew₂]; exact Set.union_subset_union_right _ LetNames_mono
  | ex x φ ih =>
    intro hm ρ Ls hρ hL
    obtain ⟨L₁, n₁⟩ := ih hm ρ Ls hρ hL
    have c := (norm_chi nm φ hm ρ Ls).1
    simp only [norm]
    split_ifs with hf
    · exact ⟨L₁, n₁⟩
    · exact emit_scope nm _ _ L₁ (Or.inl ⟨[x], _, rfl, c⟩) n₁
  | prev I φ ih =>
    intro hm ρ Ls hρ hL
    obtain ⟨L₁, n₁⟩ := ih hm.2 ρ Ls hρ hL
    have c := (norm_chi nm φ hm.2 ρ Ls).1
    exact emit_scope nm _ _ L₁ (Or.inr (Or.inl ⟨I, _, rfl, [], _, rfl, c⟩)) n₁
  | agg ys ω ss gs φ ih =>
    intro hm ρ Ls hρ hL
    obtain ⟨L₁, n₁⟩ := ih hm ρ Ls hρ hL
    have c := (norm_chi nm φ hm ρ Ls).1
    exact emit_scope nm _ _ L₁ (Or.inr (Or.inr (Or.inr ⟨ys, ω, _, gs, _, rfl, [], _, rfl, c⟩))) n₁
  | since I φ ψ ih₁ ih₂ =>
    intro hm ρ Ls hρ hL
    obtain ⟨L₁, n₁⟩ := ih₁ hm.2.1 ρ Ls hρ hL
    obtain ⟨new, hnew, _⟩ := norm_prefix nm φ ρ Ls
    obtain ⟨new₂, hnew₂, _⟩ := norm_prefix nm ψ ρ (norm nm ρ φ Ls).2
    obtain ⟨L₂, n₂⟩ := ih₂ hm.2.2 ρ (norm nm ρ φ Ls).2
      (fun e f hf => by rw [hnew]; exact LetNames_mono (hρ e f hf)) L₁
    have c₁ := (norm_chi nm φ hm.2.1 ρ Ls).1
    have c₂ := (norm_chi nm ψ hm.2.2 ρ (norm nm ρ φ Ls).2).1
    refine emit_scope nm _ _ L₂ (Or.inr (Or.inr (Or.inl ⟨I, _, _, rfl, ⟨[], _, rfl, c₁⟩,
      ⟨[], _, rfl, c₂⟩⟩))) ?_
    simp only [Formula.names]
    refine Set.union_subset (n₁.trans ?_) n₂
    rw [hnew₂]; exact Set.union_subset_union_right _ LetNames_mono
  | letin e xs φ ψ ih₁ ih₂ =>
    intro hm ρ Ls hρ hL
    obtain ⟨L₁, n₁⟩ := ih₁ hm.1 ρ Ls hρ hL
    obtain ⟨new, hnew, _⟩ := norm_prefix nm φ ρ Ls
    have c := (norm_chi nm φ hm.1 ρ Ls).1
    simp only [norm]
    apply ih₂ hm.2
    · intro e' f hf
      by_cases he : e' = e
      · subst he
        simp only [Function.update_self, List.mem_cons] at hf
        rcases hf with rfl | hf
        · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
        · rw [hnew]; exact LetNames_mono (LetNames_mono (hρ e' f hf))
      · rw [Function.update_of_ne he] at hf
        rw [hnew]; exact LetNames_mono (LetNames_mono (hρ e' f hf))
    · exact L₁.snoc nm (Or.inl ⟨[], _, rfl, c⟩) n₁ ⟨_, rfl⟩


/-! ### Semantics -/

/-- The events named like the let `d` are exactly those `d` defines. -/
def LetDefined (S : Str (Voc.ext L ιL)) (d : LetDef (Voc.ext L ιL)) : Prop :=
  ∀ j (args : List (Voc.ext L ιL).𝔻), (d.e, args) ∈ S.D j ↔
    ∃ v' : (Voc.ext L ιL).𝕍 → (Voc.ext L ιL).𝔻, args = d.xs.map v' ∧ d.φ.sat S v' j

/-- `T` (over `Voc`, with the source lets in scope) and `S` (over the extended
    vocabulary) agree: an `e`-event of `T` is an `e`-event or an `f`-event of
    `S` for a fresh name `f ∈ ρ e`. -/
def Rel (ρ : Voc.ℰ → List L) (T : Str Voc) (S : Str (Voc.ext L ιL)) : Prop :=
  T.τ = S.τ ∧ ∀ j (e : Voc.ℰ) (args : List Voc.𝔻),
    (e, args) ∈ T.D j ↔ ∃ n ∈ (Sum.inl e :: (ρ e).map Sum.inr : List (Voc.ext L ιL).ℰ), (n, args) ∈ S.D j

theorem mapM_eq_some {α β : Type} (f : α → Option β) (xs : List α) (ds : List β) :
    xs.mapM f = some ds ↔ xs.map f = ds.map some := by
  induction xs generalizing ds with
  | nil => cases ds <;> simp
  | cons x xs ih =>
    cases ds with
    | nil =>
      simp only [List.mapM_cons, List.map_cons, List.map_nil, reduceCtorEq, iff_false]
      cases f x <;> simp
      cases List.mapM f xs <;> simp
    | cons d ds =>
      simp only [List.mapM_cons, List.map_cons, List.cons.injEq]
      rw [← ih]
      cases hfx : f x <;> cases hm : List.mapM f xs <;> simp

theorem mapM_isSome {α β : Type} (f : α → Option β) (xs : List α) (h : ∀ x ∈ xs, (f x).isSome) :
    ∃ ds, xs.mapM f = some ds := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (h x (by simp))
    obtain ⟨ds, hds⟩ := ih (fun y hy => h y (by simp [hy]))
    exact ⟨d :: ds, by simp [hd, hds]⟩

theorem eval?_var {W : Vocabulary} (v : Val W) (x : W.𝕍) : Term.eval? v (.var x : Term W) = v x := by
  cases h : v x with
  | none => simp [Term.eval?, Term.vars, Draft.Val.dom, h]
  | some d => simp [Term.eval?, Term.vars, Draft.Val.dom, h, Term.eval]

theorem evalList_map_var {W : Vocabulary} (v : Val W) (xs : List W.𝕍) :
    Draft.evalList? v (xs.map Term.var) = xs.mapM v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Draft.evalList?, List.map_cons, List.mapM_cons, eval?_var] at ih ⊢
    rw [ih]

/-- The same for a valuation of all variables. -/
theorem map_eval_map_var {W : Vocabulary} (v : W.𝕍 → W.𝔻) (xs : List W.𝕍) :
    (xs.map Term.var).map (Term.eval W v) = xs.map v := by
  rw [List.map_map]; exact List.map_congr_left fun x _ => by simp only [Function.comp, Term.eval]

theorem sat_predDisj (ns : List (Voc.ext L ιL).ℰ) (ts : List (Term (Voc.ext L ιL)))
    (S : Str (Voc.ext L ιL)) (v : Voc.𝕍 → Voc.𝔻) (i : ℕ) :
    (predDisj ns ts).sat S v i ↔ ∃ n ∈ ns, (Formula.pred n ts).sat S v i := by
  induction ns with
  | nil => simp [predDisj]
  | cons n ns ih =>
    simp only [predDisj, List.foldr_cons, sat_or] at ih ⊢
    rw [ih]; simp

theorem emit_sat (β : Formula (Voc.ext L ιL)) (Ls : List (LetDef (Voc.ext L ιL))) (S : Str (Voc.ext L ιL))
    (hd : LetDefined S ⟨Sum.inr (nm Ls.length β.fvList.length), β.fvList, β⟩) (v : Voc.𝕍 → Voc.𝔻) (i : ℕ) :
    (emit nm β Ls).1.sat S v i ↔ β.sat S v i := by
  simp only [emit, Formula.sat]
  rw [map_eval_map_var]
  refine (hd i _).trans ?_
  constructor
  · rintro ⟨v', hv', hs⟩
    exact (Formula.sat_congr β S v v' i fun x hx => List.map_inj_left.1 hv' x (Formula.mem_fvList.2 hx)).2 hs
  · exact fun hs => ⟨v, rfl, hs⟩

theorem mem_norm_of_mem {φ : Formula Voc} {ρ} {Ls : List (LetDef (Voc.ext L ιL))} {d}
    (h : d ∈ Ls) : d ∈ (norm nm ρ φ Ls).2 := by
  obtain ⟨n, hn, _⟩ := norm_prefix nm φ ρ Ls
  rw [hn]; exact List.mem_append_left _ h

theorem emit_last (β : Formula (Voc.ext L ιL)) (Ls : List (LetDef (Voc.ext L ιL))) :
    (⟨Sum.inr (nm Ls.length β.fvList.length), β.fvList, β⟩ : LetDef _) ∈ (emit nm β Ls).2 :=
  List.mem_append_right _ (List.mem_singleton_self _)

theorem emit_mem {β : Formula (Voc.ext L ιL)} {Ls : List (LetDef (Voc.ext L ιL))} {d}
    (h : d ∈ Ls) : d ∈ (emit nm β Ls).2 := List.mem_append_left _ h

theorem norm_sem (φ : Formula Voc) :
    ∀ ρ (Ls : List (LetDef (Voc.ext L ιL))) (S : Str (Voc.ext L ιL)) (T : Str Voc),
      (∀ d ∈ (norm nm ρ φ Ls).2, LetDefined S d) → Rel ρ T S →
      ∀ (v : Voc.𝕍 → Voc.𝔻) (i : ℕ), (φ.sat T v i ↔ (norm nm ρ φ Ls).1.sat S v i) := by
  induction φ with
  | top => intros; exact Iff.rfl
  | eq t c =>
    intro ρ Ls S T _ _ v i
    simp only [norm, Formula.sat]
    rw [Term.eval_embed]; exact Iff.rfl
  | note _ φ ih => intro ρ Ls S T hD hR v i; exact ih ρ Ls S T hD hR v i
  | pred e ts =>
    intro ρ Ls S T _ hR v i
    simp only [norm]; rw [sat_predDisj]
    simp only [Formula.sat]
    rw [Term.map_eval_embed]
    exact hR.2 i e _
  | neg φ ih =>
    intro ρ Ls S T hD hR v i
    simp only [norm, Formula.sat]; rw [ih ρ Ls S T hD hR v i]
  | and φ ψ ih₁ ih₂ =>
    intro ρ Ls S T hD hR v i
    simp only [norm] at hD ⊢; simp only [Formula.sat]
    rw [ih₁ ρ Ls S T (fun d hd => hD d (mem_norm_of_mem nm hd)) hR v i, ih₂ ρ _ S T hD hR v i]
  | next I φ ih =>
    intro ρ Ls S T hD hR v i
    simp only [norm, Formula.sat]; rw [ih ρ Ls S T hD hR v, hR.1]
  | «until» I φ ψ ih₁ ih₂ =>
    intro ρ Ls S T hD hR v i
    simp only [norm] at hD ⊢; simp only [Formula.sat]
    refine exists_congr fun j => ?_
    simp only [ih₁ ρ Ls S T (fun d hd => hD d (mem_norm_of_mem nm hd)) hR v, ih₂ ρ _ S T hD hR v, hR.1]
  | ex x φ ih =>
    intro ρ Ls S T hD hR v i
    simp only [norm] at hD ⊢
    split_ifs at hD ⊢ with hf
    · simp only [Formula.sat]
      exact exists_congr fun d => ih ρ Ls S T hD hR _ i
    · rw [emit_sat nm _ _ S (hD _ (emit_last nm _ _)) v i]
      simp only [Formula.sat]
      exact exists_congr fun d => ih ρ Ls S T (fun d hd => hD d (emit_mem nm hd)) hR _ i
  | prev I φ ih =>
    intro ρ Ls S T hD hR v i
    simp only [norm] at hD ⊢
    rw [emit_sat nm _ _ S (hD _ (emit_last nm _ _)) v i]
    simp only [Formula.sat]
    rw [ih ρ Ls S T (fun d hd => hD d (emit_mem nm hd)) hR v, hR.1]
  | since I φ ψ ih₁ ih₂ =>
    intro ρ Ls S T hD hR v i
    simp only [norm] at hD ⊢
    have hD₂ : ∀ d ∈ (norm nm ρ ψ (norm nm ρ φ Ls).2).2, LetDefined S d :=
      fun d hd => hD d (emit_mem nm hd)
    have hD₁ : ∀ d ∈ (norm nm ρ φ Ls).2, LetDefined S d :=
      fun d hd => hD₂ d (mem_norm_of_mem nm hd)
    rw [emit_sat nm _ _ S (hD _ (emit_last nm _ _)) v i]
    simp only [Formula.sat]
    refine exists_congr fun j => ?_
    simp only [ih₁ ρ Ls S T hD₁ hR v, ih₂ ρ _ S T hD₂ hR v, hR.1]
  | agg ys ω ss gs φ ih =>
    intro ρ Ls S T hD hR v i
    have hfv := norm_fv nm φ ρ Ls
    simp only [norm] at hD ⊢
    rw [emit_sat nm _ _ S (hD _ (emit_last nm _ _)) v i]
    have key : ∀ v' : Voc.𝕍 → Voc.𝔻, (φ.sat T v' i ↔ (norm nm ρ φ Ls).1.sat S v' i) := fun v' =>
      ih ρ Ls S T (fun d hd => hD d (emit_mem nm hd)) hR v' i
    have hset : {v' : Voc.𝕍 → Voc.𝔻 | φ.sat T v' i ∧ (∀ x ∈ gs, v' x = v x) ∧ ∀ x ∉ φ.fv, v' x = v x} =
        {v' : Voc.𝕍 → Voc.𝔻 | (norm nm ρ φ Ls).1.sat S v' i ∧ (∀ x ∈ gs, v' x = v x) ∧
          ∀ x ∉ (norm nm ρ φ Ls).1.fv, v' x = v x} := by
      ext v'
      rw [hfv]
      exact and_congr (key v') Iff.rfl
    have hfun : ∀ v' : Voc.𝕍 → Voc.𝔻,
        (Term.embedList (L := L) (ιL := ιL) ss).map (Term.eval (Voc.ext L ιL) v') = ss.map (Term.eval Voc v') :=
      fun v' => Term.map_eval_embed v' ss
    have hvars : (∀ t ∈ Term.embedList (L := L) (ιL := ιL) ss, t.vars (Voc.ext L ιL) ⊆ φ.fv) ↔ ∀ t ∈ ss, t.vars Voc ⊆ φ.fv := by
      rw [Term.embedList_eq]
      constructor
      · intro h t ht
        rw [← Term.vars_embed (L := L) (ιL := ιL) t]; exact h _ (List.mem_map_of_mem ht)
      · intro h t' ht'
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
        rw [Term.vars_embed]; exact h t ht
    simp only [Formula.sat]
    rw [hset]
    simp only [hfun, hfv]
    exact and_congr Iff.rfl (and_congr hvars.symm Iff.rfl)
  | letin e xs φ ψ ih₁ ih₂ =>
    intro ρ Ls S T hD hR v i
    simp only [norm] at hD ⊢
    simp only [Formula.sat]
    set f := nm (norm nm ρ φ Ls).2.length xs.length with hf
    set χφ := (norm nm ρ φ Ls).1
    have hDf : LetDefined S ⟨Sum.inr f, xs, χφ⟩ :=
      hD _ (mem_norm_of_mem nm (List.mem_append_right _ (List.mem_singleton_self _)))
    have hD₁ : ∀ d ∈ (norm nm ρ φ Ls).2, LetDefined S d :=
      fun d hd => hD d (mem_norm_of_mem nm (List.mem_append_left _ hd))
    have hφ : ∀ v' j, (φ.sat T v' j ↔ χφ.sat S v' j) := fun v' j => ih₁ ρ Ls S T hD₁ hR v' j
    refine ih₂ _ _ S ⟨T.τ, fun j => T.D j ∪ {ev | ∃ v', ev = (e, xs.map v') ∧ φ.sat T v' j}⟩ hD ⟨hR.1, fun j e' args => ?_⟩ v i
    simp only [Set.mem_union, Set.mem_setOf_eq, Prod.mk.injEq]
    rw [hR.2 j e' args]
    by_cases he : e' = e
    · subst he
      have hnew := hDf j args
      constructor
      · rintro (⟨n, hn, h⟩ | ⟨v', ⟨-, ha⟩, h⟩)
        · refine ⟨n, ?_, h⟩
          rw [Function.update_self]
          rcases List.mem_cons.1 hn with rfl | hn
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)
        · refine ⟨Sum.inr f, ?_, hnew.2 ⟨v', ha, (hφ v' j).1 h⟩⟩
          rw [Function.update_self]
          exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · rintro ⟨n, hn, h⟩
        rw [Function.update_self] at hn
        rcases List.mem_cons.1 hn with rfl | hn
        · exact Or.inl ⟨_, List.mem_cons_self .., h⟩
        rcases List.mem_cons.1 hn with rfl | hn
        · obtain ⟨v', ha, hs⟩ := hnew.1 h
          exact Or.inr ⟨v', ⟨rfl, ha⟩, (hφ v' j).2 hs⟩
        · exact Or.inl ⟨n, List.mem_cons_of_mem _ hn, h⟩
    · simp only [Function.update_of_ne he, he, false_and, exists_false, or_false]

/-! ### The lets of an LNF build the structure -/

/-- Apply the lets in order (the semantics of nested `let … in`). -/
def applyLets {W : Vocabulary} (Ls : List (LetDef W)) (S : Str W) : Str W :=
  Ls.foldl (fun S d => S.extend d.e d.xs (fun v' j => d.φ.sat S v' j)) S

theorem toFormula_sat {W : Vocabulary} (Ls : List (LetDef W)) (chis : List (Formula W)) :
    ∀ (S : Str W) v i,
      (LNF.toFormula ⟨Ls, chis⟩).sat S v i ↔ (LNF.body ⟨Ls, chis⟩).sat (applyLets Ls S) v i := by
  induction Ls with
  | nil => intros; rfl
  | cons d Ls ih =>
    intro S v i
    exact ih _ v i

theorem LetsOK.names_ne {Ls : List (LetDef (Voc.ext L ιL))} (hL : LetsOK nm Ls)
    (hinj : ∀ k k' a a', k < Ls.length → k' < Ls.length → nm k a = nm k' a' → k = k')
    {k m : ℕ} (hk : k < Ls.length) (hm : m < Ls.length) (hne : k ≠ m) : Ls[k].e ≠ Ls[m].e := by
  obtain ⟨-, -, a, ha⟩ := hL k hk
  obtain ⟨-, -, b, hb⟩ := hL m hm
  rw [ha, hb]; intro h
  exact hne (hinj k m a b hk hm (Sum.inr_injective h))

theorem mem_LetNames_take {Ls : List (LetDef (Voc.ext L ιL))} {k : ℕ} {n} :
    n ∈ LetNames (Ls.take k) → ∃ m, ∃ hm : m < Ls.length, m < k ∧ Ls[m].e = n := by
  rintro ⟨d, hd, rfl⟩
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hd
  rw [List.length_take] at hm
  exact ⟨m, by omega, by omega, by simp⟩

theorem applyLets_spec (Ls : List (LetDef (Voc.ext L ιL))) (hL : LetsOK nm Ls)
    (hinj : ∀ k k' a a', k < Ls.length → k' < Ls.length → nm k a = nm k' a' → k = k')
    (S₀ : Str (Voc.ext L ιL)) (h₀ : ∀ j, ∀ ev ∈ S₀.D j, ev.1 ∈ Set.range Sum.inl) :
    ∀ n ≤ Ls.length, (applyLets (Ls.take n) S₀).τ = S₀.τ ∧
      (∀ j ev, (∀ k (hk : k < Ls.length), k < n → ev.1 ≠ Ls[k].e) →
        (ev ∈ (applyLets (Ls.take n) S₀).D j ↔ ev ∈ S₀.D j)) ∧
      ∀ k (hk : k < Ls.length), k < n → LetDefined (applyLets (Ls.take n) S₀) Ls[k] := by
  intro n
  induction n with
  | zero => intro _; exact ⟨rfl, fun _ _ _ => Iff.rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro hn
    obtain ⟨iτ, iD, iDef⟩ := ih (by omega)
    have hnl : n < Ls.length := by omega
    set d := Ls[n] with hd
    set Sn := applyLets (Ls.take n) S₀
    have hstep : applyLets (Ls.take (n + 1)) S₀ =
        Sn.extend d.e d.xs (fun v' j => d.φ.sat Sn v' j) := by
      simp only [applyLets, Sn, List.take_add_one, List.getElem?_eq_getElem hnl, Option.toList_some,
        List.foldl_append, List.foldl_cons, List.foldl_nil, d]
    rw [hstep]
    -- the new let's name differs from the names of the earlier lets and of base events
    have hdinr : ∃ a, d.e = Sum.inr (nm n a) := (hL n hnl).2.2
    have hnot : ∀ m (hm : m < Ls.length), m < n → Ls[m].e ≠ d.e := fun m hm hmn =>
      hL.names_ne nm hinj hm hnl (by omega)
    -- `Sn` and the extension agree on every name other than `d.e`
    have hagree : ∀ N : Set (Voc.ext L ιL).ℰ, d.e ∉ N →
        Sn.Agree (Sn.extend d.e d.xs (fun v' j => d.φ.sat Sn v' j)) N := by
      intro N hN
      refine ⟨rfl, fun j ev hev => ?_⟩
      simp only [Str.extend, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · exact Or.inl
      · rintro (h | ⟨v', he, _⟩)
        · exact h
        · rw [he] at hev; exact absurd hev hN
    -- the names a let body mentions do not include later let names
    have hscope : ∀ k (hk : k < Ls.length), k ≤ n → d.e ∉ Ls[k].φ.names ∨ k = n := by
      intro k hk hkn
      rcases Nat.lt_or_eq_of_le hkn with hlt | heq
      · left
        intro hmem
        rcases (hL k hk).2.1 hmem with ⟨b, hb⟩ | hmem'
        · obtain ⟨a, ha⟩ := hdinr; rw [ha] at hb; exact Sum.inl_ne_inr hb
        · obtain ⟨m, hm, hmk, hme⟩ := mem_LetNames_take hmem'
          exact hnot m hm (by omega) hme
      · exact Or.inr heq
    have hself : d.e ∉ d.φ.names := by
      intro hmem
      rcases (hL n hnl).2.1 hmem with ⟨b, hb⟩ | hmem'
      · obtain ⟨a, ha⟩ := hdinr; rw [ha] at hb; exact Sum.inl_ne_inr hb
      · obtain ⟨m, hm, hmk, hme⟩ := mem_LetNames_take hmem'
        exact hnot m hm hmk hme
    refine ⟨iτ, ?_, ?_⟩
    · intro j ev hev
      simp only [Str.extend, Set.mem_union, Set.mem_setOf_eq]
      rw [← iD j ev (fun k hk hkn => hev k hk (by omega))]
      constructor
      · rintro (h | ⟨v', he, _⟩)
        · exact h
        · exact absurd (by rw [he]) (hev n hnl (by omega))
      · exact Or.inl
    · intro k hk hkn
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hkn) with hlt | heq
      · intro j args
        have hne : Ls[k].e ≠ d.e := hnot k hk hlt
        rw [← ((hagree {x | x ≠ d.e} (by simp)).2 j (Ls[k].e, args) hne), iDef k hk hlt j args]
        have hn' : d.e ∉ Ls[k].φ.names := by
          rcases hscope k hk hlt.le with h | h
          · exact h
          · omega
        exact exists_congr fun v' => and_congr_right fun _ => Formula.sat_agree _ _ _ _ _ (hagree _ hn')
      · subst heq
        intro j args
        have h0 : (d.e, args) ∉ Sn.D j := by
          intro hev
          rw [iD j _ (fun m hm hmn => (hnot m hm hmn).symm)] at hev
          obtain ⟨b, hb⟩ := h₀ j _ hev
          obtain ⟨a, ha⟩ := hdinr
          rw [ha] at hb; exact Sum.inl_ne_inr hb
        simp only [Str.extend, Set.mem_union, Set.mem_setOf_eq]
        constructor
        · rintro (h | ⟨v', he, hs⟩)
          · exact absurd h h0
          · exact ⟨v', congrArg Prod.snd he, (Formula.sat_agree _ _ _ _ _ (hagree _ hself)).1 hs⟩
        · rintro ⟨v', he, hs⟩
          exact Or.inr ⟨v', by rw [he], (Formula.sat_agree _ _ _ _ _ (hagree _ hself)).2 hs⟩

/-! ### Arities -/

/-- The largest arity of a let of the formula. -/
def _root_.Draft.Formula.letArity : Formula Voc → ℕ
  | .top | .pred _ _ | .eq _ _ => 0
  | .neg φ | .next _ φ | .note _ φ | .ex _ φ | .prev _ φ | .agg _ _ _ _ φ => φ.letArity
  | .and φ ψ | .«until» _ φ ψ | .since _ φ ψ => max φ.letArity ψ.letArity
  | .letin _ xs φ ψ => max xs.length (max φ.letArity ψ.letArity)

theorem termArityOK_embed : ∀ t : Term Voc, t.ArityOK Voc → (Term.embed (L := L) (ιL := ιL) t).ArityOK (Voc.ext L ιL)
  | .var _, _ => by simp only [Term.embed, Term.ArityOK]
  | .const _, _ => by simp only [Term.embed, Term.ArityOK]
  | .app f ts, h => by
    simp only [Term.ArityOK] at h
    simp only [Term.embed, Term.ArityOK, Term.embedList_eq, List.length_map]
    refine ⟨h.1, fun t' ht' => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
    exact termArityOK_embed t (h.2 t ht)

theorem termsArityOK_embed {ts : List (Term Voc)} (h : ∀ t ∈ ts, t.ArityOK Voc) :
    ∀ t ∈ Term.embedList (L := L) (ιL := ιL) ts, t.ArityOK (Voc.ext L ιL) := by
  rw [Term.embedList_eq]
  intro t' ht'
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
  exact termArityOK_embed t (h t ht)

theorem predDisj_arity {ts : List (Term (Voc.ext L ιL))} (hts : ∀ t ∈ ts, t.ArityOK (Voc.ext L ιL)) :
    ∀ {ns : List (Voc.ext L ιL).ℰ}, (∀ n ∈ ns, ts.length = (Voc.ext L ιL).ι n) → (predDisj ns ts).ArityOK (Voc.ext L ιL)
  | [], _ => trivial
  | n :: ns, h => ⟨⟨h n (List.mem_cons_self ..), hts⟩, predDisj_arity hts fun m hm => h m (List.mem_cons_of_mem _ hm)⟩

/-- Every let has as many parameters as its name's arity says, and its body applies every name to as many arguments. -/
def LetsArity (Ls : List (LetDef (Voc.ext L ιL))) : Prop :=
  ∀ d ∈ Ls, d.xs.length = (Voc.ext L ιL).ι d.e ∧ d.φ.ArityOK (Voc.ext L ιL)

theorem emit_arity {U : Set Voc.𝕍} {A : ℕ} (hU : U.Finite) (hUA : U.ncard < A) (hA : ∀ k a, a < A → ιL (nm k a) = a)
    {β : Formula (Voc.ext L ιL)} (hβ : β.fv ⊆ U) (ha : β.ArityOK (Voc.ext L ιL)) {Ls : List (LetDef (Voc.ext L ιL))}
    (h : LetsArity Ls) : LetsArity (emit nm β Ls).2 ∧ (emit nm β Ls).1.ArityOK (Voc.ext L ιL) := by
  have hl : β.fvList.length = ιL (nm Ls.length β.fvList.length) := by
    refine (hA _ _ ?_).symm
    rw [Formula.length_fvList]
    exact lt_of_le_of_lt (Set.ncard_le_ncard hβ hU) hUA
  refine ⟨fun d hd => ?_, ?_, fun t ht => ?_⟩
  · rcases List.mem_append.1 hd with hd | hd
    · exact h d hd
    · rw [List.mem_singleton.1 hd]; exact ⟨hl, ha⟩
  · rw [List.length_map]; exact hl
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 ht
    simp only [Term.ArityOK]

theorem norm_arity {U : Set Voc.𝕍} {A : ℕ} (hU : U.Finite) (hUA : U.ncard < A) (hA : ∀ k a, a < A → ιL (nm k a) = a)
    (φ : Formula Voc) : φ.ArityOK Voc → φ.allV ⊆ U → φ.letArity < A → ∀ ρ (Ls : List (LetDef (Voc.ext L ιL))),
      (∀ e, ∀ f ∈ ρ e, ιL f = Voc.ι e) → LetsArity Ls →
      LetsArity (norm nm ρ φ Ls).2 ∧ (norm nm ρ φ Ls).1.ArityOK (Voc.ext L ιL) := by
  induction φ with
  | top => intro _ _ _ ρ Ls _ h; exact ⟨h, trivial⟩
  | eq t c => intro ha _ _ ρ Ls _ h; exact ⟨h, termArityOK_embed t ha⟩
  | pred e ts =>
    intro ha _ _ ρ Ls hρ h
    refine ⟨h, predDisj_arity (termsArityOK_embed ha.2) fun n hn => ?_⟩
    rw [Term.embedList_eq, List.length_map, ha.1]
    rcases List.mem_cons.1 hn with rfl | hn
    · rfl
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hn
      exact (hρ e f hf).symm
  | neg φ ih | next _ φ ih | note _ φ ih => intro ha hu hl ρ Ls hρ h; exact ih ha hu hl ρ Ls hρ h
  | and φ ψ ih₁ ih₂ | «until» _ φ ψ ih₁ ih₂ =>
    intro ha hu hl ρ Ls hρ h
    obtain ⟨h₁, a₁⟩ := ih₁ ha.1 (Set.subset_union_left.trans hu) (lt_of_le_of_lt (le_max_left _ _) hl) ρ Ls hρ h
    obtain ⟨h₂, a₂⟩ := ih₂ ha.2 (Set.subset_union_right.trans hu) (lt_of_le_of_lt (le_max_right _ _) hl) ρ _ hρ h₁
    exact ⟨h₂, a₁, a₂⟩
  | ex x φ ih =>
    intro ha hu hl ρ Ls hρ h
    obtain ⟨h₁, a₁⟩ := ih ha (Set.subset_union_right.trans hu) hl ρ Ls hρ h
    simp only [norm]
    split_ifs
    · exact ⟨h₁, a₁⟩
    · refine emit_arity nm hU hUA hA (β := .ex x (norm nm ρ φ Ls).1) ?_ a₁ h₁
      show (norm nm ρ φ Ls).1.fv \ {x} ⊆ U
      rw [norm_fv]; exact Set.subset_union_left.trans hu
  | prev I φ ih =>
    intro ha hu hl ρ Ls hρ h
    obtain ⟨h₁, a₁⟩ := ih ha hu hl ρ Ls hρ h
    refine emit_arity nm hU hUA hA (β := .prev I (norm nm ρ φ Ls).1) ?_ a₁ h₁
    show (norm nm ρ φ Ls).1.fv ⊆ U
    rw [norm_fv]; exact (Formula.fv_sub_allV φ).trans hu
  | agg ys ω ss gs φ ih =>
    intro ha hu hl ρ Ls hρ h
    obtain ⟨h₁, a₁⟩ := ih ha.2.2 (Set.subset_union_right.trans hu) hl ρ Ls hρ h
    refine emit_arity nm hU hUA hA (β := .agg ys ω (Term.embedList ss) gs (norm nm ρ φ Ls).1)
      (Set.subset_union_left.trans hu) ⟨?_, termsArityOK_embed ha.2.1, a₁⟩ h₁
    rw [Term.embedList_eq, List.length_map]; exact ha.1
  | since I φ ψ ih₁ ih₂ =>
    intro ha hu hl ρ Ls hρ h
    obtain ⟨h₁, a₁⟩ := ih₁ ha.1 (Set.subset_union_left.trans hu) (lt_of_le_of_lt (le_max_left _ _) hl) ρ Ls hρ h
    obtain ⟨h₂, a₂⟩ := ih₂ ha.2 (Set.subset_union_right.trans hu) (lt_of_le_of_lt (le_max_right _ _) hl) ρ _ hρ h₁
    refine emit_arity nm hU hUA hA (β := .since I (norm nm ρ φ Ls).1 (norm nm ρ ψ (norm nm ρ φ Ls).2).1) ?_ ⟨a₁, a₂⟩ h₂
    show (norm nm ρ φ Ls).1.fv ∪ (norm nm ρ ψ (norm nm ρ φ Ls).2).1.fv ⊆ U
    rw [norm_fv, norm_fv]
    exact (Set.union_subset_union (Formula.fv_sub_allV φ) (Formula.fv_sub_allV ψ)).trans hu
  | letin e xs φ ψ ih₁ ih₂ =>
    intro ha hu hl ρ Ls hρ h
    simp only [Formula.letArity, max_lt_iff] at hl
    obtain ⟨h₁, a₁⟩ := ih₁ ha.2.1 (Set.subset_union_left.trans hu) hl.2.1 ρ Ls hρ h
    refine ih₂ ha.2.2 (Set.subset_union_right.trans hu) hl.2.2 _ _ (fun e' f hf => ?_) fun d hd => ?_
    · by_cases he : e' = e
      · subst he
        rw [Function.update_self] at hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact (hA _ _ hl.1).trans ha.1
        · exact hρ e' f hf
      · rw [Function.update_of_ne he] at hf; exact hρ e' f hf
    · rcases List.mem_append.1 hd with hd | hd
      · exact h₁ d hd
      · rw [List.mem_singleton.1 hd]
        exact ⟨(hA _ _ hl.1).symm, a₁⟩

/-- Every let has as many parameters as its name's arity says; without a condition on `φ`. -/
theorem emit_letArity {U : Set Voc.𝕍} {A : ℕ} (hU : U.Finite) (hUA : U.ncard < A) (hA : ∀ k a, a < A → ιL (nm k a) = a)
    {β : Formula (Voc.ext L ιL)} (hβ : β.fv ⊆ U) {Ls : List (LetDef (Voc.ext L ιL))}
    (h : ∀ d ∈ Ls, d.xs.length = (Voc.ext L ιL).ι d.e) :
    ∀ d ∈ (emit nm β Ls).2, d.xs.length = (Voc.ext L ιL).ι d.e := by
  intro d hd
  rcases List.mem_append.1 hd with hd | hd
  · exact h d hd
  · rw [List.mem_singleton.1 hd]
    refine (hA _ _ ?_).symm
    rw [Formula.length_fvList]
    exact lt_of_le_of_lt (Set.ncard_le_ncard hβ hU) hUA

theorem norm_letArity {U : Set Voc.𝕍} {A : ℕ} (hU : U.Finite) (hUA : U.ncard < A) (hA : ∀ k a, a < A → ιL (nm k a) = a)
    (φ : Formula Voc) : φ.allV ⊆ U → φ.letArity < A → ∀ ρ (Ls : List (LetDef (Voc.ext L ιL))),
      (∀ d ∈ Ls, d.xs.length = (Voc.ext L ιL).ι d.e) →
      ∀ d ∈ (norm nm ρ φ Ls).2, d.xs.length = (Voc.ext L ιL).ι d.e := by
  induction φ with
  | top | eq _ _ | pred _ _ => intro _ _ ρ Ls h; exact h
  | neg φ ih | next _ φ ih | note _ φ ih => intro hu hl ρ Ls h; exact ih hu hl ρ Ls h
  | and φ ψ ih₁ ih₂ | «until» _ φ ψ ih₁ ih₂ =>
    intro hu hl ρ Ls h
    exact ih₂ (Set.subset_union_right.trans hu) (lt_of_le_of_lt (le_max_right _ _) hl) ρ _
      (ih₁ (Set.subset_union_left.trans hu) (lt_of_le_of_lt (le_max_left _ _) hl) ρ Ls h)
  | ex x φ ih =>
    intro hu hl ρ Ls h
    have h₁ := ih (Set.subset_union_right.trans hu) hl ρ Ls h
    simp only [norm]
    split_ifs
    · exact h₁
    · refine emit_letArity nm hU hUA hA (β := .ex x (norm nm ρ φ Ls).1) ?_ h₁
      show (norm nm ρ φ Ls).1.fv \ {x} ⊆ U
      rw [norm_fv]; exact Set.subset_union_left.trans hu
  | prev I φ ih =>
    intro hu hl ρ Ls h
    refine emit_letArity nm hU hUA hA (β := .prev I (norm nm ρ φ Ls).1) ?_ (ih hu hl ρ Ls h)
    show (norm nm ρ φ Ls).1.fv ⊆ U
    rw [norm_fv]; exact (Formula.fv_sub_allV φ).trans hu
  | agg ys ω ss gs φ ih =>
    intro hu hl ρ Ls h
    exact emit_letArity nm hU hUA hA (β := .agg ys ω (Term.embedList ss) gs (norm nm ρ φ Ls).1)
      (Set.subset_union_left.trans hu) (ih (Set.subset_union_right.trans hu) hl ρ Ls h)
  | since I φ ψ ih₁ ih₂ =>
    intro hu hl ρ Ls h
    refine emit_letArity nm hU hUA hA (β := .since I (norm nm ρ φ Ls).1 (norm nm ρ ψ (norm nm ρ φ Ls).2).1) ?_
      (ih₂ (Set.subset_union_right.trans hu) (lt_of_le_of_lt (le_max_right _ _) hl) ρ _
        (ih₁ (Set.subset_union_left.trans hu) (lt_of_le_of_lt (le_max_left _ _) hl) ρ Ls h))
    show (norm nm ρ φ Ls).1.fv ∪ (norm nm ρ ψ (norm nm ρ φ Ls).2).1.fv ⊆ U
    rw [norm_fv, norm_fv]
    exact (Set.union_subset_union (Formula.fv_sub_allV φ) (Formula.fv_sub_allV ψ)).trans hu
  | letin e xs φ ψ ih₁ ih₂ =>
    intro hu hl ρ Ls h
    simp only [Formula.letArity, max_lt_iff] at hl
    refine ih₂ (Set.subset_union_right.trans hu) hl.2.2 _ _ fun d hd => ?_
    rcases List.mem_append.1 hd with hd | hd
    · exact ih₁ (Set.subset_union_left.trans hu) hl.2.1 ρ Ls h d hd
    · rw [List.mem_singleton.1 hd]; exact (hA _ _ hl.1).symm

theorem toFormula_arity {W : Vocabulary} (chis : List (Formula W)) : ∀ Ls : List (LetDef W),
    (∀ d ∈ Ls, d.xs.length = W.ι d.e ∧ d.φ.ArityOK W) → (LNF.body ⟨[], chis⟩).ArityOK W → (LNF.toFormula ⟨Ls, chis⟩).ArityOK W
  | [], _, h => h
  | d :: Ls, hL, h => ⟨(hL d (List.mem_cons_self ..)).1, (hL d (List.mem_cons_self ..)).2,
      toFormula_arity chis Ls (fun d' hd' => hL d' (List.mem_cons_of_mem _ hd')) h⟩

end norm

/-! ## Theorem 4.1 -/

/-- **Theorem 4.1**, and if `φ` applies every name to as many arguments as its arity says, so does the let-normal
    form. -/
theorem theorem_4_1_arity (φ : Formula Voc) (hφ : φ.IsMFOTL) :
    ∃ (L : Type) (_ : Finite L) (ιL : L → ℕ) (N : LNF (Voc.ext L ιL)),
      N.Valid ∧ N.FreshLets ∧ N.LetArity ∧ (φ.ArityOK Voc → N.toFormula.ArityOK (Voc.ext L ιL)) ∧
      ∀ σ v i, ((Formula.Always φ).sat σ v i ↔ N.toFormula.sat (Str.embed σ) v i) := by
  classical
  set U := φ.allV
  set A := U.ncard + φ.letArity + 1
  set K := φ.count + 1
  have hA0 : 0 < A := by omega
  have hK0 : 0 < K := by omega
  let nm : ℕ → ℕ → Fin K × Fin A := fun k a => (⟨k % K, Nat.mod_lt _ hK0⟩, ⟨a % A, Nat.mod_lt _ hA0⟩)
  let ιL : Fin K × Fin A → ℕ := fun l => l.2.val
  have hA : ∀ k a, a < A → ιL (nm k a) = a := fun k a ha => Nat.mod_eq_of_lt ha
  let r := norm (ιL := ιL) nm (fun _ => []) φ []
  obtain ⟨new, hnew, hcount⟩ := norm_prefix (ιL := ιL) nm φ (fun _ => []) []
  have hlen : r.2.length ≤ φ.count := by
    show (norm nm (fun _ => []) φ []).2.length ≤ φ.count
    rw [hnew]; simpa using hcount
  obtain ⟨hOK, -⟩ := norm_scope (ιL := ιL) nm φ hφ (fun _ => []) [] (by simp) (by intro k hk; simp at hk)
  have hinj : ∀ k k' a a', k < r.2.length → k' < r.2.length → nm k a = nm k' a' → k = k' := by
    intro k k' a a' hk hk' h
    have := congrArg (fun l => l.1.val) h
    simp only [nm, Nat.mod_eq_of_lt (show k < K by omega), Nat.mod_eq_of_lt (show k' < K by omega)] at this
    exact this
  refine ⟨Fin K × Fin A, inferInstance, ιL, ⟨r.2, [r.1]⟩, ⟨?_, by simp, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    exact (hOK k hk).1
  · intro χ hχ; simp at hχ; subst hχ; exact norm_isChi nm φ hφ _ _
  · intro d hd
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    obtain ⟨-, -, a, ha⟩ := hOK k hk
    exact ⟨_, ha⟩
  · exact norm_letArity (ιL := ιL) nm φ.allV_finite (show U.ncard < A by omega) hA φ le_rfl (by omega)
      (fun _ => []) [] (fun d hd => absurd hd List.not_mem_nil)
  · intro ha
    obtain ⟨h₁, a₁⟩ := norm_arity (ιL := ιL) nm φ.allV_finite (show U.ncard < A by omega) hA φ ha le_rfl (by omega)
      (fun _ => []) [] (fun _ _ hf => absurd hf List.not_mem_nil) (fun d hd => absurd hd List.not_mem_nil)
    exact toFormula_arity _ _ h₁ ⟨trivial, a₁⟩
  · intro σ v i
    set S := applyLets r.2 (Str.embed σ)
    obtain ⟨hτ, hD0, hDef⟩ := applyLets_spec nm r.2 hOK hinj (Str.embed σ)
      (by rintro j ev ⟨ev', -, rfl⟩; exact ⟨_, rfl⟩) r.2.length le_rfl
    rw [List.take_length] at hτ hD0 hDef
    have hD : ∀ d ∈ r.2, LetDefined S d := by
      intro d hd
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
      exact hDef k hk hk
    have hR : Rel (fun _ => []) σ S := by
      refine ⟨hτ.symm, fun j e args => ?_⟩
      simp only [List.map_nil, List.mem_singleton, exists_eq_left]
      refine Iff.trans ?_ (hD0 j (Sum.inl e, args) (fun k hk _ h => by
        obtain ⟨-, -, a, ha'⟩ := hOK k hk
        rw [ha'] at h; exact Sum.inl_ne_inr h)).symm
      constructor
      · exact fun h => ⟨_, h, rfl⟩
      · rintro ⟨⟨e', a'⟩, h, he⟩
        obtain ⟨he, rfl⟩ := Prod.mk.inj he
        rw [Sum.inl_injective he]; exact h
    have hsem := fun j => norm_sem (ιL := ιL) nm φ (fun _ => []) [] S σ hD hR v j
    rw [toFormula_sat]
    show (Formula.Always φ).sat σ v i ↔ (Formula.Always r.1).sat S v i
    simp only [Formula.Always, Formula.always, Formula.eventually, Formula.sat]
    rw [hτ]
    refine not_congr (exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => ?_)
    exact and_congr (not_congr (hsem j)) Iff.rfl

theorem theorem_4_1 : Theorem_4_1 Voc := fun φ hφ => by
  obtain ⟨L, hL, ιL, N, h₁, h₂, h₄, -, h₃⟩ := theorem_4_1_arity φ hφ
  exact ⟨L, hL, ιL, N, h₁, h₂, h₄, h₃⟩

end Paper
