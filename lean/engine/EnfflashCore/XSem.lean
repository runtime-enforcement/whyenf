/-
  What a filter let contains. In OneEF (`../../trusted/Ef/Algorithm2.lean`, departure E2) it is `rows R c x̄ x̄`: the rows of
  the valuations of its clause that also give its parameters `x̄` values. The engine only tests a filter let on rows that it
  knows: it starts from the valuation that gives the row to `x̄`, and looks for an extension for which the clause holds
  (`satFrom`). Both are the same (`rows_params`).
-/
import trusted.Ef.Algorithm2

namespace EnfflashCore
open Draft (Vocabulary Interpretation Val Clause Col)

variable {Voc : Vocabulary}

/-- The clause `c` holds for some extension of the valuation `E`. -/
def satFrom (R : Interpretation Voc) (E : Val Voc) (c : Clause Voc.toNames) : Prop :=
  ∃ u ∈ c.sem R E.dom, ∀ x d, E x = some d → u x = some d

/-- `E` gives the values `r` to the variables `xs`, and to no other variable. -/
def Gives (xs : List Voc.𝕍) (r : List Voc.𝔻) (E : Val Voc) : Prop :=
  xs.map E = r.map some ∧ ∀ x, E x ≠ none → x ∈ xs

theorem mapM_eq_some {xs : List Voc.𝕍} {v : Val Voc} {r : List Voc.𝔻} :
    xs.mapM v = some r ↔ xs.map v = r.map some := by
  induction xs generalizing r with
  | nil => cases r <;> simp
  | cons x xs ih =>
    cases r with
    | nil => cases h : v x <;> cases h' : xs.mapM v <;> simp [h, h']
    | cons d r =>
      simp only [List.mapM_cons, List.map_cons, List.cons.injEq, ← ih]
      cases h : v x <;> cases h' : xs.mapM v <;> simp

theorem Gives.dom {xs : List Voc.𝕍} {r : List Voc.𝔻} {E : Val Voc} (h : Gives xs r E) : E.dom = {x | x ∈ xs} := by
  ext x
  refine ⟨fun hx => h.2 x (Option.isSome_iff_ne_none.1 hx), fun hx => ?_⟩
  have : E x ∈ r.map some := h.1 ▸ List.mem_map_of_mem hx
  obtain ⟨d, _, hd⟩ := List.mem_map.1 this
  show (E x).isSome
  rw [← hd]; rfl

open Classical in
/-- **The rows of a filter let** with the parameters `xs` and the clause `c`, for any `c`. -/
theorem rows_params (R : Interpretation Voc) (c : Clause Voc.toNames) (xs : List Voc.𝕍) :
    Draft.rows R c xs {x | x ∈ xs} = {r | ∃ E, Gives xs r E ∧ satFrom R E c} := by
  ext r
  constructor
  · rintro ⟨v, hv, hr⟩
    have hr := mapM_eq_some.1 hr
    let E : Val Voc := fun x => if x ∈ xs then v x else none
    have hE : Gives xs r E := by
      refine ⟨?_, fun x hx => ?_⟩
      · rw [← hr]; exact List.map_congr_left fun x hx => if_pos hx
      · by_contra h; exact hx (if_neg h)
    refine ⟨E, hE, v, hE.dom ▸ hv, fun x d h => ?_⟩
    by_cases hx : x ∈ xs
    · rwa [show E x = v x from if_pos hx] at h
    · rw [show E x = none from if_neg hx] at h; cases h
  · rintro ⟨E, hE, u, hu, he⟩
    refine ⟨u, hE.dom ▸ hu, mapM_eq_some.2 ?_⟩
    rw [← hE.1]
    refine List.map_congr_left fun x hx => ?_
    have : x ∈ E.dom := hE.dom ▸ hx
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 this
    rw [hd, he x d hd]

/-- What `Eval` gives for a filter let. -/
theorem eval_filter_let (ℓ : Option Draft.Label) (p : Voc.ℰ) (cols : List (Col Voc.toNames)) (c : Clause Voc.toNames)
    (R : Interpretation Voc) (T : Draft.Tables Voc) (τ : ℕ) :
    Draft.Eval (.let_ ℓ true p cols c) R T τ = {r | ∃ E, Gives (cols.map Col.var) r E ∧ satFrom R E c} := by
  rw [← rows_params]; rfl

end EnfflashCore
