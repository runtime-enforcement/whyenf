/-
  An addition to the semantics of EF (`Paper.EFSemantics`): what filter lets contain.

  In the paper, a let contains the rows `v↾x̄` of the valuations `v` of its clause, as these
  are found without any variable having a value.  A filter let is only tested on rows that
  the engine knows, and the compiler gives it guards that bind some of its parameters only,
  or none (as in `filter let P(x) := { q(y) if x = y + 1 }`): it contains the rows `r` such
  that its clause holds for some extension of the valuation that gives `r` to `x̄`.  For the
  filter lets whose guards bind all parameters, or that have no guards and whose filter has
  exactly the parameters as variables, both agree (`filterRows_eq_rows` in `Support`).
-/
import Paper.EFSemantics

namespace EnfflashCore
open Paper

variable {Voc : Vocabulary}

/-- The clause `c` holds for some extension of the valuation `E`. -/
def satFrom (R : Interpretation Voc) (E : Val Voc) : Clause Voc → Prop
  | .guarded π φ => ∃ κ ∈ π.toList, ∃ u ∈ join {E} (κ.sem R), ∀ f ∈ φ, f.holds R u
  | .filter φ => φ.holds R E

/-- `E` gives the values `r` to the variables `xs`, and to no other variable. -/
def Gives (xs : List Voc.𝕍) (r : List Voc.𝔻) (E : Val Voc) : Prop :=
  xs.map E = r.map some ∧ ∀ x, E x ≠ none → x ∈ xs

/-- The rows of the filter let with the parameters `xs` and the clause `c`. -/
def filterRows (R : Interpretation Voc) (c : Clause Voc) (xs : List Voc.𝕍) : Set (List Voc.𝔻) :=
  {r | ∃ E, Gives xs r E ∧ satFrom R E c}

/-- `Eval`, with filter lets as above. -/
def XEval (d : Item Voc) (R : Interpretation Voc) (T : Tables Voc) (τ : ℕ) : Set (List Voc.𝔻) :=
  match d with
  | .let_ _ true _ cols c => filterRows R c (cols.map Col.name)
  | d => Eval d R T τ

open Classical in
/-- `Interp`, with `XEval`. -/
def XInterp (P : Program Voc) (𝒮 : WorkingSet Voc) : Interpretation Voc :=
  let R₀ : Interpretation Voc := fun p => {r | (p, r) ∈ (𝒮.D \ 𝒮.S) ∪ 𝒮.C}
  P.defs.foldl (fun R d => Function.update R d.1 (XEval d.2 R 𝒮.T 𝒮.τ)) R₀

theorem xeval_of_ne {d : Item Voc} (h : ∀ ℓ p cols c, d ≠ .let_ ℓ true p cols c)
    (R : Interpretation Voc) (T : Tables Voc) (τ : ℕ) : XEval d R T τ = Eval d R T τ := by
  unfold XEval
  split
  · next ℓ p cols c => exact absurd rfl (h ℓ p cols c)
  · rfl

open Classical in
/-- `updTable`, with `XInterp`. -/
def XupdTable (P : Program Voc) (τ : ℕ) (D C S : Set (REv Voc)) (T : Tables Voc) : Item Voc → Tables Voc
  | .table _ false p cols _ a r =>
    let R := XInterp P ⟨T, τ, D, C, S⟩
    let xs := cols.map Col.name
    Function.update T p
      ((T p \ {tr | ∃ rr, (match r with | some r => rr ∈ rows R r xs | none => False) ∧
          tr.2 = rr}) ∪
        {tr | tr.1 = τ ∧ tr.2 ∈ rows R a xs})
  | _ => T

open Classical in
/-- `updLagged`, with `XInterp`. -/
def XupdLagged (P : Program Voc) (τ : ℕ) (D C S : Set (REv Voc)) (T : Tables Voc)
    (TT : Tables Voc × Tables Voc) : Item Voc → Tables Voc × Tables Voc
  | .table _ true p cols _ c _ =>
    let R := XInterp P ⟨T, τ, D, C, S⟩
    let TN := Function.update TT.2 p {tr | tr.1 = τ ∧ tr.2 ∈ rows R c (cols.map Col.name)}
    (Function.update TT.1 p (TN p), TN)
  | _ => TT

open Classical in
/-- If filter lets have the same rows in both, `XInterp` is `Interp`. -/
theorem xinterp_eq (P : Program Voc)
    (h : ∀ q ℓ p cols c, (q, Item.let_ ℓ true p cols c) ∈ P.defs → ∀ R,
      filterRows R c (cols.map Col.name) = rows R c (cols.map Col.name))
    (𝒮 : WorkingSet Voc) : XInterp P 𝒮 = Interp P 𝒮 := by
  unfold XInterp Interp
  simp only
  have key : ∀ (ds : List (Voc.ℰ × Item Voc)), (∀ x ∈ ds, x ∈ P.defs) → ∀ R₀ : Interpretation Voc,
      ds.foldl (fun R d => Function.update R d.1 (XEval d.2 R 𝒮.T 𝒮.τ)) R₀ =
      ds.foldl (fun R d => Function.update R d.1 (Eval d.2 R 𝒮.T 𝒮.τ)) R₀ := by
    intro ds
    induction ds with
    | nil => intro _ _; rfl
    | cons d ds ih =>
      intro hd R₀
      simp only [List.foldl_cons]
      have e : XEval d.2 R₀ 𝒮.T 𝒮.τ = Eval d.2 R₀ 𝒮.T 𝒮.τ := by
        obtain ⟨q, it⟩ := d
        have hm : (q, it) ∈ P.defs := hd _ List.mem_cons_self
        cases it with
        | let_ ℓ f p cols c =>
          cases f with
          | true => exact h q ℓ p cols c hm R₀
          | false => rfl
        | _ => rfl
      rw [e]
      exact ih (fun x hx => hd x (List.mem_cons_of_mem _ hx)) _
  exact key P.defs (fun _ h => h) _

open Classical in
theorem xupdTable_eq (P : Program Voc)
    (h : ∀ q ℓ p cols c, (q, Item.let_ ℓ true p cols c) ∈ P.defs → ∀ R,
      filterRows R c (cols.map Col.name) = rows R c (cols.map Col.name))
    (τ : ℕ) (D C S : Set (REv Voc)) : XupdTable P τ D C S = updTable P τ D C S := by
  funext T it
  cases it with
  | table ℓ lagged p cols w a r =>
    cases lagged with
    | false => (simp only [XupdTable, updTable, xinterp_eq P h]) <;> rfl
    | true => rfl
  | _ => rfl

open Classical in
theorem xupdLagged_eq (P : Program Voc)
    (h : ∀ q ℓ p cols c, (q, Item.let_ ℓ true p cols c) ∈ P.defs → ∀ R,
      filterRows R c (cols.map Col.name) = rows R c (cols.map Col.name))
    (τ : ℕ) (D C S : Set (REv Voc)) : XupdLagged P τ D C S = updLagged P τ D C S := by
  funext T TT it
  cases it with
  | table ℓ lagged p cols w a r =>
    cases lagged with
    | true => (simp only [XupdLagged, updLagged, xinterp_eq P h]) <;> rfl
    | false => rfl
  | _ => rfl

end EnfflashCore
