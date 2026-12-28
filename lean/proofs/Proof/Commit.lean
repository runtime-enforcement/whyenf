/-
  Finitely many values across time-points, part 1: the commit of the tables at the end of a
  time-point keeps finitely many values, if the tables, the events given and the events
  caused or suppressed had finitely many.
-/
import Proof.Ends

namespace EnfflashVerified.Fin
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace runA)
open Paper (StabOrder Stable ValsIn ValsIn_mono ValsIn_finite Wb Wb_base Wb_mono Wb_down Wb_Φ Wb_finite)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

/-- The values of the tables. -/
def tvals (T : Tables Voc) : Set Voc.𝔻 := {d | ∃ q t row, (t, row) ∈ T q ∧ d ∈ row}

/-- A lagged table's clause: its guards read `N`, with constants in `B`, and bind the variables of its filter; without guards, no
    columns. -/
def LagOk (N : Set Voc.ℰ) (B : Set Voc.𝔻) (c : Clause Voc.toNames) (cols : List (Col Voc.toNames)) : Prop :=
  match c with
  | .guarded π φ => ∀ κ ∈ π.toList, GuardIn N κ ∧ guardConsts κ ⊆ B ∧ ∀ f ∈ φ, f.fv ⊆ guardVars κ
  | .filter _ => cols = []

theorem proj_mem {v : Val Voc} {xs : List Voc.𝕍} {r : List Voc.𝔻} (h : xs.mapM v = some r)
    {d : Voc.𝔻} (hd : d ∈ r) : ∃ x ∈ xs, v x = some d := by
  rw [proj_eval] at h
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hd
  obtain ⟨t, ht, he⟩ := evalList_get h j d hj
  simp only [List.getElem?_map, Option.map_eq_some_iff] at ht
  obtain ⟨x, hx, rfl⟩ := ht
  rw [eval?_var] at he
  exact ⟨x, List.mem_of_getElem? hx, he⟩

theorem defs_mem {P : Program Voc.toNames} {it : Item Voc.toNames} (hit : it ∈ P.items) {p : Voc.ℰ}
    (hp : it.defName? = some p) : (p, it) ∈ defsOf P := by
  simp only [defsOf, List.mem_filterMap, Option.map_eq_some_iff]
  exact ⟨it, hit, p, hp, rfl⟩

section
variable (P : XProgram Voc) (O : StabOrder Voc) (stab : Set Voc.𝔽) (hstab : ∀ f ∈ stab, Stable O f)
  (tms : List (Term Voc.toNames)) (ags : List (Voc.Ω × ℕ × List (Term Voc.toNames))) (doms : List (Set Voc.𝕍))
  (hdoms : ∀ F ∈ doms, F.Finite) (N : Set Voc.ℰ) (lvl : Voc.ℰ × ℕ → ℕ) (M : ℕ)
  (hM : ∀ q, lvl q ≤ M) (B₀ : Set Voc.𝔻)
  (hdefs : ∀ B, B₀ ⊆ B → ∀ d ∈ (defsOf P.prog), DefFlows N stab lvl B tms ags doms d.2)
  (hlag : ∀ B, B₀ ⊆ B → ∀ ℓ p cols w c r, Item.table ℓ true p cols w c r ∈ P.prog.items →
    LagOk N B c cols)
  (τ : ℕ) (D C S : Set (REv Voc))

include hdoms in
theorem W_finite (B : Set Voc.𝔻) (hB : B.Finite) : (W O tms ags doms B M).Finite :=
  Wb_finite O _ _ (hB.union (Φ_finite tms ags doms hdoms hB))
    (fun X hX => Φ_finite tms ags doms hdoms hX) M

include hstab hM hdefs in
/-- The rows that the clause of a table adds have values bounded by `W B M`. -/
theorem table_rows (B : Set Voc.𝔻) (hB0 : B₀ ⊆ B) (T : Tables Voc) (hT : tvals T ⊆ B)
    (hD : ∀ e ∈ D, e.1 ∈ N → ∀ d ∈ e.2, d ∈ B) (hC : ∀ e ∈ C, ∀ d ∈ e.2, d ∈ B)
    {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc.toNames)} {w : Option (ℕ × Option ℕ)} {a : Clause Voc.toNames}
    {r : Option (Clause Voc.toNames)} (hit : Item.table ℓ false p cols w a r ∈ P.prog.items) :
    ∀ row ∈ rows (Interp P.prog ⟨T, τ, D, C, S⟩) a (cols.map Col.var), ∀ d ∈ row,
      d ∈ W O tms ags doms B M := by
  have hR := interp_bound P O stab hstab tms ags doms B T τ D C S hD
    (fun q t row h d hd => hT ⟨q, t, row, h, hd⟩)
    (fun e he j d hd => base_W O tms ags doms B _ (hC e he d (List.mem_of_getElem? hd)))
    (hdefs B hB0)
  have hfl := hdefs B hB0 _ (defs_mem hit rfl)
  rintro row ⟨v, hv, hproj⟩ d hd
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hd
  rw [proj_eval] at hproj
  have := clause_vals O stab hstab tms ags doms B hR a p _ hfl.1 hfl.2.1
    (fun t ht => ⟨hfl.2.2 t ht, by rw [colTerms_consts cols t ht]; exact Set.empty_subset _, colTerms_arity cols t ht⟩) v hv _ hproj j d hj
  exact Wb_mono O _ _ (hM _) this

include hstab hM hdefs hlag in
/-- The rows of a lagged table have values in `B ∪ W B M`. -/
theorem lagged_rows (B : Set Voc.𝔻) (hB0 : B₀ ⊆ B) (T : Tables Voc) (hT : tvals T ⊆ B)
    (hD : ∀ e ∈ D, e.1 ∈ N → ∀ d ∈ e.2, d ∈ B) (hC : ∀ e ∈ C, ∀ d ∈ e.2, d ∈ B)
    {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc.toNames)} {w : Option (ℕ × Option ℕ)} {c : Clause Voc.toNames}
    {r : Option (Clause Voc.toNames)} (hit : Item.table ℓ true p cols w c r ∈ P.prog.items) :
    ∀ row ∈ rows (Interp P.prog ⟨T, τ, D, C, S⟩) c (cols.map Col.var), ∀ d ∈ row,
      d ∈ B ∪ W O tms ags doms B M := by
  have hR := interp_bound P O stab hstab tms ags doms B T τ D C S hD
    (fun q t row h d hd => hT ⟨q, t, row, h, hd⟩)
    (fun e he j d hd => base_W O tms ags doms B _ (hC e he d (List.mem_of_getElem? hd)))
    (hdefs B hB0)
  have hl := hlag B hB0 ℓ p cols w c r hit
  rintro row ⟨v, hv, hproj⟩ d hd
  obtain ⟨x, hx, hxd⟩ := proj_mem hproj hd
  cases c with
  | guarded π φs =>
    obtain ⟨κ, hκ, hdom, hvκ⟩ := sem_dom hv fun κ hκ => (hl κ hκ).2.2
    have hxg : x ∈ guardVars κ := by rw [← hdom]; show (v x).isSome; rw [hxd]; rfl
    rcases guard_prop hR κ (hl κ hκ).1 v hvκ x hxg d hxd with ⟨q, i, _, hq⟩ | hc
    · exact Or.inr (Wb_mono O _ _ (hM _) hq)
    · exact Or.inl ((hl κ hκ).2.1 hc)
  | filter φ =>
    simp only [LagOk] at hl
    subst hl
    cases hx

open Classical in
theorem tvals_update (T : Tables Voc) (p : Voc.ℰ) (A : Set (ℕ × List Voc.𝔻)) {X : Set Voc.𝔻}
    (hT : tvals T ⊆ X) (hA : ∀ tr ∈ A, ∀ d ∈ tr.2, d ∈ X) : tvals (Function.update T p A) ⊆ X := by
  rintro d ⟨q, t, row, h, hd⟩
  by_cases hq : q = p
  · subst hq; rw [Function.update_self] at h; exact hA _ h d hd
  · rw [Function.update_of_ne hq] at h; exact hT ⟨q, t, row, h, hd⟩

include hstab hM hdefs hdoms in
theorem updTable_fold : ∀ (its : List (Item Voc.toNames)), (∀ it ∈ its, it ∈ P.prog.items) →
    ∀ (B : Set Voc.𝔻) (T : Tables Voc), B.Finite → B₀ ⊆ B → tvals T ⊆ B →
      (∀ e ∈ D, e.1 ∈ N → ∀ d ∈ e.2, d ∈ B) → (∀ e ∈ C, ∀ d ∈ e.2, d ∈ B) →
      ∃ B', B ⊆ B' ∧ B'.Finite ∧ tvals (its.foldl (updTable P.prog τ D C S) T) ⊆ B'
  | [], _, B, T, hB, _, hT, _, _ => ⟨B, le_rfl, hB, hT⟩
  | it :: its, hits, B, T, hB, hB0, hT, hD, hC => by
    have hit := hits it List.mem_cons_self
    set B₁ := B ∪ W O tms ags doms B M
    have hB₁ : B₁.Finite := hB.union (W_finite O tms ags doms hdoms M B hB)
    have hT₁ : tvals (updTable P.prog τ D C S T it) ⊆ B₁ := by
      cases it with
      | table ℓ lag p cols w a r =>
        cases lag with
        | false =>
          simp only [updTable]
          refine tvals_update T p _ (hT.trans Set.subset_union_left) ?_
          rintro tr (⟨htr, _⟩ | ⟨_, htr⟩) d hd
          · exact Or.inl (hT ⟨p, tr.1, tr.2, htr, hd⟩)
          · exact Or.inr (table_rows P O stab hstab tms ags doms N lvl M hM B₀ hdefs τ D C S B hB0 T hT
              hD hC hit _ htr d hd)
        | true => exact hT.trans Set.subset_union_left
      | _ => exact hT.trans Set.subset_union_left
    obtain ⟨B', h1, h2, h3⟩ := updTable_fold its (fun i h => hits i (List.mem_cons_of_mem _ h)) B₁ _ hB₁
      (hB0.trans Set.subset_union_left) hT₁ (fun e he hn d hd => Or.inl (hD e he hn d hd))
      (fun e he d hd => Or.inl (hC e he d hd))
    exact ⟨B', Set.subset_union_left.trans h1, h2, h3⟩

include hstab hM hdefs hlag in
theorem updNext_fold (B : Set Voc.𝔻) (hB0 : B₀ ⊆ B) (T : Tables Voc) (hT : tvals T ⊆ B)
    (hD : ∀ e ∈ D, e.1 ∈ N → ∀ d ∈ e.2, d ∈ B) (hC : ∀ e ∈ C, ∀ d ∈ e.2, d ∈ B) :
    ∀ (its : List (Item Voc.toNames)), (∀ it ∈ its, it ∈ P.prog.items) → ∀ TN : Tables Voc,
      tvals TN ⊆ B ∪ W O tms ags doms B M →
      tvals (its.foldl (updNext P.prog τ D C S T) TN) ⊆ B ∪ W O tms ags doms B M
  | [], _, _, h => h
  | it :: its, hits, TN, h => by
    have hit := hits it List.mem_cons_self
    refine updNext_fold B hB0 T hT hD hC its (fun i h => hits i (List.mem_cons_of_mem _ h)) _ ?_
    cases it with
    | table ℓ lag p cols w c r =>
      cases lag with
      | false => exact h
      | true =>
        refine tvals_update _ p _ h ?_
        rintro tr ⟨_, htr⟩ d hd
        exact lagged_rows P O stab hstab tms ags doms N lvl M hM B₀ hdefs hlag τ D C S B hB0 T hT hD hC
          hit _ htr d hd
    | _ => exact h

omit hdoms hdefs hlag in
theorem putLagged_fold {X : Set Voc.𝔻} (TN : Tables Voc) (hTN : tvals TN ⊆ X) :
    ∀ (its : List (Item Voc.toNames)) (T : Tables Voc), tvals T ⊆ X → tvals (its.foldl (putLagged TN) T) ⊆ X
  | [], _, h => h
  | it :: its, T, h => by
    refine putLagged_fold TN hTN its _ ?_
    cases it with
    | table ℓ lag p cols w c r =>
      cases lag with
      | false => exact h
      | true => exact tvals_update _ p _ h fun tr htr d hd => hTN ⟨p, tr.1, tr.2, htr, hd⟩
    | _ => exact h

include hstab hM hdefs hlag hdoms in
/-- **The commit keeps finitely many values.** -/
theorem commit_vals (B : Set Voc.𝔻) (hB : B.Finite) (hB0 : B₀ ⊆ B) (T : Tables Voc) (hT : tvals T ⊆ B)
    (hD : ∀ e ∈ D, e.1 ∈ N → ∀ d ∈ e.2, d ∈ B) (hC : ∀ e ∈ C, ∀ d ∈ e.2, d ∈ B) :
    ∃ B', B ⊆ B' ∧ B'.Finite ∧ tvals (Ext.commit P T τ D C S) ⊆ B' := by
  obtain ⟨B₁, h01, hB₁, hT₁⟩ := updTable_fold P O stab hstab tms ags doms hdoms N lvl M hM B₀ hdefs τ D C S
    P.prog.items (fun _ h => h) B T hB hB0 hT hD hC
  refine ⟨B₁ ∪ W O tms ags doms B₁ M, h01.trans Set.subset_union_left,
    hB₁.union (W_finite O tms ags doms hdoms M B₁ hB₁), ?_⟩
  refine putLagged_fold _ ?_ _ _ (hT₁.trans Set.subset_union_left)
  exact updNext_fold P O stab hstab tms ags doms N lvl M hM B₀ hdefs hlag τ D C S B₁ (hB0.trans h01) _ hT₁
    (fun e he hn d hd => h01 (hD e he hn d hd)) (fun e he d hd => h01 (hC e he d hd)) P.prog.items
    (fun _ h => h) _ (by rintro d ⟨q, t, row, h, hd⟩; cases h)

end

end EnfflashVerified.Fin
