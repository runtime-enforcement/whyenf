/-
  Finitely many values across time-points, part 1: the commit of the tables at the end of a
  time-point keeps finitely many values, if the tables, the events given and the events
  caused or suppressed had finitely many.
-/
import Proof.Ends

namespace EnfflashVerified.Fin
open Paper EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}

/-- The values of the tables. -/
def tvals (T : Tables Voc) : Set Voc.𝔻 := {d | ∃ q t row, (t, row) ∈ T q ∧ d ∈ row}

/-- A lagged table's clause: its guards read `N`, with constants in `B`; without guards, no
    columns. -/
def LagOk (N : Set Voc.ℰ) (B : Set Voc.𝔻) (c : Clause Voc) (cols : List (Col Voc)) : Prop :=
  match c with
  | .guarded π _ => ∀ κ ∈ π.toList, GuardIn N κ ∧ guardConsts κ ⊆ B
  | .filter _ => cols = []

theorem proj_mem {v : Val Voc} {xs : List Voc.𝕍} {r : List Voc.𝔻} (h : v.proj xs = some r)
    {d : Voc.𝔻} (hd : d ∈ r) : ∃ x ∈ xs, v x = some d := by
  rw [proj_eval] at h
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hd
  obtain ⟨t, ht, he⟩ := evalList_get h j d hj
  simp only [List.getElem?_map, Option.map_eq_some_iff] at ht
  obtain ⟨x, hx, rfl⟩ := ht
  exact ⟨x, List.mem_of_getElem? hx, he⟩

theorem defs_mem {P : Program Voc} {it : Item Voc} (hit : it ∈ P.items) {p : Voc.ℰ}
    (hp : it.defName? = some p) : (p, it) ∈ P.defs := by
  simp only [Program.defs, List.mem_filterMap, Option.map_eq_some_iff]
  exact ⟨it, hit, p, hp, rfl⟩

section
variable (P : XProgram Voc) (O : StabOrder Voc) (stab : Set Voc.𝔽) (hstab : ∀ f ∈ stab, Stable O f)
  (tms : List (Term Voc)) (ags : List (Voc.Ω × List (Term Voc))) (doms : List (Set Voc.𝕍))
  (hdoms : ∀ F ∈ doms, F.Finite) (N : Set Voc.ℰ) (lvl : Voc.ℰ × ℕ → ℕ) (M : ℕ)
  (hM : ∀ q, lvl q ≤ M) (B₀ : Set Voc.𝔻)
  (hdefs : ∀ B, B₀ ⊆ B → ∀ d ∈ P.prog.defs, DefFlows N stab lvl B tms ags doms d.2)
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
    {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc)} {w : Option (ℕ × ℕ∞)} {a : Clause Voc}
    {r : Option (Clause Voc)} (hit : Item.table ℓ false p cols w a r ∈ P.prog.items) :
    ∀ row ∈ rows (XInterp P.prog ⟨T, τ, D, C, S⟩) a (cols.map Col.name), ∀ d ∈ row,
      d ∈ W O tms ags doms B M := by
  have hR := xinterp_bound P O stab hstab tms ags doms B T τ D C S hD
    (fun q t row h d hd => hT ⟨q, t, row, h, hd⟩)
    (fun e he j d hd => base_W O tms ags doms B _ (hC e he d (List.mem_of_getElem? hd)))
    (hdefs B hB0)
  have hfl := hdefs B hB0 _ (defs_mem hit rfl)
  rintro row ⟨v, hv, hproj⟩ d hd
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hd
  rw [proj_eval] at hproj
  have := clause_vals O stab hstab tms ags doms B hR a p _ hfl.1 hfl.2.1
    (fun t ht => ⟨hfl.2.2 t ht, by rw [colTerms_consts cols t ht]; exact Set.empty_subset _⟩) v hv _ hproj j d hj
  exact Wb_mono O _ _ (hM _) this

include hstab hM hdefs hlag in
/-- The rows of a lagged table have values in `B ∪ W B M`. -/
theorem lagged_rows (B : Set Voc.𝔻) (hB0 : B₀ ⊆ B) (T : Tables Voc) (hT : tvals T ⊆ B)
    (hD : ∀ e ∈ D, e.1 ∈ N → ∀ d ∈ e.2, d ∈ B) (hC : ∀ e ∈ C, ∀ d ∈ e.2, d ∈ B)
    {ℓ : Option Label} {p : Voc.ℰ} {cols : List (Col Voc)} {w : Option (ℕ × ℕ∞)} {c : Clause Voc}
    {r : Option (Clause Voc)} (hit : Item.table ℓ true p cols w c r ∈ P.prog.items) :
    ∀ row ∈ rows (XInterp P.prog ⟨T, τ, D, C, S⟩) c (cols.map Col.name), ∀ d ∈ row,
      d ∈ B ∪ W O tms ags doms B M := by
  have hR := xinterp_bound P O stab hstab tms ags doms B T τ D C S hD
    (fun q t row h d hd => hT ⟨q, t, row, h, hd⟩)
    (fun e he j d hd => base_W O tms ags doms B _ (hC e he d (List.mem_of_getElem? hd)))
    (hdefs B hB0)
  have hl := hlag B hB0 ℓ p cols w c r hit
  rintro row ⟨v, hv, hproj⟩ d hd
  obtain ⟨x, hx, hxd⟩ := proj_mem hproj hd
  cases c with
  | guarded π φs =>
    obtain ⟨⟨κ, hκ, hvκ⟩, _⟩ := hv
    rcases guard_prop hR κ (hl κ hκ).1 v hvκ x d hxd with ⟨q, i, _, hq⟩ | hc
    · exact Or.inr (Wb_mono O _ _ (hM _) hq)
    · exact Or.inl ((hl κ hκ).2 hc)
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
theorem updTable_fold : ∀ (its : List (Item Voc)), (∀ it ∈ its, it ∈ P.prog.items) →
    ∀ (B : Set Voc.𝔻) (T : Tables Voc), B.Finite → B₀ ⊆ B → tvals T ⊆ B →
      (∀ e ∈ D, e.1 ∈ N → ∀ d ∈ e.2, d ∈ B) → (∀ e ∈ C, ∀ d ∈ e.2, d ∈ B) →
      ∃ B', B ⊆ B' ∧ B'.Finite ∧ tvals (its.foldl (XupdTable P.prog τ D C S) T) ⊆ B'
  | [], _, B, T, hB, _, hT, _, _ => ⟨B, le_rfl, hB, hT⟩
  | it :: its, hits, B, T, hB, hB0, hT, hD, hC => by
    have hit := hits it List.mem_cons_self
    set B₁ := B ∪ W O tms ags doms B M
    have hB₁ : B₁.Finite := hB.union (W_finite O tms ags doms hdoms M B hB)
    have hT₁ : tvals (XupdTable P.prog τ D C S T it) ⊆ B₁ := by
      cases it with
      | table ℓ lag p cols w a r =>
        cases lag with
        | false =>
          simp only [XupdTable]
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
theorem updLagged_fold (B : Set Voc.𝔻) (hB0 : B₀ ⊆ B) (T : Tables Voc) (hT : tvals T ⊆ B)
    (hD : ∀ e ∈ D, e.1 ∈ N → ∀ d ∈ e.2, d ∈ B) (hC : ∀ e ∈ C, ∀ d ∈ e.2, d ∈ B) :
    ∀ (its : List (Item Voc)), (∀ it ∈ its, it ∈ P.prog.items) → ∀ TT : Tables Voc × Tables Voc,
      tvals TT.1 ⊆ B ∪ W O tms ags doms B M → tvals TT.2 ⊆ B ∪ W O tms ags doms B M →
      tvals (its.foldl (XupdLagged P.prog τ D C S T) TT).1 ⊆ B ∪ W O tms ags doms B M
  | [], _, TT, h1, _ => h1
  | it :: its, hits, TT, h1, h2 => by
    have hit := hits it List.mem_cons_self
    refine updLagged_fold B hB0 T hT hD hC its (fun i h => hits i (List.mem_cons_of_mem _ h)) _ ?_ ?_
    · cases it with
      | table ℓ lag p cols w c r =>
        cases lag with
        | false => exact h1
        | true =>
          simp only [XupdLagged, Function.update_self]
          refine tvals_update _ p _ h1 ?_
          rintro tr ⟨_, htr⟩ d hd
          exact lagged_rows P O stab hstab tms ags doms N lvl M hM B₀ hdefs hlag τ D C S B hB0 T hT hD hC
            hit _ htr d hd
      | _ => exact h1
    · cases it with
      | table ℓ lag p cols w c r =>
        cases lag with
        | false => exact h2
        | true =>
          simp only [XupdLagged]
          refine tvals_update _ p _ h2 ?_
          rintro tr ⟨_, htr⟩ d hd
          exact lagged_rows P O stab hstab tms ags doms N lvl M hM B₀ hdefs hlag τ D C S B hB0 T hT hD hC
            hit _ htr d hd
      | _ => exact h2

include hstab hM hdefs hlag hdoms in
/-- **The commit keeps finitely many values.** -/
theorem commit_vals (B : Set Voc.𝔻) (hB : B.Finite) (hB0 : B₀ ⊆ B) (T : Tables Voc) (hT : tvals T ⊆ B)
    (hD : ∀ e ∈ D, e.1 ∈ N → ∀ d ∈ e.2, d ∈ B) (hC : ∀ e ∈ C, ∀ d ∈ e.2, d ∈ B) :
    ∃ B', B ⊆ B' ∧ B'.Finite ∧ tvals (Ext.commit P T τ D C S) ⊆ B' := by
  obtain ⟨B₁, h01, hB₁, hT₁⟩ := updTable_fold P O stab hstab tms ags doms hdoms N lvl M hM B₀ hdefs τ D C S
    P.prog.items (fun _ h => h) B T hB hB0 hT hD hC
  refine ⟨B₁ ∪ W O tms ags doms B₁ M, h01.trans Set.subset_union_left,
    hB₁.union (W_finite O tms ags doms hdoms M B₁ hB₁), ?_⟩
  exact updLagged_fold P O stab hstab tms ags doms N lvl M hM B₀ hdefs hlag τ D C S B₁ (hB0.trans h01) _ hT₁
    (fun e he hn d hd => h01 (hD e he hn d hd)) (fun e he d hd => h01 (hC e he d hd)) P.prog.items
    (fun _ h => h) _ (hT₁.trans Set.subset_union_left) (hT₁.trans Set.subset_union_left)

end

end EnfflashVerified.Fin
