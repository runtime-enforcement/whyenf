/-
  What `commit` in the specification does to each table.  It evaluates the program again
  after every table that it updates; this always gives the same relations.
-/
import EnfflashCore.Eager
import EnfflashCore.Support
import EnfflashCore.Ext

namespace EnfflashCore
open Paper

variable {Voc : Vocabulary}

theorem ordered_pairwise : ∀ {ds : List (Defn Voc)}, Ordered ds → ds.Pairwise fun d d' => d.name ≠ d'.name
  | [], _ => List.Pairwise.nil
  | _ :: _, h => List.Pairwise.cons (fun d' hd' => ((h.2.1 d' hd').1).symm) (ordered_pairwise h.2.2)

theorem mem_defs' {P : Program Voc} {q : Voc.ℰ} {it : Item Voc} :
    (q, it) ∈ P.defs ↔ it ∈ P.items ∧ it.defName? = some q := by
  unfold Program.defs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨q', hq', h⟩ := Option.map_eq_some_iff.1 h
    cases h; exact ⟨hd, hq'⟩
  · rintro ⟨h₁, h₂⟩; exact ⟨it, h₁, by rw [h₂]; rfl⟩

section
variable (P : Program Voc) (hP : ∀ T τ, Ordered (P.defs.map fun d => itemDefn T τ d.1 d.2))
include hP

/-- Items that define the same name are at the same place. -/
theorem items_split {pre its : List (Item Voc)} {x y : Item Voc} (h : P.items = pre ++ x :: its)
    {p : Voc.ℰ} (hx : x.defName? = some p) (hy : y.defName? = some p) : y ∉ pre ∧ y ∉ its := by
  have hp := ordered_pairwise (hP (fun _ => ∅) 0)
  rw [List.pairwise_map] at hp
  have hd : P.defs = pre.filterMap (fun d => d.defName?.map (·, d)) ++
      (p, x) :: its.filterMap (fun d => d.defName?.map (·, d)) := by
    unfold Program.defs
    rw [h, List.filterMap_append, List.filterMap_cons]
    simp [hx]
  rw [hd, List.pairwise_append] at hp
  have hmem : ∀ l : List (Item Voc), y ∈ l → (p, y) ∈ l.filterMap (fun d => d.defName?.map (·, d)) :=
    fun l hl => List.mem_filterMap.2 ⟨y, hl, by rw [hy]; rfl⟩
  constructor
  · intro hl; exact hp.2.2 _ (hmem _ hl) (p, x) (by simp) rfl
  · intro hl; exact (List.pairwise_cons.1 hp.2.1).1 _ (hmem _ hl) rfl

theorem interp_tables {T T' : Tables Voc} {τ : ℕ} {D C S : Set (REv Voc)}
    (h : ∀ x ∈ P.defs, XEval x.2 (XInterp P ⟨T, τ, D, C, S⟩) T' τ =
      XEval x.2 (XInterp P ⟨T, τ, D, C, S⟩) T τ) :
    XInterp P ⟨T', τ, D, C, S⟩ = XInterp P ⟨T, τ, D, C, S⟩ := by
  rw [interp_evalDefs P ⟨T', τ, D, C, S⟩]
  symm
  refine evalDefs_unique _ _ _ (hP T' τ) ?_ ?_
  · intro p hp
    rw [interp_evalDefs]
    refine evalDefs_other _ _ _ fun d hd => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
    exact hp (itemDefn T' τ x.1 x.2) (List.mem_map_of_mem (f := fun d => itemDefn T' τ d.1 d.2) hx)
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
    show XInterp P ⟨T, τ, D, C, S⟩ x.1 = XEval x.2 (XInterp P ⟨T, τ, D, C, S⟩) T' τ
    rw [h x hx]
    have := evalDefs_eq _ (fun p => {r | (p, r) ∈ (D \ S) ∪ C}) (hP T τ) (itemDefn T τ x.1 x.2)
      (List.mem_map_of_mem (f := fun d => itemDefn T τ d.1 d.2) hx)
    rw [← interp_evalDefs P ⟨T, τ, D, C, S⟩] at this
    exact this

/-- The table of `it`, when only the tables without lag are updated. -/
def newTable (T : Tables Voc) (τ : ℕ) (R : Interpretation Voc) (p : Voc.ℰ) : Item Voc → Set (ℕ × List Voc.𝔻)
  | .table _ false _ cols _ a r =>
    updated (T p) τ (match r with | some r => rows R r (cols.map Col.name) | none => ∅)
      (rows R a (cols.map Col.name))
  | _ => T p

/-- The table of `it`, when all tables are updated. -/
def finalTable (T : Tables Voc) (τ : ℕ) (R : Interpretation Voc) (p : Voc.ℰ) : Item Voc → Set (ℕ × List Voc.𝔻)
  | .table _ true _ cols _ c _ => {x | x.1 = τ ∧ x.2 ∈ rows R c (cols.map Col.name)}
  | it => newTable T τ R p it

omit hP in
theorem eval_newTable {T T' : Tables Voc} {τ : ℕ} {R : Interpretation Voc} {p : Voc.ℰ} {it : Item Voc}
    (hn : it.defName? = some p) (h : T' p = T p ∨ T' p = newTable T τ R p it) :
    Eval it R T' τ = Eval it R T τ := by
  cases it with
  | table ℓ lag p' cols w a r =>
    have hn : p' = p := by simpa [Item.defName?] using hn
    subst hn
    cases lag with
    | true =>
      have h : T' p' = T p' := h.elim id id
      simp only [Eval, h]
    | false =>
      rcases h with h | h
      · simp only [Eval, h]
      · simp only [Eval, h, newTable]
        rw [window_updated]
        ext l
        simp only [Set.mem_union, Set.mem_sdiff]
        tauto
  | _ => rfl

omit hP in
theorem xeval_newTable {T T' : Tables Voc} {τ : ℕ} {R : Interpretation Voc} {p : Voc.ℰ} {it : Item Voc}
    (hn : it.defName? = some p) (h : T' p = T p ∨ T' p = newTable T τ R p it) :
    XEval it R T' τ = XEval it R T τ := by
  cases it with
  | let_ ℓ f p' cols c => cases f <;> rfl
  | table => exact eval_newTable hn h
  | agg => exact eval_newTable hn h
  | rule => rfl
  | sec => rfl

theorem updTables_spec (τ : ℕ) (D C S : Set (REv Voc)) (T : Tables Voc) :
    ∀ (its pre : List (Item Voc)) (T₁ : Tables Voc), P.items = pre ++ its →
      (∀ x ∈ P.defs, (x.2 ∈ pre → T₁ x.1 = newTable T τ (XInterp P ⟨T, τ, D, C, S⟩) x.1 x.2) ∧
        (x.2 ∉ pre → T₁ x.1 = T x.1)) →
      ∀ x ∈ P.defs, its.foldl (XupdTable P τ D C S) T₁ x.1 =
        newTable T τ (XInterp P ⟨T, τ, D, C, S⟩) x.1 x.2
  | [], pre, T₁, h, hT => by
    intro x hx
    refine (hT x hx).1 ?_
    rw [List.append_nil] at h; rw [← h]; exact (mem_defs'.1 hx).1
  | y :: its, pre, T₁, h, hT => by
    classical
    have hR : XInterp P ⟨T₁, τ, D, C, S⟩ = XInterp P ⟨T, τ, D, C, S⟩ := by
      refine interp_tables P hP fun x hx => xeval_newTable (mem_defs'.1 hx).2 ?_
      by_cases hm : x.2 ∈ pre
      · exact Or.inr ((hT x hx).1 hm)
      · exact Or.inl ((hT x hx).2 hm)
    refine updTables_spec τ D C S T its (pre ++ [y]) _ (by rw [h]; simp) ?_
    -- items other than `y`
    have hne : ∀ x ∈ P.defs, x.2 ≠ y → XupdTable P τ D C S T₁ y x.1 = T₁ x.1 := by
      intro x hx hxy
      cases y with
      | table ℓ lag p cols w a r =>
        cases lag with
        | true => rfl
        | false =>
          suffices hxp : x.1 ≠ p from Function.update_of_ne hxp _ _
          refine fun he => hxy ?_
          have hx' := mem_defs'.1 hx
          obtain ⟨h₁, h₂⟩ := items_split P hP h (p := p) rfl (by rw [hx'.2, he])
          rw [h] at hx'
          rcases List.mem_append.1 hx'.1 with hm | hm
          · exact absurd hm h₁
          · exact (List.mem_cons.1 hm).resolve_right h₂
      | _ => rfl
    intro x hx
    by_cases hxy : x.2 = y
    · subst hxy
      have hnot : x.2 ∉ pre := (items_split P hP h (mem_defs'.1 hx).2 (mem_defs'.1 hx).2).1
      refine ⟨fun _ => ?_, fun hm => absurd (by simp) hm⟩
      obtain ⟨p, it⟩ := x
      have hTp : T₁ p = T p := (hT _ hx).2 hnot
      have hn := (mem_defs'.1 hx).2
      cases it with
      | table ℓ lag p' cols w a r =>
        have hn : p' = p := by simpa [Item.defName?] using hn
        subst hn
        cases lag with
        | true => exact hTp
        | false =>
          simp only [XupdTable, Function.update_self, newTable, hR, hTp, updated]
          congr 2
          ext z
          cases r <;> simp
      | _ => exact hTp
    · rw [hne x hx hxy]
      have : x.2 ∈ pre ++ [y] ↔ x.2 ∈ pre := by simp [hxy]
      rw [this]; exact hT x hx

theorem updLaggeds_spec (τ : ℕ) (D C S : Set (REv Voc)) (T : Tables Voc) (R : Interpretation Voc)
    (hR : XInterp P ⟨T, τ, D, C, S⟩ = R) :
    ∀ (its pre : List (Item Voc)) (TT : Tables Voc × Tables Voc), P.items = pre ++ its →
      (∀ x ∈ P.defs, (x.2 ∈ pre → TT.1 x.1 = (match x.2 with
          | .table _ true _ cols _ c _ => {z | z.1 = τ ∧ z.2 ∈ rows R c (cols.map Col.name)}
          | _ => T x.1)) ∧ (x.2 ∉ pre → TT.1 x.1 = T x.1)) →
      ∀ x ∈ P.defs, (its.foldl (XupdLagged P τ D C S T) TT).1 x.1 = (match x.2 with
          | .table _ true _ cols _ c _ => {z | z.1 = τ ∧ z.2 ∈ rows R c (cols.map Col.name)}
          | _ => T x.1)
  | [], pre, TT, h, hT => by
    intro x hx
    refine (hT x hx).1 ?_
    rw [List.append_nil] at h; rw [← h]; exact (mem_defs'.1 hx).1
  | y :: its, pre, TT, h, hT => by
    classical
    refine updLaggeds_spec τ D C S T R hR its (pre ++ [y]) _ (by rw [h]; simp) ?_
    have hne : ∀ x ∈ P.defs, x.2 ≠ y → (XupdLagged P τ D C S T TT y).1 x.1 = TT.1 x.1 := by
      intro x hx hxy
      cases y with
      | table ℓ lag p cols w a r =>
        cases lag with
        | false => rfl
        | true =>
          suffices hxp : x.1 ≠ p from Function.update_of_ne hxp _ _
          refine fun he => hxy ?_
          have hx' := mem_defs'.1 hx
          obtain ⟨h₁, h₂⟩ := items_split P hP h (p := p) rfl (by rw [hx'.2, he])
          rw [h] at hx'
          rcases List.mem_append.1 hx'.1 with hm | hm
          · exact absurd hm h₁
          · exact (List.mem_cons.1 hm).resolve_right h₂
      | _ => rfl
    intro x hx
    by_cases hxy : x.2 = y
    · subst hxy
      have hnot : x.2 ∉ pre := (items_split P hP h (mem_defs'.1 hx).2 (mem_defs'.1 hx).2).1
      refine ⟨fun _ => ?_, fun hm => absurd (by simp) hm⟩
      obtain ⟨p, it⟩ := x
      have hTp : TT.1 p = T p := (hT _ hx).2 hnot
      have hn := (mem_defs'.1 hx).2
      cases it with
      | table ℓ lag p' cols w a r =>
        have hn : p' = p := by simpa [Item.defName?] using hn
        subst hn
        cases lag with
        | true => simp only [XupdLagged, Function.update_self, hR]
        | false => exact hTp
      | _ => exact hTp
    · rw [hne x hx hxy]
      have : x.2 ∈ pre ++ [y] ↔ x.2 ∈ pre := by simp [hxy]
      rw [this]; exact hT x hx

/-- What `commit` does to the table of a definition. -/
theorem commit_spec (X : Ext.XProgram Voc) (hX : X.prog = P) (T : Tables Voc) (τ : ℕ)
    (D C S : Set (REv Voc)) :
    ∀ x ∈ P.defs, Ext.commit X T τ D C S x.1 = finalTable T τ (XInterp P ⟨T, τ, D, C, S⟩) x.1 x.2 := by
  subst hX
  have h₁ := updTables_spec X.prog hP τ D C S T X.prog.items [] T rfl
    (fun x _ => ⟨fun h => absurd h (by simp), fun _ => rfl⟩)
  have hR : XInterp X.prog ⟨X.prog.items.foldl (XupdTable X.prog τ D C S) T, τ, D, C, S⟩ =
      XInterp X.prog ⟨T, τ, D, C, S⟩ :=
    interp_tables X.prog hP fun x hx => xeval_newTable (mem_defs'.1 hx).2 (Or.inr (h₁ x hx))
  have h₂ := updLaggeds_spec X.prog hP τ D C S _ _ hR X.prog.items []
    (X.prog.items.foldl (XupdTable X.prog τ D C S) T, X.prog.items.foldl (XupdTable X.prog τ D C S) T) rfl
    (fun x _ => ⟨fun h => absurd h (by simp), fun _ => rfl⟩)
  rintro ⟨p, it⟩ hx
  refine (h₂ _ hx).trans ?_
  have h₁ := h₁ _ hx
  cases it with
  | table ℓ lag p' cols w a r =>
    cases lag with
    | true => rfl
    | false => exact h₁
  | _ => exact h₁

end

end EnfflashCore
