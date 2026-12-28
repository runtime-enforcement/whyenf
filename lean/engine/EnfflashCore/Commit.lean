/-
  What `commit` in the specification does to each table.  It evaluates the program again
  after every table that it updates; this always gives the same relations.
-/
import EnfflashCore.Eager
import EnfflashCore.Support
import EnfflashCore.Ext

namespace EnfflashCore
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col)

variable {Voc : Vocabulary}

theorem ordered_pairwise : ∀ {ds : List (Defn Voc)}, Ordered ds → ds.Pairwise fun d d' => d.name ≠ d'.name
  | [], _ => List.Pairwise.nil
  | _ :: _, h => List.Pairwise.cons (fun d' hd' => ((h.2.1 d' hd').1).symm) (ordered_pairwise h.2.2)

theorem mem_defs' {P : Program Voc.toNames} {q : Voc.ℰ} {it : Item Voc.toNames} :
    (q, it) ∈ (defsOf P) ↔ it ∈ P.items ∧ it.defName? = some q := by
  unfold defsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨q', hq', h⟩ := Option.map_eq_some_iff.1 h
    cases h; exact ⟨hd, hq'⟩
  · rintro ⟨h₁, h₂⟩; exact ⟨it, h₁, by rw [h₂]; rfl⟩

section
variable (P : Program Voc.toNames) (hP : ∀ T τ, Ordered ((defsOf P).map fun d => itemDefn T τ d.1 d.2))
include hP

/-- Items that define the same name are at the same place. -/
theorem items_split {pre its : List (Item Voc.toNames)} {x y : Item Voc.toNames} (h : P.items = pre ++ x :: its)
    {p : Voc.ℰ} (hx : x.defName? = some p) (hy : y.defName? = some p) : y ∉ pre ∧ y ∉ its := by
  have hp := ordered_pairwise (hP (fun _ => ∅) 0)
  rw [List.pairwise_map] at hp
  have hd : (defsOf P) = pre.filterMap (fun d => d.defName?.map (·, d)) ++
      (p, x) :: its.filterMap (fun d => d.defName?.map (·, d)) := by
    unfold defsOf
    rw [h, List.filterMap_append, List.filterMap_cons]
    simp [hx]
  rw [hd, List.pairwise_append] at hp
  have hmem : ∀ l : List (Item Voc.toNames), y ∈ l → (p, y) ∈ l.filterMap (fun d => d.defName?.map (·, d)) :=
    fun l hl => List.mem_filterMap.2 ⟨y, hl, by rw [hy]; rfl⟩
  constructor
  · intro hl; exact hp.2.2 _ (hmem _ hl) (p, x) (by simp) rfl
  · intro hl; exact (List.pairwise_cons.1 hp.2.1).1 _ (hmem _ hl) rfl

theorem interp_tables {T T' : Tables Voc} {τ : ℕ} {D C S : Set (REv Voc)}
    (h : ∀ x ∈ (defsOf P), Eval x.2 (Interp P ⟨T, τ, D, C, S⟩) T' τ =
      Eval x.2 (Interp P ⟨T, τ, D, C, S⟩) T τ) :
    Interp P ⟨T', τ, D, C, S⟩ = Interp P ⟨T, τ, D, C, S⟩ := by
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
    show Interp P ⟨T, τ, D, C, S⟩ x.1 = Eval x.2 (Interp P ⟨T, τ, D, C, S⟩) T' τ
    rw [h x hx]
    have := evalDefs_eq _ (fun p => {r | (p, r) ∈ (D \ S) ∪ C}) (hP T τ) (itemDefn T τ x.1 x.2)
      (List.mem_map_of_mem (f := fun d => itemDefn T τ d.1 d.2) hx)
    rw [← interp_evalDefs P ⟨T, τ, D, C, S⟩] at this
    exact this

/-- The table of `it`, when only the tables without lag are updated. -/
def newTable (T : Tables Voc) (τ : ℕ) (R : Interpretation Voc) (p : Voc.ℰ) : Item Voc.toNames → Set (ℕ × List Voc.𝔻)
  | .table _ false _ cols _ a r =>
    updated (T p) τ {x | ∃ c ∈ r, x ∈ rows R c (cols.map Col.var)} (rows R a (cols.map Col.var))
  | _ => T p

/-- The table of `it`, when all tables are updated. -/
def finalTable (T : Tables Voc) (τ : ℕ) (R : Interpretation Voc) (p : Voc.ℰ) : Item Voc.toNames → Set (ℕ × List Voc.𝔻)
  | .table _ true _ cols _ c _ => {x | x.1 = τ ∧ x.2 ∈ rows R c (cols.map Col.var)}
  | it => newTable T τ R p it

omit hP in
theorem eval_newTable {T T' : Tables Voc} {τ : ℕ} {R : Interpretation Voc} {p : Voc.ℰ} {it : Item Voc.toNames}
    (hn : it.defName? = some p) (h : T' p = T p ∨ T' p = newTable T τ R p it) :
    Eval it R T' τ = Eval it R T τ := by
  cases it with
  | table ℓ lag p' cols w a r =>
    have hn : p' = p := by simpa [Draft.Item.defName?] using hn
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
        simp only [Set.mem_setOf_eq]
        tauto
  | _ => rfl

theorem updTables_spec (τ : ℕ) (D C S : Set (REv Voc)) (T : Tables Voc) :
    ∀ (its pre : List (Item Voc.toNames)) (T₁ : Tables Voc), P.items = pre ++ its →
      (∀ x ∈ (defsOf P), (x.2 ∈ pre → T₁ x.1 = newTable T τ (Interp P ⟨T, τ, D, C, S⟩) x.1 x.2) ∧
        (x.2 ∉ pre → T₁ x.1 = T x.1)) →
      ∀ x ∈ (defsOf P), its.foldl (updTable P τ D C S) T₁ x.1 =
        newTable T τ (Interp P ⟨T, τ, D, C, S⟩) x.1 x.2
  | [], pre, T₁, h, hT => by
    intro x hx
    refine (hT x hx).1 ?_
    rw [List.append_nil] at h; rw [← h]; exact (mem_defs'.1 hx).1
  | y :: its, pre, T₁, h, hT => by
    classical
    have hR : Interp P ⟨T₁, τ, D, C, S⟩ = Interp P ⟨T, τ, D, C, S⟩ := by
      refine interp_tables P hP fun x hx => eval_newTable (mem_defs'.1 hx).2 ?_
      by_cases hm : x.2 ∈ pre
      · exact Or.inr ((hT x hx).1 hm)
      · exact Or.inl ((hT x hx).2 hm)
    refine updTables_spec τ D C S T its (pre ++ [y]) _ (by rw [h]; simp) ?_
    -- items other than `y`
    have hne : ∀ x ∈ (defsOf P), x.2 ≠ y → updTable P τ D C S T₁ y x.1 = T₁ x.1 := by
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
        have hn : p' = p := by simpa [Draft.Item.defName?] using hn
        subst hn
        cases lag with
        | true => exact hTp
        | false =>
          simp only [updTable, Function.update_self, newTable, hR, hTp, updated]
          rfl
      | _ => exact hTp
    · rw [hne x hx hxy]
      have : x.2 ∈ pre ++ [y] ↔ x.2 ∈ pre := by simp [hxy]
      rw [this]; exact hT x hx

/-- An item with the name of the definition `x` is `x`. -/
theorem name_inj {x : Voc.ℰ × Item Voc.toNames} (hx : x ∈ defsOf P) {y : Item Voc.toNames} (hy : y ∈ P.items)
    (hn : y.defName? = some x.1) : y = x.2 := by
  obtain ⟨pre, its, h⟩ := List.append_of_mem hy
  have hx' := mem_defs'.1 hx
  obtain ⟨h₁, h₂⟩ := items_split P hP h hn hx'.2
  have := hx'.1
  rw [h] at this
  rcases List.mem_append.1 this with hm | hm
  · exact absurd hm h₁
  · exact ((List.mem_cons.1 hm).resolve_right h₂).symm

omit hP in
theorem fold_keep {step : Tables Voc → Item Voc.toNames → Tables Voc} {p : Voc.ℰ} : ∀ (its : List (Item Voc.toNames)) (N : Tables Voc),
    (∀ y ∈ its, ∀ N, step N y p = N p) → its.foldl step N p = N p
  | [], _, _ => rfl
  | y :: its, N, h => (fold_keep its _ fun z hz => h z (by simp [hz])).trans (h y (by simp) N)

omit hP in
/-- If `x` sets the table `p` to `v`, and no other item changes it, then `v` is the table in the end. -/
theorem fold_set {step : Tables Voc → Item Voc.toNames → Tables Voc} {p : Voc.ℰ} {x : Item Voc.toNames} {v : Set (ℕ × List Voc.𝔻)}
    {its : List (Item Voc.toNames)} (hx : x ∈ its) (hv : ∀ N, step N x p = v) (h : ∀ y ∈ its, y ≠ x → ∀ N, step N y p = N p)
    (N : Tables Voc) : its.foldl step N p = v := by
  induction its generalizing N with
  | nil => cases hx
  | cons y its ih =>
    rw [List.foldl_cons]
    by_cases hm : x ∈ its
    · exact ih hm (fun z hz => h z (by simp [hz])) _
    · have : y = x := ((List.mem_cons.1 hx).resolve_right hm).symm
      subst this
      rw [fold_keep its _ fun z hz => h z (by simp [hz]) fun e => hm (e ▸ hz)]
      exact hv N

/-- What `commit` does to the table of a definition. -/
theorem commit_spec (X : Ext.XProgram Voc) (hX : X.prog = P) (T : Tables Voc) (τ : ℕ)
    (D C S : Set (REv Voc)) :
    ∀ x ∈ defsOf P, Ext.commit X T τ D C S x.1 = finalTable T τ (Interp P ⟨T, τ, D, C, S⟩) x.1 x.2 := by
  subst hX
  have h₁ := updTables_spec X.prog hP τ D C S T X.prog.items [] T rfl
    (fun x _ => ⟨fun h => absurd h (by simp), fun _ => rfl⟩)
  have hR : Interp X.prog ⟨X.prog.items.foldl (updTable X.prog τ D C S) T, τ, D, C, S⟩ =
      Interp X.prog ⟨T, τ, D, C, S⟩ :=
    interp_tables X.prog hP fun x hx => eval_newTable (mem_defs'.1 hx).2 (Or.inr (h₁ x hx))
  intro x hx
  have hx' := mem_defs'.1 hx
  have h₁ := h₁ x hx
  unfold Ext.commit
  generalize X.prog.items.foldl (updTable X.prog τ D C S) T = T₁ at hR h₁ ⊢
  -- other items leave the table of `x` as it is
  have ho₁ : ∀ y ∈ X.prog.items, y ≠ x.2 → ∀ N, updNext X.prog τ D C S T₁ N y x.1 = N x.1 := by
    intro y hy hne N
    cases y with
    | table ℓ lag p cols w c r =>
      cases lag with
      | false => rfl
      | true => exact Function.update_of_ne (fun e => hne (name_inj X.prog hP hx hy (by rw [e]; rfl))) _ _
    | _ => rfl
  have ho₂ : ∀ TN, ∀ y ∈ X.prog.items, y ≠ x.2 → ∀ N, putLagged TN N y x.1 = N x.1 := by
    intro TN y hy hne N
    cases y with
    | table ℓ lag p cols w c r =>
      cases lag with
      | false => rfl
      | true => exact Function.update_of_ne (fun e => hne (name_inj X.prog hP hx hy (by rw [e]; rfl))) _ _
    | _ => rfl
  by_cases hl : ∃ ℓ p cols w c r, x.2 = .table ℓ true p cols w c r
  · obtain ⟨ℓ, p, cols, w, c, r, e⟩ := hl
    have hp : p = x.1 := by have := hx'.2; rw [e] at this; simpa [Draft.Item.defName?] using this
    rw [fold_set (v := {z | z.1 = τ ∧ z.2 ∈ rows (Interp X.prog ⟨T, τ, D, C, S⟩) c (cols.map Col.var)}) hx'.1 ?_ (ho₂ _), e]
    · rfl
    · intro N
      rw [e]
      show Function.update N p _ x.1 = _
      rw [hp, Function.update_self]
      refine fold_set hx'.1 (fun N => ?_) ho₁ _
      rw [e]
      show Function.update N p _ x.1 = _
      rw [hp, Function.update_self, hR]
  · have hkeep : ∀ TN, ∀ y ∈ X.prog.items, ∀ N, putLagged TN N y x.1 = N x.1 := by
      intro TN y hy N
      by_cases hy' : y = x.2
      · subst hy'
        obtain ⟨p, it⟩ := x
        cases it with
        | table ℓ lag p' cols w a r =>
          cases lag with
          | true => exact absurd ⟨_, _, _, _, _, _, rfl⟩ hl
          | false => rfl
        | _ => rfl
      · exact ho₂ _ y hy hy' N
    rw [fold_keep _ _ (hkeep _), h₁]
    obtain ⟨p, it⟩ := x
    cases it with
    | table ℓ lag p' cols w a r =>
      cases lag with
      | true => exact absurd ⟨_, _, _, _, _, _, rfl⟩ hl
      | false => rfl
    | _ => rfl

end

end EnfflashCore
