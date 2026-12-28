/-
  What a definition computes depends only on the relations it reads, and evaluating the
  definitions of a program in order has exactly one result.
-/
import EnfflashCore.XSem

namespace EnfflashCore
open Draft (Vocabulary Program Item Clause Filter Atom EGuard Interpretation Val Tables WorkingSet REv Eval Interp rows)

variable {Voc : Vocabulary}

/-! ### Evaluating definitions in order -/

/-- A definition of `name`, which depends on the relations `reads` only. -/
structure Defn (Voc : Vocabulary) where
  name : Voc.ℰ
  value : Interpretation Voc → Set (List Voc.𝔻)
  reads : Set Voc.ℰ
  local_ : ∀ R R' : Interpretation Voc, (∀ p ∈ reads, R p = R' p) → value R = value R'

/-- The interpretation after evaluating `ds` in order, from `R₀`. -/
def evalDefs (ds : List (Defn Voc)) (R₀ : Interpretation Voc) : Interpretation Voc :=
  open Classical in ds.foldl (fun R d => Function.update R d.name (d.value R)) R₀

/-- Names are defined once, and each definition reads none that is defined at the same
    place or later. -/
def Ordered : List (Defn Voc) → Prop
  | [] => True
  | d :: ds => d.name ∉ d.reads ∧ (∀ d' ∈ ds, d'.name ≠ d.name ∧ d'.name ∉ d.reads) ∧ Ordered ds

theorem evalDefs_other (ds : List (Defn Voc)) : ∀ (R₀ : Interpretation Voc) (p : Voc.ℰ),
    (∀ d ∈ ds, d.name ≠ p) → evalDefs ds R₀ p = R₀ p := by
  classical
  induction ds with
  | nil => intro R₀ p _; rfl
  | cons d ds ih =>
    intro R₀ p h
    show evalDefs ds (Function.update R₀ d.name (d.value R₀)) p = _
    rw [ih _ p (fun d' hd => h d' (by simp [hd]))]
    exact Function.update_of_ne (h d (by simp)).symm _ _

/-- The result satisfies the definitions. -/
theorem evalDefs_eq (ds : List (Defn Voc)) : ∀ (R₀ : Interpretation Voc), Ordered ds →
    ∀ d ∈ ds, evalDefs ds R₀ d.name = d.value (evalDefs ds R₀) := by
  classical
  induction ds with
  | nil => intro _ _ d hd; cases hd
  | cons d₀ ds ih =>
    intro R₀ ho d hd
    obtain ⟨h₁, h₂, h₃⟩ := ho
    show evalDefs ds (Function.update R₀ d₀.name (d₀.value R₀)) d.name =
      d.value (evalDefs ds (Function.update R₀ d₀.name (d₀.value R₀)))
    rcases List.mem_cons.1 hd with rfl | hd
    · rw [evalDefs_other ds _ _ (fun d' hd' => (h₂ d' hd').1), Function.update_self]
      refine d.local_ _ _ fun p hp => ?_
      rw [evalDefs_other ds _ _ (fun d' hd' h => (h₂ d' hd').2 (by rw [h]; exact hp))]
      exact (Function.update_of_ne (fun h => h₁ (by rw [← h]; exact hp)) _ _).symm
    · exact ih _ h₃ d hd

/-- Only the result satisfies the definitions, and leaves other names as they are. -/
theorem evalDefs_unique (ds : List (Defn Voc)) : ∀ (R₀ R : Interpretation Voc), Ordered ds →
    (∀ p, (∀ d ∈ ds, d.name ≠ p) → R p = R₀ p) → (∀ d ∈ ds, R d.name = d.value R) →
    R = evalDefs ds R₀ := by
  classical
  induction ds with
  | nil => intro R₀ R _ h _; funext p; exact h p (by simp)
  | cons d ds ih =>
    intro R₀ R ho hother hdefs
    obtain ⟨h₁, h₂, h₃⟩ := ho
    refine ih (Function.update R₀ d.name (d.value R₀)) R h₃ ?_ (fun d' hd' => hdefs d' (by simp [hd']))
    intro p hp
    by_cases e : p = d.name
    · subst e
      rw [Function.update_self, hdefs d (by simp)]
      refine d.local_ _ _ fun q hq => ?_
      refine hother q fun d' hd' h => ?_
      rcases List.mem_cons.1 hd' with e | hd'
      · subst e; exact h₁ (by rw [h]; exact hq)
      · exact (h₂ d' hd').2 (by rw [h]; exact hq)
    · rw [Function.update_of_ne e]
      refine hother p fun d' hd' h => ?_
      rcases List.mem_cons.1 hd' with rfl | hd'
      · exact e h.symm
      · exact hp d' hd' h

/-! ### What clauses read -/

def filterReads : Filter Voc.toNames → Set Voc.ℰ
  | .tt | .ff | .eq _ _ => ∅
  | .pred p _ => {p}
  | .and φ ψ | .or φ ψ => filterReads φ ∪ filterReads ψ
  | .not φ => filterReads φ

def atomReads : Atom Voc.toNames → Set Voc.ℰ
  | .pred p _ => {p}
  | .eq _ _ => ∅

def clauseReads : Clause Voc.toNames → Set Voc.ℰ
  | .guarded π φ => {p | (∃ κ ∈ π.toList, ∃ γ ∈ κ.toList, p ∈ atomReads γ) ∨ ∃ f ∈ φ, p ∈ filterReads f}
  | .filter φ => filterReads φ

theorem filter_local {R R' : Interpretation Voc} (v : Val Voc) : ∀ (φ : Filter Voc.toNames),
    (∀ p ∈ filterReads φ, R p = R' p) → (φ.holds R v ↔ φ.holds R' v)
  | .tt, _ => Iff.rfl
  | .ff, _ => Iff.rfl
  | .eq _ _, _ => Iff.rfl
  | .pred p ts, h => by
    simp only [Filter.holds]; rw [h p rfl]
  | .and φ ψ, h => by
    simp only [Filter.holds]
    rw [filter_local v φ fun p hp => h p (Or.inl hp), filter_local v ψ fun p hp => h p (Or.inr hp)]
  | .or φ ψ, h => by
    simp only [Filter.holds]
    rw [filter_local v φ fun p hp => h p (Or.inl hp), filter_local v ψ fun p hp => h p (Or.inr hp)]
  | .not φ, h => by
    simp only [Filter.holds]
    rw [filter_local v φ h]

theorem atom_local {R R' : Interpretation Voc} (v : Val Voc) (γ : Atom Voc.toNames) (h : ∀ p ∈ atomReads γ, R p = R' p) :
    γ.holds R v ↔ γ.holds R' v := by
  cases γ with
  | pred p args => simp only [Atom.holds]; rw [h p rfl]
  | eq x c => rfl

theorem clause_local {R R' : Interpretation Voc} (X : Set Voc.𝕍) (c : Clause Voc.toNames)
    (h : ∀ p ∈ clauseReads c, R p = R' p) : c.sem R X = c.sem R' X := by
  cases c with
  | guarded π φ =>
    ext v
    refine exists_congr fun κ => and_congr_right fun hκ => and_congr_right fun _ => and_congr ?_ ?_
    · exact forall_congr' fun γ => forall_congr' fun hγ => atom_local v γ fun p hp => h p (Or.inl ⟨κ, hκ, γ, hγ, hp⟩)
    · exact forall_congr' fun f => forall_congr' fun hf => filter_local v f fun p hp => h p (Or.inr ⟨f, hf, hp⟩)
  | filter φ =>
    ext v
    exact and_congr_right fun _ => filter_local v φ h

theorem rows_local {R R' : Interpretation Voc} (c : Clause Voc.toNames) (xs : List Voc.𝕍) (X : Set Voc.𝕍)
    (h : ∀ p ∈ clauseReads c, R p = R' p) : rows R c xs X = rows R' c xs X := by
  unfold rows; rw [clause_local X c h]

/-! ### Items -/

/-- The relations that the value of a definition depends on.  That of a lagged table
    depends on none: its clause says what it contains at the next time-point. -/
def itemReads : Item Voc.toNames → Set Voc.ℰ
  | .table _ false _ _ _ a r => clauseReads a ∪ {p | ∃ c ∈ r, p ∈ clauseReads c}
  | .table _ true _ _ _ _ _ => ∅
  | .let_ _ _ _ _ c => clauseReads c
  | .agg _ _ _ _ _ _ _ c => clauseReads c
  | _ => ∅

theorem satFrom_local {R R' : Interpretation Voc} (E : Val Voc) (c : Clause Voc.toNames)
    (h : ∀ p ∈ clauseReads c, R p = R' p) : satFrom R E c ↔ satFrom R' E c := by
  unfold satFrom; rw [clause_local _ c h]

theorem eval_local (d : Item Voc.toNames) {R R' : Interpretation Voc} (T : Tables Voc) (τ : ℕ)
    (h : ∀ p ∈ itemReads d, R p = R' p) : Eval d R T τ = Eval d R' T τ := by
  cases d with
  | table ℓ lagged p cols w a r =>
    cases lagged with
    | true => rfl
    | false =>
      simp only [Eval]
      rw [rows_local a _ _ fun p hp => h p (Or.inl hp)]
      have : ∀ x, (∃ c ∈ r, x ∈ rows R c (cols.map Draft.Col.var)) ↔ ∃ c ∈ r, x ∈ rows R' c (cols.map Draft.Col.var) :=
        fun x => exists_congr fun c => and_congr_right fun hc => by
          rw [rows_local c _ _ fun p hp => h p (Or.inr ⟨c, hc, hp⟩)]
      simp only [this]
  | let_ ℓ f p cols c => simp only [Eval]; exact rows_local c _ _ h
  | agg ℓ p cols g ss gs ys c => simp only [Eval]; rw [clause_local ∅ c h]
  | rule => rfl
  | sec => rfl

/-- The definition that an item is, when the tables are `T` at `τ`. -/
def itemDefn (T : Tables Voc) (τ : ℕ) (p : Voc.ℰ) (d : Item Voc.toNames) : Defn Voc where
  name := p
  value := fun R => Eval d R T τ
  reads := itemReads d
  local_ := fun _ _ h => eval_local d T τ h

/-- The definitions of a program, with their names. -/
def defsOf (P : Program Voc.toNames) : List (Voc.ℰ × Item Voc.toNames) :=
  P.items.filterMap fun d => d.defName?.map (·, d)

/-- `Interp` evaluates the definitions of the program in order. -/
theorem interp_evalDefs (P : Program Voc.toNames) (𝒮 : WorkingSet Voc) :
    Interp P 𝒮 = evalDefs ((defsOf P).map fun d => itemDefn 𝒮.T 𝒮.τ d.1 d.2)
      (fun p => {r | (p, r) ∈ (𝒮.D \ 𝒮.S) ∪ 𝒮.C}) := by
  unfold Interp evalDefs defsOf
  generalize (fun p => {r | (p, r) ∈ (𝒮.D \ 𝒮.S) ∪ 𝒮.C} : Interpretation Voc) = R₀
  induction P.items generalizing R₀ with
  | nil => rfl
  | cons d ds ih =>
    rw [List.foldl_cons, ih]
    cases h : d.defName? with
    | none => simp [List.filterMap_cons, h]
    | some p => simp only [List.filterMap_cons, h, Option.map_some, List.map_cons, List.foldl_cons]; rfl

end EnfflashCore
