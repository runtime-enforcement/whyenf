/-
  What a definition computes depends only on the relations it reads, and evaluating the
  definitions of a program in order has exactly one result.
-/
import EnfflashCore.XSem

namespace EnfflashCore
open Paper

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

def filterReads : Filter Voc → Set Voc.ℰ
  | .tt => ∅
  | .ff => ∅
  | .pred p _ => {p}
  | .and φ ψ => filterReads φ ∪ filterReads ψ
  | .or φ ψ => filterReads φ ∪ filterReads ψ
  | .not φ => filterReads φ

def atomReads : Atom Voc → Set Voc.ℰ
  | .pred p _ => {p}
  | .eq _ _ => ∅

def clauseReads : Clause Voc → Set Voc.ℰ
  | .guarded π φ => {p | (∃ κ ∈ π.toList, ∃ γ ∈ κ.toList, p ∈ atomReads γ) ∨ ∃ f ∈ φ, p ∈ filterReads f}
  | .filter φ => filterReads φ

theorem filter_local {R R' : Interpretation Voc} (v : Val Voc) : ∀ (φ : Filter Voc),
    (∀ p ∈ filterReads φ, R p = R' p) → (φ.holds R v ↔ φ.holds R' v)
  | .tt, _ => Iff.rfl
  | .ff, _ => Iff.rfl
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

theorem atom_local {R R' : Interpretation Voc} (γ : Atom Voc) (h : ∀ p ∈ atomReads γ, R p = R' p) :
    γ.sem R = γ.sem R' := by
  cases γ with
  | pred p args => simp only [Atom.sem]; rw [h p rfl]
  | eq x c => rfl

theorem guard_local {R R' : Interpretation Voc} (κ : EGuard Voc)
    (h : ∀ γ ∈ κ.toList, ∀ p ∈ atomReads γ, R p = R' p) : κ.sem R = κ.sem R' := by
  obtain ⟨γ₀, l⟩ := κ
  have key : ∀ (l : List (Atom Voc)) (A : Set (Val Voc)), (∀ γ ∈ l, γ.sem R = γ.sem R') →
      l.foldl (fun A γ => join A (γ.sem R)) A = l.foldl (fun A γ => join A (γ.sem R')) A := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons γ l ih =>
      intro A hl
      simp only [List.foldl_cons]
      rw [hl γ (by simp), ih _ fun γ hγ => hl γ (by simp [hγ])]
  unfold EGuard.sem
  rw [atom_local γ₀ (h γ₀ (by simp [NList.toList]))]
  exact key l _ fun γ hγ => atom_local γ (h γ (by simp [NList.toList, hγ]))

theorem clause_local {R R' : Interpretation Voc} (c : Clause Voc)
    (h : ∀ p ∈ clauseReads c, R p = R' p) : c.sem R = c.sem R' := by
  cases c with
  | guarded π φ =>
    simp only [Clause.sem]
    ext v
    refine and_congr ?_ ?_
    · refine exists_congr fun κ => and_congr_right fun hκ => ?_
      rw [guard_local κ fun γ hγ p hp => h p (Or.inl ⟨κ, hκ, γ, hγ, hp⟩)]
    · refine forall_congr' fun f => forall_congr' fun hf => ?_
      exact filter_local v f fun p hp => h p (Or.inr ⟨f, hf, hp⟩)
  | filter φ =>
    simp only [Clause.sem]
    ext v
    exact and_congr_right fun _ => filter_local v φ h

theorem rows_local {R R' : Interpretation Voc} (c : Clause Voc) (xs : List Voc.𝕍)
    (h : ∀ p ∈ clauseReads c, R p = R' p) : rows R c xs = rows R' c xs := by
  unfold rows; rw [clause_local c h]

/-! ### Items -/

/-- The relations that the value of a definition depends on.  That of a lagged table
    depends on none: its clause says what it contains at the next time-point. -/
def itemReads : Item Voc → Set Voc.ℰ
  | .table _ false _ _ _ a r => clauseReads a ∪ {p | ∃ c ∈ r, p ∈ clauseReads c}
  | .table _ true _ _ _ _ _ => ∅
  | .let_ _ _ _ _ c => clauseReads c
  | .agg _ _ _ _ _ _ c => clauseReads c
  | _ => ∅

theorem satFrom_local {R R' : Interpretation Voc} (E : Val Voc) (c : Clause Voc)
    (h : ∀ p ∈ clauseReads c, R p = R' p) : satFrom R E c ↔ satFrom R' E c := by
  cases c with
  | guarded π φ =>
    simp only [satFrom]
    refine exists_congr fun κ => and_congr_right fun hκ => ?_
    rw [guard_local κ fun γ hγ p hp => h p (Or.inl ⟨κ, hκ, γ, hγ, hp⟩)]
    refine exists_congr fun u => and_congr_right fun _ => ?_
    refine forall_congr' fun f => forall_congr' fun hf => ?_
    exact filter_local u f fun p hp => h p (Or.inr ⟨f, hf, hp⟩)
  | filter φ => exact filter_local E φ h

theorem filterRows_local {R R' : Interpretation Voc} (c : Clause Voc) (xs : List Voc.𝕍)
    (h : ∀ p ∈ clauseReads c, R p = R' p) : filterRows R c xs = filterRows R' c xs := by
  ext r
  exact exists_congr fun E => and_congr_right fun _ => satFrom_local E c h

theorem eval_local (d : Item Voc) {R R' : Interpretation Voc} (T : Tables Voc) (τ : ℕ)
    (h : ∀ p ∈ itemReads d, R p = R' p) : Eval d R T τ = Eval d R' T τ := by
  cases d with
  | table ℓ lagged p cols w a r =>
    cases lagged with
    | true => rfl
    | false =>
      simp only [Eval]
      rw [rows_local a _ fun p hp => h p (Or.inl hp)]
      cases r with
      | none => rfl
      | some c => simp only; rw [rows_local c _ fun p hp => h p (Or.inr ⟨c, rfl, hp⟩)]
  | let_ ℓ f p cols c => simp only [Eval]; exact rows_local c _ h
  | agg ℓ p cols g ss gs c => simp only [Eval]; rw [clause_local c h]
  | rule => rfl
  | sec => rfl

theorem xeval_local (d : Item Voc) {R R' : Interpretation Voc} (T : Tables Voc) (τ : ℕ)
    (h : ∀ p ∈ itemReads d, R p = R' p) : XEval d R T τ = XEval d R' T τ := by
  cases d with
  | let_ ℓ f p cols c =>
    cases f with
    | true => exact filterRows_local c _ h
    | false => exact eval_local _ T τ h
  | _ => exact eval_local _ T τ h

/-- The definition that an item is, when the tables are `T` at `τ`. -/
def itemDefn (T : Tables Voc) (τ : ℕ) (p : Voc.ℰ) (d : Item Voc) : Defn Voc where
  name := p
  value := fun R => XEval d R T τ
  reads := itemReads d
  local_ := fun _ _ h => xeval_local d T τ h

/-- `XInterp` evaluates the definitions of the program in order. -/
theorem interp_evalDefs (P : Program Voc) (𝒮 : WorkingSet Voc) :
    XInterp P 𝒮 = evalDefs (P.defs.map fun d => itemDefn 𝒮.T 𝒮.τ d.1 d.2)
      (fun p => {r | (p, r) ∈ (𝒮.D \ 𝒮.S) ∪ 𝒮.C}) := by
  unfold XInterp evalDefs
  rw [List.foldl_map]
  rfl

end EnfflashCore
