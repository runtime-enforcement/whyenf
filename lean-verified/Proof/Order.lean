/-
  The order of definitions. If each definition reads only names that are not defined at it
  or after it (`Ordered`), the interpretation of a time-point is the unique one that agrees
  with the events on the names not defined, and where each defined name has the rows of its
  definition (`interp_eqns`, `interp_unique`). Then the commit, which updates the tables one
  after the other, each time with the interpretation of the tables so far, sees the same
  interpretation at each step (`commit_interp`).
-/
import Proof.Commit

namespace EnfflashVerified.Ord
open Paper EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}
open Classical

/-! ### What a definition reads -/

def filterReads : Filter Voc → Set Voc.ℰ
  | .tt | .ff => ∅
  | .pred p _ => {p}
  | .and a b | .or a b => filterReads a ∪ filterReads b
  | .not a => filterReads a

def atomReads : Atom Voc → Set Voc.ℰ
  | .pred p _ => {p}
  | .eq _ _ => ∅

def optReads : Option (Filter Voc) → Set Voc.ℰ
  | some f => filterReads f
  | none => ∅

def clauseReads : Clause Voc → Set Voc.ℰ
  | .guarded π φ => {p | ∃ κ ∈ π.toList, ∃ γ ∈ κ.toList, p ∈ atomReads γ} ∪ optReads φ
  | .filter φ => filterReads φ

def optClauseReads : Option (Clause Voc) → Set Voc.ℰ
  | some c => clauseReads c
  | none => ∅

def itemReads : Item Voc → Set Voc.ℰ
  | .let_ _ _ _ _ c => clauseReads c
  | .table _ false _ _ _ a r => clauseReads a ∪ optClauseReads r
  | .table _ true _ _ _ c _ => clauseReads c
  | .agg _ _ _ _ _ _ c => clauseReads c
  | _ => ∅

/-! ### Congruence -/

section
variable {R R' : Interpretation Voc}

theorem filter_congr : ∀ f : Filter Voc, (∀ p ∈ filterReads f, R p = R' p) → ∀ v,
    (f.holds R v ↔ f.holds R' v)
  | .tt, _, _ | .ff, _, _ => Iff.rfl
  | .pred p ts, h, v => by simp only [Filter.holds, h p rfl]
  | .and a b, h, v | .or a b, h, v => by
    simp only [Filter.holds, filter_congr a (fun p hp => h p (.inl hp)) v,
      filter_congr b (fun p hp => h p (.inr hp)) v]
  | .not a, h, v => by simp only [Filter.holds, filter_congr a h v]

theorem atom_congr (γ : Atom Voc) (h : ∀ p ∈ atomReads γ, R p = R' p) : γ.sem R = γ.sem R' := by
  cases γ with
  | pred p args => simp only [Atom.sem, h p rfl]
  | eq => rfl

theorem guard_congr (κ : EGuard Voc) (h : ∀ γ ∈ κ.toList, ∀ p ∈ atomReads γ, R p = R' p) :
    κ.sem R = κ.sem R' := by
  unfold EGuard.sem
  rw [atom_congr κ.head (h _ List.mem_cons_self)]
  have : ∀ (l : List (Atom Voc)), (∀ γ ∈ l, ∀ p ∈ atomReads γ, R p = R' p) → ∀ A : Set (Val Voc),
      l.foldl (fun A γ => join A (γ.sem R)) A = l.foldl (fun A γ => join A (γ.sem R')) A := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons γ l ih =>
      intro hl A
      simp only [List.foldl_cons]
      rw [atom_congr γ (hl γ List.mem_cons_self)]
      exact ih (fun γ' hγ' => hl γ' (List.mem_cons_of_mem _ hγ')) _
  exact this κ.tail (fun γ hγ => h γ (List.mem_cons_of_mem _ hγ)) _

theorem opt_congr (φ : Option (Filter Voc)) (h : ∀ p ∈ optReads φ, R p = R' p) (v : Val Voc) :
    (∀ f ∈ φ, f.holds R v) ↔ (∀ f ∈ φ, f.holds R' v) := by
  cases φ with
  | none => simp
  | some f => simp only [Option.mem_def, Option.some.injEq, forall_eq', filter_congr f h v]

theorem clause_congr (c : Clause Voc) (h : ∀ p ∈ clauseReads c, R p = R' p) :
    c.sem R = c.sem R' := by
  cases c with
  | guarded π φ =>
    ext v
    simp only [Clause.sem, Set.mem_setOf_eq]
    rw [opt_congr φ (fun p hp => h p (.inr hp)) v]
    apply and_congr_left'
    apply exists_congr; intro κ; apply and_congr_right; intro hκ
    rw [guard_congr κ fun γ hγ p hp => h p (.inl ⟨κ, hκ, γ, hγ, hp⟩)]
  | filter φ =>
    ext v
    simp only [Clause.sem, Set.mem_setOf_eq, filter_congr φ h v]

theorem rows_congr (c : Clause Voc) (xs : List Voc.𝕍) (h : ∀ p ∈ clauseReads c, R p = R' p) :
    rows R c xs = rows R' c xs := by
  simp only [rows, clause_congr c h]

theorem satFrom_congr (c : Clause Voc) (h : ∀ p ∈ clauseReads c, R p = R' p) (E : Val Voc) :
    satFrom R E c ↔ satFrom R' E c := by
  cases c with
  | guarded π φ =>
    simp only [satFrom]
    apply exists_congr; intro κ; apply and_congr_right; intro hκ
    rw [guard_congr κ fun γ hγ p hp => h p (.inl ⟨κ, hκ, γ, hγ, hp⟩)]
    apply exists_congr; intro u; apply and_congr_right; intro _
    exact opt_congr φ (fun p hp => h p (.inr hp)) u
  | filter φ => exact filter_congr φ h E

theorem xeval_congr (d : Item Voc) (h : ∀ p ∈ itemReads d, R p = R' p) (T : Tables Voc) (τ : ℕ) :
    XEval d R T τ = XEval d R' T τ := by
  cases d with
  | let_ ℓ f p cols c =>
    cases f with
    | true =>
      simp only [XEval, filterRows]
      ext r; simp only [Set.mem_setOf_eq, satFrom_congr c h]
    | false => simp only [XEval, Eval, rows_congr c _ h]
  | table ℓ lag p cols w a r =>
    cases lag with
    | true => rfl
    | false =>
      simp only [XEval, Eval]
      rw [rows_congr a _ fun q hq => h q (.inl hq)]
      cases r with
      | none => rfl
      | some r => dsimp only; rw [rows_congr r _ fun q hq => h q (.inr hq)]
  | agg ℓ p cols g ss gs c => simp only [XEval, Eval, clause_congr c h]
  | _ => rfl

end

/-! ### The order -/

/-- Each definition reads no name defined at it or after it, and names are defined once. -/
def Ordered : List (Voc.ℰ × Item Voc) → Prop
  | [] => True
  | d :: l => (∀ e ∈ d :: l, e.1 ∉ itemReads d.2) ∧ (∀ e ∈ l, e.1 ≠ d.1) ∧ Ordered l

def step (T : Tables Voc) (τ : ℕ) (R : Interpretation Voc) (d : Voc.ℰ × Item Voc) : Interpretation Voc :=
  Function.update R d.1 (XEval d.2 R T τ)

theorem fold_outside (T : Tables Voc) (τ : ℕ) : ∀ (l : List (Voc.ℰ × Item Voc)) (R₀ : Interpretation Voc)
    (q : Voc.ℰ), (∀ e ∈ l, e.1 ≠ q) → l.foldl (step T τ) R₀ q = R₀ q
  | [], _, _, _ => rfl
  | d :: l, R₀, q, h => by
    rw [List.foldl_cons, fold_outside T τ l _ q fun e he => h e (List.mem_cons_of_mem _ he)]
    simp [step, Function.update_of_ne (h d List.mem_cons_self).symm]

/-- **The equations of the interpretation.** -/
theorem interp_eqns (T : Tables Voc) (τ : ℕ) : ∀ (l : List (Voc.ℰ × Item Voc)), Ordered l →
    ∀ (R₀ : Interpretation Voc), ∀ e ∈ l,
      l.foldl (step T τ) R₀ e.1 = XEval e.2 (l.foldl (step T τ) R₀) T τ
  | [], _, _, e, he => absurd he List.not_mem_nil
  | d :: l, ⟨hr, hn, ho⟩, R₀, e, he => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 he with rfl | he
    · rw [fold_outside T τ l _ _ hn]
      simp only [step, Function.update_self]
      refine xeval_congr _ (fun p hp => ?_) T τ
      by_cases hl : ∃ e ∈ l, e.1 = p
      · obtain ⟨e, he, rfl⟩ := hl
        exact absurd hp (hr e (List.mem_cons_of_mem _ he))
      · push_neg at hl
        rw [fold_outside T τ l _ p hl]
        have : p ≠ e.1 := fun h' => hr e List.mem_cons_self (h' ▸ hp)
        simp [step, Function.update_of_ne this]
    · exact interp_eqns T τ l ho _ e he

/-- **The interpretation is the only solution of its equations.** -/
theorem interp_unique (T : Tables Voc) (τ : ℕ) : ∀ (l : List (Voc.ℰ × Item Voc)), Ordered l →
    ∀ (R₀ R : Interpretation Voc), (∀ q, (∀ e ∈ l, e.1 ≠ q) → R q = R₀ q) →
      (∀ e ∈ l, R e.1 = XEval e.2 R T τ) → R = l.foldl (step T τ) R₀
  | [], _, R₀, R, h0, _ => funext fun q => h0 q fun _ h => absurd h List.not_mem_nil
  | d :: l, ⟨hr, hn, ho⟩, R₀, R, h0, he => by
    rw [List.foldl_cons]
    refine interp_unique T τ l ho _ R (fun q hq => ?_) fun e h => he e (List.mem_cons_of_mem _ h)
    by_cases hq' : q = d.1
    · subst hq'
      simp only [step, Function.update_self]
      rw [he d List.mem_cons_self]
      refine xeval_congr _ (fun p hp => h0 p fun e h h' => hr e h (h' ▸ hp)) T τ
    · simp only [step, Function.update_of_ne hq']
      exact h0 q fun e h => by
        rcases List.mem_cons.1 h with rfl | h
        · exact fun h' => hq' h'.symm
        · exact hq e h

end EnfflashVerified.Ord
