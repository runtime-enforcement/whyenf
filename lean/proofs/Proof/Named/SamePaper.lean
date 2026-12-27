/-
  **For clauses that keep the paper's rule, `clause` is the paper's definition** (`same_as_paper`; difference 1 in
  `trusted/Ef/EF.lean`). The rule: every variable of the filter occurs in every guard (`KeepsRule`).

  `paperClause` is the paper's definition as `trusted/Ef/EF.lean` quotes it, on the syntax of the file. `paperClause_eq` says
  that it is the one of `lean/paper` (`Paper.Clause.sem`): this one does not need the rule.
-/
import Proof.Named.EfFinal

namespace EnfflashVerified.Named.EfProof
open Paper Efc.EF.Src Efc.EfLoad

open Gen.Ef.EfProof (AtomAt atom_sem_at eguard_at varsOf)

variable {M : Meaning}

theorem value_cons (v : Vl M) (t : TE) (ts : List TE) : value v (t :: ts) = (Term.eval v (tm M t)).bind fun d => (value v ts).map (d :: ·) := by
  rw [← value_gen, ← value_gen, ← tm_gen]; exact Gen.Ef.EfProof.value_cons v t ts

theorem mem_atomVars (x : String) (γ : GP) : x ∈ atomVars M γ ↔ x ∈ gpVars γ := by
  rw [← atomVars_gen]; exact Gen.Ef.EfProof.mem_atomVars x γ

theorem atomHolds_congr {R : Rels} {v w : Vl M} (γ : GP) (h : ∀ x ∈ gpVars γ, v x = w x) : atomHolds R v γ ↔ atomHolds R w γ := by
  rw [← atomHolds_gen, ← atomHolds_gen]; exact Gen.Ef.EfProof.atomHolds_congr γ h

/-! ### The paper's definition -/

/-- `⟦γ⟧_R`: `⟦p(t̄)⟧_R = {v ∣ dom(v) = fv(t̄), ⟦t̄⟧_v ∈ R(p)}` and `⟦x == d⟧_R = {{x ↦ d}}`. -/
def atomSem (R : Rels) : GP → Set (Vl M)
  | .event p zs => {v | v.dom = Term.varsList (tms M (zs.map argTerm)) ∧ ∃ r ∈ R p, value v (zs.map argTerm) = some r}
  | .eqConst x d => {Val.empty.upd x d}

/-- `⋈_{γ ∈ κ} ⟦γ⟧_R`, with the join `⋈` of `lean/paper`. (The join of no atoms has only the empty valuation.) -/
def guardSem (R : Rels) (κ : List GP) : Set (Vl M) := κ.foldl (fun A γ => join A (atomSem R γ)) {Val.empty}

variable (M) in
/-- `⟦κ₁ or … or κₙ if φ⟧_R = {v ∈ ⋃ᵢ ⋈_{γ ∈ κᵢ} ⟦γ⟧_R ∣ v ⊨_R φ}` and `⟦if φ⟧_R = {v ∣ dom(v) = fv(φ), v ⊨_R φ}`. -/
def paperClause (R : Rels) (c : EClause) : Set (Vl M) :=
  if c.patterns.isEmpty then {v | v.dom = filterVars M c.filter ∧ holds R v c.filter}
  else {v | (∃ κ ∈ c.patterns, v ∈ guardSem R κ) ∧ holds R v c.filter}

variable (M) in
def guardVars (κ : List GP) : Set String := {x | ∃ γ ∈ κ, x ∈ atomVars M γ}

variable (M) in
/-- The paper's rule: every variable of the filter occurs in every guard. For a filter let, so do its parameters `xs`; if
    it has no guards, they occur in the filter. (Otherwise `xs = ∅`.) -/
def KeepsRule (xs : Set String) (c : EClause) : Prop :=
  (∀ κ ∈ c.patterns, xs ∪ filterVars M c.filter ⊆ guardVars M κ) ∧ (c.patterns = [] → xs ⊆ filterVars M c.filter)

/-! ### The two definitions agree -/

theorem atomSem_eq (R : Rels) (γ : GP) : atomSem (M := M) R γ = {v | v.dom = atomVars M γ ∧ atomHolds R v γ} := by
  cases γ with
  | event p zs => rfl
  | eqConst x d => exact atom_sem_at (Voc := voc M ∅) (R := fun _ => ∅) (.eq x d)

theorem atomHolds_local (R : Rels) (γ : GP) : Local (fun v : Vl M => atomHolds R v γ) (atomVars M γ) :=
  fun _ _ h => atomHolds_congr γ fun x hx => h x ((mem_atomVars x γ).2 hx)

theorem foldl_guard (R : Rels) : ∀ (κ : List GP) {X : Set String} {P : Vl M → Prop}, Local P X →
    κ.foldl (fun A γ => join A (atomSem R γ)) {v : Vl M | v.dom = X ∧ P v} =
      {v | v.dom = X ∪ guardVars M κ ∧ P v ∧ ∀ γ ∈ κ, atomHolds R v γ}
  | [], X, P, _ => by simp [guardVars]
  | γ :: κ, X, P, h => by
    have h2 : Local (fun v : Vl M => P v ∧ atomHolds R v γ) (X ∪ atomVars M γ) := fun v w hvw =>
      and_congr (h v w fun x hx => hvw x (.inl hx)) (atomHolds_local R γ v w fun x hx => hvw x (.inr hx))
    rw [List.foldl_cons, atomSem_eq, join_char h (atomHolds_local R γ), foldl_guard R κ h2]
    ext v
    have : X ∪ atomVars M γ ∪ guardVars M κ = X ∪ guardVars M (γ :: κ) := by
      ext x; simp [guardVars, or_assoc]
    simp only [this, Set.mem_setOf_eq, List.mem_cons, forall_eq_or_imp, and_assoc]

theorem empty_dom (v : Vl M) : v.dom = ∅ ↔ v = Val.empty := by
  constructor
  · intro h
    funext x
    have : x ∉ v.dom := by rw [h]; exact id
    simpa [Val.dom, Val.empty] using this
  · rintro rfl; ext x; simp [Val.dom, Val.empty]

theorem guardSem_eq (R : Rels) (κ : List GP) :
    guardSem (M := M) R κ = {v | v.dom = guardVars M κ ∧ ∀ γ ∈ κ, atomHolds R v γ} := by
  have h0 : ({Val.empty} : Set (Vl M)) = {v | v.dom = ∅ ∧ True} := by
    ext v; simp only [Set.mem_singleton_iff, Set.mem_setOf_eq, and_true]; exact (empty_dom v).symm
  unfold guardSem
  rw [h0, foldl_guard R κ (P := fun _ => True) fun _ _ _ => Iff.rfl]
  simp

/-- **Difference 1 changes nothing for clauses that keep the paper's rule.** -/
theorem same_as_paper (R : Rels) (xs : Set String) (c : EClause) (h : KeepsRule M xs c) :
    clause M R xs c = paperClause M R c := by
  obtain ⟨h1, h2⟩ := h
  ext v
  unfold clause paperClause
  by_cases hp : c.patterns.isEmpty
  · have hv : xs ∪ filterVars M c.filter = filterVars M c.filter := Set.union_eq_right.2 (h2 (List.isEmpty_iff.1 hp))
    simp only [hp, ↓reduceIte, List.mem_singleton, exists_eq_left, Set.mem_setOf_eq, List.not_mem_nil, false_implies,
      implies_true, true_and, false_and, exists_false, Set.setOf_false, Set.union_empty, hv]
    exact and_comm
  · simp only [hp, Bool.false_eq_true, ↓reduceIte, Set.mem_setOf_eq, guardSem_eq]
    have hv : ∀ κ ∈ c.patterns, xs ∪ {x | ∃ γ ∈ κ, x ∈ atomVars M γ} ∪ filterVars M c.filter = guardVars M κ := by
      intro κ hκ
      have := h1 κ hκ
      exact Set.Subset.antisymm (Set.union_subset (Set.union_subset (Set.subset_union_left.trans this) subset_rfl)
        (Set.subset_union_right.trans this)) (Set.subset_union_right.trans Set.subset_union_left)
    constructor
    · rintro ⟨κ, hκ, ha, hf, hd⟩; exact ⟨⟨κ, hκ, hd.trans (hv κ hκ), ha⟩, hf⟩
    · rintro ⟨⟨κ, hκ, hd, ha⟩, hf⟩; exact ⟨κ, hκ, ha, hf, hd.trans (hv κ hκ).symm⟩

/-- The same for the rows of a definition. -/
theorem rows_same_as_paper (R : Rels) (cols : List (String × Efc.Ty)) (c : EClause) (filter : Bool)
    (h : KeepsRule M (if filter then {x | x ∈ cols.map (·.1)} else ∅) c) :
    rows M R cols c filter = {r | ∃ v ∈ paperClause M R c, (cols.map (·.1)).mapM v = some r} := by
  unfold rows; dsimp only; rw [same_as_paper R _ c h]

/-! ### `paperClause` is the definition of `lean/paper` -/

variable {E : Finset (String × ℕ)}

mutual
def ofTerm : Term (voc M E) → TE
  | .var x => .var x
  | .const d => .lit d
  | .app f ts => .app f (ofTerms ts)
def ofTerms : List (Term (voc M E)) → List TE
  | [] => []
  | t :: ts => ofTerm t :: ofTerms ts
end

def ofArg : GArg (voc M E) → PA
  | .var x => .var x
  | .val d => .lit d

def ofAtom : Paper.Atom (voc M E) → GP
  | .pred e zs => .event e.1.1 (zs.map ofArg)
  | .eq x d => .eqConst x d

def ofFilter : Paper.Filter (voc M E) → FE
  | .tt => .bool true
  | .ff => .bool false
  | .pred e ts => .lookup e.1.1 (ofTerms ts)
  | .and φ ψ => .and (ofFilter φ) (ofFilter ψ)
  | .or φ ψ => .or (ofFilter φ) (ofFilter ψ)
  | .not φ => .not (ofFilter φ)

/-- A clause of the paper as a clause of a file. (The paper has no comparisons: difference 3.) -/
def ofClause : Paper.Clause (voc M E) → EClause
  | .guarded π φ => ⟨π.toList.map (·.toList.map ofAtom), (φ.map ofFilter).getD (.bool true)⟩
  | .filter φ => ⟨[], ofFilter φ⟩

variable (M E) in
/-- An interpretation by names, for the events of `voc M E`. -/
def byName (R : Rels) : Interpretation (voc M E) := fun e => R e.1.1

mutual
theorem eval_ofTerm (v : Vl M) : ∀ t : Term (voc M E), Term.eval v (tm M (ofTerm t)) = Term.eval (Voc := voc M E) v t
  | .var _ => rfl
  | .const _ => rfl
  | .app f ts => by simp only [ofTerm, tm, Term.eval, eval_ofTerms v ts]
theorem eval_ofTerms (v : Vl M) : ∀ ts : List (Term (voc M E)),
    Term.evalList v (tms M (ofTerms ts)) = Term.evalList (Voc := voc M E) v ts
  | [] => rfl
  | t :: ts => by simp only [ofTerms, tms, Term.evalList, eval_ofTerm v t, eval_ofTerms v ts]
end

mutual
theorem vars_ofTerm : ∀ t : Term (voc M E), Term.vars (tm M (ofTerm t)) = Term.vars t
  | .var _ => rfl
  | .const _ => rfl
  | .app _ ts => by simp only [ofTerm, tm, Term.vars, vars_ofTerms ts]
theorem vars_ofTerms : ∀ ts : List (Term (voc M E)), Term.varsList (tms M (ofTerms ts)) = Term.varsList ts
  | [] => rfl
  | t :: ts => by simp only [ofTerms, tms, Term.varsList, vars_ofTerm t, vars_ofTerms ts]
end

theorem args_eval (v : Vl M) : ∀ zs : List (GArg (voc M E)),
    value v ((zs.map ofArg).map argTerm) = zs.mapM (GArg.eval (Voc := voc M E) v)
  | [] => rfl
  | a :: zs => by
    rw [List.map_cons, List.map_cons, List.mapM_cons, value_cons, args_eval v zs]
    cases a with
    | var x => simp only [ofArg, GArg.eval, argTerm, tm, Term.eval]; cases v x <;> cases zs.mapM (GArg.eval (Voc := voc M E) v) <;> rfl
    | val d => simp only [ofArg, GArg.eval, argTerm, tm, Term.eval]; cases zs.mapM (GArg.eval (Voc := voc M E) v) <;> rfl

theorem arg_vars (x : String) (a : GArg (voc M E)) : (x ∈ paVars (ofArg a)) = (x ∈ a.vars) := by
  cases a <;> simp [ofArg, GArg.vars, paVars]

theorem atom_vars (γ : Paper.Atom (voc M E)) : atomVars M (ofAtom γ) = γ.vars := by
  ext x
  rw [mem_atomVars]
  cases γ with
  | pred e zs =>
    simp only [ofAtom, Paper.Atom.vars, gpVars, Set.mem_setOf_eq, List.mem_map, List.mem_flatMap]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩; exact ⟨a, ha, arg_vars x a ▸ hx⟩
    · rintro ⟨a, ha, hx⟩; exact ⟨_, ⟨a, ha, rfl⟩, (arg_vars x a).symm ▸ hx⟩
  | eq y d => simp [ofAtom, Paper.Atom.vars, gpVars]

theorem atom_holds (R : Rels) (v : Vl M) (γ : Paper.Atom (voc M E)) :
    atomHolds R v (ofAtom γ) ↔ AtomAt (byName M E R) v γ := by
  cases γ with
  | pred e zs =>
    simp only [ofAtom, atomHolds, AtomAt, args_eval, byName]
    exact ⟨fun ⟨r, h1, h2⟩ => ⟨r, h2, h1⟩, fun ⟨r, h1, h2⟩ => ⟨r, h2, h1⟩⟩
  | eq x d => exact Iff.rfl

theorem filter_fv : ∀ φ : Paper.Filter (voc M E), filterVars M (ofFilter φ) = φ.fv
  | .tt => rfl
  | .ff => rfl
  | .pred _ ts => vars_ofTerms ts
  | .and φ ψ => by simp only [ofFilter, Filter.fv, filterVars, filter_fv φ, filter_fv ψ]
  | .or φ ψ => by simp only [ofFilter, Filter.fv, filterVars, filter_fv φ, filter_fv ψ]
  | .not φ => by simp only [ofFilter, Filter.fv, filterVars, filter_fv φ]

theorem filter_holds (R : Rels) (v : Vl M) : ∀ φ : Paper.Filter (voc M E), holds R v (ofFilter φ) ↔ φ.holds (byName M E R) v
  | .tt => by simp [ofFilter, Filter.holds, holds]
  | .ff => by simp [ofFilter, Filter.holds, holds]
  | .pred e ts => by
    simp only [ofFilter, Filter.holds, holds, value, eval_ofTerms, byName]
    exact ⟨fun ⟨r, h1, h2⟩ => ⟨r, h2, h1⟩, fun ⟨r, h1, h2⟩ => ⟨r, h2, h1⟩⟩
  | .and φ ψ => and_congr (filter_holds R v φ) (filter_holds R v ψ)
  | .or φ ψ => or_congr (filter_holds R v φ) (filter_holds R v ψ)
  | .not φ => not_congr (filter_holds R v φ)

theorem guard_sem (R : Rels) (κ : EGuard (voc M E)) : guardSem (M := M) R (κ.toList.map ofAtom) = κ.sem (byName M E R) := by
  rw [eguard_at, guardSem_eq]
  have hd : guardVars M (κ.toList.map ofAtom) = varsOf κ.toList := by
    ext x
    simp only [varsOf, guardVars, List.mem_map, Set.mem_setOf_eq]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, hx⟩; exact ⟨g, hg, atom_vars g ▸ hx⟩
    · rintro ⟨g, hg, hx⟩; exact ⟨_, ⟨g, hg, rfl⟩, (atom_vars g).symm ▸ hx⟩
  ext v
  simp only [hd, Set.mem_setOf_eq, List.forall_mem_map, atom_holds]
  exact Iff.rfl

/-- **`paperClause` is the paper's definition** as `lean/paper` has it, for every clause of the paper, whether it keeps the
    rule or not. -/
theorem paperClause_eq (R : Rels) (c : Paper.Clause (voc M E)) : paperClause M R (ofClause c) = c.sem (byName M E R) := by
  cases c with
  | filter φ =>
    ext v
    simp only [ofClause, paperClause, List.isEmpty_nil, ↓reduceIte, Clause.sem, Set.mem_setOf_eq, filter_fv, filter_holds]
    exact Iff.rfl
  | guarded π φ =>
    ext v
    have hf : holds R v ((φ.map ofFilter).getD (.bool true)) ↔ ∀ f ∈ φ, f.holds (byName M E R) v := by
      cases φ with
      | none => simp [holds]
      | some f => simp [filter_holds]
    have hne : (π.toList.map (·.toList.map ofAtom) : List (List GP)).isEmpty = false := rfl
    simp only [ofClause, paperClause, hne, Bool.false_eq_true, ↓reduceIte, Clause.sem, Set.mem_setOf_eq, hf, List.mem_map]
    refine and_congr_left' ⟨?_, ?_⟩
    · rintro ⟨_, ⟨κ, hκ, rfl⟩, hv⟩; exact ⟨κ, hκ, guard_sem R κ ▸ hv⟩
    · rintro ⟨κ, hκ, hv⟩; exact ⟨_, ⟨κ, hκ, rfl⟩, (guard_sem R κ).symm ▸ hv⟩

/-- Both together: a clause of the paper that keeps the rule means in a file what it means in the paper. -/
theorem clause_same_as_paper (R : Rels) (c : Paper.Clause (voc M E)) (h : KeepsRule M ∅ (ofClause c)) :
    clause M R ∅ (ofClause c) = c.sem (byName M E R) :=
  (same_as_paper R ∅ _ h).trans (paperClause_eq R c)

end EnfflashVerified.Named.EfProof
