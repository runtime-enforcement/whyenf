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
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace runA)
open EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary}
open Classical

/-! ### The order -/

/-- Each definition reads no name defined at it or after it, and names are defined once. -/
def Ordered : List (Voc.ℰ × Item Voc.toNames) → Prop
  | [] => True
  | d :: l => (∀ e ∈ d :: l, e.1 ∉ itemReads d.2) ∧ (∀ e ∈ l, e.1 ≠ d.1) ∧ Ordered l

theorem ordered_of_defns (T : Tables Voc) (τ : ℕ) : ∀ l : List (Voc.ℰ × Item Voc.toNames),
    EnfflashCore.Ordered (l.map fun d => itemDefn T τ d.1 d.2) → Ord.Ordered l
  | [], _ => trivial
  | d :: l, ⟨h1, h2, h3⟩ => by
    refine ⟨fun e he => ?_, fun e he => ?_, ordered_of_defns T τ l h3⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact h1
      · exact (h2 _ (List.mem_map_of_mem he)).2
    · exact (h2 _ (List.mem_map_of_mem he)).1

def step (T : Tables Voc) (τ : ℕ) (R : Interpretation Voc) (d : Voc.ℰ × Item Voc.toNames) : Interpretation Voc :=
  Function.update R d.1 (Eval d.2 R T τ)

theorem fold_outside (T : Tables Voc) (τ : ℕ) : ∀ (l : List (Voc.ℰ × Item Voc.toNames)) (R₀ : Interpretation Voc)
    (q : Voc.ℰ), (∀ e ∈ l, e.1 ≠ q) → l.foldl (step T τ) R₀ q = R₀ q
  | [], _, _, _ => rfl
  | d :: l, R₀, q, h => by
    rw [List.foldl_cons, fold_outside T τ l _ q fun e he => h e (List.mem_cons_of_mem _ he)]
    simp [step, Function.update_of_ne (h d List.mem_cons_self).symm]

/-- **The equations of the interpretation.** -/
theorem interp_eqns (T : Tables Voc) (τ : ℕ) : ∀ (l : List (Voc.ℰ × Item Voc.toNames)), Ordered l →
    ∀ (R₀ : Interpretation Voc), ∀ e ∈ l,
      l.foldl (step T τ) R₀ e.1 = Eval e.2 (l.foldl (step T τ) R₀) T τ
  | [], _, _, e, he => absurd he List.not_mem_nil
  | d :: l, ⟨hr, hn, ho⟩, R₀, e, he => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 he with rfl | he
    · rw [fold_outside T τ l _ _ hn]
      simp only [step, Function.update_self]
      refine eval_local _ T τ (fun p hp => ?_)
      by_cases hl : ∃ e ∈ l, e.1 = p
      · obtain ⟨e, he, rfl⟩ := hl
        exact absurd hp (hr e (List.mem_cons_of_mem _ he))
      · push_neg at hl
        rw [fold_outside T τ l _ p hl]
        have : p ≠ e.1 := fun h' => hr e List.mem_cons_self (h' ▸ hp)
        simp [step, Function.update_of_ne this]
    · exact interp_eqns T τ l ho _ e he

/-- **The interpretation is the only solution of its equations.** -/
theorem interp_unique (T : Tables Voc) (τ : ℕ) : ∀ (l : List (Voc.ℰ × Item Voc.toNames)), Ordered l →
    ∀ (R₀ R : Interpretation Voc), (∀ q, (∀ e ∈ l, e.1 ≠ q) → R q = R₀ q) →
      (∀ e ∈ l, R e.1 = Eval e.2 R T τ) → R = l.foldl (step T τ) R₀
  | [], _, R₀, R, h0, _ => funext fun q => h0 q fun _ h => absurd h List.not_mem_nil
  | d :: l, ⟨hr, hn, ho⟩, R₀, R, h0, he => by
    rw [List.foldl_cons]
    refine interp_unique T τ l ho _ R (fun q hq => ?_) fun e h => he e (List.mem_cons_of_mem _ h)
    by_cases hq' : q = d.1
    · subst hq'
      simp only [step, Function.update_self]
      rw [he d List.mem_cons_self]
      exact eval_local _ T τ (fun p hp => (h0 p fun e h h' => hr e h (h' ▸ hp)).symm) |>.symm
    · simp only [step, Function.update_of_ne hq']
      exact h0 q fun e h => by
        rcases List.mem_cons.1 h with rfl | h
        · exact fun h' => hq' h'.symm
        · exact hq e h

/-! ### The commit -/

def base (D C S : Set (REv Voc)) : Interpretation Voc := fun p => {r | (p, r) ∈ (D \ S) ∪ C}

theorem interp_fold (P : Program Voc.toNames) (T : Tables Voc) (τ : ℕ) (D C S : Set (REv Voc)) :
    Interp P ⟨T, τ, D, C, S⟩ = (defsOf P).foldl (step T τ) (base D C S) := by
  rw [interp_evalDefs]; unfold evalDefs; rw [List.foldl_map]; rfl

/-- The equations of the interpretation, for the definitions of a program. -/
theorem interp_def {P : Program Voc.toNames} (hO : Ordered (defsOf P)) (T : Tables Voc) (τ : ℕ) (D C S : Set (REv Voc))
    {d : Voc.ℰ × Item Voc.toNames} (hd : d ∈ defsOf P) :
    Interp P ⟨T, τ, D, C, S⟩ d.1 = Eval d.2 (Interp P ⟨T, τ, D, C, S⟩) T τ := by
  rw [interp_fold]; exact interp_eqns T τ _ hO _ d hd

/-- The table `p` after the update of the table `it` with the interpretation `R`. -/
def bodyOf (R : Interpretation Voc) (T : Tables Voc) (τ : ℕ) : Item Voc.toNames → Set (ℕ × List Voc.𝔻)
  | .table _ false p cols _ a r =>
    (T p \ {e | ∃ c ∈ r, e.2 ∈ rows R c (cols.map Col.var)}) ∪ {e | e.1 = τ ∧ e.2 ∈ rows R a (cols.map Col.var)}
  | _ => ∅

def IsTable (p : Voc.ℰ) : Item Voc.toNames → Prop
  | .table _ false q _ _ _ _ => q = p
  | _ => False

theorem ordered_unique : ∀ {l : List (Voc.ℰ × Item Voc.toNames)}, Ordered l → ∀ {p d d'},
    (p, d) ∈ l → (p, d') ∈ l → d = d'
  | [], _, _, _, _, h, _ => absurd h List.not_mem_nil
  | e :: l, ⟨_, hn, ho⟩, p, d, d', h, h' => by
    rcases List.mem_cons.1 h with rfl | h1 <;> rcases List.mem_cons.1 h' with h2 | h2
    · cases h2; rfl
    · exact absurd rfl (hn (p, d') h2)
    · subst h2; exact absurd rfl (hn (p, d) h1)
    · exact ordered_unique ho h1 h2

theorem table_def {P : Program Voc.toNames} {it : Item Voc.toNames} {p : Voc.ℰ} (hit : it ∈ P.items) (h : IsTable p it) :
    (p, it) ∈ defsOf P := by
  refine Fin.defs_mem hit ?_
  cases it with
  | table ℓ lag q =>
    cases lag
    · cases h; rfl
    · cases h
  | _ => cases h

/-- The order that the engine's proofs use (`commit_spec`). -/
theorem defns_of_ordered (T : Tables Voc) (τ : ℕ) : ∀ l : List (Voc.ℰ × Item Voc.toNames),
    Ord.Ordered l → EnfflashCore.Ordered (l.map fun d => itemDefn T τ d.1 d.2)
  | [], _ => trivial
  | d :: l, ⟨h1, h2, h3⟩ => by
    refine ⟨h1 d List.mem_cons_self, fun d' hd' => ?_, defns_of_ordered T τ l h3⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd'
    exact ⟨h2 e he, h1 e (List.mem_cons_of_mem _ he)⟩

/-! ### Lagged tables, and the whole commit -/

def IsLagged (p : Voc.ℰ) : Item Voc.toNames → Prop
  | .table _ true q _ _ _ _ => q = p
  | _ => False

def lagOf (R : Interpretation Voc) (τ : ℕ) : Item Voc.toNames → Set (ℕ × List Voc.𝔻)
  | .table _ true _ cols _ c _ => {tr | tr.1 = τ ∧ tr.2 ∈ rows R c (cols.map Col.var)}
  | _ => ∅

theorem isLagged_name {q : Voc.ℰ} : ∀ {it : Item Voc.toNames}, IsLagged q it → it.defName? = some q
  | .table _ true _ _ _ _ _, h => by cases h; rfl
  | .table _ false _ _ _ _ _, h => h.elim
  | .let_ .., h | .agg .., h | .rule .., h | .sec .., h => h.elim

/-- **The commit**: each table gets its update, each lagged table the rows of its clause at
    `τ`, with the interpretation of the time-point; other names are unchanged. -/
theorem commit_eq (P : XProgram Voc) (hO : Ordered (defsOf P.prog)) (T : Tables Voc) (τ : ℕ)
    (D C S : Set (REv Voc)) :
    let R := Interp P.prog ⟨T, τ, D, C, S⟩
    (∀ it ∈ P.prog.items, ∀ q, IsTable q it → commit P T τ D C S q = bodyOf R T τ it) ∧
    (∀ it ∈ P.prog.items, ∀ q, IsLagged q it → commit P T τ D C S q = lagOf R τ it) ∧
    (∀ q, (∀ it ∈ P.prog.items, ¬ IsTable q it ∧ ¬ IsLagged q it) → commit P T τ D C S q = T q) := by
  intro R
  have hs := commit_spec P.prog (fun T τ => defns_of_ordered T τ _ hO) P rfl T τ D C S
  refine ⟨fun it hit q hq => ?_, fun it hit q hq => ?_, fun q hq => ?_⟩
  · refine (hs (q, it) (table_def hit hq)).trans ?_
    cases it with
    | table ℓ lag p cols w a r =>
      cases lag with
      | true => exact hq.elim
      | false => cases hq; rfl
    | _ => exact hq.elim
  · refine (hs (q, it) (Fin.defs_mem hit (isLagged_name hq))).trans ?_
    cases it with
    | table ℓ lag p cols w a r =>
      cases lag with
      | true => rfl
      | false => exact hq.elim
    | _ => exact hq.elim
  · unfold commit
    have h1 : ∀ y ∈ P.prog.items, ∀ N, updTable P.prog τ D C S N y q = N q := by
      intro y hy N
      cases y with
      | table ℓ lag p cols w a r =>
        cases lag with
        | true => rfl
        | false => exact Function.update_of_ne (fun e => (hq _ hy).1 e.symm) _ _
      | _ => rfl
    have h2 : ∀ TN, ∀ y ∈ P.prog.items, ∀ N, putLagged TN N y q = N q := by
      intro TN y hy N
      cases y with
      | table ℓ lag p cols w a r =>
        cases lag with
        | false => rfl
        | true => exact Function.update_of_ne (fun e => (hq _ hy).2 e.symm) _ _
      | _ => rfl
    rw [fold_keep _ _ (h2 _), fold_keep _ _ h1]

end EnfflashVerified.Ord
