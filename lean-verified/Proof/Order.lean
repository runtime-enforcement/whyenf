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

/-! ### The commit -/

def base (D C S : Set (REv Voc)) : Interpretation Voc := fun p => {r | (p, r) ∈ (D \ S) ∪ C}

theorem xinterp_fold (P : Program Voc) (T : Tables Voc) (τ : ℕ) (D C S : Set (REv Voc)) :
    XInterp P ⟨T, τ, D, C, S⟩ = P.defs.foldl (step T τ) (base D C S) := rfl

/-- The table `p` after the update of the table `it` with the interpretation `R`. -/
def bodyOf (R : Interpretation Voc) (T : Tables Voc) (τ : ℕ) : Item Voc → Set (ℕ × List Voc.𝔻)
  | .table _ false p cols _ a r =>
    (T p \ {tr | ∃ rr, (match r with | some r => rr ∈ rows R r (cols.map Col.name) | none => False) ∧
        tr.2 = rr}) ∪ {tr | tr.1 = τ ∧ tr.2 ∈ rows R a (cols.map Col.name)}
  | _ => ∅

def IsTable (p : Voc.ℰ) : Item Voc → Prop
  | .table _ false q _ _ _ _ => q = p
  | _ => False

theorem window_upd (s : Set (ℕ × List Voc.𝔻)) (τ n : ℕ) (b : ℕ∞) (Rm A : Set (List Voc.𝔻)) :
    (window ((s \ {tr | ∃ rr, rr ∈ Rm ∧ tr.2 = rr}) ∪ {tr | tr.1 = τ ∧ tr.2 ∈ A}) τ n b \ Rm) ∪
        (if n = 0 then A else ∅) = (window s τ n b \ Rm) ∪ (if n = 0 then A else ∅) := by
  ext x
  simp only [window, Set.mem_union, Set.mem_diff, Set.mem_setOf_eq]
  constructor
  · rintro (⟨⟨t, (⟨hs, hn⟩ | ⟨rfl, ha⟩), h1, h2, h3⟩, hr⟩ | h)
    · exact .inl ⟨⟨t, hs, h1, h2, h3⟩, hr⟩
    · have : n = 0 := by simpa using h2
      subst this; exact .inr (by simpa using ha)
    · exact .inr h
  · rintro (⟨⟨t, hs, h1, h2, h3⟩, hr⟩ | h)
    · exact .inl ⟨⟨t, .inl ⟨hs, fun ⟨rr, hrr, he⟩ => hr (he ▸ hrr)⟩, h1, h2, h3⟩, hr⟩
    · exact .inr h

theorem eval_body (R : Interpretation Voc) (T : Tables Voc) (τ : ℕ) (it : Item Voc) {p : Voc.ℰ}
    (hit : IsTable p it) : XEval it R (Function.update T p (bodyOf R T τ it)) τ = XEval it R T τ := by
  cases it with
  | table ℓ lag q cols w a r =>
    cases lag with
    | true => cases hit
    | false =>
      cases hit
      simp only [XEval, Eval, bodyOf, Function.update_self]
      cases r with
      | none =>
        have := window_upd (T p) τ (w.getD (0, ⊤)).1 (w.getD (0, ⊤)).2 ∅ (rows R a (cols.map Col.name))
        simpa using this
      | some r =>
        exact window_upd (T p) τ _ _ (rows R r (cols.map Col.name)) (rows R a (cols.map Col.name))
  | _ => cases hit

theorem xeval_T (d : Item Voc) {p : Voc.ℰ} (hp : d.defName? = some p) (R : Interpretation Voc)
    {T T' : Tables Voc} (h : T' p = T p) (τ : ℕ) : XEval d R T' τ = XEval d R T τ := by
  cases d with
  | let_ ℓ f q cols c => cases f <;> rfl
  | table ℓ lag q cols w a r =>
    simp only [Item.defName?, Option.some.injEq] at hp
    subst hp
    cases lag <;> simp only [XEval, Eval, h]
  | agg => rfl
  | _ => simp [Item.defName?] at hp

theorem ordered_unique : ∀ {l : List (Voc.ℰ × Item Voc)}, Ordered l → ∀ {p d d'},
    (p, d) ∈ l → (p, d') ∈ l → d = d'
  | [], _, _, _, _, h, _ => absurd h List.not_mem_nil
  | e :: l, ⟨_, hn, ho⟩, p, d, d', h, h' => by
    rcases List.mem_cons.1 h with rfl | h1 <;> rcases List.mem_cons.1 h' with h2 | h2
    · cases h2; rfl
    · exact absurd rfl (hn (p, d') h2)
    · subst h2; exact absurd rfl (hn (p, d) h1)
    · exact ordered_unique ho h1 h2

theorem table_def {P : Program Voc} {it : Item Voc} {p : Voc.ℰ} (hit : it ∈ P.items) (h : IsTable p it) :
    (p, it) ∈ P.defs := by
  refine Fin.defs_mem hit ?_
  cases it with
  | table ℓ lag q =>
    cases lag
    · cases h; rfl
    · cases h
  | _ => cases h

section
variable (P : Program Voc) (τ : ℕ) (D C S : Set (REv Voc)) (T : Tables Voc)

/-- Each table is as in `T`, or updated with the interpretation `R`. -/
def Good (R : Interpretation Voc) (T' : Tables Voc) : Prop :=
  ∀ q, T' q = T q ∨ ∃ it ∈ P.items, IsTable q it ∧ T' q = bodyOf R T τ it

/-- **During the commit, the interpretation does not change.** -/
theorem good_interp (hO : Ordered P.defs) {T' : Tables Voc}
    (hT : Good P τ T (XInterp P ⟨T, τ, D, C, S⟩) T') :
    XInterp P ⟨T', τ, D, C, S⟩ = XInterp P ⟨T, τ, D, C, S⟩ := by
  set R := XInterp P ⟨T, τ, D, C, S⟩
  rw [xinterp_fold]
  symm
  refine interp_unique T' τ P.defs hO _ R (fun q hq => fold_outside T τ _ _ q hq) fun e he => ?_
  rw [show R e.1 = XEval e.2 R T τ from interp_eqns T τ _ hO _ e he]
  have hn := Fin.defs_name (show (e.1, e.2) ∈ P.defs from he)
  rcases hT e.1 with h | ⟨it, hit, hti, h⟩
  · exact (xeval_T e.2 hn R h τ).symm
  · have : it = e.2 := ordered_unique hO (table_def hit hti) he
    subst this
    have h1 : XEval e.2 R T' τ = XEval e.2 R (Function.update T e.1 (bodyOf R T τ e.2)) τ :=
      xeval_T _ hn R (by simp [h]) τ
    rw [h1, eval_body R T τ e.2 hti]

/-- The tables of `its` are distinct. -/
def Distinct (its : List (Item Voc)) : Prop :=
  its.Pairwise fun i j => ∀ q, IsTable q i → ¬ IsTable q j

theorem upd_fold (hO : Ordered P.defs) : ∀ (its : List (Item Voc)) (T' : Tables Voc),
    (∀ it ∈ its, it ∈ P.items) → Distinct its →
    Good P τ T (XInterp P ⟨T, τ, D, C, S⟩) T' → (∀ it ∈ its, ∀ q, IsTable q it → T' q = T q) →
    let T'' := its.foldl (XupdTable P τ D C S) T'
    Good P τ T (XInterp P ⟨T, τ, D, C, S⟩) T'' ∧
      (∀ it ∈ its, ∀ q, IsTable q it → T'' q = bodyOf (XInterp P ⟨T, τ, D, C, S⟩) T τ it) ∧
      (∀ q, (∀ it ∈ its, ¬ IsTable q it) → T'' q = T' q)
  | [], T', _, _, hG, _ => ⟨hG, by simp, fun _ _ => rfl⟩
  | it :: its, T', hits, hd, hG, hT => by
    set R := XInterp P ⟨T, τ, D, C, S⟩
    have hdist := List.pairwise_cons.1 hd
    -- One step.
    have hstep : ∃ T₁, XupdTable P τ D C S T' it = T₁ ∧ Good P τ T R T₁ ∧
        (∀ q, IsTable q it → T₁ q = bodyOf R T τ it) ∧ (∀ q, ¬ IsTable q it → T₁ q = T' q) := by
      have hR := good_interp P τ D C S T hO hG
      cases it with
      | table ℓ lag p cols w a r =>
        cases lag with
        | true =>
          exact ⟨_, rfl, hG, fun q h => h.elim, fun q _ => rfl⟩
        | false =>
          have hTp : T' p = T p := hT _ List.mem_cons_self p rfl
          refine ⟨_, rfl, fun q => ?_, fun q hq => ?_, fun q hq => ?_⟩
          · by_cases hq : q = p
            · subst hq
              refine .inr ⟨_, hits _ List.mem_cons_self, rfl, ?_⟩
              simp only [XupdTable, Function.update_self, hR, hTp, bodyOf]; try rfl
            · simp only [XupdTable, Function.update_of_ne hq]
              exact hG q
          · cases hq
            simp only [XupdTable, Function.update_self, hR, hTp, bodyOf]; try rfl
          · have : q ≠ p := fun h => hq (h ▸ rfl)
            simp only [XupdTable, Function.update_of_ne this]
      | _ => exact ⟨_, rfl, hG, fun q h => h.elim, fun q _ => rfl⟩
    obtain ⟨T₁, h1, hG1, hb1, ho1⟩ := hstep
    simp only [List.foldl_cons, h1]
    have ih := upd_fold hO its T₁ (fun i hi => hits i (List.mem_cons_of_mem _ hi)) hdist.2 hG1
      (fun i hi q hq => by
        rw [ho1 q fun h => hdist.1 i hi q h hq]
        exact hT i (List.mem_cons_of_mem _ hi) q hq)
    refine ⟨ih.1, fun i hi q hq => ?_, fun q hq => ?_⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · rw [ih.2.2 q fun j hj hj' => hdist.1 j hj q hq hj']
        exact hb1 q hq
      · exact ih.2.1 i hi q hq
    · rw [ih.2.2 q fun j hj => hq j (List.mem_cons_of_mem _ hj)]
      exact ho1 q (hq _ List.mem_cons_self)

end

/-! ### Lagged tables, and the whole commit -/

def IsLagged (p : Voc.ℰ) : Item Voc → Prop
  | .table _ true q _ _ _ _ => q = p
  | _ => False

def lagOf (R : Interpretation Voc) (τ : ℕ) : Item Voc → Set (ℕ × List Voc.𝔻)
  | .table _ true _ cols _ c _ => {tr | tr.1 = τ ∧ tr.2 ∈ rows R c (cols.map Col.name)}
  | _ => ∅

theorem isTable_name {q : Voc.ℰ} : ∀ {it : Item Voc}, IsTable q it → it.defName? = some q
  | .table _ false _ _ _ _ _, h => by cases h; rfl
  | .table _ true _ _ _ _ _, h => h.elim
  | .let_ .., h | .agg .., h | .rule .., h | .sec .., h => h.elim

theorem isLagged_name {q : Voc.ℰ} : ∀ {it : Item Voc}, IsLagged q it → it.defName? = some q
  | .table _ true _ _ _ _ _, h => by cases h; rfl
  | .table _ false _ _ _ _ _, h => h.elim
  | .let_ .., h | .agg .., h | .rule .., h | .sec .., h => h.elim

/-- The items define distinct names. -/
def DistinctD (its : List (Item Voc)) : Prop :=
  its.Pairwise fun i j => ∀ q, i.defName? = some q → j.defName? ≠ some q

theorem ordered_pairwise : ∀ {l : List (Voc.ℰ × Item Voc)}, Ordered l → l.Pairwise fun a b => a.1 ≠ b.1
  | [], _ => .nil
  | d :: l, ⟨_, hn, ho⟩ => List.pairwise_cons.2 ⟨fun e he h => hn e he h.symm, ordered_pairwise ho⟩

theorem distinct_of_ordered {P : Program Voc} (hO : Ordered P.defs) : DistinctD P.items := by
  have h := ordered_pairwise hO
  simp only [Program.defs, List.pairwise_filterMap] at h
  refine h.imp fun {i j} hij q hi hj => ?_
  exact hij (q, i) (by simp [hi]) (q, j) (by simp [hj]) rfl

theorem distinct_tables {its : List (Item Voc)} (h : DistinctD its) : Distinct its :=
  h.imp fun {_ _} hij q hi hj => hij q (isTable_name hi) (isTable_name hj)

theorem lag_fold (P : Program Voc) (τ : ℕ) (D C S : Set (REv Voc)) (T₁ : Tables Voc) :
    ∀ (its : List (Item Voc)) (TT : Tables Voc × Tables Voc), DistinctD its →
    let TT' := its.foldl (XupdLagged P τ D C S T₁) TT
    (∀ it ∈ its, ∀ q, IsLagged q it → TT'.1 q = lagOf (XInterp P ⟨T₁, τ, D, C, S⟩) τ it) ∧
      (∀ q, (∀ it ∈ its, ¬ IsLagged q it) → TT'.1 q = TT.1 q)
  | [], TT, _ => ⟨by simp, fun _ _ => rfl⟩
  | it :: its, TT, hd => by
    have hdist := List.pairwise_cons.1 hd
    have hstep : (∀ q, IsLagged q it → (XupdLagged P τ D C S T₁ TT it).1 q =
          lagOf (XInterp P ⟨T₁, τ, D, C, S⟩) τ it) ∧
        (∀ q, ¬ IsLagged q it → (XupdLagged P τ D C S T₁ TT it).1 q = TT.1 q) := by
      cases it with
      | table ℓ lag p cols w a r =>
        cases lag with
        | true =>
          refine ⟨fun q hq => ?_, fun q hq => ?_⟩
          · cases hq; simp [XupdLagged, lagOf]
          · have : q ≠ p := fun h => hq (h ▸ rfl)
            simp [XupdLagged, Function.update_of_ne this]
        | false => exact ⟨fun q h => h.elim, fun q _ => rfl⟩
      | _ => exact ⟨fun q h => h.elim, fun q _ => rfl⟩
    have ih := lag_fold P τ D C S T₁ its (XupdLagged P τ D C S T₁ TT it) hdist.2
    simp only [List.foldl_cons]
    refine ⟨fun i hi q hq => ?_, fun q hq => ?_⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · rw [ih.2 q fun j hj hj' => hdist.1 j hj q (isLagged_name hq) (isLagged_name hj')]
        exact hstep.1 q hq
      · exact ih.1 i hi q hq
    · rw [ih.2 q fun j hj => hq j (List.mem_cons_of_mem _ hj)]
      exact hstep.2 q (hq _ List.mem_cons_self)

/-- **The commit**: each table gets its update, each lagged table the rows of its clause at
    `τ`, with the interpretation of the time-point; other names are unchanged. -/
theorem commit_eq (P : XProgram Voc) (hO : Ordered P.prog.defs) (T : Tables Voc) (τ : ℕ)
    (D C S : Set (REv Voc)) :
    let R := XInterp P.prog ⟨T, τ, D, C, S⟩
    (∀ it ∈ P.prog.items, ∀ q, IsTable q it → commit P T τ D C S q = bodyOf R T τ it) ∧
    (∀ it ∈ P.prog.items, ∀ q, IsLagged q it → commit P T τ D C S q = lagOf R τ it) ∧
    (∀ q, (∀ it ∈ P.prog.items, ¬ IsTable q it ∧ ¬ IsLagged q it) → commit P T τ D C S q = T q) := by
  intro R
  have hd := distinct_of_ordered hO
  have hu := upd_fold P.prog τ D C S T hO P.prog.items T (fun _ h => h) (distinct_tables hd)
    (fun q => .inl rfl) (fun _ _ _ _ => rfl)
  set T₁ := P.prog.items.foldl (XupdTable P.prog τ D C S) T
  have hR : XInterp P.prog ⟨T₁, τ, D, C, S⟩ = R := good_interp P.prog τ D C S T hO hu.1
  have hl := lag_fold P.prog τ D C S T₁ P.prog.items (T₁, T₁) hd
  rw [hR] at hl
  have hc : commit P T τ D C S = (P.prog.items.foldl (XupdLagged P.prog τ D C S T₁) (T₁, T₁)).1 := rfl
  refine ⟨fun it hit q hq => ?_, fun it hit q hq => hc ▸ hl.1 it hit q hq, fun q hq => ?_⟩
  · rw [hc, hl.2 q fun j hj hj' => ?_]
    · exact hu.2.1 it hit q hq
    · have : it = j := ordered_unique hO (table_def hit hq) (Fin.defs_mem hj (isLagged_name hj'))
      subst this
      cases it with
      | table ℓ lag => cases lag <;> simp_all [IsTable, IsLagged]
      | _ => exact hq.elim
  · rw [hc, hl.2 q fun j hj => (hq j hj).2]
    exact hu.2.2 q fun j hj => (hq j hj).1

end EnfflashVerified.Ord
