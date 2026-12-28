/-
  `Eval` of the compiled items on a history.
-/
import Paper.Proof.Hist

namespace Paper
open Draft (Signature Vocabulary Names Term Formula Interval Str Event DB DBOf Enforcer Val)
open EnfflashVerified.EfNew (Seq Trace runA)
open Draft (NList Ty Col Label GArg Atom Filter Clause Item REv Tables Interpretation window rows Eval)

open Classical

variable {Voc : Vocabulary}

theorem atoms_gdisj (π : GDisj Voc) :
    π.toFormula.atoms = {a | ∃ κ ∈ π, a ∈ κ.toFormula.atoms} := by
  induction π with
  | nil => simp [GDisj.toFormula, Formula.bot, Formula.atoms]
  | cons κ π ih =>
    simp only [GDisj.toFormula, List.foldr_cons, Formula.or, Formula.atoms] at ih ⊢
    rw [ih]; ext a; simp

theorem atoms_prod_sub (π₁ π₂ : GDisj Voc) :
    (π₁.prod π₂).toFormula.atoms ⊆ π₁.toFormula.atoms ∪ π₂.toFormula.atoms := by
  rw [atoms_gdisj, atoms_gdisj, atoms_gdisj]
  rintro a ⟨κ, hκ, ha⟩
  simp only [GDisj.prod, List.mem_flatMap, List.mem_map] at hκ
  obtain ⟨κ₁, h₁, κ₂, h₂, rfl⟩ := hκ
  have : ∀ κ κ' : GConj Voc, (κ ++ κ').toFormula.atoms = κ.toFormula.atoms ∪ κ'.toFormula.atoms := by
    intro κ κ'
    induction κ with
    | nil => simp [GConj.toFormula, Formula.atoms]
    | cons γ κ ih =>
      simp only [List.cons_append, GConj.toFormula, List.foldr_cons, Formula.atoms] at ih ⊢
      rw [ih, Set.union_assoc]
  rw [this] at ha
  rcases ha with ha | ha
  · exact Or.inl ⟨κ₁, h₁, ha⟩
  · exact Or.inr ⟨κ₂, h₂, ha⟩

theorem GX.atoms_sub {m : Set Voc.ℰ} {p X Φ π φ} (h : GX m p X Φ π φ) :
    π.toFormula.atoms ⊆ Φ.atoms ∧ φ.atoms ⊆ Φ.atoms := by
  induction h with
  | none => simp [GDisj.toFormula, GConj.toFormula, Formula.or, Formula.bot, Formula.atoms]
  | vac => simp [GDisj.toFormula, Formula.bot, Formula.atoms]
  | pred => simp [GDisj.toFormula, GConj.toFormula, Formula.or, Formula.bot, Formula.atoms,
      GAtom.toFormula]
  | eq => simp [GDisj.toFormula, GConj.toFormula, Formula.or, Formula.bot, Formula.atoms,
      GAtom.toFormula]
  | andPos _ _ _ ih₁ ih₂ =>
    refine ⟨(atoms_prod_sub _ _).trans (Set.union_subset_union ih₁.1 ih₂.1), ?_⟩
    simp only [Formula.atoms]; exact Set.union_subset_union ih₁.2 ih₂.2
  | andNeg _ _ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · have : ∀ π₁ π₂ : GDisj Voc, (π₁ ++ π₂).toFormula.atoms =
          π₁.toFormula.atoms ∪ π₂.toFormula.atoms := by
        intro π₁ π₂; rw [atoms_gdisj, atoms_gdisj, atoms_gdisj]; ext a
        simp only [List.mem_append, Set.mem_setOf_eq, Set.mem_union]
        constructor
        · rintro ⟨κ, h | h, ha⟩
          · exact Or.inl ⟨κ, h, ha⟩
          · exact Or.inr ⟨κ, h, ha⟩
        · rintro (⟨κ, h, ha⟩ | ⟨κ, h, ha⟩)
          · exact ⟨κ, Or.inl h, ha⟩
          · exact ⟨κ, Or.inr h, ha⟩
      rw [this]; simp only [Formula.atoms]; exact Set.union_subset_union ih₁.1 ih₂.1
    · simp only [Formula.atoms, Formula.imp, Formula.or]
      exact Set.union_subset_union (Set.union_subset ih₁.1 ih₁.2) (Set.union_subset ih₂.1 ih₂.2)
  | neg _ ih => exact ih

theorem GuardClause.preds_sub {m : Set Voc.ℰ} {X : Set Voc.𝕍} {Φ : Formula Voc} {a : Clause Voc.toNames}
    {π : GDisj Voc} {ψ : Formula Voc} (hg : Guards m X Φ = some (π, ψ)) :
    (Formula.and π.toFormula ψ).preds ⊆ Φ.preds := by
  obtain ⟨h1, h2⟩ := (Guards_spec hg).atoms_sub
  simp only [Formula.preds, Formula.atoms, Set.image_union]
  exact Set.union_subset (Set.image_mono h1) (Set.image_mono h2)

/-- The rows of a compiled clause. -/
theorem rows_guard {R : Interpretation Voc} {S : Str Voc} {j : ℕ}
    {m : Set Voc.ℰ} {X : Set Voc.𝕍} {Φ : Formula Voc} {a : Clause Voc.toNames}
    (ha : GuardClause m X Φ a) (hX : Φ.fv ⊆ X) (hR : ∀ q ∈ Φ.preds, R q = RelOf S j q)
    (xs : List Voc.𝕍) :
    rows R a xs = {r | ∃ v : Val Voc, v.dom = X ∧ Φ.sat S v.tot j ∧ xs.mapM v = some r} := by
  obtain ⟨π, ψ, hg, hc⟩ := ha
  have hsem := clause_sem hR (GuardClause.preds_sub (a := a) hg) hc
  rw [trigSem_guards hg hX] at hsem
  ext r
  simp only [rows, hsem, Set.mem_setOf_eq]
  constructor
  · rintro ⟨v, ⟨h1, h2⟩, h3⟩; exact ⟨v, h1, h2, h3⟩
  · rintro ⟨v, h1, h2, h3⟩; exact ⟨v, ⟨h1, h2⟩, h3⟩

/-! ## Partial and total valuations -/

/-- The values of `w` on `X`. -/
noncomputable def _root_.Draft.Val.ofTot (w : Voc.𝕍 → Voc.𝔻) (X : Set Voc.𝕍) : Val Voc :=
  fun x => if x ∈ X then some (w x) else none

theorem _root_.Draft.Val.ofTot_dom (w : Voc.𝕍 → Voc.𝔻) (X : Set Voc.𝕍) : (Val.ofTot w X).dom = X := by
  ext x; by_cases h : x ∈ X <;> simp [Val.dom, Val.ofTot, h]

theorem _root_.Draft.Val.ofTot_of_mem {w : Voc.𝕍 → Voc.𝔻} {X : Set Voc.𝕍} {x : Voc.𝕍} (h : x ∈ X) :
    Val.ofTot w X x = some (w x) := by simp [Val.ofTot, h]

theorem _root_.Draft.Val.ofTot_tot {w : Voc.𝕍 → Voc.𝔻} {X : Set Voc.𝕍} {x : Voc.𝕍} (h : x ∈ X) :
    (Val.ofTot w X).tot x = w x := by simp [Val.tot, Val.ofTot, h]

/-- `v↾x̄ = r`, with the total valuation. -/
theorem mapM_tot {v : Val Voc} {xs : List Voc.𝕍} {r : List Voc.𝔻} :
    xs.mapM v = some r ↔ (∀ x ∈ xs, x ∈ v.dom) ∧ xs.map v.tot = r := by
  rw [mapM_eq_some]
  constructor
  · intro h
    have hd : ∀ x ∈ xs, x ∈ v.dom := fun x hx => by
      have : v x ∈ r.map some := h ▸ List.mem_map_of_mem hx
      obtain ⟨a, -, ha⟩ := List.mem_map.1 this
      show (v x).isSome; rw [← ha]; rfl
    refine ⟨hd, List.map_injective_iff.2 (Option.some_injective _) ?_⟩
    rw [← h, List.map_map]
    exact List.map_congr_left fun x hx => (Val.some_tot (hd x hx)).symm
  · rintro ⟨hd, rfl⟩
    rw [List.map_map]
    exact List.map_congr_left fun x hx => Val.some_tot (hd x hx)

/-- The rows of a formula, by partial valuations with the domain `X`. -/
theorem rows_dom_eq {S : Str Voc} {j : ℕ} {Φ : Formula Voc} {X : Set Voc.𝕍} {xs : List Voc.𝕍}
    (hfv : Φ.fv ⊆ X) (hxs : ∀ x ∈ xs, x ∈ X) :
    {r | ∃ v : Val Voc, v.dom = X ∧ Φ.sat S v.tot j ∧ xs.mapM v = some r} = RowsAt S j Φ xs := by
  ext r
  simp only [Set.mem_setOf_eq, mapM_tot, RowsAt]
  constructor
  · rintro ⟨v, -, hs, -, hr⟩; exact ⟨v.tot, hr, hs⟩
  · rintro ⟨w, hr, hs⟩
    refine ⟨Val.ofTot w X, Val.ofTot_dom w X,
      (Formula.sat_congr Φ S _ w j fun z hz => Val.ofTot_tot (hfv hz)).2 hs,
      fun x hx => by rw [Val.ofTot_dom]; exact hxs x hx, ?_⟩
    rw [← hr]; exact List.map_congr_left fun x hx => Val.ofTot_tot (hxs x hx)

/-! ## Existential prefixes -/

theorem exs_sat (S : Str Voc) (j : ℕ) (χ : Formula Voc) :
    ∀ (ys : List Voc.𝕍) (v : Voc.𝕍 → Voc.𝔻), (Formula.exs ys χ).sat S v j ↔
      ∃ w : Voc.𝕍 → Voc.𝔻, (∀ z, z ∉ ys → w z = v z) ∧ χ.sat S w j
  | [], v => by
    simp only [Formula.exs, List.foldr_nil, List.not_mem_nil, not_false_eq_true, forall_const]
    constructor
    · intro h; exact ⟨v, fun _ => rfl, h⟩
    · rintro ⟨w, hw, h⟩; rwa [show w = v from funext hw] at h
  | y :: ys, v => by
    rw [show Formula.exs (y :: ys) χ = .ex y (Formula.exs ys χ) from rfl]
    simp only [Formula.sat]
    constructor
    · rintro ⟨d, hd⟩
      obtain ⟨w, h1, h3⟩ := (exs_sat S j χ ys _).1 hd
      refine ⟨w, fun z hz => ?_, h3⟩
      simp only [List.mem_cons, not_or] at hz
      rw [h1 z hz.2, Function.update_of_ne hz.1]
    · rintro ⟨w, h1, h3⟩
      refine ⟨w y, (exs_sat S j χ ys _).2 ⟨w, fun z hz => ?_, h3⟩⟩
      by_cases hzy : z = y
      · subst hzy; simp
      · rw [Function.update_of_ne hzy]; exact h1 z (by simp [hzy, hz])

theorem fv_exs (χ : Formula Voc) : ∀ ys : List Voc.𝕍, (Formula.exs ys χ).fv = χ.fv \ {x | x ∈ ys}
  | [] => by simp [Formula.exs]
  | y :: ys => by
    rw [show Formula.exs (y :: ys) χ = .ex y (Formula.exs ys χ) from rfl]
    simp only [Formula.fv, fv_exs χ ys]
    ext x; simp; tauto

theorem clean_exs (χ : Formula Voc) : ∀ (ys : List Voc.𝕍) (G : Set Voc.𝕍),
    (Formula.exs ys χ).Clean G → ∀ y ∈ ys, y ∉ G
  | [], _, _ => by simp
  | y :: ys, G, h => by
    rw [show Formula.exs (y :: ys) χ = .ex y (Formula.exs ys χ) from rfl] at h
    obtain ⟨hy, h⟩ := h
    intro y' hy'
    rcases List.mem_cons.1 hy' with rfl | hy'
    · exact hy
    · exact fun h' => clean_exs χ ys _ h y' hy' (Or.inl h')

/-- The rows of a present let. -/
theorem present_rows (S : Str Voc) (j : ℕ) {χ : Formula Voc} {ys xs : List Voc.𝕍}
    (hcl : (Formula.exs ys χ).Clean {x | x ∈ xs}) :
    RowsAt S j χ xs = RowsAt S j (Formula.exs ys χ) xs := by
  have hdis := clean_exs χ ys _ hcl
  ext r
  simp only [RowsAt, Set.mem_setOf_eq]
  constructor
  · rintro ⟨v, hr, hs⟩
    exact ⟨v, hr, (exs_sat S j χ ys v).2 ⟨v, fun _ _ => rfl, hs⟩⟩
  · rintro ⟨v, hr, hs⟩
    obtain ⟨w, h1, h3⟩ := (exs_sat S j χ ys v).1 hs
    refine ⟨w, ?_, h3⟩
    rw [← hr]
    exact List.map_congr_left fun x hx => h1 x fun hy => hdis x hy hx

/-! ## Rows of a formula -/

theorem rowsAt_iff {S : Str Voc} {m : ℕ} {φ : Formula Voc} {xs : List Voc.𝕍}
    (hfv : φ.fv ⊆ {x | x ∈ xs}) {v : Voc.𝕍 → Voc.𝔻} {r : List Voc.𝔻} (hv : xs.map v = r) :
    r ∈ RowsAt S m φ xs ↔ φ.sat S v m := by
  constructor
  · rintro ⟨w, hw, hs⟩
    exact (Formula.sat_congr φ S w v m fun x hx => (List.map_inj_left.1 (hw.trans hv.symm)) x (hfv hx)).1 hs
  · intro hs; exact ⟨v, hv, hs⟩

theorem rowsAt_len {S : Str Voc} {m : ℕ} {φ : Formula Voc} {xs : List Voc.𝕍}
    {r : List Voc.𝔻} (h : r ∈ RowsAt S m φ xs) : r.length = xs.length := by
  obtain ⟨v, rfl, -⟩ := h; simp

/-- A total valuation that gives `r` for `x̄`. -/
theorem tot_of_args {xs : List Voc.𝕍} (hnd : xs.Nodup) {r : List Voc.𝔻} (h : r.length = xs.length) :
    ∃ v : Voc.𝕍 → Voc.𝔻, xs.map v = r := by
  refine ⟨fun x => ((xs.zip r).lookup x).getD (Classical.arbitrary _), ?_⟩
  induction xs generalizing r with
  | nil => cases r <;> simp_all
  | cons x xs ih =>
    cases r with
    | nil => simp at h
    | cons a r =>
      obtain ⟨hx, hnd⟩ := List.nodup_cons.1 hnd
      simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, Option.getD_some,
        List.cons.injEq, true_and]
      refine Eq.trans (List.map_congr_left fun y hy => ?_) (ih hnd (by simpa using h))
      have : (y == x) = false := by simpa using fun h : y = x => hx (h ▸ hy)
      simp [this]

/-! ## Windows -/

theorem mem_window {s : Set (ℕ × List Voc.𝔻)} {τ : ℕ} {I : Interval} {r : List Voc.𝔻} :
    r ∈ window s τ (some (I.lo, I.hi)) ↔ ∃ τ', (τ', r) ∈ s ∧ τ' ≤ τ ∧ τ - τ' ∈ I := by
  simp only [window, Set.mem_setOf_eq, Option.mem_def, Option.some.injEq, forall_eq', Interval.mem_def]
  exact ⟨fun ⟨t, a, b, c⟩ => ⟨t, b, a, c⟩, fun ⟨t, b, a, c⟩ => ⟨t, a, b, c⟩⟩

/-- `[window I]` lets in the current time-point: `n = 0`. -/
theorem window_now {I : Interval} : (∀ nb ∈ (some (I.lo, I.hi) : Option (ℕ × Option ℕ)), nb.1 = 0) ↔ 0 ∈ I := by
  simp [Interval.mem_def]

/-- **A table for `φ_l S_I φ_r`** (with `⧫ = ⊤ S`) computes the semantics of the
    since, both before and after its update at the current time-point. -/
theorem since_eval (S : Str Voc) (j : ℕ) (I : Interval) (φl φr : Formula Voc)
    (xs : List Voc.𝕍) (hfvl : φl.fv ⊆ {x | x ∈ xs}) (hfvr : φr.fv ⊆ {x | x ∈ xs})
    (hmono : ∀ m ≤ j, S.τ m ≤ S.τ j) (hnd : xs.Nodup)
    (T : Set (ℕ × List Voc.𝔻))
    (hT : T = {tr | ∃ m < j, tr.1 = S.τ m ∧ tr.2 ∈ RowsAt S m φr xs ∧
        ∀ m', m < m' → m' < j → tr.2 ∈ RowsAt S m' φl xs} ∨
      T = {tr | ∃ m < j + 1, tr.1 = S.τ m ∧ tr.2 ∈ RowsAt S m φr xs ∧
        ∀ m', m < m' → m' < j + 1 → tr.2 ∈ RowsAt S m' φl xs})
    (Rem : Set (List Voc.𝔻)) (hRem : Rem = RowsAt S j (.neg φl) xs) :
    (window T (S.τ j) (some (I.lo, I.hi)) \ Rem) ∪
        {r | (∀ nb ∈ (some (I.lo, I.hi) : Option (ℕ × Option ℕ)), nb.1 = 0) ∧ r ∈ RowsAt S j φr xs} =
      RowsAt S j (.since I φl φr) xs := by
  subst hRem
  have hfv : (Formula.since I φl φr).fv ⊆ {x | x ∈ xs} := Set.union_subset hfvl hfvr
  ext r
  by_cases hlen : r.length = xs.length
  · obtain ⟨v, hv⟩ := tot_of_args hnd hlen
    have hrl : ∀ m, r ∈ RowsAt S m φl xs ↔ φl.sat S v m := fun m => rowsAt_iff hfvl hv
    have hrr : ∀ m, r ∈ RowsAt S m φr xs ↔ φr.sat S v m := fun m => rowsAt_iff hfvr hv
    have hrn : r ∈ RowsAt S j (.neg φl) xs ↔ ¬ φl.sat S v j := rowsAt_iff (φ := .neg φl) hfvl hv
    rw [rowsAt_iff hfv hv]
    simp only [Set.mem_union, Set.mem_sdiff, mem_window, hrn, not_not, window_now, Set.mem_setOf_eq]
    simp only [Formula.sat]
    constructor
    · rintro (⟨⟨τ', hT', hle, hI⟩, hlj⟩ | ⟨h0, hcur⟩)
      · rcases hT with rfl | rfl
        · obtain ⟨m, hm, rfl, h1, h2⟩ := hT'
          exact ⟨m, hm.le, hI, (hrr m).1 h1, fun k hk1 hk2 => by
            rcases Nat.lt_or_eq_of_le hk2 with hk2 | rfl
            · exact (hrl k).1 (h2 k hk1 hk2)
            · exact hlj⟩
        · obtain ⟨m, hm, rfl, h1, h2⟩ := hT'
          exact ⟨m, by omega, hI, (hrr m).1 h1, fun k hk1 hk2 => by
            rcases Nat.lt_or_eq_of_le hk2 with hk2 | rfl
            · exact (hrl k).1 (h2 k hk1 (by omega))
            · exact hlj⟩
      · exact ⟨j, le_rfl, by simpa using h0, (hrr j).1 hcur, fun k h1 h2 => absurd h2 (by omega)⟩
    · rintro ⟨m, hm, hI, hr, hl⟩
      rcases Nat.lt_or_eq_of_le hm with hm | rfl
      · left
        refine ⟨⟨S.τ m, ?_, hmono m hm.le, hI⟩, hl j hm le_rfl⟩
        rcases hT with rfl | rfl
        · exact ⟨m, hm, rfl, (hrr m).2 hr, fun k h1 h2 => (hrl k).2 (hl k h1 h2.le)⟩
        · exact ⟨m, by omega, rfl, (hrr m).2 hr, fun k h1 h2 => (hrl k).2 (hl k h1 (by omega))⟩
      · right
        exact ⟨by simpa using hI, (hrr m).2 hr⟩
  · have hno : r ∉ RowsAt S j (.since I φl φr) xs := fun h => hlen (rowsAt_len h)
    simp only [hno, iff_false, Set.mem_union, Set.mem_sdiff, not_or, not_and, not_not, Set.mem_setOf_eq]
    refine ⟨fun h => ?_, fun _ h => hlen (rowsAt_len h)⟩
    exfalso
    obtain ⟨τ', hT', -⟩ := mem_window.1 h
    rcases hT with rfl | rfl <;> (obtain ⟨m, -, -, h1, -⟩ := hT'; exact hlen (rowsAt_len h1))

/-- **A lagged table for `●_I φ`** computes the semantics of the previous
    operator. -/
theorem prev_eval (S : Str Voc) (j : ℕ) (I : Interval) (φ : Formula Voc)
    (xs : List Voc.𝕍) (hfvφ : φ.fv ⊆ {x | x ∈ xs})
    (hmono : ∀ m ≤ j, S.τ m ≤ S.τ j) (hnd : xs.Nodup) (T : Set (ℕ × List Voc.𝔻))
    (hT : T = {tr | ∃ m, m + 1 = j ∧ tr.1 = S.τ m ∧ tr.2 ∈ RowsAt S m φ xs}) :
    window T (S.τ j) (some (I.lo, I.hi)) = RowsAt S j (.prev I φ) xs := by
  subst hT
  ext r
  by_cases hlen : r.length = xs.length
  · obtain ⟨v, hv⟩ := tot_of_args hnd hlen
    rw [rowsAt_iff (φ := .prev I φ) hfvφ hv, mem_window]
    simp only [Formula.sat, Set.mem_setOf_eq]
    constructor
    · rintro ⟨τ', ⟨m, rfl, rfl, h1⟩, -, hI⟩
      exact ⟨by omega, by simpa using (rowsAt_iff hfvφ hv).1 h1, by simpa using hI⟩
    · rintro ⟨hj, h1, hI⟩
      refine ⟨S.τ (j - 1), ⟨j - 1, by omega, rfl, (rowsAt_iff hfvφ hv).2 h1⟩,
        hmono _ (by omega), hI⟩
  · have hno : r ∉ RowsAt S j (.prev I φ) xs := fun h => hlen (rowsAt_len h)
    simp only [hno, iff_false, mem_window, not_exists, not_and]
    rintro τ' ⟨m, -, -, h1⟩; exact absurd (rowsAt_len h1) hlen

/-! ## Aggregations -/

theorem evalList?_some {v : Val Voc} : ∀ {ts : List (Term Voc)} {r : List Voc.𝔻}, Draft.evalList? v ts = some r →
    (∀ t ∈ ts, t.vars Voc ⊆ v.dom) ∧ ts.map (Term.eval Voc v.tot) = r := by
  intro ts r h
  have h := (mapM_eq_some _ _ _).1 h
  have hd : ∀ t ∈ ts, t.vars Voc ⊆ v.dom := fun t ht => by
    have : Term.eval? v t ∈ r.map some := h ▸ List.mem_map_of_mem ht
    obtain ⟨a, -, ha⟩ := List.mem_map.1 this
    by_contra hn
    simp only [Term.eval?, if_neg hn] at ha
    cases ha
  refine ⟨hd, List.map_injective_iff.2 (Option.some_injective _) ?_⟩
  rw [← h, List.map_map]
  exact List.map_congr_left fun t ht => (Term.eval?_tot fun x hx => hd t ht hx).symm

/-- The columns of a row by their names. -/
theorem lookup_zip : ∀ {ys : List Voc.𝕍} {w : List Voc.𝔻}, ys.Nodup → w.length = ys.length →
    ys.map (fun y => (ys.zip w).lookup y) = w.map some
  | [], [], _, _ => rfl
  | y :: ys, a :: w, hnd, h => by
    obtain ⟨hy, hnd⟩ := List.nodup_cons.1 hnd
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, List.cons.injEq, true_and]
    rw [← lookup_zip hnd (by simpa using h)]
    refine List.map_congr_left fun z hz => ?_
    have : (z == y) = false := by simpa using fun h : z = y => hy (h ▸ hz)
    simp [this]

/-- The group of `v` in the semantics of the aggregation (total valuations) is the image of the group of `u` in `Eval`
    (valuations on `fv φ`). -/
theorem group_image {S : Str Voc} {j : ℕ} {φ : Formula Voc} {gs : List Voc.𝕍} {u : Val Voc} {v : Voc.𝕍 → Voc.𝔻}
    (hgs : ∀ x ∈ gs, x ∈ φ.fv) (huv : ∀ x ∈ gs, u x = some (v x)) (A : Set (Val Voc))
    (hA : A = {v' : Val Voc | (v'.dom = φ.fv ∧ φ.sat S v'.tot j) ∧ gs.map v' = gs.map u}) :
    let g : Val Voc → Voc.𝕍 → Voc.𝔻 := fun v' x => if x ∈ φ.fv then v'.tot x else v x
    {v' | φ.sat S v' j ∧ (∀ x ∈ gs, v' x = v x) ∧ ∀ x ∉ φ.fv, v' x = v x} = g '' A ∧ Set.InjOn g A := by
  subst hA
  intro g
  have hg : ∀ v', ∀ x ∈ φ.fv, g v' x = v'.tot x := fun v' x hx => if_pos hx
  constructor
  · ext w
    constructor
    · rintro ⟨hs, h1, h2⟩
      have ht : ∀ x ∈ φ.fv, (Val.ofTot w φ.fv).tot x = w x := fun x hx => Val.ofTot_tot hx
      refine ⟨Val.ofTot w φ.fv, ⟨⟨Val.ofTot_dom w _, (Formula.sat_congr φ S _ w j ht).2 hs⟩, ?_⟩, ?_⟩
      · refine List.map_congr_left fun x hx => ?_
        rw [Val.ofTot_of_mem (hgs x hx), h1 x hx, huv x hx]
      · funext x
        by_cases hx : x ∈ φ.fv
        · rw [hg _ x hx, ht x hx]
        · exact (if_neg hx).trans (h2 x hx).symm
    · rintro ⟨v', ⟨⟨hd, hs⟩, hgr⟩, rfl⟩
      refine ⟨(Formula.sat_congr φ S _ v'.tot j (hg v')).2 hs, fun x hx => ?_, fun x hx => if_neg hx⟩
      rw [hg v' x (hgs x hx)]
      exact Val.tot_eq ((List.map_inj_left.1 hgr x hx).trans (huv x hx))
  · rintro v₁ ⟨⟨hd₁, -⟩, -⟩ v₂ ⟨⟨hd₂, -⟩, -⟩ he
    funext x
    by_cases hx : x ∈ φ.fv
    · rw [Val.some_tot (v := v₁) (x := x) (show x ∈ v₁.dom from hd₁ ▸ hx),
        Val.some_tot (v := v₂) (x := x) (show x ∈ v₂.dom from hd₂ ▸ hx), ← hg v₁ x hx, ← hg v₂ x hx, he]
    · have h₁ : x ∉ v₁.dom := hd₁ ▸ hx
      have h₂ : x ∉ v₂.dom := hd₂ ▸ hx
      simp only [Val.dom, Set.mem_setOf_eq, Option.not_isSome_iff_eq_none] at h₁ h₂
      rw [h₁, h₂]

/-- The multisets that the aggregation gets are the same. -/
theorem group_rows {φ : Formula Voc} {ss : List (Term Voc)} {v : Voc.𝕍 → Voc.𝔻} {A : Set (Val Voc)}
    {B : Set (Voc.𝕍 → Voc.𝔻)} (hss : ∀ t ∈ ss, t.vars Voc ⊆ φ.fv)
    (hB : B = (fun (v' : Val Voc) x => if x ∈ φ.fv then v'.tot x else v x) '' A)
    (hinj : Set.InjOn (fun (v' : Val Voc) x => if x ∈ φ.fv then v'.tot x else v x) A)
    (hA : A.Finite) (hBf : B.Finite) :
    hBf.toFinset.val.map (fun v' => ss.map (Term.eval Voc v')) =
      hA.toFinset.val.map fun v' => ss.map (Term.eval Voc v'.tot) := by
  subst hB
  have he : hBf.toFinset = hA.toFinset.image (fun (v' : Val Voc) x => if x ∈ φ.fv then v'.tot x else v x) := by
    ext; simp
  rw [he, Finset.image_val_of_injOn (by simpa using hinj), Multiset.map_map]
  refine Multiset.map_congr rfl fun v' _ => ?_
  exact Term.map_eval_congr _ _ ss fun x ⟨t, ht, hx⟩ => if_pos (hss t ht hx)

/-- **An aggregation let** computes the semantics of the aggregation. -/
theorem agg_eval (S : Str Voc) (j : ℕ) (R : Interpretation Voc) (T : Tables Voc)
    (τ : ℕ) (φ : Formula Voc) (ys gs xs : List Voc.𝕍) (ω : Voc.Ω) (ss : List (Term Voc))
    (c : Clause Voc.toNames) (ℓ : Option Label) (p : Voc.ℰ) (cols : List (Col Voc.toNames))
    (hc : c.sem R ∅ = {v | v.dom = φ.fv ∧ φ.sat S v.tot j}) (hcols : cols.map Col.var = xs) (hxs : xs = gs ++ ys)
    (hnd : (gs ++ ys).Nodup) (hlen : ∀ M, ∀ w ∈ Voc.ωhat ω ys.length M, w.length = ys.length) :
    Eval (.agg ℓ p cols ω ss gs ys c) R T τ = RowsAt S j (.agg ys ω ss gs φ) xs := by
  subst hxs
  obtain ⟨-, hndy, hdis⟩ := List.nodup_append.1 hnd
  have hng : ∀ y ∈ ys, y ∉ gs := fun y hy hg => hdis y hg y hy rfl
  ext row
  simp only [Eval, hc, hcols, Set.mem_setOf_eq, RowsAt]
  constructor
  · rintro ⟨u, ⟨hud, hus⟩, fin, M, hM, w, hw, hrow⟩
    rw [mapM_eq_some] at hrow
    set f : Voc.𝕍 → Option Voc.𝔻 := fun x => if x ∈ gs then u x else (ys.zip w).lookup x with hf
    set v : Voc.𝕍 → Voc.𝔻 := fun x => (f x).getD (Classical.arbitrary _) with hv
    have hfv : ∀ x ∈ gs ++ ys, f x = some (v x) := fun x hx => by
      have : f x ∈ row.map some := hrow ▸ List.mem_map_of_mem hx
      obtain ⟨a, -, ha⟩ := List.mem_map.1 this
      simp only [hv, ← ha, Option.getD_some]
    have huv : ∀ x ∈ gs, u x = some (v x) := fun x hx => by
      rw [← hfv x (List.mem_append_left _ hx)]; exact (if_pos hx).symm
    have hgs : ∀ x ∈ gs, x ∈ φ.fv := fun x hx => by
      rw [← hud]; show (u x).isSome; rw [huv x hx]; rfl
    have hysv : ys.map v = w := by
      refine List.map_injective_iff.2 (Option.some_injective _) ?_
      rw [← lookup_zip hndy (hlen M w hw), List.map_map]
      refine List.map_congr_left fun y hy => ?_
      exact (hfv y (List.mem_append_right _ hy)).symm.trans (if_neg (hng y hy))
    have hu : u ∈ fin.toFinset.val := by
      rw [Finset.mem_val, Set.Finite.mem_toFinset]; exact ⟨⟨hud, hus⟩, rfl⟩
    have hss : ∀ t ∈ ss, t.vars Voc ⊆ φ.fv := by
      have : Draft.evalList? u ss ∈ M.map some := hM ▸ Multiset.mem_map_of_mem (fun v => Draft.evalList? v ss) hu
      obtain ⟨r, -, hr⟩ := Multiset.mem_map.1 this
      rw [← hud]; exact (evalList?_some hr.symm).1
    obtain ⟨himg, hinj⟩ := group_image (S := S) (j := j) hgs huv _ rfl
    have hMe : M = fin.toFinset.val.map fun v' => ss.map (Term.eval Voc v'.tot) := by
      refine Multiset.map_injective (Option.some_injective _) ?_
      rw [hM, Multiset.map_map]
      refine Multiset.map_congr rfl fun v' hv' => ?_
      rw [Finset.mem_val, Set.Finite.mem_toFinset] at hv'
      exact Draft.evalList?_tot fun x ⟨t, ht, hx⟩ => show x ∈ v'.dom from hv'.1.1 ▸ hss t ht hx
    refine ⟨v, ?_, ?_⟩
    · refine List.map_injective_iff.2 (Option.some_injective _) ?_
      rw [← hrow, List.map_map]
      exact List.map_congr_left fun x hx => (hfv x hx).symm
    · simp only [Formula.sat]
      have hBf : {v' | φ.sat S v' j ∧ (∀ x ∈ gs, v' x = v x) ∧ ∀ x ∉ φ.fv, v' x = v x}.Finite :=
        himg ▸ fin.image _
      refine ⟨hgs, hss, himg ▸ ⟨_, u, ⟨⟨hud, hus⟩, rfl⟩, rfl⟩, hBf, ?_⟩
      rw [group_rows hss himg hinj fin hBf, ← hMe, hysv]
      exact hw
  · rintro ⟨v, hv, hs⟩
    simp only [Formula.sat] at hs
    obtain ⟨hgs, hss, ⟨u₀, hu₀, hu₁, hu₂⟩, hBf, hmem⟩ := hs
    set u := Val.ofTot u₀ φ.fv with hu
    have hud : u.dom = φ.fv := Val.ofTot_dom _ _
    have hus : φ.sat S u.tot j := (Formula.sat_congr φ S _ u₀ j fun x hx => Val.ofTot_tot hx).2 hu₀
    have huv : ∀ x ∈ gs, u x = some (v x) := fun x hx => by
      rw [hu, Val.ofTot_of_mem (hgs x hx), hu₁ x hx]
    obtain ⟨himg, hinj⟩ := group_image (S := S) (j := j) hgs huv _ rfl
    have fin : {v' : Val Voc | (v'.dom = φ.fv ∧ φ.sat S v'.tot j) ∧ gs.map v' = gs.map u}.Finite :=
      Set.Finite.of_finite_image (himg ▸ hBf) hinj
    refine ⟨u, ⟨hud, hus⟩, fin, _, ?_, ys.map v, group_rows hss himg hinj fin hBf ▸ hmem, ?_⟩
    · rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun v' hv' => ?_
      rw [Finset.mem_val, Set.Finite.mem_toFinset] at hv'
      exact (Draft.evalList?_tot fun x ⟨t, ht, hx⟩ => show x ∈ v'.dom from hv'.1.1 ▸ hss t ht hx).symm
    · rw [mapM_eq_some, ← hv, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      by_cases hg : x ∈ gs
      · rw [if_pos hg]; exact huv x hg
      · rw [if_neg hg]
        have hy : x ∈ ys := (List.mem_append.1 hx).resolve_left hg
        have h := lookup_zip hndy (w := ys.map v) (by simp)
        rw [List.map_map] at h
        exact List.map_inj_left.1 h x hy

end Paper
