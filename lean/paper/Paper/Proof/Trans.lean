/-
  EF clauses (Figure 3, `⟦·⟧_R`) and the MFOTL triggers they are compiled from.
-/
import Paper.Proof.Final

namespace Paper
open Draft (Signature Vocabulary Names Term Formula Interval Str Event DB DBOf Enforcer Val)
open EnfflashVerified.EfNew (Seq Trace runA)

open Draft (GArg Atom Filter Clause EGuard EGuards Interpretation NList)
open Classical

variable {Voc : Vocabulary}

/-- The tuples of the `q`-events of `S` at `j`. -/
def RelOf (S : Str Voc) (j : ℕ) (q : Voc.ℰ) : Set (List Voc.𝔻) :=
  {a | (q, a) ∈ S.D j}

/-- Restriction of a valuation. -/
noncomputable def _root_.Draft.Val.restrict (v : Val Voc) (X : Set Voc.𝕍) : Val Voc :=
  fun y => if y ∈ X then v y else none

theorem _root_.Draft.Val.restrict_dom {v : Val Voc} {X : Set Voc.𝕍} (h : v.Covers X) : (v.restrict X).dom = X := by
  ext y; simp only [Val.dom, Val.restrict, Set.mem_setOf_eq]
  by_cases hy : y ∈ X <;> simp [hy, h y]

theorem _root_.Draft.Val.restrict_agree (v : Val Voc) (X : Set Voc.𝕍) : ∀ y ∈ X, v.restrict X y = v y := by
  intro y hy; simp [Val.restrict, hy]

/-! ## Atoms and guards

  OneEF's clauses (Algorithm2, `Clause.sem`) on partial valuations `v`; the formulas they come from on `v.tot`. -/

theorem toGArg_term {t : Term Voc} {g : GArg Voc.toNames} (h : t.toGArg = some g) : g.term = t := by
  cases t with
  | var x => simp [Term.toGArg] at h; subst h; rfl
  | const c => simp [Term.toGArg] at h; subst h; rfl
  | app => simp [Term.toGArg] at h

theorem toGArgs_term : ∀ {ts : List (Term Voc)} {gs : List (GArg Voc.toNames)},
    List.Forall₂ (fun t g => t.toGArg = some g) ts gs → gs.map GArg.term = ts
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hs => by rw [List.map_cons, toGArg_term h, toGArgs_term hs]

theorem pred_holds_iff {R : Interpretation Voc} {S : Str Voc} {j : ℕ} {p : Voc.ℰ} (hR : R p = RelOf S j p)
    {ts : List (Term Voc)} {v : Val Voc} (hv : (Formula.pred p ts).fv ⊆ v.dom) :
    (∃ r ∈ R p, Draft.evalList? v ts = some r) ↔ (Formula.pred p ts).sat S v.tot j := by
  rw [Draft.evalList?_tot (fun x hx => hv hx), hR]
  simp [RelOf, Formula.sat]

theorem atom_spec {R : Interpretation Voc} {S : Str Voc} {j : ℕ} {N : Set Voc.ℰ}
    (hR : ∀ q ∈ N, R q = RelOf S j q) {γ : GAtom Voc} (hγ : γ.toFormula.preds ⊆ N) {a : Atom Voc.toNames}
    (h : γ.toAtom = some a) :
    a.vars = γ.toFormula.fv ∧
      ∀ v : Val Voc, γ.toFormula.fv ⊆ v.dom → (a.holds R v ↔ γ.toFormula.sat S v.tot j) := by
  cases γ with
  | pred p ts =>
    simp only [GAtom.toAtom, Option.map_eq_some_iff] at h
    obtain ⟨gs, hgs, rfl⟩ := h
    have ht := toGArgs_term (mapM_forall₂ hgs)
    have hp : p ∈ N := hγ ⟨(p, ts), by simp [GAtom.toFormula, Formula.atoms], rfl⟩
    refine ⟨?_, fun v hd => ?_⟩
    · rw [← ht]; ext x; simp [Atom.vars, GAtom.toFormula, Formula.fv]
    · simp only [Atom.holds, ht]
      exact pred_holds_iff (hR p hp) hd
  | eq x c =>
    simp only [GAtom.toAtom, Option.some.injEq] at h; subst h
    refine ⟨by simp [Atom.vars, GAtom.toFormula, Formula.fv, Term.vars], fun v hd => ?_⟩
    have hx : (v x).isSome := hd (by simp [GAtom.toFormula, Formula.fv, Term.vars])
    simp only [Atom.holds, GAtom.toFormula, Formula.sat, Term.eval]
    rw [Draft.Val.some_tot hx]; simp

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ a ∈ l, ∃ b ∈ l', R a b
  | [], [], .nil, a, ha => by simp at ha
  | a :: l, b' :: l', .cons h hs, a', ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b', by simp, h⟩
    · obtain ⟨b, h1, h2⟩ := forall₂_mem_left hs a' ha; exact ⟨b, by simp [h1], h2⟩

/-- The EF guard of `κ` holds of `v` iff `κ` does, when `v` has the variables of `κ`. -/
theorem guard_spec {R : Interpretation Voc} {S : Str Voc} {j : ℕ} {N : Set Voc.ℰ}
    (hR : ∀ q ∈ N, R q = RelOf S j q) {κ : GConj Voc} (hN : ∀ γ ∈ κ, γ.toFormula.preds ⊆ N)
    {as : List (Atom Voc.toNames)} (h : κ.mapM GAtom.toAtom = some as) :
    {x | ∃ a ∈ as, x ∈ a.vars} = κ.toFormula.fv ∧
      ∀ v : Val Voc, κ.toFormula.fv ⊆ v.dom → ((∀ a ∈ as, a.holds R v) ↔ κ.toFormula.sat S v.tot j) := by
  have hf := mapM_forall₂ h
  have hfv : ∀ γ ∈ κ, γ.toFormula.fv ⊆ κ.toFormula.fv := fun γ hγ x hx => by
    rw [fv_gconj]; exact ⟨γ, hγ, hx⟩
  refine ⟨?_, fun v hd => ?_⟩
  · rw [fv_gconj]; ext x; simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, ha, hx⟩
      obtain ⟨γ, hγ, hγa⟩ := forall₂_mem_right hf a ha
      exact ⟨γ, hγ, by rw [← (atom_spec hR (hN γ hγ) hγa).1]; exact hx⟩
    · rintro ⟨γ, hγ, hx⟩
      obtain ⟨a, ha, hγa⟩ := forall₂_mem_left hf γ hγ
      exact ⟨a, ha, by rw [(atom_spec hR (hN γ hγ) hγa).1]; exact hx⟩
  · rw [sat_conj]
    constructor
    · intro H γ hγ
      obtain ⟨a, ha, hγa⟩ := forall₂_mem_left hf γ hγ
      exact ((atom_spec hR (hN γ hγ) hγa).2 v ((hfv γ hγ).trans hd)).1 (H a ha)
    · intro H a ha
      obtain ⟨γ, hγ, hγa⟩ := forall₂_mem_right hf a ha
      exact ((atom_spec hR (hN γ hγ) hγa).2 v ((hfv γ hγ).trans hd)).2 (H γ hγ)

/-! ## Filters and clauses -/

/-- A filter holds of `v` iff its formula does, when `v` has the free variables of the formula. -/
theorem filter_spec {R : Interpretation Voc} {S : Str Voc} {j : ℕ} {N : Set Voc.ℰ}
    (hR : ∀ q ∈ N, R q = RelOf S j q) :
    ∀ {ψ : Formula Voc} {f : Filter Voc.toNames}, ψ.preds ⊆ N → ψ.toFilter = some f →
      f.fv = ψ.fv ∧ ∀ v : Val Voc, ψ.fv ⊆ v.dom → (f.holds R v ↔ ψ.sat S v.tot j)
  | .top, f, _, h => by
    simp [Formula.toFilter] at h; subst h; simp [Filter.holds, Formula.sat, Filter.fv, Formula.fv]
  | .pred p ts, f, hN, h => by
    simp [Formula.toFilter] at h; subst h
    have hp : p ∈ N := hN ⟨(p, ts), by simp [Formula.atoms], rfl⟩
    exact ⟨by simp [Filter.fv, Formula.fv], fun v hd => pred_holds_iff (hR p hp) hd⟩
  | .neg ψ, f, hN, h => by
    simp only [Formula.toFilter, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨f', hf', rfl⟩ := h
    obtain ⟨h1, h2⟩ := filter_spec (ψ := ψ) hR hN hf'
    exact ⟨h1, fun v hd => by simp only [Filter.holds, Formula.sat]; rw [h2 v hd]⟩
  | .and ψ χ, f, hN, h => by
    simp only [Formula.toFilter] at h
    cases h₁ : ψ.toFilter <;> cases h₂ : χ.toFilter <;>
      simp [h₁, h₂, Seq.seq, Option.map_eq_map] at h
    subst h
    have hN1 : ψ.preds ⊆ N := fun q hq => hN (by
      simp only [Formula.preds, Formula.atoms, Set.image_union]; exact Or.inl hq)
    have hN2 : χ.preds ⊆ N := fun q hq => hN (by
      simp only [Formula.preds, Formula.atoms, Set.image_union]; exact Or.inr hq)
    obtain ⟨a1, a2⟩ := filter_spec hR hN1 h₁
    obtain ⟨b1, b2⟩ := filter_spec hR hN2 h₂
    refine ⟨by simp only [Filter.fv, Formula.fv, a1, b1], fun v hd => ?_⟩
    simp only [Filter.holds, Formula.sat]
    rw [a2 v fun x hx => hd (Or.inl hx), b2 v fun x hx => hd (Or.inr hx)]
  | .ex .., _, _, h | .next .., _, _, h | .prev .., _, _, h | .note .., _, _, h | .«until» .., _, _, h
  | .since .., _, _, h | .letin .., _, _, h | .agg .., _, _, h | .eq .., _, _, h => by
    simp [Formula.toFilter] at h

theorem atoms_gdisj_sub (π : GDisj Voc) :
    ∀ κ ∈ π, ∀ γ ∈ κ, γ.toFormula.atoms ⊆ π.toFormula.atoms := by
  induction π with
  | nil => simp
  | cons κ π ih =>
    intro κ' hκ' γ hγ a ha
    simp only [GDisj.toFormula, List.foldr_cons, Formula.or, Formula.atoms] at ih ⊢
    rcases List.mem_cons.1 hκ' with rfl | hκ'
    · left
      clear ih hκ'
      induction κ' with
      | nil => simp at hγ
      | cons γ' κ' ih' =>
        simp only [GConj.toFormula, List.foldr_cons, Formula.atoms] at ih' ⊢
        rcases List.mem_cons.1 hγ with rfl | hγ
        · exact Or.inl ha
        · exact Or.inr (ih' hγ)
    · right; exact ih κ' hκ' γ hγ ha

theorem toNList_toList {α : Type} {l : List α} {n : NList α} (h : toNList l = some n) :
    n.toList = l := by
  cases l with
  | nil => simp [toNList] at h
  | cons a l => simp [toNList] at h; subst h; rfl

/-- The compiled clause denotes the valuations that fire the trigger (`TrigSem`, Basic), for `X = ∅`. -/
theorem clause_sem {R : Interpretation Voc} {S : Str Voc} {j : ℕ} {N : Set Voc.ℰ}
    (hR : ∀ q ∈ N, R q = RelOf S j q) {π : GDisj Voc} {ψ : Formula Voc}
    (hN : (Formula.and π.toFormula ψ).preds ⊆ N) {cl : Clause Voc.toNames}
    (h : toClause π ψ = some cl) : cl.sem R ∅ = TrigSem S j π ψ := by
  have hψ : ψ.preds ⊆ N := fun q hq => hN (by
    simp only [Formula.preds, Formula.atoms, Set.image_union]; exact Or.inr hq)
  have hκN : ∀ κ ∈ π, ∀ γ ∈ κ, γ.toFormula.preds ⊆ N := by
    intro κ hκ γ hγ q hq
    apply hN
    simp only [Formula.preds, Formula.atoms, Set.image_union]
    left
    obtain ⟨a, ha, rfl⟩ := hq
    exact ⟨a, atoms_gdisj_sub π κ hκ γ hγ ha, rfl⟩
  unfold toClause at h
  split at h
  · simp only [Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨f, hf, rfl⟩ := h
    obtain ⟨h1, h2⟩ := filter_spec hR hψ hf
    ext v
    simp only [Clause.sem, TrigSem, Set.mem_setOf_eq, Set.union_empty, h1]
    exact and_congr_right fun hd => h2 v (by rw [hd])
  · rename_i hπ
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨g, hg, f, hf, rfl⟩ := h
    obtain ⟨h1, h2⟩ := filter_spec hR hψ hf
    simp only [GDisj.toEGuards, bind, Option.bind_eq_some_iff] at hg
    obtain ⟨κs, hκs, hg⟩ := hg
    have hl := toNList_toList hg
    have hfa := mapM_forall₂ hκs
    have hT : TrigSem S j π ψ =
        {v | (∃ κ ∈ π, v.dom = κ.toFormula.fv ∪ ψ.fv ∧ κ.toFormula.sat S v.tot j) ∧ ψ.sat S v.tot j} := by
      unfold TrigSem; split
      · exact absurd rfl hπ
      · rfl
    have hfv : {x | ∃ f', f = f' ∧ x ∈ f'.fv} = ψ.fv := by ext x; simp [h1]
    rw [hT]
    ext v
    simp only [Clause.sem, Set.mem_setOf_eq, Set.union_empty, hfv, hl, Option.mem_def, Option.some.injEq,
      forall_eq']
    constructor
    · rintro ⟨κ', hκ', hd, hγ, hf'⟩
      obtain ⟨κ, hκ, hκκ'⟩ := forall₂_mem_right hfa κ' hκ'
      simp only [bind, Option.bind_eq_some_iff] at hκκ'
      obtain ⟨as, has, hκ''⟩ := hκκ'
      have hl' := toNList_toList hκ''
      obtain ⟨g1, g2⟩ := guard_spec hR (hκN κ hκ) has
      rw [hl', g1] at hd; rw [hl'] at hγ
      exact ⟨⟨κ, hκ, hd, (g2 v (by rw [hd]; exact Set.subset_union_left)).1 hγ⟩,
        (h2 v (by rw [hd]; exact Set.subset_union_right)).1 hf'⟩
    · rintro ⟨⟨κ, hκ, hd, hs⟩, hψs⟩
      obtain ⟨κ', hκ', hκκ'⟩ := forall₂_mem_left hfa κ hκ
      simp only [bind, Option.bind_eq_some_iff] at hκκ'
      obtain ⟨as, has, hκ''⟩ := hκκ'
      have hl' := toNList_toList hκ''
      obtain ⟨g1, g2⟩ := guard_spec hR (hκN κ hκ) has
      refine ⟨κ', hκ', by rw [hl', g1]; exact hd, by rw [hl']; exact (g2 v (by rw [hd]; exact Set.subset_union_left)).2 hs,
        (h2 v (by rw [hd]; exact Set.subset_union_right)).2 hψs⟩

end Paper
