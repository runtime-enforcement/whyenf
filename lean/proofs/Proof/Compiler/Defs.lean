/-
  C2: from the meaning of a clause to that of a definition. A definition has the rows of
  `letF c xs` (`Mean.let_meaning`, `table_meaning`, …): the variables of a conjunction of guards
  that are not columns are quantified. A clause that holds (`clauseF`) under a valuation `v'`
  that agrees with `v` on the columns and the filter gives `letF` under `v` (`clauseF_letF`).
-/
import Proof.FormMean

namespace EnfflashVerified.Mean
open Paper EnfflashCore

variable {Voc : Vocabulary}

theorem atomF_fv : ∀ (γ : Atom Voc) (x : Voc.𝕍), x ∈ (atomF γ).fv → x ∈ γ.vars
  | .pred p args, x, hx => by
    simp only [atomF, UFormula.fv] at hx
    induction args with
    | nil => simp [Term.varsList] at hx
    | cons a args ih =>
      simp only [List.map_cons, Term.varsList, Set.mem_union] at hx
      rcases hx with hx | hx
      · cases a with
        | var y =>
          simp only [gargTerm, Term.vars, Set.mem_singleton_iff] at hx; subst hx
          exact ⟨.var _, .head _, rfl⟩
        | val d => simp [gargTerm, Term.vars] at hx
      · obtain ⟨b, hb, hxb⟩ := ih hx
        exact ⟨b, .tail _ hb, hxb⟩
  | .eq y c, x, hx => by
    simpa [atomF, UFormula.fv, Term.vars, Atom.vars] using hx

theorem conjF_fv : ∀ (l : List (Atom Voc)) (x : Voc.𝕍), x ∈ (conjF l).fv → ∃ γ ∈ l, x ∈ γ.vars
  | [], x, hx => by simp [conjF, UFormula.fv] at hx
  | γ :: l, x, hx => by
    simp only [conjF, UFormula.fv, Set.mem_union] at hx
    rcases hx with hx | hx
    · exact ⟨γ, .head _, atomF_fv γ x hx⟩
    · obtain ⟨δ, hδ, h⟩ := conjF_fv l x hx; exact ⟨δ, .tail _ hδ, h⟩

/-- The free variables of the filter of a clause. -/
def filterFv : Clause Voc → Set Voc.𝕍
  | .guarded _ φ => (optF φ).fv
  | .filter φ => (filterF φ).fv

open Classical in
/-- **A clause that holds gives its definition's formula**, under a valuation that agrees on
    the columns and the variables of the filter. -/
theorem clauseF_letF {σ : Str Voc.toSignature} {i : ℕ} {c : Clause Voc} {xs : List Voc.𝕍}
    {v v' : Val Voc} (hs : (clauseF c).sat σ v' i)
    (hag : ∀ x, x ∈ xs ∨ x ∈ filterFv c → v' x = v x) :
    (letF c xs).sat σ v i := by
  cases c with
  | filter φ =>
    simp only [clauseF, letF] at hs ⊢
    exact (sat_congr _ σ v v' i fun x hx => (hag x (.inr hx)).symm).2 hs
  | guarded π φ =>
    simp only [clauseF, UFormula.sat] at hs
    obtain ⟨hd, hf⟩ := hs
    rw [disjF_sat] at hd
    obtain ⟨ψ, hψ, hψs⟩ := hd
    obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 hψ
    simp only [letF]
    rw [disjF_sat]
    refine ⟨_, List.mem_map.2 ⟨κ, hκ, rfl⟩, ?_⟩
    set ys := (guardVarsL κ).filter fun y => y ∉ xs
    rw [exsF_sat]
    refine ⟨fun x => if x ∈ ys then v' x else v x, fun x hx => by simp [hx], fun y hy => ?_, ?_⟩
    · simp only [hy, if_true]
      have hy' := (List.mem_filter.1 hy).1
      rw [guardVarsL_mem] at hy'
      obtain ⟨γ, hγ, hyγ⟩ := hy'
      exact atom_covers γ ((conjF_sat _).1 hψs γ hγ) y hyγ
    · refine (sat_congr _ σ _ v' i fun x hx => ?_).2 ⟨hψs, hf⟩
      by_cases hxy : x ∈ ys
      · simp [hxy]
      · simp only [hxy, if_false]
        simp only [UFormula.fv, Set.mem_union] at hx
        rcases hx with hx | hx
        · obtain ⟨γ, hγ, hxγ⟩ := conjF_fv _ x hx
          have hxg : x ∈ guardVarsL κ := (guardVarsL_mem κ x).2 ⟨γ, hγ, hxγ⟩
          have : x ∈ xs := by
            by_contra hn; exact hxy (List.mem_filter.2 ⟨hxg, by simpa using hn⟩)
          exact (hag x (.inl this)).symm
        · exact (hag x (.inr hx)).symm

open Classical in
/-- **The same, for a clause that binds its columns** (as definitions do, `Binds`): agreeing on
    the columns is enough. -/
theorem clauseF_letF_binds {σ : Str Voc.toSignature} {i : ℕ} {c : Clause Voc} {xs : List Voc.𝕍}
    (hb : Binds c xs) {v v' : Val Voc} (hs : (clauseF c).sat σ v' i) (hag : ∀ x ∈ xs, v' x = v x) :
    (letF c xs).sat σ v i := by
  cases c with
  | filter φ =>
    simp only [clauseF, letF] at hs ⊢
    exact (sat_congr _ σ v v' i fun x hx => by
      rw [fv_filterF, hb.1] at hx; exact absurd hx (Set.notMem_empty x)).2 hs
  | guarded π φ =>
    simp only [clauseF, UFormula.sat] at hs
    obtain ⟨hd, hf⟩ := hs
    rw [disjF_sat] at hd
    obtain ⟨ψ, hψ, hψs⟩ := hd
    obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 hψ
    simp only [letF]
    rw [disjF_sat]
    refine ⟨_, List.mem_map.2 ⟨κ, hκ, rfl⟩, ?_⟩
    set ys := (guardVarsL κ).filter fun y => y ∉ xs
    rw [exsF_sat]
    refine ⟨fun x => if x ∈ ys then v' x else v x, fun x hx => by simp [hx], fun y hy => ?_, ?_⟩
    · simp only [hy, if_true]
      have hy' := (List.mem_filter.1 hy).1
      rw [guardVarsL_mem] at hy'
      obtain ⟨γ, hγ, hyγ⟩ := hy'
      exact atom_covers γ ((conjF_sat _).1 hψs γ hγ) y hyγ
    · refine (sat_congr _ σ _ v' i fun x hx => ?_).2 ⟨hψs, hf⟩
      by_cases hxy : x ∈ ys
      · simp [hxy]
      · simp only [hxy, if_false]
        have hxg : x ∈ guardVarsL κ := by
          simp only [UFormula.fv, Set.mem_union] at hx
          rcases hx with hx | hx
          · obtain ⟨γ, hγ, hxγ⟩ := conjF_fv _ x hx
            exact (guardVarsL_mem κ x).2 ⟨γ, hγ, hxγ⟩
          · cases φ with
            | none => simp [optF, UFormula.fv] at hx
            | some f =>
              exact (guardVarsL_mem κ x).2 ((hb κ hκ).2 f rfl (by simpa [optF, fv_filterF] using hx))
        have : x ∈ xs := by
          by_contra hn; exact hxy (List.mem_filter.2 ⟨hxg, by simpa using hn⟩)
        exact (hag x this).symm

open Classical in
/-- **The same, for a filter let** (`FBinds`): the filter may also use the columns. -/
theorem clauseF_letF_fbinds {σ : Str Voc.toSignature} {i : ℕ} {c : Clause Voc} {xs : List Voc.𝕍}
    (hb : FBinds c xs) {v v' : Val Voc} (hs : (clauseF c).sat σ v' i) (hag : ∀ x ∈ xs, v' x = v x) :
    (letF c xs).sat σ v i := by
  cases c with
  | filter φ =>
    simp only [clauseF, letF] at hs ⊢
    exact (sat_congr _ σ v v' i fun x hx => by
      rw [fv_filterF] at hx; exact (hag x (hb hx)).symm).2 hs
  | guarded π φ =>
    simp only [clauseF, UFormula.sat] at hs
    obtain ⟨hd, hf⟩ := hs
    rw [disjF_sat] at hd
    obtain ⟨ψ, hψ, hψs⟩ := hd
    obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 hψ
    simp only [letF]
    rw [disjF_sat]
    refine ⟨_, List.mem_map.2 ⟨κ, hκ, rfl⟩, ?_⟩
    set ys := (guardVarsL κ).filter fun y => y ∉ xs
    rw [exsF_sat]
    refine ⟨fun x => if x ∈ ys then v' x else v x, fun x hx => by simp [hx], fun y hy => ?_, ?_⟩
    · simp only [hy, if_true]
      have hy' := (List.mem_filter.1 hy).1
      rw [guardVarsL_mem] at hy'
      obtain ⟨γ, hγ, hyγ⟩ := hy'
      exact atom_covers γ ((conjF_sat _).1 hψs γ hγ) y hyγ
    · refine (sat_congr _ σ _ v' i fun x hx => ?_).2 ⟨hψs, hf⟩
      by_cases hxy : x ∈ ys
      · simp [hxy]
      · simp only [hxy, if_false]
        have : x ∈ xs := by
          simp only [UFormula.fv, Set.mem_union] at hx
          rcases hx with hx | hx
          · obtain ⟨γ, hγ, hxγ⟩ := conjF_fv _ x hx
            have hxg : x ∈ guardVarsL κ := (guardVarsL_mem κ x).2 ⟨γ, hγ, hxγ⟩
            by_contra hn; exact hxy (List.mem_filter.2 ⟨hxg, by simpa using hn⟩)
          · cases φ with
            | none => simp [optF, UFormula.fv] at hx
            | some f =>
              rcases (hb κ hκ f rfl) (by simpa [optF, fv_filterF] using hx) with h | h
              · exact h
              · have hxg : x ∈ guardVarsL κ := (guardVarsL_mem κ x).2 h
                by_contra hn; exact hxy (List.mem_filter.2 ⟨hxg, by simpa using hn⟩)
        exact (hag x this).symm

end EnfflashVerified.Mean
