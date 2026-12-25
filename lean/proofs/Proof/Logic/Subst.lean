/-
  Substituting a constant for a variable in a formula (`substC`), as the compiler does for an
  existential it causes: the result holds for `w` iff the formula does for `w[x ↦ d]`
  (`substC_spec`). A constant has no variables, so nothing is captured.
-/
import Spec.MFOTL
import Paper.Proof.Basic
import Proof.FormMean

namespace EnfflashVerified
open Paper

variable {Voc : Vocabulary}

/-- `φ[d/x]`, on the free occurrences of `x`; none in an aggregation that has `x` free. -/
def UFormula.substC (x : Voc.𝕍) (d : Voc.𝔻) : UFormula Voc → Option (UFormula Voc)
  | .top => some .top
  | .pred e ts => some (.pred e (Term.substList d x ts))
  | .neg φ => (φ.substC x d).map .neg
  | .and φ ψ => do pure (.and (← φ.substC x d) (← ψ.substC x d))
  | .ex y φ => if y = x then some (.ex y φ) else (φ.substC x d).map (.ex y)
  | .next I φ => (φ.substC x d).map (.next I)
  | .prev I φ => (φ.substC x d).map (.prev I)
  | .since I φ ψ => do pure (.since I (← φ.substC x d) (← ψ.substC x d))
  | .«until» I φ ψ => do pure (.«until» I (← φ.substC x d) (← ψ.substC x d))
  | .letin e xs φ ψ => (ψ.substC x d).map (.letin e xs φ)
  | .agg ys ω ss gs φ => if x ∈ ys ∨ x ∈ gs then none else some (.agg ys ω ss gs φ)
  | .eq t c => some (.eq (Term.subst d x t) c)

theorem upd_comm (w : Val Voc) {x y : Voc.𝕍} (h : y ≠ x) (d d' : Voc.𝔻) :
    (w.upd x d).upd y d' = (w.upd y d').upd x d := by
  simp only [Val.upd]; exact Function.update_comm h.symm _ _ _

theorem upd_upd (w : Val Voc) (x : Voc.𝕍) (d d' : Voc.𝔻) : (w.upd x d).upd x d' = w.upd x d' := by
  simp [Val.upd]

theorem substC_spec (x : Voc.𝕍) (d : Voc.𝔻) : ∀ (φ φ' : UFormula Voc), φ.substC x d = some φ' →
    φ'.fv = φ.fv \ {x} ∧ ∀ S w i, φ'.sat S w i ↔ φ.sat S (w.upd x d) i := by
  intro φ
  induction φ with
  | top => intro φ' h; cases h; simp [UFormula.fv, UFormula.sat]
  | pred e ts =>
    intro φ' h; cases h
    refine ⟨Term.varsList_subst d x ts, fun S w i => ?_⟩
    simp only [UFormula.sat, Term.evalList_subst]
  | neg φ ih =>
    intro φ' h
    simp only [UFormula.substC, Option.map_eq_some_iff] at h
    obtain ⟨φ₁, h1, rfl⟩ := h
    obtain ⟨hf, hs⟩ := ih _ h1
    exact ⟨hf, fun S w i => by simp only [UFormula.sat, hs]⟩
  | and φ ψ ihφ ihψ =>
    intro φ' h
    simp only [UFormula.substC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨φ₁, h1, ψ₁, h2, rfl⟩ := h
    obtain ⟨hf1, hs1⟩ := ihφ _ h1
    obtain ⟨hf2, hs2⟩ := ihψ _ h2
    exact ⟨by simp only [UFormula.fv, hf1, hf2, Set.union_diff_distrib],
      fun S w i => by simp only [UFormula.sat, hs1, hs2]⟩
  | ex y φ ih =>
    intro φ' h
    simp only [UFormula.substC] at h
    split_ifs at h with hy
    · cases h; subst hy
      refine ⟨by simp [UFormula.fv], fun S w i => ?_⟩
      simp only [UFormula.sat, upd_upd]
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨φ₁, h1, rfl⟩ := h
      obtain ⟨hf, hs⟩ := ih _ h1
      refine ⟨by simp only [UFormula.fv, hf, Set.diff_diff_comm], fun S w i => ?_⟩
      simp only [UFormula.sat, hs, upd_comm w hy]
  | next I φ ih =>
    intro φ' h
    simp only [UFormula.substC, Option.map_eq_some_iff] at h
    obtain ⟨φ₁, h1, rfl⟩ := h
    obtain ⟨hf, hs⟩ := ih _ h1
    exact ⟨hf, fun S w i => by simp only [UFormula.sat, hs]⟩
  | prev I φ ih =>
    intro φ' h
    simp only [UFormula.substC, Option.map_eq_some_iff] at h
    obtain ⟨φ₁, h1, rfl⟩ := h
    obtain ⟨hf, hs⟩ := ih _ h1
    exact ⟨hf, fun S w i => by simp only [UFormula.sat, hs]⟩
  | since I φ ψ ihφ ihψ =>
    intro φ' h
    simp only [UFormula.substC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨φ₁, h1, ψ₁, h2, rfl⟩ := h
    obtain ⟨hf1, hs1⟩ := ihφ _ h1
    obtain ⟨hf2, hs2⟩ := ihψ _ h2
    exact ⟨by simp only [UFormula.fv, hf1, hf2, Set.union_diff_distrib],
      fun S w i => by simp only [UFormula.sat, hs1, hs2]⟩
  | «until» I φ ψ ihφ ihψ =>
    intro φ' h
    simp only [UFormula.substC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨φ₁, h1, ψ₁, h2, rfl⟩ := h
    obtain ⟨hf1, hs1⟩ := ihφ _ h1
    obtain ⟨hf2, hs2⟩ := ihψ _ h2
    exact ⟨by simp only [UFormula.fv, hf1, hf2, Set.union_diff_distrib],
      fun S w i => by simp only [UFormula.sat, hs1, hs2]⟩
  | letin e xs φ ψ _ ihψ =>
    intro φ' h
    simp only [UFormula.substC, Option.map_eq_some_iff] at h
    obtain ⟨ψ₁, h1, rfl⟩ := h
    obtain ⟨hf, hs⟩ := ihψ _ h1
    exact ⟨hf, fun S w i => by simp only [UFormula.sat, hs]⟩
  | agg ys ω ss gs φ _ =>
    intro φ' h
    simp only [UFormula.substC] at h
    split_ifs at h with hx
    cases h
    push_neg at hx
    have hnot : x ∉ (UFormula.agg ys ω ss gs φ).fv := by
      simp only [UFormula.fv, Set.mem_union, Set.mem_setOf_eq]; tauto
    refine ⟨by rw [Set.diff_singleton_eq_self hnot], fun S w i => ?_⟩
    refine Mean.sat_congr _ S w (w.upd x d) i fun y hy => ?_
    have : y ≠ x := fun h => hnot (h ▸ hy)
    rw [Val.upd_ne _ _ this]
  | eq t c =>
    intro φ' h; cases h
    refine ⟨Term.vars_subst d x t, fun S w i => ?_⟩
    simp only [UFormula.sat, Term.eval_subst]

end EnfflashVerified
