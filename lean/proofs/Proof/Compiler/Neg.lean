/-
  `simplifyNeg` negates: if the formula of `simplifyNeg f` holds, that of `f` does not
  (`simplifyNeg_sound`).
-/
import Proof.Compiler.Snow

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}
  {σ : Draft.Str S.voc} {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ}

theorem conj_mem_sat : ∀ (fs : List Efc.Enf.TF) {φ : UFormula S.voc}, conj N fs = some φ → φ.sat σ v i →
    ∀ f ∈ fs, ∃ ψ, formula N f = some ψ ∧ ψ.sat σ v i
  | [], _, _, _, f, hf => by cases hf
  | [g], φ, h, hs, f, hf => by
    rw [List.mem_singleton.1 hf]; exact ⟨φ, h, hs⟩
  | g :: g' :: fs, φ, h, hs, f, hf => by
    simp only [conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨a, ha, hs.1⟩
    · exact conj_mem_sat (g' :: fs) hb hs.2 f hf

theorem disj_mem_sat : ∀ (fs : List Efc.Enf.TF) {φ : UFormula S.voc}, disj N fs = some φ → φ.sat σ v i →
    ∃ f ∈ fs, ∃ ψ, formula N f = some ψ ∧ ψ.sat σ v i
  | [], φ, h, hs => by
    simp only [disj, Option.some.injEq] at h; subst h; exact absurd trivial hs
  | [g], φ, h, hs => ⟨g, .head _, φ, h, hs⟩
  | g :: g' :: fs, φ, h, hs => by
    simp only [disj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp only [UFormula.or, Draft.Formula.sat, not_and, not_not] at hs
    by_cases hsa : a.sat σ v i
    · exact ⟨g, .head _, a, ha, hsa⟩
    · obtain ⟨f, hf, r⟩ := disj_mem_sat (g' :: fs) hb (hs hsa)
      exact ⟨f, .tail _ hf, r⟩

theorem simplifyNegList_mem : ∀ {fs : List Efc.Enf.TF} {f' : Efc.Enf.TF}, f' ∈ EF.simplifyNegList fs →
    ∃ f ∈ fs, f' = EF.simplifyNeg f
  | f :: fs, f', h => by
    simp only [EF.simplifyNegList, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨f, .head _, rfl⟩
    · obtain ⟨g, hg, rfl⟩ := simplifyNegList_mem h; exact ⟨g, .tail _ hg, rfl⟩

theorem simplifyNegList_of_mem : ∀ {fs : List Efc.Enf.TF} {f : Efc.Enf.TF}, f ∈ fs →
    EF.simplifyNeg f ∈ EF.simplifyNegList fs
  | g :: fs, f, h => by
    simp only [EF.simplifyNegList, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr (simplifyNegList_of_mem h)

theorem formula_neg (g : Efc.Enf.TF) (u : Unit) :
    formula (S := S) N (Efc.F.mk (Form.neg g) u) = (formula N g).bind fun a => some (.neg a) := by
  simp only [formula, form, Option.bind_eq_bind]

/-- **`simplifyNeg` negates.** -/
theorem simplifyNeg_sound : ∀ (f : Efc.Enf.TF) {ψ φ : UFormula S.voc},
    formula N (EF.simplifyNeg f) = some ψ → ψ.sat σ v i → formula N f = some φ → ¬ φ.sat σ v i
  | .mk (.neg g) u, ψ, φ, h, hs, hf, hφ => by
    simp only [EF.simplifyNeg] at h
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hf
    obtain ⟨a, ha, rfl⟩ := hf
    rw [h] at ha; cases ha
    exact hφ hs
  | .mk .TT u, ψ, φ, h, hs, hf, hφ => by
    simp only [EF.simplifyNeg, Enf.mkF, formula, form, Option.some.injEq] at h
    subst h; exact hs trivial
  | .mk .FF u, ψ, φ, h, hs, hf, hφ => by
    simp only [formula, form, Option.some.injEq] at hf
    subst hf; exact hφ trivial
  | .mk (.and s fs) u, ψ, φ, h, hs, hf, hφ => by
    simp only [EF.simplifyNeg, Enf.mkF, formula, form] at h
    simp only [formula, form] at hf
    obtain ⟨f', hf', ψ', hψ', hs'⟩ := disj_mem_sat _ h hs
    obtain ⟨f, hfm, rfl⟩ := simplifyNegList_mem hf'
    obtain ⟨φ', hφ', hφs'⟩ := conj_mem_sat fs hf hφ f hfm
    have := List.sizeOf_lt_of_mem hfm
    exact simplifyNeg_sound f hψ' hs' hφ' hφs'
  | .mk (.or s fs) u, ψ, φ, h, hs, hf, hφ => by
    simp only [EF.simplifyNeg, Enf.mkF, formula, form] at h
    simp only [formula, form] at hf
    obtain ⟨f, hfm, φ', hφ', hφs'⟩ := disj_mem_sat fs hf hφ
    obtain ⟨ψ', hψ', hs'⟩ := conj_mem_sat _ h hs _ (simplifyNegList_of_mem hfm)
    have := List.sizeOf_lt_of_mem hfm
    exact simplifyNeg_sound f hψ' hs' hφ' hφs'
  | .mk (.eqConst ..) u, ψ, φ, h, hs, hf, hφ | .mk (.pred ..) u, ψ, φ, h, hs, hf, hφ
  | .mk (.pred' ..) u, ψ, φ, h, hs, hf, hφ | .mk (.flet ..) u, ψ, φ, h, hs, hf, hφ
  | .mk (.flet' ..) u, ψ, φ, h, hs, hf, hφ | .mk (.agg ..) u, ψ, φ, h, hs, hf, hφ
  | .mk (.top ..) u, ψ, φ, h, hs, hf, hφ | .mk (.imp ..) u, ψ, φ, h, hs, hf, hφ
  | .mk (.exists ..) u, ψ, φ, h, hs, hf, hφ | .mk (.forall ..) u, ψ, φ, h, hs, hf, hφ
  | .mk (.prev ..) u, ψ, φ, h, hs, hf, hφ | .mk (.next ..) u, ψ, φ, h, hs, hf, hφ
  | .mk (.once ..) u, ψ, φ, h, hs, hf, hφ | .mk (.eventually ..) u, ψ, φ, h, hs, hf, hφ
  | .mk (.historically ..) u, ψ, φ, h, hs, hf, hφ | .mk (.always ..) u, ψ, φ, h, hs, hf, hφ
  | .mk (.since ..) u, ψ, φ, h, hs, hf, hφ | .mk (.until ..) u, ψ, φ, h, hs, hf, hφ
  | .mk (.type ..) u, ψ, φ, h, hs, hf, hφ | .mk (.label ..) u, ψ, φ, h, hs, hf, hφ => by
    simp only [EF.simplifyNeg, Enf.mkF] at h
    rw [formula_neg, hf] at h
    simp only [Option.bind_some, Option.some.injEq] at h
    subst h; exact hs hφ
termination_by f => sizeOf f
decreasing_by all_goals (simp_wf; omega)

end EnfflashVerified
