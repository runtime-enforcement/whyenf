/-
  `simplifyNeg` negates exactly: if the formula of `f` does not hold, that of `simplifyNeg f`
  does (`simplifyNeg_complete`, the converse of `simplifyNeg_sound`).
-/
import Proof.Compiler.Neg

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}
  {σ : Draft.Str S.voc} {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ}

theorem conj_all_sat : ∀ (fs : List Efc.Enf.TF) {φ : UFormula S.voc}, conj N fs = some φ →
    (∀ f ∈ fs, ∀ ψ, formula N f = some ψ → ψ.sat σ v i) → φ.sat σ v i
  | [], φ, h, _ => by simp only [conj, Option.some.injEq] at h; subst h; trivial
  | [g], φ, h, hall => hall g (.head _) φ h
  | g :: g' :: gs, φ, h, hall => by
    simp only [conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact ⟨hall g (.head _) a ha, conj_all_sat (g' :: gs) hb (fun f hf => hall f (.tail _ hf))⟩

theorem conj_some_mem : ∀ (fs : List Efc.Enf.TF) {φ : UFormula S.voc}, conj N fs = some φ →
    ∀ f ∈ fs, ∃ ψ, formula (S := S) N f = some ψ
  | [], _, _, f, hf => by cases hf
  | [g], φ, h, f, hf => by rw [List.mem_singleton.1 hf]; exact ⟨φ, h⟩
  | g :: g' :: gs, φ, h, f, hf => by
    simp only [conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨a, ha⟩
    · exact conj_some_mem (g' :: gs) hb f hf

theorem disj_some_mem : ∀ (fs : List Efc.Enf.TF) {φ : UFormula S.voc}, disj N fs = some φ →
    ∀ f ∈ fs, ∃ ψ, formula (S := S) N f = some ψ
  | [], _, _, f, hf => by cases hf
  | [g], φ, h, f, hf => by rw [List.mem_singleton.1 hf]; exact ⟨φ, h⟩
  | g :: g' :: gs, φ, h, f, hf => by
    simp only [disj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨a, ha⟩
    · exact disj_some_mem (g' :: gs) hb f hf

theorem conj_not : ∀ (fs : List Efc.Enf.TF) {φ : UFormula S.voc}, conj N fs = some φ → ¬ φ.sat σ v i →
    ∃ f ∈ fs, ∃ ψ, formula N f = some ψ ∧ ¬ ψ.sat σ v i
  | [], φ, h, hn => by simp only [conj, Option.some.injEq] at h; subst h; exact absurd trivial hn
  | [g], φ, h, hn => ⟨g, .head _, φ, h, hn⟩
  | g :: g' :: gs, φ, h, hn => by
    simp only [conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    by_cases ha' : a.sat σ v i
    · obtain ⟨f, hf, ψ, hψ, hn'⟩ := conj_not (g' :: gs) hb (fun hb' => hn ⟨ha', hb'⟩)
      exact ⟨f, .tail _ hf, ψ, hψ, hn'⟩
    · exact ⟨g, .head _, a, ha, ha'⟩

theorem disj_of_mem : ∀ (fs : List Efc.Enf.TF) {φ : UFormula S.voc}, disj N fs = some φ →
    ∀ f ∈ fs, ∀ ψ, formula N f = some ψ → ψ.sat σ v i → φ.sat σ v i
  | [], _, _, f, hf, _, _, _ => by cases hf
  | [g], φ, h, f, hf, ψ, hψ, hs => by
    rw [List.mem_singleton.1 hf] at hψ
    simp only [disj] at h
    rw [h, Option.some.injEq] at hψ; subst hψ; exact hs
  | g :: g' :: gs, φ, h, f, hf, ψ, hψ, hs => by
    simp only [disj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp only [UFormula.or, Draft.Formula.sat, not_and, not_not]
    rcases List.mem_cons.1 hf with rfl | hf
    · rw [ha, Option.some.injEq] at hψ; subst hψ; exact fun h1 => absurd hs h1
    · exact fun _ => disj_of_mem (g' :: gs) hb f hf ψ hψ hs

/-- **`simplifyNeg` negates exactly.** -/
theorem simplifyNeg_complete : ∀ (f : Efc.Enf.TF) {ψ φ : UFormula S.voc},
    formula N (EF.simplifyNeg f) = some ψ → formula N f = some φ → ¬ φ.sat σ v i → ψ.sat σ v i
  | .mk (.neg g) u, ψ, φ, h, hf, hφ => by
    simp only [EF.simplifyNeg] at h
    simp only [formula, form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hf
    obtain ⟨a, ha, rfl⟩ := hf
    rw [h] at ha; cases ha
    simpa [Draft.Formula.sat] using hφ
  | .mk .TT u, ψ, φ, h, hf, hφ => by
    simp only [formula, form, Option.some.injEq] at hf
    subst hf; exact absurd trivial hφ
  | .mk .FF u, ψ, φ, h, hf, hφ => by
    simp only [EF.simplifyNeg, Enf.mkF, formula, form, Option.some.injEq] at h
    subst h; trivial
  | .mk (.and s fs) u, ψ, φ, h, hf, hφ => by
    simp only [EF.simplifyNeg, Enf.mkF, formula, form] at h
    simp only [formula, form] at hf
    obtain ⟨f, hfm, φ', hφ', hn⟩ := conj_not fs hf hφ
    obtain ⟨ψ', hψ'⟩ := disj_some_mem _ h _ (simplifyNegList_of_mem hfm)
    have := List.sizeOf_lt_of_mem hfm
    exact disj_of_mem _ h _ (simplifyNegList_of_mem hfm) ψ' hψ' (simplifyNeg_complete f hψ' hφ' hn)
  | .mk (.or s fs) u, ψ, φ, h, hf, hφ => by
    simp only [EF.simplifyNeg, Enf.mkF, formula, form] at h
    simp only [formula, form] at hf
    refine conj_all_sat _ h fun g hg ψ' hψ' => ?_
    obtain ⟨f, hfm, rfl⟩ := simplifyNegList_mem hg
    obtain ⟨φ', hφ'⟩ := disj_some_mem fs hf f hfm
    have := List.sizeOf_lt_of_mem hfm
    exact simplifyNeg_complete f hψ' hφ' fun hs => hφ (disj_of_mem fs hf f hfm φ' hφ' hs)
  | .mk (.eqConst ..) u, ψ, φ, h, hf, hφ | .mk (.pred ..) u, ψ, φ, h, hf, hφ
  | .mk (.pred' ..) u, ψ, φ, h, hf, hφ | .mk (.flet ..) u, ψ, φ, h, hf, hφ
  | .mk (.flet' ..) u, ψ, φ, h, hf, hφ | .mk (.agg ..) u, ψ, φ, h, hf, hφ
  | .mk (.top ..) u, ψ, φ, h, hf, hφ | .mk (.imp ..) u, ψ, φ, h, hf, hφ
  | .mk (.exists ..) u, ψ, φ, h, hf, hφ | .mk (.forall ..) u, ψ, φ, h, hf, hφ
  | .mk (.prev ..) u, ψ, φ, h, hf, hφ | .mk (.next ..) u, ψ, φ, h, hf, hφ
  | .mk (.once ..) u, ψ, φ, h, hf, hφ | .mk (.eventually ..) u, ψ, φ, h, hf, hφ
  | .mk (.historically ..) u, ψ, φ, h, hf, hφ | .mk (.always ..) u, ψ, φ, h, hf, hφ
  | .mk (.since ..) u, ψ, φ, h, hf, hφ | .mk (.until ..) u, ψ, φ, h, hf, hφ
  | .mk (.type ..) u, ψ, φ, h, hf, hφ | .mk (.label ..) u, ψ, φ, h, hf, hφ => by
    simp only [EF.simplifyNeg, Enf.mkF] at h
    rw [formula_neg, hf] at h
    simp only [Option.bind_some, Option.some.injEq] at h
    subst h; exact hφ
termination_by f => sizeOf f
decreasing_by all_goals (simp_wf; omega)

end EnfflashVerified
