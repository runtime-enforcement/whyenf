/-
  C2, filter lets: the compiler translates the formula of the trigger (`triggerFormula`) into a
  filter. Where the trigger holds, the definition's formula holds on the engine's structure
  (`filter_let_row`).
-/
import Proof.Compiler.Since

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof Aeneas.Std

variable {V : Type} [Vals V]

variable {S : EnfflashCore.Sem V} {M : EFNames V} {N : Names Efc.TVar V}
  {σ : Draft.Str S.voc} {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ}

theorem conj_sat_all : ∀ (fs : List Efc.Enf.TF) {φ : UFormula S.voc}, conj N fs = some φ →
    (∀ f ∈ fs, ∃ ψ, formula N f = some ψ ∧ ψ.sat σ v i) → φ.sat σ v i
  | [], φ, h, _ => by simp only [conj, Option.some.injEq] at h; subst h; trivial
  | [g], φ, h, hs => by
    obtain ⟨ψ, hψ, hψs⟩ := hs g (.head _)
    simp only [conj] at h; rw [h] at hψ; cases hψ; exact hψs
  | g :: g' :: fs, φ, h, hs => by
    simp only [conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨ψ, hψ, hψs⟩ := hs g (.head _)
    rw [ha] at hψ; cases hψ
    exact ⟨hψs, conj_sat_all (g' :: fs) hb fun f hf => hs f (.tail _ hf)⟩

theorem disj_sat_mem : ∀ (fs : List Efc.Enf.TF) {φ : UFormula S.voc}, disj N fs = some φ →
    ∀ f ∈ fs, ∀ ψ, formula N f = some ψ → ψ.sat σ v i → φ.sat σ v i
  | [], _, _, f, hf, _, _, _ => by cases hf
  | [g], φ, h, f, hf, ψ, hψ, hs => by
    rw [List.mem_singleton.1 hf] at hψ
    simp only [disj] at h; rw [h] at hψ; cases hψ; exact hs
  | g :: g' :: fs, φ, h, f, hf, ψ, hψ, hs => by
    simp only [disj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp only [UFormula.or, Draft.Formula.sat, not_and, not_not]
    intro hna
    rcases List.mem_cons.1 hf with rfl | hf
    · rw [ha] at hψ; cases hψ; exact absurd hs hna
    · exact disj_sat_mem (g' :: fs) hb f hf ψ hψ hs

theorem disj_defined : ∀ (fs : List Efc.Enf.TF) {φ : UFormula S.voc}, disj N fs = some φ →
    ∀ f ∈ fs, (formula (S := S) N f).isSome
  | [], _, _, f, hf => by cases hf
  | [g], φ, h, f, hf => by
    rw [List.mem_singleton.1 hf]; simp only [disj] at h; simp [h]
  | g :: g' :: fs, φ, h, f, hf => by
    simp only [disj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rcases List.mem_cons.1 hf with rfl | hf
    · simp [ha]
    · exact disj_defined (g' :: fs) hb f hf

/-- **Where a trigger holds, so does its formula.** -/
theorem triggerFormula_sat {t : Efc.Enf.Trigger} {φ : UFormula S.voc}
    (hφ : formula N (EF.triggerFormula t) = some φ) (hs : THolds N σ v i t) : φ.sat σ v i := by
  obtain ⟨hg, φf, hφf, hfs⟩ := hs
  unfold EF.triggerFormula at hφ
  split at hφ
  · rw [hφ] at hφf; cases hφf; exact hfs
  · rename_i guards hne
    simp only [Enf.mkF, formula, form, conj, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at hφ
    obtain ⟨a, ha, b, hb, rfl⟩ := hφ
    rw [hb] at hφf; cases hφf
    refine ⟨?_, hfs⟩
    rcases hg with hg | ⟨g, hgm, hgs⟩
    · exact absurd hg hne
    · have hgd : ∃ ψ, formula N (Enf.mkF (.and .N g)) = some ψ ∧ ψ.sat σ v i := by
        simp only [Enf.mkF, formula, form]
        cases hc : conj N g with
        | none =>
          exfalso
          have := disj_defined (N := N) _ ha (Enf.mkF (.and .N g)) (List.mem_map.2 ⟨g, hgm, rfl⟩)
          simp [Enf.mkF, formula, form, hc] at this
        | some ψ => exact ⟨ψ, rfl, conj_sat_all g hc hgs⟩
      obtain ⟨ψ, hψ, hψs⟩ := hgd
      exact disj_sat_mem _ ha _ (List.mem_map.2 ⟨g, hgm, rfl⟩) ψ hψ hψs

/-- **A filter let holds its rows**: where its trigger holds, the definition's formula
    (`Mean.filter_meaning`) holds on the engine's structure. -/
theorem filter_let_row (hC : Compat M N) {σP σC : Draft.Str S.voc} (hσ : CmpOk M N σP)
    {t : Efc.Enf.Trigger} (hw : EF.filterWeaker true (EF.triggerFormula t) = true)
    {φ : UFormula S.voc} (hφ : formula N (EF.triggerFormula t) = some φ)
    {ec : enfflash_core.eval.Clause V} {fr : Nat}
    (hL : Loaded M σP σC { patterns := [], filter := EF.filterOf (EF.triggerFormula t) } ec fr)
    {xs : List U32} (hb : Mean.FBinds (clauseBack S ec) xs) (hcols : ∀ y ∈ xs, y.val < fr)
    {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ} (hs : THolds N σP v i t) :
    (Mean.letF (clauseBack S ec) xs).sat σC v i := by
  have he : EHolds M σP v i { patterns := [], filter := EF.filterOf (EF.triggerFormula t) } :=
    ⟨.inl rfl, filterOf_weaker hC hσ hw hφ v i (triggerFormula_sat hφ hs)⟩
  obtain ⟨params, reads, rs, s, t', sf, cc, hrun, hok, hle, hoksf, hA, hR, hlift, hfr⟩ := hL
  obtain ⟨v', hv', hc⟩ := eholds_loaded hrun hok hle hoksf hA hR hlift he
  exact Mean.clauseF_letF_fbinds hb hc fun y hy => hv' y (by rw [hfr]; exact hcols y hy)

end EnfflashVerified
