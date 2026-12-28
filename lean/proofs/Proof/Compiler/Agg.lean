/-
  C2, aggregations: the compiler requires the clause of an aggregation to translate its
  trigger exactly. Then the clause the engine runs holds under exactly the valuations where
  the trigger's formula does (`agg_clause_iff`), and the aggregations over the two agree
  (`agg_congr`, `agg_row`), given that the two have the same free variables, numbered below
  the loader's wildcards.
-/
import Proof.Compiler.FilterLet

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof Aeneas.Std

variable {V : Type} [Vals V]

variable {S : EnfflashCore.Sem V} {M : EFNames V} {N : Names Efc.TVar V}

/-- **Where the formula of a trigger holds, so does the trigger.** -/
theorem trigger_of_formula {σ : Draft.Str S.voc} {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ}
    {t : Efc.Enf.Trigger} {φ : UFormula S.voc}
    (hφ : formula N (EF.triggerFormula t) = some φ) (hs : φ.sat σ v i) : THolds N σ v i t := by
  unfold EF.triggerFormula at hφ
  split at hφ
  · rename_i hg
    exact ⟨.inl hg, φ, hφ, hs⟩
  · simp only [Enf.mkF, formula, form, conj, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at hφ
    obtain ⟨a, ha, b, hb, rfl⟩ := hφ
    refine ⟨.inr ?_, b, hb, hs.2⟩
    obtain ⟨f, hf, ψ, hψ, hψs⟩ := disj_mem_sat _ ha hs.1
    obtain ⟨g, hgm, rfl⟩ := List.mem_map.1 hf
    simp only [formula, form] at hψ
    exact ⟨g, hgm, conj_mem_sat g hψ hψs⟩

/-- **The clause of an aggregation holds where its trigger's formula does, and only there.** -/
theorem agg_clause_iff (hC : Compat M N) {σP σC : Draft.Str S.voc} (hσ : CmpOk M N σP)
    {t : Efc.Enf.Trigger} {c : EF.EClause} (ht : EF.triggerToClause t = .ok c)
    (hwf : EF.filterWeaker false t.filter = true) (hex : t.guards.all (·.all EF.exactGuard) = true)
    {φf : UFormula S.voc} (hφf : formula N t.filter = some φf)
    {φ : UFormula S.voc} (hφ : formula N (EF.triggerFormula t) = some φ)
    {ec : enfflash_core.eval.Clause V} {fr : Nat} (hL : Loaded M σP σC c ec fr)
    (hfv : (Mean.clauseF (clauseBack S ec)).fv = φ.fv) (hlt : ∀ y ∈ φ.fv, y.val < fr)
    (w : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) :
    (Mean.clauseF (clauseBack S ec)).sat σC w i ↔ φ.sat σP w i := by
  obtain ⟨params, reads, rs, s, t', sf, cc, hrun, hok, hle, hoksf, hA, hR, hlift, hfr⟩ := hL
  constructor
  · intro hs
    exact triggerFormula_sat hφ (loaded_trigger_exact hC hσ ht
      (by simpa using hwf) (by simpa using hex) hφf hrun hok hle hA hR hlift hs)
  · intro hs
    obtain ⟨w', hw', hc⟩ := trigger_loaded hC hσ ht hrun hok hle hoksf hA hR hlift
      (trigger_of_formula hφ hs)
    refine (Mean.sat_congr _ σC w w' i fun y hy => ?_).2 hc
    rw [hfv] at hy
    exact (hw' y (by rw [hfr]; exact hlt y hy)).symm

/-- Aggregations over formulas that hold alike and have the same free variables agree. -/
theorem agg_congr {σ₁ σ₂ : Draft.Str S.voc} {φ₁ φ₂ : UFormula S.voc} {i : ℕ}
    (hfv : φ₁.fv = φ₂.fv) (hiff : ∀ w, φ₁.sat σ₁ w i ↔ φ₂.sat σ₂ w i)
    (ys : List U32) (g : S.voc.Ω) (ss : List (Term S.voc.toNames)) (gs : List U32) (v : (S.voc.𝕍 → S.voc.𝔻)) :
    (Draft.Formula.agg ys g ss gs φ₁).sat σ₁ v i ↔ (Draft.Formula.agg ys g ss gs φ₂).sat σ₂ v i := by
  have : {v' : (S.voc.𝕍 → S.voc.𝔻) | φ₁.sat σ₁ v' i ∧ (∀ x ∈ gs, v' x = v x) ∧ ∀ x ∉ φ₁.fv, v' x = v x} =
      {v' | φ₂.sat σ₂ v' i ∧ (∀ x ∈ gs, v' x = v x) ∧ ∀ x ∉ φ₂.fv, v' x = v x} := by
    ext v'; simp only [Set.mem_setOf_eq, hfv, hiff]
  simp only [Draft.Formula.sat]
  rw [this, hfv]

/-- **An aggregation holds its rows**: the aggregation over its clause on the engine's
    structure is that over its trigger's formula. -/
theorem agg_row (hC : Compat M N) {σP σC : Draft.Str S.voc} (hσ : CmpOk M N σP)
    {t : Efc.Enf.Trigger} {c : EF.EClause} (ht : EF.triggerToClause t = .ok c)
    (hwf : EF.filterWeaker false t.filter = true) (hex : t.guards.all (·.all EF.exactGuard) = true)
    {φf : UFormula S.voc} (hφf : formula N t.filter = some φf)
    {φ : UFormula S.voc} (hφ : formula N (EF.triggerFormula t) = some φ)
    {ec : enfflash_core.eval.Clause V} {fr : Nat} (hL : Loaded M σP σC c ec fr)
    (hfv : (Mean.clauseF (clauseBack S ec)).fv = φ.fv) (hlt : ∀ y ∈ φ.fv, y.val < fr)
    (ys : List U32) (g : S.voc.Ω) (ss : List (Term S.voc.toNames)) (gs : List U32) (v : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) :
    (Draft.Formula.agg ys g ss gs (Mean.clauseF (clauseBack S ec))).sat σC v i ↔
      (Draft.Formula.agg ys g ss gs φ).sat σP v i :=
  agg_congr hfv (agg_clause_iff hC hσ ht hwf hex hφf hφ hL hfv hlt · i) ys g ss gs v

end EnfflashVerified
