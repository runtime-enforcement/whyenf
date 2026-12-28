/-
  The C2 theorems for aggregations (`agg_row_ref`), filter lets (`filter_let_row_ref`) and held
  tables (`held_row_ref`), with the clauses that the engine runs after the rewrites.
-/
import Proof.Compiler.Refined
import Proof.Compiler.Agg
import Proof.Compiler.FilterLet
import Proof.Compiler.Held
namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof Aeneas.Std

variable {V : Type} [Vals V]

variable {S : EnfflashCore.Sem V} {M : EFNames V} {N : Names Efc.TVar V}

/-- **The clause of an aggregation holds where its trigger's formula does, and only there**,
    after the rewrites (which keep all values: `Ref` on all variables). -/
theorem agg_clause_iff_ref (hC : Compat M N) {σA σP σC : Draft.Str S.voc} (hσ : CmpOk M N σA)
    {t : Efc.Enf.Trigger} {c : EF.EClause} (ht : EF.triggerToClause t = .ok c)
    (hwf : EF.filterWeaker false t.filter = true) (hex : t.guards.all (·.all EF.exactGuard) = true)
    {φf : UFormula S.voc} (hφf : formula N t.filter = some φf)
    {φ : UFormula S.voc} (hφ : formula N (EF.triggerFormula t) = some φ)
    {c' : EF.EClause} (href : Ref M σA Set.univ c c')
    {ec : enfflash_core.eval.Clause V} {fr : Nat} (hL : Loaded M σP σC c' ec fr)
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames c'))
    (hfv : (Mean.clauseF (clauseBack S ec)).fv = φ.fv) (hlt : ∀ y ∈ φ.fv, y.val < fr)
    (w : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) :
    (Mean.clauseF (clauseBack S ec)).sat σC w i ↔ φ.sat σA w i := by
  constructor
  · intro hs
    exact triggerFormula_sat hφ (triggerToClause_exact hC hσ ht (by simpa using hwf)
      (by simpa using hex) hφf w i (loaded_ref_eholds href hL hS hs))
  · intro hs
    obtain ⟨w', hw', hc⟩ := eholds_ref_loaded href.1 hL hS
      (triggerToClause_weaker hC hσ ht w i (trigger_of_formula hφ hs))
    refine (Mean.sat_congr _ σC w w' i fun y hy => ?_).2 hc
    rw [hfv] at hy
    exact (hw' y trivial (hlt y hy)).symm

theorem agg_row_ref (hC : Compat M N) {σA σP σC : Draft.Str S.voc} (hσ : CmpOk M N σA)
    {t : Efc.Enf.Trigger} {c : EF.EClause} (ht : EF.triggerToClause t = .ok c)
    (hwf : EF.filterWeaker false t.filter = true) (hex : t.guards.all (·.all EF.exactGuard) = true)
    {φf : UFormula S.voc} (hφf : formula N t.filter = some φf)
    {φ : UFormula S.voc} (hφ : formula N (EF.triggerFormula t) = some φ)
    {c' : EF.EClause} (href : Ref M σA Set.univ c c')
    {ec : enfflash_core.eval.Clause V} {fr : Nat} (hL : Loaded M σP σC c' ec fr)
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames c'))
    (hfv : (Mean.clauseF (clauseBack S ec)).fv = φ.fv) (hlt : ∀ y ∈ φ.fv, y.val < fr)
    (ys : List U32) (g : S.voc.Ω) (ss : List (Term S.voc.toNames)) (gs : List U32) (v : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) :
    (Draft.Formula.agg ys g ss gs (Mean.clauseF (clauseBack S ec))).sat σC v i ↔
      (Draft.Formula.agg ys g ss gs φ).sat σA v i :=
  agg_congr hfv (agg_clause_iff_ref hC hσ ht hwf hex hφf hφ href hL hS hfv hlt · i) ys g ss gs v

/-- A filter let holds its rows, with a refined clause. -/
theorem filter_let_row_ref (hC : Compat M N) {σA σP σC : Draft.Str S.voc} (hσ : CmpOk M N σA)
    {t : Efc.Enf.Trigger} (hw : EF.filterWeaker true (EF.triggerFormula t) = true)
    {φ : UFormula S.voc} (hφ : formula N (EF.triggerFormula t) = some φ)
    {Y : Set S.voc.𝕍} {c' : EF.EClause}
    (href : CRef M σA Y { patterns := [], filter := EF.filterOf (EF.triggerFormula t) } c')
    {ec : enfflash_core.eval.Clause V} {fr : Nat} (hL : Loaded M σP σC c' ec fr)
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames c'))
    {xs : List U32} (hb : Mean.FBinds (clauseBack S ec) xs) (hcols : ∀ y ∈ xs, y.val < fr ∧ y ∈ Y)
    {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ} (hs : THolds N σA v i t) :
    (Mean.letF (clauseBack S ec) xs).sat σC v i := by
  have he : EHolds M σA v i { patterns := [], filter := EF.filterOf (EF.triggerFormula t) } :=
    ⟨.inl rfl, filterOf_weaker hC hσ hw hφ v i (triggerFormula_sat hφ hs)⟩
  obtain ⟨v', hv', hc⟩ := eholds_ref_loaded href hL hS he
  exact Mean.clauseF_letF_fbinds hb hc fun y hy => hv' y (hcols y hy).2 (hcols y hy).1

/-- **A row of a held table comes from its trigger**, with a refined add clause. -/
theorem held_row_ref (hC : Compat M N) {σA σP σC : Draft.Str S.voc} (hσ : CmpOk M N σA)
    {t : Efc.Enf.Trigger} {c : EF.EClause} {n n' : ℕ}
    (h : (EF.exactTriggerToClause t).run n = .ok (c, n'))
    (hwf : EF.filterWeaker false t.filter = true) {φ : UFormula S.voc}
    (hφ : formula N t.filter = some φ) (marked : Bool) {Y : Set S.voc.𝕍} {c' : EF.EClause}
    (href : Ref M σA Y (if marked then EF.addGuard (EF.outTp "_held") c else c) c')
    {ec : enfflash_core.eval.Clause V} {fr : Nat} (hL : Loaded M σP σC c' ec fr)
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames c'))
    {xs : List Aeneas.Std.U32} {v : (S.voc.𝕍 → S.voc.𝔻)} {j : ℕ} (hs : (Mean.letF (clauseBack S ec) xs).sat σC v j) :
    ∃ w : (S.voc.𝕍 → S.voc.𝔻), (∀ x ∈ xs, w x = v x) ∧ THolds N σA w j t := by
  obtain ⟨w, hw, hc⟩ := Mean.letF_clauseF hs
  have he := loaded_ref_eholds href hL hS hc
  have he' : EHolds M σA w j c := by
    cases marked
    · exact he
    · exact addGuard_rev he
  exact ⟨w, hw, exactTriggerToClause_exact hC hσ h hwf hφ he'⟩

end EnfflashVerified
