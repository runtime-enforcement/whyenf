/-
  The C2 theorems for the clauses that the engine runs after the rewrites (`Ref`, `CRef`):
  lets (`let_row_ref`) and tables (`since_table_ref`, `once_table_ref`, `prev_table_ref`).
-/
import Proof.Compiler.CompileRef
import Proof.Compiler.LetRow
import Proof.Compiler.SnowExactW
import Proof.Compiler.Since
import Proof.Compiler.C1Rev
import Proof.Compiler.Same
namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof Aeneas.Std

variable {V : Type} [Vals V]

variable {S : EnfflashCore.Sem V} {M : EFNames V} {N : Names Efc.TVar V}

/-- **A let's trigger gives its row**, for the clause the engine runs after the rewrites that
    refine it (`CRef`), when the columns are among the values a refinement keeps. -/
theorem let_row_ref (hC : Compat M N) {σA σP σC : Draft.Str S.voc} (hσ : CmpOk M N σA)
    {B : ℕ} (hF : FreshOk M B) {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {t : Efc.Enf.Trigger}
    {ex : Bool} {n n' : ℕ} {c : EF.EClause} (hsn : (snowC sg letMap ex t).run n = .ok (c, n'))
    (hB : n' ≤ B)
    {Y : Set S.voc.𝕍} {c' : EF.EClause} (href : CRef M σA Y c c')
    {ec : enfflash_core.eval.Clause V} {fr : Nat} (hL : Loaded M σP σC c' ec fr)
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames c'))
    {xs : List U32} (hb : Mean.Binds (clauseBack S ec) xs)
    (hcols : ∀ y ∈ xs, (∃ x, Apart x ∧ y = N.var x) ∧ y.val < fr ∧ y ∈ Y)
    {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ} (hs : THolds N σA v i t) :
    (Mean.letF (clauseBack S ec) xs).sat σC v i := by
  obtain ⟨params, reads, rs, s, t', sf, cc, hrun, hok, hle, hoksf, hA, hR, hl, rfl⟩ := hL
  obtain ⟨v1, hv1, he⟩ := snowC_weaker hC hσ hF hsn hB v i hs
  obtain ⟨w, hw, he'⟩ := href v1 i he
  obtain ⟨v', hv', hc⟩ := eholds_loaded hrun hok hle hoksf hA hR hl ((eholds_congr (hS i) w).1 he')
  refine Mean.clauseF_letF_binds hb hc fun y hy => ?_
  obtain ⟨⟨x, hx, rfl⟩, hlt, hY⟩ := hcols _ hy
  rw [hv' _ hlt, hw _ hY, hv1 x hx]

/-- A clause that a loaded clause refines: where it holds, the engine's clause holds. -/
theorem eholds_ref_loaded {σA σP σC : Draft.Str S.voc} {Y : Set S.voc.𝕍} {c c' : EF.EClause}
    (href : CRef M σA Y c c') {ec : enfflash_core.eval.Clause V} {fr : Nat}
    (hL : Loaded M σP σC c' ec fr)
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames c')) {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ} (hc : EHolds M σA v i c) :
    ∃ v', (∀ y ∈ Y, y.val < fr → v' y = v y) ∧ (Mean.clauseF (clauseBack S ec)).sat σC v' i := by
  obtain ⟨params, reads, rs, s, t', sf, cc, hrun, hok, hle, hoksf, hA, hR, hl, rfl⟩ := hL
  obtain ⟨w, hw, he'⟩ := href v i hc
  obtain ⟨v', hv', hs⟩ := eholds_loaded hrun hok hle hoksf hA hR hl ((eholds_congr (hS i) w).1 he')
  exact ⟨v', fun y hy hlt => (hv' y hlt).trans (hw y hy), hs⟩

/-- Where the engine's clause holds, so does the clause it refines. -/
theorem loaded_ref_eholds {σA σP σC : Draft.Str S.voc} {Y : Set S.voc.𝕍} {c c' : EF.EClause}
    (href : Ref M σA Y c c') {ec : enfflash_core.eval.Clause V} {fr : Nat}
    (hL : Loaded M σP σC c' ec fr)
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames c')) {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ}
    (hs : (Mean.clauseF (clauseBack S ec)).sat σC v i) : EHolds M σA v i c := by
  obtain ⟨params, reads, rs, s, t', sf, cc, hrun, hok, hle, -, hA, hR, hl, -⟩ := hL
  obtain ⟨_, hg, hf⟩ := clause_is hrun hok hle
  have h1 := clause_sem_rev hA hg hf hl hs
  have h2 := eholds_reord_rev hR hg hf h1
  exact href.2 v i ((eholds_congr (hS i) v).2 (guardFilterVariables_stronger M params h2))

theorem trigger_letF_ref (hC : Compat M N) {σA σP σC : Draft.Str S.voc} (hσ : CmpOk M N σA)
    {t : Efc.Enf.Trigger} {ca : EF.EClause} (hta : EF.triggerToClause t = .ok ca)
    {Y : Set S.voc.𝕍} {ca' : EF.EClause} (href : CRef M σA Y ca ca')
    {ea : enfflash_core.eval.Clause V} {fa : Nat} (hLa : Loaded M σP σC ca' ea fa)
    (hSa : ∀ i, SameAt M σA σP i (EF.clauseNames ca'))
    {xs : List U32} (hba : Mean.Binds (clauseBack S ea) xs) (hcols : ∀ y ∈ xs, y.val < fa ∧ y ∈ Y)
    {v : (S.voc.𝕍 → S.voc.𝔻)} {j : ℕ} (hr : THolds N σA v j t) :
    (Mean.letF (clauseBack S ea) xs).sat σC v j := by
  obtain ⟨v', hv', hc⟩ := eholds_ref_loaded href hLa hSa (triggerToClause_weaker hC hσ hta v j hr)
  exact Mean.clauseF_letF_binds hba hc fun y hy => hv' y (hcols y hy).2 (hcols y hy).1

theorem since_rm_ref (hC : Compat M N) {σA σP σC : Draft.Str S.voc} (hσ : CmpOk M N σA)
    {l : Efc.Enf.Trigger} {c : EF.EClause}
    (ht : EF.triggerToClause { l with filter := EF.simplifyNeg l.filter } = .ok c)
    (hwf : EF.filterWeaker false (EF.simplifyNeg l.filter) = true)
    (hex : l.guards.all (·.all EF.exactGuard) = true)
    {φl φn : UFormula S.voc} (hφl : formula N l.filter = some φl)
    (hφn : formula N (EF.simplifyNeg l.filter) = some φn)
    {xs : List U32} (hfv : ∀ y ∈ φl.fv, y ∈ xs)
    {Y : Set S.voc.𝕍} {c' : EF.EClause} (href : Ref M σA Y c c')
    {ec : enfflash_core.eval.Clause V} {fr : Nat} (hL : Loaded M σP σC c' ec fr)
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames c'))
    {v : (S.voc.𝕍 → S.voc.𝔻)} {k : ℕ} (hk : THolds N σA v k l) :
    ¬ (Mean.letF (clauseBack S ec) xs).sat σC v k := by
  intro hs
  obtain ⟨w, hw, hc⟩ := Mean.letF_clauseF hs
  have ht' := triggerToClause_exact hC hσ ht hwf hex hφn w k (loaded_ref_eholds href hL hS hc)
  obtain ⟨_, φ', hφ', hn⟩ := ht'
  obtain ⟨_, φ'', hφ'', hp⟩ := hk
  rw [hφl] at hφ''; cases hφ''
  apply simplifyNeg_sound l.filter hφ' hn hφl
  exact (Mean.sat_congr φl σA w v k fun y hy => hw y (hfv y hy)).2 hp

/-- **A `since` table holds its rows**, with refined clauses. -/
theorem since_table_ref (hC : Compat M N) {σA σP σC : Draft.Str S.voc} (hσ : CmpOk M N σA)
    (hτ : σC.τ = σP.τ) {l r : Efc.Enf.Trigger} {cl ca : EF.EClause}
    (htl : EF.triggerToClause { l with filter := EF.simplifyNeg l.filter } = .ok cl)
    (hta : EF.triggerToClause r = .ok ca)
    (hwf : EF.filterWeaker false (EF.simplifyNeg l.filter) = true)
    (hex : l.guards.all (·.all EF.exactGuard) = true)
    {φl φn : UFormula S.voc} (hφl : formula N l.filter = some φl)
    (hφn : formula N (EF.simplifyNeg l.filter) = some φn)
    {xs : List U32} (hfv : ∀ y ∈ φl.fv, y ∈ xs) {Y : Set S.voc.𝕍} {cl' ca' : EF.EClause}
    (hrl : Ref M σA Y cl cl') (hra : CRef M σA Y ca ca')
    {el ea : enfflash_core.eval.Clause V} {fl fa : Nat} (hLl : Loaded M σP σC cl' el fl)
    (hSl : ∀ i, SameAt M σA σP i (EF.clauseNames cl'))
    (hLa : Loaded M σP σC ca' ea fa)
    (hSa : ∀ i, SameAt M σA σP i (EF.clauseNames ca')) (hba : Mean.Binds (clauseBack S ea) xs)
    (hcols : ∀ y ∈ xs, y.val < fa ∧ y ∈ Y)
    {I : Draft.Interval} {v : (S.voc.𝕍 → S.voc.𝔻)} {i j : ℕ} (hji : j ≤ i) (hI : σP.τ i - σP.τ j ∈ I)
    (hr : THolds N σA v j r) (hl : ∀ k, j < k → k ≤ i → THolds N σA v k l) :
    (Draft.Formula.since I (.neg (Mean.letF (clauseBack S el) xs)) (Mean.letF (clauseBack S ea) xs)).sat
      σC v i :=
  ⟨j, hji, by rw [hτ]; exact hI, trigger_letF_ref hC hσ hta hra hLa hSa hba hcols hr,
    fun k hjk hki => since_rm_ref hC hσ htl hwf hex hφl hφn hfv hrl hLl hSl (hl k hjk hki)⟩

theorem once_table_ref (hC : Compat M N) {σA σP σC : Draft.Str S.voc} (hσ : CmpOk M N σA)
    (hτ : σC.τ = σP.τ) {t : Efc.Enf.Trigger} {ca : EF.EClause} (hta : EF.triggerToClause t = .ok ca)
    {Y : Set S.voc.𝕍} {ca' : EF.EClause} (hra : CRef M σA Y ca ca')
    {ea : enfflash_core.eval.Clause V} {fa : Nat} (hLa : Loaded M σP σC ca' ea fa)
    (hSa : ∀ i, SameAt M σA σP i (EF.clauseNames ca'))
    {xs : List U32} (hba : Mean.Binds (clauseBack S ea) xs) (hcols : ∀ y ∈ xs, y.val < fa ∧ y ∈ Y)
    {I : Draft.Interval} {v : (S.voc.𝕍 → S.voc.𝔻)} {i j : ℕ} (hji : j ≤ i) (hI : σP.τ i - σP.τ j ∈ I)
    (hr : THolds N σA v j t) :
    (Draft.Formula.since I (.neg (Mean.rmF xs none)) (Mean.letF (clauseBack S ea) xs)).sat σC v i :=
  ⟨j, hji, by rw [hτ]; exact hI, trigger_letF_ref hC hσ hta hra hLa hSa hba hcols hr,
    fun _ _ _ h => h trivial⟩

theorem prev_table_ref (hC : Compat M N) {σA σP σC : Draft.Str S.voc} (hσ : CmpOk M N σA)
    (hτ : σC.τ = σP.τ) {t : Efc.Enf.Trigger} {ca : EF.EClause} (hta : EF.triggerToClause t = .ok ca)
    {Y : Set S.voc.𝕍} {ca' : EF.EClause} (hra : CRef M σA Y ca ca')
    {ea : enfflash_core.eval.Clause V} {fa : Nat} (hLa : Loaded M σP σC ca' ea fa)
    (hSa : ∀ i, SameAt M σA σP i (EF.clauseNames ca'))
    {xs : List U32} (hba : Mean.Binds (clauseBack S ea) xs) (hcols : ∀ y ∈ xs, y.val < fa ∧ y ∈ Y)
    {I : Draft.Interval} {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ} (hi : i > 0) (hI : σP.τ i - σP.τ (i - 1) ∈ I)
    (hr : THolds N σA v (i - 1) t) :
    (Draft.Formula.prev I (Mean.letF (clauseBack S ea) xs)).sat σC v i :=
  ⟨hi, trigger_letF_ref hC hσ hta hra hLa hSa hba hcols hr, by rw [hτ]; exact hI⟩

/-- A filter let with a snow clause holds its rows where its trigger holds, with a refined clause. -/
theorem snow_filter_row_ref (hC : Compat M N) {σA σP σC : Draft.Str S.voc} (hσ : CmpOk M N σA)
    {B : ℕ} (hF : FreshOk M B) {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {t : Efc.Enf.Trigger}
    {ex : Bool} {n n' : ℕ} {c : EF.EClause} (hsn : (snowC sg letMap ex t).run n = .ok (c, n'))
    (hB : n' ≤ B)
    {Y : Set S.voc.𝕍} {c' : EF.EClause} (href : CRef M σA Y c c')
    {ec : enfflash_core.eval.Clause V} {fr : Nat} (hL : Loaded M σP σC c' ec fr)
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames c'))
    {xs : List U32} (hb : Mean.FBinds (clauseBack S ec) xs)
    (hcols : ∀ y ∈ xs, (∃ x, Apart x ∧ y = N.var x) ∧ y.val < fr ∧ y ∈ Y)
    {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ} (hs : THolds N σA v i t) :
    (Mean.letF (clauseBack S ec) xs).sat σC v i := by
  obtain ⟨params, reads, rs, s, t', sf, cc, hrun, hok, hle, hoksf, hA, hR, hl, rfl⟩ := hL
  obtain ⟨v1, hv1, he⟩ := snowC_weaker hC hσ hF hsn hB v i hs
  obtain ⟨w, hw, he'⟩ := href v1 i he
  obtain ⟨v', hv', hc⟩ := eholds_loaded hrun hok hle hoksf hA hR hl ((eholds_congr (hS i) w).1 he')
  refine Mean.clauseF_letF_fbinds hb hc fun y hy => ?_
  obtain ⟨⟨x, hx, rfl⟩, hlt, hY⟩ := hcols _ hy
  rw [hv' _ hlt, hw _ hY, hv1 x hx]

end EnfflashVerified
