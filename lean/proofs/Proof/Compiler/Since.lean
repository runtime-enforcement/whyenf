/-
  C2, `since` tables: the compiler makes `l S_I r` into a table that adds the rows of `r` and
  removes those of `l` negated. If the source formula holds, so does the table's formula
  `(¬ letF rm) S_I (letF add)` (`table_meaning`) on the engine's structure (`since_table`).
-/
import Proof.Compiler.C1
import Proof.Compiler.C1Rev
import Proof.Compiler.Neg
import Proof.Compiler.Defs

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof Aeneas.Std

variable {V : Type} [Vals V]

variable {S : EnfflashCore.Sem V} {M : EFNames V} {N : Names Efc.TVar V}

/-- The `.ef` clause `c` is loaded into the engine's clause `ec`, with fresh numbers from
    `fresh` on, and the columns of `σC` are those of the loader. -/
def Loaded (M : EFNames V) (σP σC : Draft.Str S.voc) (c : EF.EClause)
    (ec : enfflash_core.eval.Clause V) (fresh : Nat) : Prop :=
  ∃ (params : List String) (reads rs : List Nat) (s t' sf : Load.St) (cc : Core.Clause),
    Runs (Load.clause c params reads) s (cc, rs) t' ∧ Ok s ∧ Le t' sf ∧ Ok sf ∧ Agree M sf ∧
    Reord M s.orders σP σC ∧ liftClause cc = some ec ∧ sf.fresh = fresh

theorem Mean.letF_clauseF {σ : Draft.Str S.voc} {i : ℕ} {c : Clause S.voc.toNames}
    {xs : List U32} {v : (S.voc.𝕍 → S.voc.𝔻)} (h : (Mean.letF c xs).sat σ v i) :
    ∃ w : (S.voc.𝕍 → S.voc.𝔻), (∀ x ∈ xs, w x = v x) ∧ (Mean.clauseF c).sat σ w i := by
  classical
  cases c with
  | filter φ => exact ⟨v, fun _ _ => rfl, h⟩
  | guarded π φ =>
    simp only [Mean.letF] at h
    rw [Mean.disjF_sat] at h
    obtain ⟨ψ, hψ, hs⟩ := h
    obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 hψ
    rw [Mean.exsF_sat] at hs
    obtain ⟨w, hw, hc, hf⟩ := hs
    refine ⟨w, fun x hx => hw x fun hm => ?_, ?_⟩
    · have := (List.mem_filter.1 hm).2
      simp only [decide_eq_true_eq] at this
      exact this hx
    simp only [Mean.clauseF, Draft.Formula.sat]
    refine ⟨?_, hf⟩
    rw [Mean.disjF_sat]
    exact ⟨_, List.mem_map.2 ⟨κ, hκ, rfl⟩, hc⟩

/-- **The remove clause of a `since` table does not hold where `l` does.** -/
theorem since_rm (hC : Compat M N) {σP σC : Draft.Str S.voc} (hσ : CmpOk M N σP)
    {l : Efc.Enf.Trigger} {c : EF.EClause}
    (ht : EF.triggerToClause { l with filter := EF.simplifyNeg l.filter } = .ok c)
    (hwf : EF.filterWeaker false (EF.simplifyNeg l.filter) = true)
    (hex : l.guards.all (·.all EF.exactGuard) = true)
    {φl φn : UFormula S.voc} (hφl : formula N l.filter = some φl)
    (hφn : formula N (EF.simplifyNeg l.filter) = some φn)
    {xs : List U32} (hfv : ∀ y ∈ φl.fv, y ∈ xs)
    {ec : enfflash_core.eval.Clause V} {fr : Nat} (hL : Loaded M σP σC c ec fr)
    {v : (S.voc.𝕍 → S.voc.𝔻)} {k : ℕ} (hk : THolds N σP v k l) :
    ¬ (Mean.letF (clauseBack S ec) xs).sat σC v k := by
  intro hs
  obtain ⟨w, hw, hc⟩ := Mean.letF_clauseF hs
  obtain ⟨params, reads, rs, s, t', sf, cc, hrun, hok, hle, _, hA, hR, hl, _⟩ := hL
  have ht' := loaded_trigger_exact hC hσ ht hwf hex hφn hrun hok hle hA hR hl hc
  obtain ⟨_, φ', hφ', hn⟩ := ht'
  obtain ⟨_, φ'', hφ'', hp⟩ := hk
  rw [hφl] at hφ''; cases hφ''
  apply simplifyNeg_sound l.filter hφ' hn hφl
  exact (Mean.sat_congr φl σP w v k fun y hy => hw y (hfv y hy)).2 hp

/-- The add clause of a table: where its trigger holds, so does `letF`. -/
theorem trigger_letF (hC : Compat M N) {σP σC : Draft.Str S.voc} (hσ : CmpOk M N σP)
    {t : Efc.Enf.Trigger} {ca : EF.EClause} (hta : EF.triggerToClause t = .ok ca)
    {ea : enfflash_core.eval.Clause V} {fa : Nat} (hLa : Loaded M σP σC ca ea fa)
    {xs : List U32} (hba : Mean.Binds (clauseBack S ea) xs) (hcols : ∀ y ∈ xs, y.val < fa)
    {v : (S.voc.𝕍 → S.voc.𝔻)} {j : ℕ} (hr : THolds N σP v j t) :
    (Mean.letF (clauseBack S ea) xs).sat σC v j := by
  obtain ⟨params, reads, rs, s, t', sf, cc, hrun, hok, hle, hoksf, hA, hR, hlift, hfr⟩ := hLa
  obtain ⟨v', hv', hc⟩ := trigger_loaded hC hσ hta hrun hok hle hoksf hA hR hlift hr
  exact Mean.clauseF_letF_binds hba hc fun y hy => hv' y (by rw [hfr]; exact hcols y hy)

/-- **A `since` table holds its rows**: where `l S_I r` holds, the table's formula does. -/
theorem since_table (hC : Compat M N) {σP σC : Draft.Str S.voc} (hσ : CmpOk M N σP)
    (hτ : σC.τ = σP.τ) {l r : Efc.Enf.Trigger} {cl ca : EF.EClause}
    (htl : EF.triggerToClause { l with filter := EF.simplifyNeg l.filter } = .ok cl)
    (hta : EF.triggerToClause r = .ok ca)
    (hwf : EF.filterWeaker false (EF.simplifyNeg l.filter) = true)
    (hex : l.guards.all (·.all EF.exactGuard) = true)
    {φl φn : UFormula S.voc} (hφl : formula N l.filter = some φl)
    (hφn : formula N (EF.simplifyNeg l.filter) = some φn)
    {xs : List U32} (hfv : ∀ y ∈ φl.fv, y ∈ xs)
    {el ea : enfflash_core.eval.Clause V} {fl fa : Nat} (hLl : Loaded M σP σC cl el fl)
    (hLa : Loaded M σP σC ca ea fa) (hba : Mean.Binds (clauseBack S ea) xs)
    (hcols : ∀ y ∈ xs, y.val < fa)
    {I : Draft.Interval} {v : (S.voc.𝕍 → S.voc.𝔻)} {i j : ℕ} (hji : j ≤ i) (hI : σP.τ i - σP.τ j ∈ I)
    (hr : THolds N σP v j r) (hl : ∀ k, j < k → k ≤ i → THolds N σP v k l) :
    (Draft.Formula.since I (.neg (Mean.letF (clauseBack S el) xs)) (Mean.letF (clauseBack S ea) xs)).sat
      σC v i :=
  ⟨j, hji, by rw [hτ]; exact hI, trigger_letF hC hσ hta hLa hba hcols hr,
    fun k h1 h2 => since_rm hC hσ htl hwf hex hφl hφn hfv hLl (hl k h1 h2)⟩

/-- **A `once` table holds its rows**: where `◆_I t` holds, the table's formula does
    (it removes nothing: `rmF xs none = ¬⊤`). -/
theorem once_table (hC : Compat M N) {σP σC : Draft.Str S.voc} (hσ : CmpOk M N σP)
    (hτ : σC.τ = σP.τ) {t : Efc.Enf.Trigger} {ca : EF.EClause} (hta : EF.triggerToClause t = .ok ca)
    {ea : enfflash_core.eval.Clause V} {fa : Nat} (hLa : Loaded M σP σC ca ea fa)
    {xs : List U32} (hba : Mean.Binds (clauseBack S ea) xs) (hcols : ∀ y ∈ xs, y.val < fa)
    {I : Draft.Interval} {v : (S.voc.𝕍 → S.voc.𝔻)} {i j : ℕ} (hji : j ≤ i) (hI : σP.τ i - σP.τ j ∈ I)
    (hr : THolds N σP v j t) :
    (Draft.Formula.since I (.neg (Mean.rmF xs none)) (Mean.letF (clauseBack S ea) xs)).sat σC v i :=
  ⟨j, hji, by rw [hτ]; exact hI, trigger_letF hC hσ hta hLa hba hcols hr,
    fun _ _ _ h => h trivial⟩

/-- **A lagged table holds its rows**: where `●_I t` holds, the table's formula does. -/
theorem prev_table (hC : Compat M N) {σP σC : Draft.Str S.voc} (hσ : CmpOk M N σP)
    (hτ : σC.τ = σP.τ) {t : Efc.Enf.Trigger} {ca : EF.EClause} (hta : EF.triggerToClause t = .ok ca)
    {ea : enfflash_core.eval.Clause V} {fa : Nat} (hLa : Loaded M σP σC ca ea fa)
    {xs : List U32} (hba : Mean.Binds (clauseBack S ea) xs) (hcols : ∀ y ∈ xs, y.val < fa)
    {I : Draft.Interval} {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ} (hi : i > 0) (hI : σP.τ i - σP.τ (i - 1) ∈ I)
    (hr : THolds N σP v (i - 1) t) :
    (Draft.Formula.prev I (Mean.letF (clauseBack S ea) xs)).sat σC v i :=
  ⟨hi, trigger_letF hC hσ hta hLa hba hcols hr, by rw [hτ]; exact hI⟩

end EnfflashVerified
