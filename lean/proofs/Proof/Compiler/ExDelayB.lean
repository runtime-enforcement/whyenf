/-
  `exDelay`, part B: a row of a marked held table comes from its trigger at a time-point where
  `_tp(_held)` held, so its `_held` is that time-point's value of `_tp` (`held_row_tp`,
  `tp_value`).
-/
import Proof.Compiler.Refined2
import Proof.Compiler.Unord

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc LoadProof

variable {V : Type} [Vals V]

variable {S : EnfflashCore.Sem V} {M : EFNames V} {N : Names Efc.TVar V}

theorem addGuard_g {σ : Draft.Str S.voc} {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ} {g : EF.GP} {c : EF.EClause}
    (h : EHolds M σ v i (EF.addGuard g c)) : GPHolds M σ v i g := by
  obtain ⟨hp, -⟩ := h
  cases hc : c.patterns with
  | nil =>
    simp only [EF.addGuard, hc] at hp
    rcases hp with hp | ⟨k, hk, hall⟩
    · cases hp
    · rw [List.mem_singleton] at hk; subst hk; exact hall g (by simp)
  | cons k ks =>
    simp only [EF.addGuard, hc] at hp
    rcases hp with hp | ⟨g', hg', hall⟩
    · cases hp
    · obtain ⟨k', -, rfl⟩ := List.mem_map.1 hg'
      exact hall g (List.mem_append.2 (.inr (List.mem_singleton_self g)))

/-- **A row of a marked held table comes from its trigger, where `_tp(_held)` held.** -/
theorem held_row_tp (hC : Compat M N) {σA σP σC : Draft.Str S.voc} (hσ : CmpOk M N σA)
    {t : Efc.Enf.Trigger} {c : EF.EClause} {n n' : ℕ}
    (h : (EF.exactTriggerToClause t).run n = .ok (c, n'))
    (hwf : EF.filterWeaker false t.filter = true) {φ : UFormula S.voc}
    (hφ : formula N t.filter = some φ) {Y : Set S.voc.𝕍} {c' : EF.EClause}
    (href : Ref M σA Y (EF.addGuard (EF.outTp "_held") c) c')
    {ec : enfflash_core.eval.Clause V} {fr : Nat} (hL : Loaded M σP σC c' ec fr)
    (hS : ∀ i, SameAt M σA σP i (EF.clauseNames c'))
    {xs : List Aeneas.Std.U32} {v : (S.voc.𝕍 → S.voc.𝔻)} {j : ℕ} (hs : (Mean.letF (clauseBack S ec) xs).sat σC v j) :
    ∃ w : (S.voc.𝕍 → S.voc.𝔻), (∀ x ∈ xs, w x = v x) ∧ THolds N σA w j t ∧ GPHolds M σA w j (EF.outTp "_held") := by
  obtain ⟨w, hw, hc⟩ := Mean.letF_clauseF hs
  have he := loaded_ref_eholds href hL hS hc
  exact ⟨w, hw, exactTriggerToClause_exact hC hσ h hwf hφ (addGuard_rev he), addGuard_g he⟩

/-- **`_tp(x)` gives `x` the value of the time-point**, where `σA` has the `_tp` events of the
    engine's structure and these are the values of the time-points. -/
theorem tp_value {σA σC : Draft.Str S.voc} {oE : S.voc.ℰ → Option (List Nat)}
    (htpA : ∀ i ev, ev.1 = M.rel "_tp" → (ev ∈ σA.D i ↔ ev ∈ (unord (S := S) oE σC).D i))
    (ho : oE (M.rel "_tp") = none) {tpv : ℕ → V} {j : ℕ}
    (htp : ∀ r ∈ Mean.rowsAt σC j (M.rel "_tp"), r = [tpv j]) {w : (S.voc.𝕍 → S.voc.𝔻)} {x : String}
    (h : GPHolds M σA w j (EF.outTp x)) : w (M.var x) = tpv j := by
  obtain ⟨ev, hev, he, hf⟩ := h
  have hev' : (ev.1, ordFn (oE ev.1) ev.2) ∈ σC.D j := (htpA j ev he).1 hev
  rw [he, ho] at hev'
  have := htp ev.2 (by simpa [Mean.rowsAt, ordFn] using hev')
  rw [this] at hf
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hf
  exact hf

end EnfflashVerified
