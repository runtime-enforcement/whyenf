/-
  The clause of a let that is only suppressed, with inexact guards (`snowExactTriggerToClause`):
  its guards become patterns with fresh variables equal to their arguments (`exactPatterns`),
  so where the clause holds, so does the trigger (`snowExactTriggerToClause_exact`).
-/
import Proof.Compiler.SnowRev
import Proof.Compiler.Held

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} [Vals V]

variable {S : EnfflashCore.Sem V} {M : EFNames V} {N : Names Efc.TVar V}
  {σ : Draft.Str S.voc} {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ}

/-- **An exact let clause made by `snowExactTriggerToClause` implies its trigger.** -/
theorem snowExactTriggerToClause_exact (hC : Compat M N) (hσ : CmpOk M N σ)
    {sg : Efc.Sig} {letMap : Efc.AMap Efc.Enf.TLet} {t : Efc.Enf.Trigger}
    {n n' : ℕ} {c : EF.EClause} (h : (EF.snowExactTriggerToClause sg letMap t).run n = .ok (c, n'))
    (hwf : EF.filterWeaker false t.filter = true)
    {φ : UFormula S.voc} (hφ : formula N t.filter = some φ) (hs : EHolds M σ v i c) : THolds N σ v i t := by
  unfold EF.snowExactTriggerToClause at h
  split at h
  · rename_i gs hg
    by_cases hfa : EF.freshApart t = true
    swap
    · simp only [hfa, Bool.not_false, if_true] at h
      simp [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift, StateT.bind, bind,
        Except.bind] at h
    simp only [hfa, Bool.not_true, Bool.false_eq_true, if_false] at h
    obtain ⟨_, n0, h0, h⟩ := cm_bind h
    obtain ⟨-, rfl⟩ := cm_pure h0
    obtain ⟨⟨gps, gex⟩, n1, h1, h⟩ := cm_bind h
    obtain ⟨c0, n2, h2, h⟩ := cm_bind h
    obtain ⟨rfl, -⟩ := cm_pure h
    obtain ⟨hpat, hfil⟩ := hs
    simp only [EF.mergeFilters] at hfil
    obtain ⟨hf0, hgex⟩ := mergeFilters_rev gex c0.filter hfil
    have hall : ∀ q ∈ gps ++ c0.patterns.flatten, GPHolds M σ v i q := by
      rcases hpat with hp | ⟨b, hb, hq⟩
      · cases hp
      · simp only [List.mem_singleton] at hb; subst hb; exact hq
    have hE0 : EHolds M σ v i c0 := by
      refine ⟨?_, hf0⟩
      cases hc : c0.patterns with
      | nil => exact .inl rfl
      | cons b bs =>
        refine .inr ⟨b, .head _, fun q hq => hall q (List.mem_append_right _ ?_)⟩
        rw [hc]; exact List.mem_flatten.2 ⟨b, .head _, hq⟩
    have hT0 := snowTriggerToClause_exact (t := { t with guards := [] }) hC hσ h2 hwf (by simp) hφ v i hE0
    have hgs := exactPatterns_rev hC hσ gs _ n1 gps gex h1
      (fun q hq => hall q (List.mem_append_left _ hq)) hgex
    exact ⟨.inr ⟨gs, by rw [hg]; exact .head _, hgs⟩, hT0.2⟩
  · simp [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift, bind,
      Except.bind] at h

end EnfflashVerified
