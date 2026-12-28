/-
  C2: exact clauses. Where a table must not lose rows (the remove clause of a `since` table),
  the clause must imply its trigger. The compiler checks that the clause is exact: its filter is
  stronger than its formula (`filterWeaker false`) and its guards have only variables and
  constants as arguments (`EF.exactGuard`). Then the clause implies the trigger
  (`triggerToClause_exact`).
-/
import Proof.Compiler.Snow

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V} {M : EFNames V} {N : Names Efc.TVar V}
  (hC : Compat M N) {σ : Draft.Str S.voc} (hσ : CmpOk M N σ)
include hC hσ

theorem filterOf_stronger {f : Efc.Enf.TF} (hw : EF.filterWeaker false f = true) {φ : UFormula S.voc}
    (hφ : formula N f = some φ) (v : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ) (hs : (feF M (EF.filterOf f)).sat σ v i) :
    φ.sat σ v i :=
  ((filterOf_good hC hσ false f hw φ hφ) v i).2 rfl hs

omit hσ in
theorem match_evalList (v : (S.voc.𝕍 → S.voc.𝔻)) :
    ∀ (ts : List Efc.Enf.TT) (ds : List V), ts.all (fun | .var _ | .const _ => true | _ => false) = true →
      List.Forall₂ (PAMatch M v) (ts.map EF.termToPA) ds → (terms (S := S) N ts).map (Term.eval S.voc v) = ds
  | [], [], _, _ => rfl
  | t :: ts, d :: ds, hex, .cons h hs => by
    simp only [List.all_cons, Bool.and_eq_true] at hex
    simp only [terms, List.map_cons, match_evalList v ts ds hex.2 hs]
    cases t with
    | var x =>
      simp only [EF.termToPA, PAMatch, hC.var] at h
      simp [term, Term.eval, h]
    | const c =>
      simp only [EF.termToPA, PAMatch, hC.val] at h
      simp [term, Term.eval, h]
    | app _ _ => simp at hex

omit hσ in
/-- **An exact guard's pattern implies the guard.** -/
theorem pattern_guard {v : (S.voc.𝕍 → S.voc.𝔻)} {i : ℕ} {f : Efc.Enf.TF} {p : EF.GP}
    (h : EF.guardToPattern f = .ok p) (hex : EF.exactGuard f = true) (hp : GPHolds M σ v i p) :
    ∃ φ, formula (S := S) N f = some φ ∧ φ.sat σ v i := by
  obtain ⟨g, u⟩ := f
  simp only [EF.guardToPattern, Efc.F.form] at h
  split at h
  · rename_i _ nm args
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [EF.exactGuard, Efc.F.form] at hex
    obtain ⟨⟨e, ds⟩, hev, he, hm⟩ := hp
    simp only at he hm
    refine ⟨_, rfl, ?_⟩
    show (_, _) ∈ σ.D i
    rw [match_evalList hC v args ds hex hm, ← hC.rel nm, ← he]; exact hev
  · rename_i _ x c
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    refine ⟨_, rfl, ?_⟩
    simp only [GPHolds, hC.var, hC.val] at hp
    simpa [Draft.Formula.sat, term, Term.eval] using hp
  · cases h

/-- **An exact clause implies its trigger.** -/
theorem triggerToClause_exact {t : Efc.Enf.Trigger} {c : EF.EClause} (h : EF.triggerToClause t = .ok c)
    (hwf : EF.filterWeaker false t.filter = true) (hex : t.guards.all (·.all EF.exactGuard) = true)
    {φ : UFormula S.voc} (hφ : formula N t.filter = some φ) (v : (S.voc.𝕍 → S.voc.𝔻)) (i : ℕ)
    (hs : EHolds M σ v i c) : THolds N σ v i t := by
  cases hw : EF.filterWeaker true t.filter with
  | false => simp only [EF.triggerToClause, hw, Bool.not_false, if_true] at h; cases h
  | true =>
  simp only [EF.triggerToClause, hw, Bool.not_true] at h
  obtain ⟨u, -, h⟩ := bind_ok' h
  obtain ⟨ps, hps, h⟩ := bind_ok' h
  simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
  obtain ⟨hg, hf⟩ := hs
  refine ⟨?_, φ, hφ, filterOf_stronger hC hσ hwf hφ v i hf⟩
  have hF := decompose_ok hps
  rcases hg with hg | ⟨p, hp, hall⟩
  · left; simp only at hg; rw [hg] at hF; exact List.forall₂_nil_right_iff.1 hF
  · right
    obtain ⟨g, hg, hgp⟩ := f2_right hF p hp
    refine ⟨g, hg, fun f hf => ?_⟩
    obtain ⟨q, hq, hfq⟩ := f2_left hgp f hf
    have hexf : EF.exactGuard f = true := by
      simp only [List.all_eq_true] at hex; exact hex g hg f hf
    exact pattern_guard hC hfq hexf (hall q hq)

end EnfflashVerified
