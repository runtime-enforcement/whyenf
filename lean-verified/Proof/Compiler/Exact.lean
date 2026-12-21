/-
  C2: exact clauses. Where a table must not lose rows (the remove clause of a `since` table),
  the clause must imply its trigger. The compiler checks that the clause is exact: its filter is
  stronger than its formula (`filterWeaker false`) and its guards have only variables and
  constants as arguments (`EF.exactGuard`). Then the clause implies the trigger
  (`triggerToClause_exact`).
-/
import Proof.Compiler.Snow

namespace EnfflashVerified
open Paper Efc

variable {V : Type} {S : EnfflashCore.Sem V} {M : EFNames V} {N : Names Efc.TVar V}
  (hC : Compat M N) {σ : Str S.voc.toSignature} (hσ : CmpOk M N σ)
include hC hσ

theorem filterOf_stronger {f : Efc.Enf.TF} (hw : EF.filterWeaker false f = true) {φ : UFormula S.voc}
    (hφ : formula N f = some φ) (v : Val S.voc) (i : ℕ) (hs : (feF M (EF.filterOf f)).sat σ v i) :
    φ.sat σ v i :=
  ((filterOf_good hC hσ false f hw φ hφ) v i).2 rfl hs

omit hσ in
theorem match_evalList (v : Val S.voc) :
    ∀ (ts : List Efc.Enf.TT) (ds : List V), ts.all (fun | .var _ | .const _ => true | _ => false) = true →
      List.Forall₂ (PAMatch M v) (ts.map EF.termToPA) ds → Term.evalList v (terms (S := S) N ts) = some ds
  | [], [], _, _ => rfl
  | t :: ts, d :: ds, hex, .cons h hs => by
    simp only [List.all_cons, Bool.and_eq_true] at hex
    simp only [terms, Term.evalList, match_evalList v ts ds hex.2 hs, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]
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
theorem pattern_guard {v : Val S.voc} {i : ℕ} {f : Efc.Enf.TF} {p : EF.GP}
    (h : EF.guardToPattern f = .ok p) (hex : EF.exactGuard f = true) (hp : GPHolds M σ v i p) :
    ∃ φ, formula (S := S) N f = some φ ∧ φ.sat σ v i := by
  obtain ⟨g, u⟩ := f
  simp only [EF.guardToPattern, Efc.F.form] at h
  split at h
  · rename_i _ nm args
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [EF.exactGuard, Efc.F.form] at hex
    obtain ⟨ev, hev, he, hm⟩ := hp
    refine ⟨_, rfl, ev.args, match_evalList hC v args ev.args hex hm, ev, hev, ?_, rfl⟩
    rw [he]; exact hC.rel nm
  · rename_i _ x c
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    refine ⟨_, rfl, ?_⟩
    simp only [GPHolds, hC.var, hC.val] at hp
    simpa [UFormula.sat, term, Term.eval] using hp
  · cases h

/-- **An exact clause implies its trigger.** -/
theorem triggerToClause_exact {t : Efc.Enf.Trigger} {c : EF.EClause} (h : EF.triggerToClause t = .ok c)
    (hwf : EF.filterWeaker false t.filter = true) (hex : t.guards.all (·.all EF.exactGuard) = true)
    {φ : UFormula S.voc} (hφ : formula N t.filter = some φ) (v : Val S.voc) (i : ℕ)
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
