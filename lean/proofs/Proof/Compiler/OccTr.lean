/-
  **The compiler's polarities are the logic's** (`formula_occ`): if every predicate that
  `F.occs p f` lists with a polarity is allowed it by `P`, the formula of `f` is `OccP P p`.
-/
import Proof.Logic.Polarity
import Proof.Compiler.FormVars
import Efc.Compile

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Logic

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

/-- What `P` allows of an occurrence of polarity `q`. -/
def Allow : Logic.Pol → Bool → Prop
  | .eq, _ => True
  | .pos, q => q = true
  | .neg, q => q = false
  | .absent, _ => False

theorem occP_pred {P : S.voc.ℰ → Logic.Pol} {p : Bool} {e : S.voc.ℰ} {ts : List (Term S.voc.toNames)}
    (h : Allow (P e) p) : OccP P p (.pred e ts) := by
  simp only [OccP]; cases hP : P e <;> rw [hP] at h <;> simpa [Allow] using h

variable (P : S.voc.ℰ → Logic.Pol)

mutual
theorem form_occ : ∀ (f : Efc.Form Efc.TVar Unit) (p : Bool) {φ : UFormula S.voc}, form N f = some φ →
    Efc.Form.plain f = true → (∀ rq ∈ Efc.EF.Form.occs p f, Allow (P (N.ev rq.1)) rq.2) → OccP P p φ
  | .TT, p, φ, h, _, _ => by simp only [form, Option.some.injEq] at h; subst h; trivial
  | .FF, p, φ, h, _, _ => by simp only [form, Option.some.injEq] at h; subst h; trivial
  | .eqConst t d, p, φ, h, _, _ => by simp only [form, Option.some.injEq] at h; subst h; trivial
  | .pred e ts, p, φ, h, _, ho | .pred' e ts _, p, φ, h, _, ho => by
    simp only [form, Option.some.injEq] at h; subst h
    exact occP_pred (ho (e, p) (by simp [Efc.EF.Form.occs]))
  | .flet .., _, _, _, hp, _ | .flet' .., _, _, _, hp, _ | .agg .., _, _, _, hp, _
  | .top .., _, _, _, hp, _ => by simp [Efc.Form.plain] at hp
  | .neg a, p, φ, h, hp, ho => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    exact formula_occ a (!p) hx hp (fun rq hr => ho rq (by simpa [Efc.EF.Form.occs] using hr))
  | .and _ fs, p, φ, h, hp, ho => conj_occ fs p h hp (fun rq hr => ho rq (by simpa [Efc.EF.Form.occs] using hr))
  | .or _ fs, p, φ, h, hp, ho => disj_occ fs p h hp (fun rq hr => ho rq (by simpa [Efc.EF.Form.occs] using hr))
  | .imp _ a b, p, φ, h, hp, ho => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Efc.Form.plain, Bool.and_eq_true] at hp
    simp only [UFormula.imp, OccP, Bool.not_not]
    exact ⟨formula_occ a (!p) hx hp.1 (fun rq hr => ho rq (by simp [Efc.EF.Form.occs, hr])),
      formula_occ b p hz hp.2 (fun rq hr => ho rq (by simp [Efc.EF.Form.occs, hr]))⟩
  | .exists xv a, p, φ, h, hp, ho | .forall xv a, p, φ, h, hp, ho => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [UFormula.all, OccP, Bool.not_not]
    exact formula_occ a p hx hp (fun rq hr => ho rq (by simpa [Efc.EF.Form.occs] using hr))
  | .prev i a, p, φ, h, hp, ho | .next i a, p, φ, h, hp, ho | .once i a, p, φ, h, hp, ho
  | .eventually i a, p, φ, h, hp, ho | .historically i a, p, φ, h, hp, ho
  | .always i a, p, φ, h, hp, ho => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [UFormula.once, UFormula.historically, UFormula.alwaysI, UFormula.eventually, OccP,
      Bool.not_not, true_and]
    exact formula_occ a p hx hp (fun rq hr => ho rq (by simpa [Efc.EF.Form.occs] using hr))
  | .since _ i a b, p, φ, h, hp, ho | .until _ i a b, p, φ, h, hp, ho => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Efc.Form.plain, Bool.and_eq_true] at hp
    exact ⟨formula_occ a p hx hp.1 (fun rq hr => ho rq (by simp [Efc.EF.Form.occs, hr])),
      formula_occ b p hz hp.2 (fun rq hr => ho rq (by simp [Efc.EF.Form.occs, hr]))⟩
  | .type a _, p, φ, h, hp, ho | .label _ a, p, φ, h, hp, ho =>
    formula_occ a p h hp (fun rq hr => ho rq (by simpa [Efc.EF.Form.occs] using hr))

theorem formula_occ : ∀ (f : Efc.Enf.TF) (p : Bool) {φ : UFormula S.voc}, formula N f = some φ →
    f.plain = true → (∀ rq ∈ Efc.EF.F.occs p f, Allow (P (N.ev rq.1)) rq.2) → OccP P p φ
  | .mk f _, p, φ, h, hp, ho => form_occ f p h hp (fun rq hr => ho rq (by simpa [Efc.EF.F.occs] using hr))

/-- **The same for the body of a let**: a plain formula or an aggregation of one. -/
theorem formula_occ_body (f : Efc.Enf.TF) (p : Bool) {φ : UFormula S.voc} (h : formula N f = some φ)
    (hp : f.plain = true ∨ f.aggPlain = true) (ho : ∀ rq ∈ Efc.EF.F.occs p f, Allow (P (N.ev rq.1)) rq.2) :
    OccP P p φ := by
  rcases hp with hp | hp
  · exact formula_occ f p h hp ho
  · obtain ⟨fm, u⟩ := f
    cases fm with
    | agg y op t gs g =>
      simp only [Efc.F.aggPlain] at hp
      simp only [formula, form, Option.bind_eq_bind] at h
      obtain ⟨x, hx, h⟩ := bind_some h
      simp only [Option.some.injEq] at h; subst h
      exact ⟨formula_occ g true hx hp (fun rq hr => ho rq (by simp [Efc.EF.F.occs, Efc.EF.Form.occs, hr])),
        formula_occ g false hx hp (fun rq hr => ho rq (by simp [Efc.EF.F.occs, Efc.EF.Form.occs, hr]))⟩
    | top ys op ts gs g =>
      simp only [Efc.F.aggPlain] at hp
      simp only [formula, form, Option.bind_eq_bind] at h
      obtain ⟨x, hx, h⟩ := bind_some h
      simp only [Option.some.injEq] at h; subst h
      exact ⟨formula_occ g true hx hp (fun rq hr => ho rq (by simp [Efc.EF.F.occs, Efc.EF.Form.occs, hr])),
        formula_occ g false hx hp (fun rq hr => ho rq (by simp [Efc.EF.F.occs, Efc.EF.Form.occs, hr]))⟩
    | _ => simp [Efc.F.aggPlain] at hp

theorem conj_occ : ∀ (fs : List Efc.Enf.TF) (p : Bool) {φ : UFormula S.voc}, conj N fs = some φ →
    Efc.F.plainList fs = true → (∀ rq ∈ Efc.EF.F.occsList p fs, Allow (P (N.ev rq.1)) rq.2) → OccP P p φ
  | [], p, φ, h, _, _ => by simp only [conj, Option.some.injEq] at h; subst h; trivial
  | [f], p, φ, h, hp, ho => by
    simp only [Efc.F.plainList, Bool.and_true] at hp
    exact formula_occ f p h hp (fun rq hr => ho rq (by simp [Efc.EF.F.occsList, hr]))
  | f :: g :: fs, p, φ, h, hp, ho => by
    simp only [conj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Efc.F.plainList, Bool.and_eq_true] at hp
    exact ⟨formula_occ f p hx hp.1 (fun rq hr => ho rq (by simp [Efc.EF.F.occsList, hr])),
      conj_occ (g :: fs) p hz (by simp [Efc.F.plainList, hp.2.1, hp.2.2])
        (fun rq hr => ho rq (by simp only [Efc.EF.F.occsList, List.mem_append] at hr ⊢; exact .inr hr))⟩

theorem disj_occ : ∀ (fs : List Efc.Enf.TF) (p : Bool) {φ : UFormula S.voc}, disj N fs = some φ →
    Efc.F.plainList fs = true → (∀ rq ∈ Efc.EF.F.occsList p fs, Allow (P (N.ev rq.1)) rq.2) → OccP P p φ
  | [], p, φ, h, _, _ => by simp only [disj, Option.some.injEq] at h; subst h; trivial
  | [f], p, φ, h, hp, ho => by
    simp only [Efc.F.plainList, Bool.and_true] at hp
    exact formula_occ f p h hp (fun rq hr => ho rq (by simp [Efc.EF.F.occsList, hr]))
  | f :: g :: fs, p, φ, h, hp, ho => by
    simp only [disj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Efc.F.plainList, Bool.and_eq_true] at hp
    simp only [UFormula.or, OccP, Bool.not_not]
    exact ⟨formula_occ f p hx hp.1 (fun rq hr => ho rq (by simp [Efc.EF.F.occsList, hr])),
      disj_occ (g :: fs) p hz (by simp [Efc.F.plainList, hp.2.1, hp.2.2])
        (fun rq hr => ho rq (by simp only [Efc.EF.F.occsList, List.mem_append] at hr ⊢; exact .inr hr))⟩
end

end EnfflashVerified
