/-
  What `sinceRecipeOk` checks of the recipe of a `since` let (`sinceRecipeOk_spec`), and the
  intervals it reads (`zero_mem`, `pos_not_mem`).
-/
import Proof.Compiler.Top

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

theorem isCauT_eq {t : Enftype} (h : EF.isCauT t = true) : t = Enftype.cau := by
  obtain ⟨a, c⟩ := t
  cases a <;> cases c <;> simp [EF.isCauT] at h ⊢ <;> rfl

theorem isSupT_eq {t : Enftype} (h : EF.isSupT t = true) : t = Enftype.sup := by
  obtain ⟨a, c⟩ := t
  cases a <;> cases c <;> simp [EF.isSupT] at h ⊢ <;> rfl

/-- The request formula of the let `r`. -/
abbrev selfF (r : Enf.LetRecipe) : Enf.TF := Enf.mkF (.pred r.name (r.args.map fun a => Enf.dummyVar a.1))

theorem sinceRecipeOk_spec {m : Enf.LetMap} {r : Enf.LetRecipe} {b : Bool} (h : EF.sinceRecipeOk m r b = true) :
    ∃ ld sd i f g, AMap.find m r.name = some ld ∧ r.args = ld.args ∧ ld.body.form = .since sd i f g ∧
      ∃ x, r.extra = some x ∧ x.plain = true ∧
      (b = true → Enf.Interval.left i = .second 0 ∧ F.beq x (Enf.negF (selfF r)) = true ∧
        ∃ p, r.parts = [p] ∧ p.t = Enftype.cau ∧ p.body.plain = true ∧ F.beq p.body g = true) ∧
      (b = false → F.beq x (selfF r) = true ∧
        ((∃ p n, r.parts = [p] ∧ Enf.Interval.left i = .second n ∧ 0 < n ∧ p.t = Enftype.sup ∧
            p.body.plain = true ∧ F.beq p.body f = true) ∨
         (∃ p1 p2, r.parts = [p1, p2] ∧ Enf.Interval.left i = .second 0 ∧ p1.t = Enftype.sup ∧
            p2.t = Enftype.sup ∧ p1.body.plain = true ∧ p2.body.plain = true ∧
            F.beq p1.body f = true ∧ F.beq p2.body g = true))) := by
  unfold EF.sinceRecipeOk at h
  cases hf : AMap.find m r.name with
  | none => rw [hf] at h; cases h
  | some ld =>
  rw [hf] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨ha, h⟩ := h
  cases hform : ld.body.form with
  | since sd i f g =>
    rw [hform] at h
    simp only at h
    refine ⟨ld, sd, i, f, g, rfl, ha, hform, ?_⟩
    cases b with
    | true =>
      simp only [if_true, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hz, h⟩ := h
      split at h
      · rename_i p x hpp hx
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨⟨ht, hpl⟩, hg⟩, hxb⟩, hxp⟩ := h
        exact ⟨x, hx, hxp, fun _ => ⟨hz, hxb, p, hpp, isCauT_eq ht, hpl, hg⟩, fun h => by cases h⟩
      · cases h
    | false =>
      simp only [Bool.false_eq_true, if_false, Bool.and_eq_true] at h
      obtain ⟨hx, hp⟩ := h
      cases hex : r.extra with
      | none => rw [hex] at hx; cases hx
      | some x =>
      rw [hex] at hx
      simp only [Bool.and_eq_true] at hx
      obtain ⟨hxb, hxp⟩ := hx
      refine ⟨x, rfl, hxp, (fun h => by cases h), fun _ => ⟨hxb, ?_⟩⟩
      split at hp
      · rename_i p hpp
        simp only [Bool.and_eq_true] at hp
        obtain ⟨⟨⟨hpos, ht⟩, hpl⟩, hfb⟩ := hp
        left
        split at hpos
        · rename_i n hn
          exact ⟨p, n, hpp, hn, by simpa using hpos, isSupT_eq ht, hpl, hfb⟩
        · cases hpos
      · rename_i p1 p2 hpp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
        obtain ⟨⟨⟨⟨⟨⟨hz, h1⟩, h2⟩, hp1⟩, hp2⟩, hf1⟩, hg2⟩ := hp
        exact .inr ⟨p1, p2, hpp, hz, isSupT_eq h1, isSupT_eq h2, hp1, hp2, hf1, hg2⟩
      · cases hp
  | _ => rw [hform] at h; simp at h

theorem zero_mem {i : Efc.Interval} {I : Draft.Interval} (hI : interval i = some I)
    (hi : Enf.Interval.left i = .second 0) : 0 ∈ I := by
  cases i with
  | B a b' =>
    simp only [Enf.Interval.left] at hi; subst hi
    simp only [interval, seconds, Option.bind_eq_bind, Option.bind_eq_some_iff] at hI
    obtain ⟨a', ha, b'', hb', hI⟩ := hI
    simp at ha; subst ha
    split at hI
    · cases hI; exact ⟨le_rfl, fun _ _ => Nat.zero_le _⟩
    · cases hI
  | U a =>
    simp only [Enf.Interval.left] at hi; subst hi
    simp only [interval, seconds, Option.bind_eq_bind, Option.bind_eq_some_iff] at hI
    obtain ⟨a', ha, hI⟩ := hI
    simp at ha; subst ha
    cases hI; exact ⟨le_rfl, fun _ _ => Nat.zero_le _⟩

theorem pos_not_mem {i : Efc.Interval} {I : Draft.Interval} (hI : interval i = some I) {n : Int}
    (hi : Enf.Interval.left i = .second n) (hn : 0 < n) : 0 ∉ I := by
  cases i with
  | B a b' =>
    simp only [Enf.Interval.left] at hi; subst hi
    simp only [interval, seconds, Option.bind_eq_bind, Option.bind_eq_some_iff] at hI
    obtain ⟨a', ha, b'', hb', hI⟩ := hI
    simp only [show (0 : Int) ≤ n from hn.le, if_true, Option.some.injEq] at ha; subst ha
    split at hI
    · cases hI; intro h; have h1 : n.toNat ≤ 0 := h.1; omega
    · cases hI
  | U a =>
    simp only [Enf.Interval.left] at hi; subst hi
    simp only [interval, seconds, Option.bind_eq_bind, Option.bind_eq_some_iff] at hI
    obtain ⟨a', ha, hI⟩ := hI
    simp only [show (0 : Int) ≤ n from hn.le, if_true, Option.some.injEq] at ha; subst ha
    cases hI; intro h; have h1 : n.toNat ≤ 0 := h.1; omega

end EnfflashVerified
