/-
  The held tables of the compiler excuse a deadline when a past-only formula holds
  (`Efc.pastUnder true`): that formula implies the one it stands for (`pastUnder_sound`).
  With `false`, it is implied by it.
-/
import Spec.Formula
import Efc.Enforce

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val
  WorkingSet evalList? DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace runA)
open Efc

variable {Voc : Vocabulary}

/-- `φ'` implies `φ` (`p`), or `φ` implies `φ'` (`¬p`), on every structure. -/
def PRel (p : Bool) (φ φ' : UFormula Voc) : Prop :=
  ∀ (σ : Draft.Str Voc) v i, (p = true → φ'.sat σ v i → φ.sat σ v i) ∧
    (p = false → φ.sat σ v i → φ'.sat σ v i)

namespace PRel

theorem refl (p : Bool) (φ : UFormula Voc) : PRel p φ φ := fun _ _ _ => ⟨fun _ h => h, fun _ h => h⟩

theorem neg {p : Bool} {φ φ' : UFormula Voc} (h : PRel (!p) φ φ') : PRel p (.neg φ) (.neg φ') := by
  intro σ v i
  cases p
  · exact ⟨(fun h' => by cases h'), fun _ h1 h2 => h1 ((h σ v i).1 rfl h2)⟩
  · exact ⟨fun _ h1 h2 => h1 ((h σ v i).2 rfl h2), (fun h' => by cases h')⟩

theorem and {p : Bool} {a a' b b' : UFormula Voc} (ha : PRel p a a') (hb : PRel p b b') :
    PRel p (.and a b) (.and a' b') := fun σ v i =>
  ⟨fun hp h => ⟨(ha σ v i).1 hp h.1, (hb σ v i).1 hp h.2⟩,
   fun hp h => ⟨(ha σ v i).2 hp h.1, (hb σ v i).2 hp h.2⟩⟩

theorem ex {p : Bool} {φ φ' : UFormula Voc} (x : Voc.𝕍) (h : PRel p φ φ') : PRel p (.ex x φ) (.ex x φ') :=
  fun σ v i => ⟨fun hp ⟨d, hd⟩ => ⟨d, (h σ _ i).1 hp hd⟩, fun hp ⟨d, hd⟩ => ⟨d, (h σ _ i).2 hp hd⟩⟩

theorem prev {p : Bool} {φ φ' : UFormula Voc} (I : Draft.Interval) (h : PRel p φ φ') :
    PRel p (.prev I φ) (.prev I φ') := fun σ v i =>
  ⟨fun hp ⟨h0, h1, h2⟩ => ⟨h0, (h σ v _).1 hp h1, h2⟩, fun hp ⟨h0, h1, h2⟩ => ⟨h0, (h σ v _).2 hp h1, h2⟩⟩

theorem since {p : Bool} {a a' b b' : UFormula Voc} (I : Draft.Interval) (ha : PRel p a a') (hb : PRel p b b') :
    PRel p (.since I a b) (.since I a' b') := fun σ v i =>
  ⟨fun hp ⟨j, hj, hI, hb', hk⟩ => ⟨j, hj, hI, (hb σ v j).1 hp hb', fun k h1 h2 => (ha σ v k).1 hp (hk k h1 h2)⟩,
   fun hp ⟨j, hj, hI, hb', hk⟩ => ⟨j, hj, hI, (hb σ v j).2 hp hb', fun k h1 h2 => (ha σ v k).2 hp (hk k h1 h2)⟩⟩

theorem toBot (φ : UFormula Voc) : PRel true φ (.neg .top) :=
  fun _ _ _ => ⟨fun _ h => absurd trivial h, (fun h => by cases h)⟩

theorem toTop (φ : UFormula Voc) : PRel false φ .top :=
  fun _ _ _ => ⟨(fun h => by cases h), fun _ _ => trivial⟩

/-- `ψ'` implies `ψ`, hence `φ U_I ψ` if `0 ∈ I`. -/
theorem untilNow {a b b' : UFormula Voc} {I : Draft.Interval} (h0 : 0 ∈ I) (hb : PRel true b b') :
    PRel true (.«until» I a b) b' := fun σ v i =>
  ⟨fun _ h => ⟨i, le_rfl, by rw [Nat.sub_self]; exact h0, (hb σ v i).1 rfl h, fun k h1 h2 => absurd h2 (by omega)⟩,
   (fun h => by cases h)⟩

end PRel

variable {ν V : Type} {S : EnfflashCore.Sem V} (N : Names ν V)

theorem interval_zero {i : Efc.Interval} {I : Draft.Interval} (hz : i.hasZero = true) (h : interval i = some I) :
    0 ∈ I := by
  have hs : ∀ a : Span, a.isZero = true → ∀ x, seconds a = some x → x = 0 := by
    intro a ha x hx
    cases a <;> simp_all [Span.isZero, seconds]
    all_goals (obtain ⟨_, rfl⟩ := hx; simp_all)
  cases i with
  | B a b =>
    simp only [interval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    split at h
    · cases h
      have := hs a hz x hx
      subst this
      exact ⟨le_rfl, by simp⟩
    · cases h
  | U a =>
    simp only [interval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    cases h
    have := hs a hz x hx
    subst this
    exact ⟨le_rfl, by simp⟩

variable {V : Type} {S : EnfflashCore.Sem V} (N : Names Efc.TVar V)

/-- What `pastUnder p` must give for `f`: a formula related to it by `PRel p`. -/
def PUGood (p : Bool) (f f' : Efc.Enf.TF) : Prop :=
  ∀ φ φ', formula (S := S) N f = some φ → formula N f' = some φ' → PRel p φ φ'

theorem except_bind_ok {α β : Type} {x : Except String α} {g : α → Except String β} {b : β}
    (h : (x >>= g) = .ok b) : ∃ a, x = .ok a ∧ g a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- The conjunctions (`conj`) and disjunctions (`disj`) of related formulas are related. -/
theorem conj_good {p : Bool} : ∀ {fs fs' : List Efc.Enf.TF}, List.Forall₂ (PUGood (S := S) N p) fs fs' →
    ∀ φ φ', conj (S := S) N fs = some φ → conj N fs' = some φ' → PRel p φ φ'
  | [], [], .nil, φ, φ', h, h' => by
    simp only [conj, Option.some.injEq] at h h'; subst h h'; exact PRel.refl p _
  | [f], [f'], .cons hf .nil, φ, φ', h, h' => by
    simp only [conj] at h h'; exact hf φ φ' h h'
  | f :: g :: fs, f' :: g' :: fs', .cons hf hrest, φ, φ', h, h' => by
    simp only [conj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h h'
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨a', ha', b', hb', rfl⟩ := h'
    exact PRel.and (hf a a' ha ha') (conj_good hrest b b' hb hb')

theorem disj_good {p : Bool} : ∀ {fs fs' : List Efc.Enf.TF}, List.Forall₂ (PUGood (S := S) N p) fs fs' →
    ∀ φ φ', disj (S := S) N fs = some φ → disj N fs' = some φ' → PRel p φ φ'
  | [], [], .nil, φ, φ', h, h' => by
    simp only [disj, Option.some.injEq] at h h'; subst h h'; exact PRel.refl p _
  | [f], [f'], .cons hf .nil, φ, φ', h, h' => by
    simp only [disj] at h h'; exact hf φ φ' h h'
  | f :: g :: fs, f' :: g' :: fs', .cons hf hrest, φ, φ', h, h' => by
    simp only [disj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h h'
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨a', ha', b', hb', rfl⟩ := h'
    have h1 : PRel (!!p) a a' := by rw [Bool.not_not]; exact hf a a' ha ha'
    have h2 : PRel (!!p) b b' := by rw [Bool.not_not]; exact disj_good hrest b b' hb hb'
    exact PRel.neg (PRel.and (PRel.neg h1) (PRel.neg h2))

theorem nn {p : Bool} {φ φ' : UFormula Voc} (h : PRel p φ φ') : PRel (!!p) φ φ' := by
  rw [Bool.not_not]; exact h

theorem noGood (p : Bool) (φ φ' : UFormula S.voc)
    (h' : formula (S := S) N (if p then Efc.Enf.mkF .FF else Efc.Enf.mkF .TT) = some φ') : PRel p φ φ' := by
  cases p
  · simp only [Bool.false_eq_true, if_false, Efc.Enf.mkF, formula, form, Option.some.injEq] at h'
    subst h'; exact PRel.toTop φ
  · simp only [if_true, Efc.Enf.mkF, formula, form, Option.some.injEq] at h'
    subst h'; exact PRel.toBot φ

open Efc.Enf in
mutual
theorem pastUnder_good : ∀ (p : Bool) (f f' : TF), pastUnder p f = .ok f' → PUGood (S := S) N p f f'
  | p, .mk g u, f', h => by
    intro φ φ' hφ hφ'
    exact pastUnderForm_good p g f' h φ φ' (by simpa only [formula] using hφ) hφ'

theorem pastUnderForm_good : ∀ (p : Bool) (g : Form TVar Unit) (f' : TF), pastUnderForm p g = .ok f' →
    ∀ φ φ', form (S := S) N g = some φ → formula N f' = some φ' → PRel p φ φ'
  | p, .TT, f', h, φ, φ', hφ, hφ' => by
    simp only [pastUnderForm, pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [mkF, formula] at hφ'; rw [hφ] at hφ'; cases hφ'; exact PRel.refl p φ
  | p, .FF, f', h, φ, φ', hφ, hφ' => by
    simp only [pastUnderForm, pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [mkF, formula] at hφ'; rw [hφ] at hφ'; cases hφ'; exact PRel.refl p φ
  | p, .eqConst t d, f', h, φ, φ', hφ, hφ' => by
    simp only [pastUnderForm, pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [mkF, formula] at hφ'; rw [hφ] at hφ'; cases hφ'; exact PRel.refl p φ
  | p, .pred e ts, f', h, φ, φ', hφ, hφ' => by
    simp only [pastUnderForm, pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [mkF, formula] at hφ'; rw [hφ] at hφ'; cases hφ'; exact PRel.refl p φ
  | p, .neg f, f', h, φ, φ', hφ, hφ' => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, mkF, formula, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ hφ'
    obtain ⟨x, hx, rfl⟩ := hφ
    obtain ⟨y, hy, rfl⟩ := hφ'
    exact PRel.neg (pastUnder_good (!p) f a ha x y hx hy)
  | p, .and s fs, f', h, φ, φ', hφ, hφ' => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, mkF, formula] at hφ hφ'
    exact conj_good N (pastUnderList_good p fs a ha) φ φ' hφ hφ'
  | p, .or s fs, f', h, φ, φ', hφ, hφ' => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, mkF, formula] at hφ hφ'
    exact disj_good N (pastUnderList_good p fs a ha) φ φ' hφ hφ'
  | p, .imp s f g, f', h, φ, φ', hφ, hφ' => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    obtain ⟨b, hb, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, mkF, formula, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ hφ'
    obtain ⟨x, hx, y, hy, rfl⟩ := hφ
    obtain ⟨x', hx', y', hy', rfl⟩ := hφ'
    exact PRel.neg (PRel.and (pastUnder_good (!p) f a ha x x' hx hx')
      (PRel.neg (nn (pastUnder_good p g b hb y y' hy hy'))))
  | p, .until s i f g, f', h, φ, φ', hφ, hφ' => by
    simp only [pastUnderForm] at h
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨I, hI, x, hx, y, hy, rfl⟩ := hφ
    split at h
    · rename_i hz
      obtain ⟨rfl, hz⟩ := Bool.and_eq_true_iff.1 hz
      exact PRel.untilNow (interval_zero hz hI) (pastUnder_good true g f' h y φ' hy hφ')
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact noGood N p _ φ' hφ'
  | p, .since s i f g, f', h, φ, φ', hφ, hφ' => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    obtain ⟨b, hb, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, mkF, formula, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ hφ'
    obtain ⟨I, hI, x, hx, y, hy, rfl⟩ := hφ
    obtain ⟨I', hI', x', hx', y', hy', rfl⟩ := hφ'
    rw [hI] at hI'; cases hI'
    exact PRel.since I (pastUnder_good p f a ha x x' hx hx') (pastUnder_good p g b hb y y' hy hy')
  | p, .exists z f, f', h, φ, φ', hφ, hφ' => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, mkF, formula, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ hφ'
    obtain ⟨x, hx, rfl⟩ := hφ
    obtain ⟨y, hy, rfl⟩ := hφ'
    exact PRel.ex _ (pastUnder_good p f a ha x y hx hy)
  | p, .forall z f, f', h, φ, φ', hφ, hφ' => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, mkF, formula, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ hφ'
    obtain ⟨x, hx, rfl⟩ := hφ
    obtain ⟨y, hy, rfl⟩ := hφ'
    exact PRel.neg (PRel.ex _ (PRel.neg (nn (pastUnder_good p f a ha x y hx hy))))
  | p, .prev i f, f', h, φ, φ', hφ, hφ' => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, mkF, formula, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ hφ'
    obtain ⟨I, hI, x, hx, rfl⟩ := hφ
    obtain ⟨I', hI', y, hy, rfl⟩ := hφ'
    rw [hI] at hI'; cases hI'
    exact PRel.prev I (pastUnder_good p f a ha x y hx hy)
  | p, .next i f, f', h, φ, φ', hφ, hφ' => by
    simp only [pastUnderForm, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact noGood N p φ φ' hφ'
  | p, .once i f, f', h, φ, φ', hφ, hφ' => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, mkF, formula, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ hφ'
    obtain ⟨I, hI, x, hx, rfl⟩ := hφ
    obtain ⟨I', hI', y, hy, rfl⟩ := hφ'
    rw [hI] at hI'; cases hI'
    exact PRel.since I (PRel.refl p _) (pastUnder_good p f a ha x y hx hy)
  | p, .eventually i f, f', h, φ, φ', hφ, hφ' => by
    simp only [pastUnderForm] at h
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ
    obtain ⟨I, hI, x, hx, rfl⟩ := hφ
    split at h
    · rename_i hz
      obtain ⟨rfl, hz⟩ := Bool.and_eq_true_iff.1 hz
      exact PRel.untilNow (interval_zero hz hI) (pastUnder_good true f f' h x φ' hx hφ')
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact noGood N p _ φ' hφ'
  | p, .historically i f, f', h, φ, φ', hφ, hφ' => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, mkF, formula, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hφ hφ'
    obtain ⟨I, hI, x, hx, rfl⟩ := hφ
    obtain ⟨I', hI', y, hy, rfl⟩ := hφ'
    rw [hI] at hI'; cases hI'
    exact PRel.neg (PRel.since I (PRel.refl _ _) (PRel.neg (nn (pastUnder_good p f a ha x y hx hy))))
  | p, .always i f, f', h, φ, φ', hφ, hφ' => by
    simp only [pastUnderForm, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact noGood N p φ φ' hφ'
  | p, .label s f, f', h, φ, φ', hφ, hφ' => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, mkF, formula] at hφ hφ'
    exact pastUnder_good p f a ha φ φ' hφ hφ'
  | p, .pred' _ _ _, f', h, _, _, _, _ => by simp [pastUnderForm, throw, throwThe, MonadExceptOf.throw] at h
  | p, .flet _ _ _ _ _, f', h, _, _, _, _ => by simp [pastUnderForm, throw, throwThe, MonadExceptOf.throw] at h
  | p, .flet' _ _ _ _ _, f', h, _, _, _, _ => by simp [pastUnderForm, throw, throwThe, MonadExceptOf.throw] at h
  | p, .agg _ _ _ _ _, f', h, _, _, _, _ => by simp [pastUnderForm, throw, throwThe, MonadExceptOf.throw] at h
  | p, .top _ _ _ _ _, f', h, _, _, _, _ => by simp [pastUnderForm, throw, throwThe, MonadExceptOf.throw] at h
  | p, .type _ _, f', h, _, _, _, _ => by simp [pastUnderForm, throw, throwThe, MonadExceptOf.throw] at h

theorem pastUnderList_good : ∀ (p : Bool) (fs fs' : List TF), pastUnderList p fs = .ok fs' →
    List.Forall₂ (PUGood (S := S) N p) fs fs'
  | p, [], fs', h => by
    simp only [pastUnderList, pure, Except.pure, Except.ok.injEq] at h; subst h; exact .nil
  | p, f :: fs, fs', h => by
    simp only [pastUnderList] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    obtain ⟨b, hb, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    exact .cons (pastUnder_good p f a ha) (pastUnderList_good p fs b hb)
end

/-- **The held formula implies the formula it stands for.** -/
theorem pastUnder_sound {f f' : Efc.Enf.TF} (h : Efc.Enf.pastUnder true f = .ok f') {φ φ' : UFormula S.voc}
    (hφ : formula N f = some φ) (hφ' : formula N f' = some φ') (σ : Draft.Str S.voc) v i
    (hs : φ'.sat σ v i) : φ.sat σ v i :=
  (pastUnder_good N true f f' h φ φ' hφ hφ' σ v i).1 rfl hs

end EnfflashVerified
