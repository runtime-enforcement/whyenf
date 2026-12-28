/-
  The formula that `pastUnder` makes has a translation when the one it starts from has one
  (`pastUnder_tr`): it keeps the intervals and drops subformulas.
-/
import Proof.Compiler.AcSimp

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V} (N : Names Efc.TVar V)

theorem noTr (p : Bool) : Tr (S := S) N (if p then Efc.Enf.mkF .FF else Efc.Enf.mkF .TT) := by
  cases p <;> exact ⟨_, rfl⟩

open Efc.Enf in
mutual
theorem pastUnder_tr : ∀ (p : Bool) (f f' : TF), pastUnder p f = .ok f' → Tr (S := S) N f → Tr (S := S) N f'
  | p, .mk g u, f', h, ⟨φ, hφ⟩ => pastUnderForm_tr p g f' h φ (by simpa only [formula] using hφ)

theorem pastUnderForm_tr : ∀ (p : Bool) (g : Form TVar Unit) (f' : TF), pastUnderForm p g = .ok f' →
    ∀ φ, form (S := S) N g = some φ → Tr (S := S) N f'
  | p, .TT, f', h, φ, hφ => by
    simp only [pastUnderForm, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨φ, hφ⟩
  | p, .FF, f', h, φ, hφ => by
    simp only [pastUnderForm, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨φ, hφ⟩
  | p, .eqConst t d, f', h, φ, hφ => by
    simp only [pastUnderForm, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨φ, hφ⟩
  | p, .pred e ts, f', h, φ, hφ => by
    simp only [pastUnderForm, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨φ, hφ⟩
  | p, .neg f, f', h, φ, hφ => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff] at hφ
    obtain ⟨x, hx, -⟩ := hφ
    obtain ⟨y, hy⟩ := pastUnder_tr (!p) f a ha ⟨x, hx⟩
    exact ⟨_, by simp only [mkF, formula, form, hy]; rfl⟩
  | p, .and s fs, f', h, φ, hφ => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form] at hφ
    obtain ⟨y, hy⟩ := conj_some (S := S) (N := N) a (pastUnderList_tr p fs a ha (conj_iff fs hφ).1)
    exact ⟨y, by simpa only [mkF, formula, form] using hy⟩
  | p, .or s fs, f', h, φ, hφ => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form] at hφ
    obtain ⟨y, hy⟩ := disj_some (S := S) (N := N) a (pastUnderList_tr p fs a ha (disj_iff fs hφ).1)
    exact ⟨y, by simpa only [mkF, formula, form] using hy⟩
  | p, .imp s f g, f', h, φ, hφ => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    obtain ⟨b, hb, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff] at hφ
    obtain ⟨x, hx, y, hy, -⟩ := hφ
    obtain ⟨x', hx'⟩ := pastUnder_tr (!p) f a ha ⟨x, hx⟩
    obtain ⟨y', hy'⟩ := pastUnder_tr p g b hb ⟨y, hy⟩
    exact ⟨_, by simp only [mkF, formula, form, hx', hy']; rfl⟩
  | p, .until s i f g, f', h, φ, hφ => by
    simp only [pastUnderForm] at h
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff] at hφ
    obtain ⟨I, hI, x, hx, y, hy, -⟩ := hφ
    split at h
    · exact pastUnder_tr p g f' h ⟨y, hy⟩
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact noTr N p
  | p, .since s i f g, f', h, φ, hφ => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    obtain ⟨b, hb, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff] at hφ
    obtain ⟨I, hI, x, hx, y, hy, -⟩ := hφ
    obtain ⟨x', hx'⟩ := pastUnder_tr p f a ha ⟨x, hx⟩
    obtain ⟨y', hy'⟩ := pastUnder_tr p g b hb ⟨y, hy⟩
    exact ⟨_, by simp only [mkF, formula, form, hx', hy', hI]; rfl⟩
  | p, .exists z f, f', h, φ, hφ => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff] at hφ
    obtain ⟨x, hx, -⟩ := hφ
    obtain ⟨y, hy⟩ := pastUnder_tr p f a ha ⟨x, hx⟩
    exact ⟨_, by simp only [mkF, formula, form, hy]; rfl⟩
  | p, .forall z f, f', h, φ, hφ => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff] at hφ
    obtain ⟨x, hx, -⟩ := hφ
    obtain ⟨y, hy⟩ := pastUnder_tr p f a ha ⟨x, hx⟩
    exact ⟨_, by simp only [mkF, formula, form, hy]; rfl⟩
  | p, .prev i f, f', h, φ, hφ => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff] at hφ
    obtain ⟨I, hI, x, hx, -⟩ := hφ
    obtain ⟨y, hy⟩ := pastUnder_tr p f a ha ⟨x, hx⟩
    exact ⟨_, by simp only [mkF, formula, form, hy, hI]; rfl⟩
  | p, .next i f, f', h, φ, hφ => by
    simp only [pastUnderForm, pure, Except.pure, Except.ok.injEq] at h; subst h; exact noTr N p
  | p, .once i f, f', h, φ, hφ => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff] at hφ
    obtain ⟨I, hI, x, hx, -⟩ := hφ
    obtain ⟨y, hy⟩ := pastUnder_tr p f a ha ⟨x, hx⟩
    exact ⟨_, by simp only [mkF, formula, form, hy, hI]; rfl⟩
  | p, .eventually i f, f', h, φ, hφ => by
    simp only [pastUnderForm] at h
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff] at hφ
    obtain ⟨I, hI, x, hx, -⟩ := hφ
    split at h
    · exact pastUnder_tr p f f' h ⟨x, hx⟩
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact noTr N p
  | p, .historically i f, f', h, φ, hφ => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind, Option.bind_eq_some_iff] at hφ
    obtain ⟨I, hI, x, hx, -⟩ := hφ
    obtain ⟨y, hy⟩ := pastUnder_tr p f a ha ⟨x, hx⟩
    exact ⟨_, by simp only [mkF, formula, form, hy, hI]; rfl⟩
  | p, .always i f, f', h, φ, hφ => by
    simp only [pastUnderForm, pure, Except.pure, Except.ok.injEq] at h; subst h; exact noTr N p
  | p, .label s f, f', h, φ, hφ => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form] at hφ
    obtain ⟨y, hy⟩ := pastUnder_tr p f a ha ⟨φ, hφ⟩
    exact ⟨y, by simpa only [mkF, formula, form] using hy⟩
  | p, .pred' _ _ _, f', h, _, _ => by simp [pastUnderForm, throw, throwThe, MonadExceptOf.throw] at h
  | p, .flet _ _ _ _ _, f', h, _, _ => by simp [pastUnderForm, throw, throwThe, MonadExceptOf.throw] at h
  | p, .flet' _ _ _ _ _, f', h, _, _ => by simp [pastUnderForm, throw, throwThe, MonadExceptOf.throw] at h
  | p, .agg _ _ _ _ _, f', h, _, _ => by simp [pastUnderForm, throw, throwThe, MonadExceptOf.throw] at h
  | p, .top _ _ _ _ _, f', h, _, _ => by simp [pastUnderForm, throw, throwThe, MonadExceptOf.throw] at h
  | p, .type _ _, f', h, _, _ => by simp [pastUnderForm, throw, throwThe, MonadExceptOf.throw] at h

theorem pastUnderList_tr : ∀ (p : Bool) (fs fs' : List TF), pastUnderList p fs = .ok fs' →
    (∀ f ∈ fs, Tr (S := S) N f) → ∀ f ∈ fs', Tr (S := S) N f
  | p, [], fs', h, _ => by
    simp only [pastUnderList, pure, Except.pure, Except.ok.injEq] at h; subst h; simp
  | p, f :: fs, fs', h, ht => by
    simp only [pastUnderList] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    obtain ⟨b, hb, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact pastUnder_tr p f g ha (ht f (by simp))
    · exact pastUnderList_tr p fs b hb (fun f' hf' => ht f' (by simp [hf'])) g hg
end

end EnfflashVerified
