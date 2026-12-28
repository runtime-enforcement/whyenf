/-
  `pastUnder` keeps a formula translatable (`pastUnder_some`): where the formula of `f` exists,
  so does that of its past-only version.
-/
import Proof.Compiler.PastUnder

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc

variable {V : Type} {S : EnfflashCore.Sem V} (N : Names Efc.TVar V)

theorem conj_isSome : ∀ fs : List Efc.Enf.TF,
    (conj (S := S) N fs).isSome ↔ ∀ f ∈ fs, (formula (S := S) N f).isSome
  | [] => by simp [conj]
  | [f] => by simp [conj]
  | f :: g :: fs => by
    have ih := conj_isSome (g :: fs)
    simp only [conj, Option.bind_eq_bind] at ih ⊢
    constructor
    · intro h x hx
      cases hf : formula (S := S) N f with
      | none => simp [hf] at h
      | some a =>
        cases hc : conj (S := S) N (g :: fs) with
        | none => simp [hf, hc] at h
        | some b =>
          rcases List.mem_cons.1 hx with rfl | hx
          · simp [hf]
          · exact ih.1 (by simp [hc]) x hx
    · intro h
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h f (.head _))
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (ih.2 fun x hx => h x (.tail _ hx))
      simp [ha, hb]

theorem disj_isSome : ∀ fs : List Efc.Enf.TF,
    (disj (S := S) N fs).isSome ↔ ∀ f ∈ fs, (formula (S := S) N f).isSome
  | [] => by simp [disj]
  | [f] => by simp [disj]
  | f :: g :: fs => by
    have ih := disj_isSome (g :: fs)
    simp only [disj, Option.bind_eq_bind] at ih ⊢
    constructor
    · intro h x hx
      cases hf : formula (S := S) N f with
      | none => simp [hf] at h
      | some a =>
        cases hc : disj (S := S) N (g :: fs) with
        | none => simp [hf, hc] at h
        | some b =>
          rcases List.mem_cons.1 hx with rfl | hx
          · simp [hf]
          · exact ih.1 (by simp [hc]) x hx
    · intro h
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h f (.head _))
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (ih.2 fun x hx => h x (.tail _ hx))
      simp [ha, hb]

theorem mkFT_some (p : Bool) :
    (formula (S := S) N (if p then Efc.Enf.mkF .FF else Efc.Enf.mkF .TT)).isSome := by
  cases p <;> simp [Efc.Enf.mkF, formula, form]

open Efc.Enf in
mutual
theorem pastUnder_some : ∀ (p : Bool) (f f' : TF), pastUnder p f = .ok f' →
    (formula (S := S) N f).isSome → (formula (S := S) N f').isSome
  | p, .mk g u, f', h, hs => pastUnderForm_some p g f' h (by simpa only [formula] using hs)

theorem pastUnderForm_some : ∀ (p : Bool) (g : Form TVar Unit) (f' : TF), pastUnderForm p g = .ok f' →
    (form (S := S) N g).isSome → (formula (S := S) N f').isSome
  | p, .TT, f', h, hs | p, .FF, f', h, hs | p, .eqConst _ _, f', h, hs | p, .pred _ _, f', h, hs => by
    simp only [pastUnderForm, pure, Except.pure, Except.ok.injEq] at h; subst h
    simpa only [mkF, formula] using hs
  | p, .neg f, f', h, hs => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind, Option.isSome_bind] at hs
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (pastUnder_some (!p) f a ha (by
      cases hf : formula (S := S) N f <;> simp_all))
    simp [mkF, formula, form, hy]
  | p, .and s fs, f', h, hs => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form] at hs
    simp only [mkF, formula, form]
    exact (conj_isSome N a).2 (pastUnderList_some p fs a ha ((conj_isSome N fs).1 hs))
  | p, .or s fs, f', h, hs => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form] at hs
    simp only [mkF, formula, form]
    exact (disj_isSome N a).2 (pastUnderList_some p fs a ha ((disj_isSome N fs).1 hs))
  | p, .imp s f g, f', h, hs => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    obtain ⟨b, hb, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind, Option.isSome_iff_exists, Option.bind_eq_some_iff] at hs
    obtain ⟨_, x, hx, y, hy, -⟩ := hs
    obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.1 (pastUnder_some (!p) f a ha (by simp [hx]))
    obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 (pastUnder_some p g b hb (by simp [hy]))
    simp [mkF, formula, form, hx', hy']
  | p, .until s i f g, f', h, hs => by
    simp only [pastUnderForm] at h
    simp only [form, Option.bind_eq_bind, Option.isSome_iff_exists, Option.bind_eq_some_iff] at hs
    obtain ⟨_, I, hI, x, hx, y, hy, -⟩ := hs
    split at h
    · exact pastUnder_some p g f' h (by simp [hy])
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact mkFT_some N p
  | p, .since s i f g, f', h, hs => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    obtain ⟨b, hb, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind, Option.isSome_iff_exists, Option.bind_eq_some_iff] at hs
    obtain ⟨_, I, hI, x, hx, y, hy, -⟩ := hs
    obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.1 (pastUnder_some p f a ha (by simp [hx]))
    obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 (pastUnder_some p g b hb (by simp [hy]))
    simp [mkF, formula, form, hI, hx', hy']
  | p, .exists z f, f', h, hs | p, .forall z f, f', h, hs => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind, Option.isSome_iff_exists, Option.bind_eq_some_iff] at hs
    obtain ⟨_, x, hx, -⟩ := hs
    obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.1 (pastUnder_some p f a ha (by simp [hx]))
    simp [mkF, formula, form, hx']
  | p, .prev i f, f', h, hs | p, .once i f, f', h, hs | p, .historically i f, f', h, hs => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form, Option.bind_eq_bind, Option.isSome_iff_exists, Option.bind_eq_some_iff] at hs
    obtain ⟨_, I, hI, x, hx, -⟩ := hs
    obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.1 (pastUnder_some p f a ha (by simp [hx]))
    simp [mkF, formula, form, hI, hx']
  | p, .next i f, f', h, hs | p, .always i f, f', h, hs => by
    simp only [pastUnderForm, pure, Except.pure, Except.ok.injEq] at h; subst h; exact mkFT_some N p
  | p, .eventually i f, f', h, hs => by
    simp only [pastUnderForm] at h
    simp only [form, Option.bind_eq_bind, Option.isSome_iff_exists, Option.bind_eq_some_iff] at hs
    obtain ⟨_, I, hI, x, hx, -⟩ := hs
    split at h
    · exact pastUnder_some p f f' h (by simp [hx])
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact mkFT_some N p
  | p, .label s f, f', h, hs => by
    simp only [pastUnderForm] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [form] at hs
    simpa only [mkF, formula, form] using pastUnder_some p f a ha (by simpa only [formula] using hs)
  | p, .pred' _ _ _, f', h, _ => by simp [pastUnderForm, throw, throwThe, MonadExceptOf.throw] at h
  | p, .flet _ _ _ _ _, f', h, _ => by simp [pastUnderForm, throw, throwThe, MonadExceptOf.throw] at h
  | p, .flet' _ _ _ _ _, f', h, _ => by simp [pastUnderForm, throw, throwThe, MonadExceptOf.throw] at h
  | p, .agg _ _ _ _ _, f', h, _ => by simp [pastUnderForm, throw, throwThe, MonadExceptOf.throw] at h
  | p, .top _ _ _ _ _, f', h, _ => by simp [pastUnderForm, throw, throwThe, MonadExceptOf.throw] at h
  | p, .type _ _, f', h, _ => by simp [pastUnderForm, throw, throwThe, MonadExceptOf.throw] at h

theorem pastUnderList_some : ∀ (p : Bool) (fs fs' : List TF), pastUnderList p fs = .ok fs' →
    (∀ f ∈ fs, (formula (S := S) N f).isSome) → ∀ f ∈ fs', (formula (S := S) N f).isSome
  | p, [], fs', h, _ => by
    simp only [pastUnderList, pure, Except.pure, Except.ok.injEq] at h; subst h; simp
  | p, f :: fs, fs', h, hs => by
    simp only [pastUnderList] at h
    obtain ⟨a, ha, h⟩ := except_bind_ok h
    obtain ⟨b, hb, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact pastUnder_some p f x ha (hs f (.head _))
    · exact pastUnderList_some p fs b hb (fun y hy => hs y (.tail _ hy)) x hx
end

end EnfflashVerified
