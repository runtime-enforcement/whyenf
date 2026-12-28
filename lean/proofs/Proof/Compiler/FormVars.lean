/-
  The free variables of the formula of the compiler's formula are the compiler's variables
  (`formula_fv`): a formula holds under `v` iff under any `w` that agrees with `v` on them.
-/
import Spec.Formula
import Proof.FormMean

namespace EnfflashVerified
open Draft (Vocabulary Term Formula Str Interval)

variable {V : Type} {S : EnfflashCore.Sem V} {ν : Type} {N : Names ν V}

/-- `y` is the number of a variable of the compiler. -/
def IsVar (N : Names ν V) (y : Aeneas.Std.U32) : Prop := ∃ x, y = N.var x

theorem mem_terms {t : Draft.Term S.voc.toNames} : ∀ {ts : List (Efc.Term ν)}, t ∈ terms N ts → ∃ u ∈ ts, t = term N u
  | [], h => by simp [terms] at h
  | u :: us, h => by
    simp only [terms, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨u, List.mem_cons_self, rfl⟩
    · obtain ⟨u', h1, h2⟩ := mem_terms h; exact ⟨u', List.mem_cons_of_mem _ h1, h2⟩

mutual
theorem term_fv : ∀ (t : Efc.Term ν), ∀ y ∈ (term (S := S) N t).vars S.voc, IsVar N y
  | .var x, y, hy => by simp only [term, Term.vars, Set.mem_singleton_iff] at hy; exact ⟨x, hy⟩
  | .const _, y, hy => by simp [term, Term.vars] at hy
  | .app _ ts, y, hy => by
    simp only [term, Term.vars, Set.mem_setOf_eq] at hy
    obtain ⟨t, ht, hy⟩ := hy
    exact terms_fv ts y ⟨t, ht, hy⟩

theorem terms_fv : ∀ (ts : List (Efc.Term ν)), ∀ y ∈ {x | ∃ t ∈ terms (S := S) N ts, x ∈ t.vars S.voc}, IsVar N y
  | [], y, hy => by simp [terms] at hy
  | t :: ts, y, hy => by
    simp only [terms, List.mem_cons, exists_eq_or_imp, Set.mem_setOf_eq] at hy
    rcases hy with hy | hy
    · exact term_fv t y hy
    · exact terms_fv ts y hy
end

theorem bind_some {α β : Type} {x : Option α} {f : α → Option β} {b : β} (h : x.bind f = some b) :
    ∃ a, x = some a ∧ f a = some b := Option.bind_eq_some_iff.1 h

mutual
theorem formula_fv : ∀ (f : Efc.F ν Unit) {φ : UFormula S.voc}, formula N f = some φ →
    ∀ y ∈ φ.fv, IsVar N y
  | .mk f _, φ, h, y, hy => form_fv f h y hy

theorem form_fv : ∀ (f : Efc.Form ν Unit) {φ : UFormula S.voc}, form N f = some φ →
    ∀ y ∈ φ.fv, IsVar N y
  | .TT, φ, h, y, hy => by simp only [form, Option.some.injEq] at h; subst h; simp [Formula.fv] at hy
  | .FF, φ, h, y, hy => by
    simp only [form, Option.some.injEq] at h; subst h; simp [UFormula.bot, Formula.fv] at hy
  | .eqConst t d, φ, h, y, hy => by
    simp only [form, Option.some.injEq] at h; subst h; exact term_fv t y hy
  | .pred e ts, φ, h, y, hy | .pred' e ts _, φ, h, y, hy => by
    simp only [form, Option.some.injEq] at h; subst h; exact terms_fv ts y hy
  | .flet e _ ps a b, φ, h, y, hy | .flet' e _ ps a b, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    exact formula_fv b hz y hy
  | .agg yv op t gs a, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Formula.fv, Set.mem_union, Set.mem_setOf_eq, List.mem_map, List.mem_singleton] at hy
    rcases hy with ⟨g, _, rfl⟩ | rfl
    · exact ⟨g, rfl⟩
    · exact ⟨yv, rfl⟩
  | .top ys op ts gs a, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Formula.fv, Set.mem_union, Set.mem_setOf_eq, List.mem_map] at hy
    rcases hy with ⟨g, _, rfl⟩ | ⟨g, _, rfl⟩
    · exact ⟨g, rfl⟩
    · exact ⟨g, rfl⟩
  | .neg a, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    exact formula_fv a hx y hy
  | .and _ fs, φ, h, y, hy => conj_fv fs h y hy
  | .or _ fs, φ, h, y, hy => disj_fv fs h y hy
  | .imp _ a b, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [UFormula.imp, Formula.fv, Set.mem_union] at hy
    rcases hy with hy | hy
    · exact formula_fv a hx y hy
    · exact formula_fv b hz y hy
  | .exists xv a, φ, h, y, hy | .forall xv a, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [UFormula.all, Formula.fv, Set.mem_sdiff] at hy
    exact formula_fv a hx y hy.1
  | .prev i a, φ, h, y, hy | .next i a, φ, h, y, hy | .once i a, φ, h, y, hy
  | .eventually i a, φ, h, y, hy | .historically i a, φ, h, y, hy | .always i a, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [UFormula.once, UFormula.historically, UFormula.alwaysI, UFormula.eventually,
      Formula.fv, Set.mem_union, Set.mem_empty_iff_false, false_or] at hy
    exact formula_fv a hx y hy
  | .since _ i a b, φ, h, y, hy | .until _ i a b, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Formula.fv, Set.mem_union] at hy
    rcases hy with hy | hy
    · exact formula_fv a hx y hy
    · exact formula_fv b hz y hy
  | .type a _, φ, h, y, hy | .label _ a, φ, h, y, hy => formula_fv a h y hy

theorem conj_fv : ∀ (fs : List (Efc.F ν Unit)) {φ : UFormula S.voc}, conj N fs = some φ →
    ∀ y ∈ φ.fv, IsVar N y
  | [], φ, h, y, hy => by simp only [conj, Option.some.injEq] at h; subst h; simp [Formula.fv] at hy
  | [f], φ, h, y, hy => formula_fv f h y hy
  | f :: g :: fs, φ, h, y, hy => by
    simp only [conj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Formula.fv, Set.mem_union] at hy
    rcases hy with hy | hy
    · exact formula_fv f hx y hy
    · exact conj_fv (g :: fs) hz y hy

theorem disj_fv : ∀ (fs : List (Efc.F ν Unit)) {φ : UFormula S.voc}, disj N fs = some φ →
    ∀ y ∈ φ.fv, IsVar N y
  | [], φ, h, y, hy => by
    simp only [disj, Option.some.injEq] at h; subst h; simp [UFormula.bot, Formula.fv] at hy
  | [f], φ, h, y, hy => formula_fv f h y hy
  | f :: g :: fs, φ, h, y, hy => by
    simp only [disj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [UFormula.or, Formula.fv, Set.mem_union] at hy
    rcases hy with hy | hy
    · exact formula_fv f hx y hy
    · exact disj_fv (g :: fs) hz y hy
end

/-- **A formula of the compiler holds under `v` iff under `w`, when they agree on its variables.** -/
theorem formula_congr {f : Efc.F ν Unit} {φ : UFormula S.voc} (h : formula N f = some φ)
    (σ : Str S.voc) {v w : S.voc.𝕍 → S.voc.𝔻} (i : ℕ) (hvw : ∀ x, v (N.var x) = w (N.var x)) :
    φ.sat σ v i ↔ φ.sat σ w i :=
  Mean.sat_congr φ σ v w i fun y hy => by obtain ⟨x, rfl⟩ := formula_fv f h y hy; exact hvw x

end EnfflashVerified
