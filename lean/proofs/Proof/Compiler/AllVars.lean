/-
  The free variables of the formula of a compiler formula `f` are the numbers of variables
  among `F.allVars f` (all its variables, free or bound): `formula_allVars`. A formula holds
  alike under valuations that agree on them (`formula_congr_all`).
-/
import Proof.Compiler.FormVars

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)


variable {V : Type} {S : EnfflashCore.Sem V} {ν : Type} {N : Names ν V}

/-- `y` is the number of one of the variables `xs`. -/
def VarIn (N : Names ν V) (xs : List ν) (y : Aeneas.Std.U32) : Prop := ∃ x ∈ xs, y = N.var x

theorem VarIn.mono {xs ys : List ν} {y : Aeneas.Std.U32} (h : VarIn N xs y) (hs : ∀ x ∈ xs, x ∈ ys) :
    VarIn N ys y := let ⟨x, hx, he⟩ := h; ⟨x, hs x hx, he⟩

mutual
theorem term_all : ∀ (t : Efc.Term ν), ∀ y ∈ (term (S := S) N t).vars, VarIn N (Efc.Term.allVars t) y
  | .var x, y, hy => by
    simp only [term, Term.vars, Set.mem_singleton_iff] at hy
    exact ⟨x, by simp [Efc.Term.allVars], hy⟩
  | .const _, y, hy => by simp [term, Term.vars] at hy
  | .app _ ts, y, hy => by
    simp only [term, Term.vars, Set.mem_setOf_eq] at hy
    obtain ⟨t', ht', hy⟩ := hy
    simpa [Efc.Term.allVars] using terms_all ts t' ht' y hy

theorem terms_all : ∀ (ts : List (Efc.Term ν)), ∀ t' ∈ terms (S := S) N ts, ∀ y ∈ t'.vars,
    VarIn N (Efc.Term.allVarsL ts) y
  | [], t', ht, _, _ => by simp [terms] at ht
  | t :: ts, t', ht, y, hy => by
    simp only [terms, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact (term_all t y hy).mono fun x hx => by simp [Efc.Term.allVarsL, hx]
    · exact (terms_all ts t' ht y hy).mono fun x hx => by simp [Efc.Term.allVarsL, hx]
end

mutual
theorem form_all : ∀ (f : Efc.Form ν Unit) {φ : UFormula S.voc}, form N f = some φ →
    ∀ y ∈ φ.fv, VarIn N (Efc.Form.allVars f) y
  | .TT, φ, h, y, hy => by simp only [form, Option.some.injEq] at h; subst h; simp [Draft.Formula.fv] at hy
  | .FF, φ, h, y, hy => by
    simp only [form, Option.some.injEq] at h; subst h; simp [UFormula.bot, Draft.Formula.fv] at hy
  | .eqConst t d, φ, h, y, hy => by
    simp only [form, Option.some.injEq] at h; subst h
    simpa [Efc.Form.allVars] using term_all t y hy
  | .pred e ts, φ, h, y, hy => by
    simp only [form, Option.some.injEq] at h; subst h
    simp only [Draft.Formula.fv, Set.mem_setOf_eq] at hy
    obtain ⟨t', ht', hy⟩ := hy
    simpa [Efc.Form.allVars] using terms_all ts t' ht' y hy
  | .pred' e ts _, φ, h, y, hy => by
    simp only [form, Option.some.injEq] at h; subst h
    simp only [Draft.Formula.fv, Set.mem_setOf_eq] at hy
    obtain ⟨t', ht', hy⟩ := hy
    exact (terms_all ts t' ht' y hy).mono fun x hx => by simp [Efc.Form.allVars, hx]
  | .flet e _ ps a b, φ, h, y, hy | .flet' e _ ps a b, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    exact (formula_all b hz y hy).mono fun x hx => by simp [Efc.Form.allVars, hx]
  | .agg yv op t gs a, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Draft.Formula.fv, Set.mem_union, Set.mem_setOf_eq, List.mem_map, List.mem_singleton] at hy
    rcases hy with ⟨g, hg, rfl⟩ | rfl
    · exact ⟨g, by simp [Efc.Form.allVars, hg], rfl⟩
    · exact ⟨yv, by simp [Efc.Form.allVars], rfl⟩
  | .top ys op ts gs a, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Draft.Formula.fv, Set.mem_union, Set.mem_setOf_eq, List.mem_map] at hy
    rcases hy with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
    · exact ⟨g, by simp [Efc.Form.allVars, hg], rfl⟩
    · exact ⟨g, by simp [Efc.Form.allVars, hg], rfl⟩
  | .neg a, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simpa [Efc.Form.allVars] using formula_all a hx y hy
  | .and _ fs, φ, h, y, hy => by simpa [Efc.Form.allVars] using conjv_all fs h y hy
  | .or _ fs, φ, h, y, hy => by simpa [Efc.Form.allVars] using disjv_all fs h y hy
  | .imp _ a b, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [UFormula.imp, Draft.Formula.fv, Set.mem_union] at hy
    rcases hy with hy | hy
    · exact (formula_all a hx y hy).mono fun x hx => by simp [Efc.Form.allVars, hx]
    · exact (formula_all b hz y hy).mono fun x hx => by simp [Efc.Form.allVars, hx]
  | .exists xv a, φ, h, y, hy | .forall xv a, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [UFormula.all, Draft.Formula.fv, Set.mem_diff] at hy
    exact (formula_all a hx y hy.1).mono fun x hx => by simp [Efc.Form.allVars, hx]
  | .prev i a, φ, h, y, hy | .next i a, φ, h, y, hy | .once i a, φ, h, y, hy
  | .eventually i a, φ, h, y, hy | .historically i a, φ, h, y, hy | .always i a, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [UFormula.once, UFormula.historically, UFormula.alwaysI, UFormula.eventually,
      Draft.Formula.fv, Set.mem_union, Set.mem_empty_iff_false, false_or] at hy
    simpa [Efc.Form.allVars] using formula_all a hx y hy
  | .since _ i a b, φ, h, y, hy | .until _ i a b, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Draft.Formula.fv, Set.mem_union] at hy
    rcases hy with hy | hy
    · exact (formula_all a hx y hy).mono fun x hx => by simp [Efc.Form.allVars, hx]
    · exact (formula_all b hz y hy).mono fun x hx => by simp [Efc.Form.allVars, hx]
  | .type a _, φ, h, y, hy | .label _ a, φ, h, y, hy => by
    simpa [Efc.Form.allVars] using formula_all a h y hy

theorem formula_all : ∀ (f : Efc.F ν Unit) {φ : UFormula S.voc}, formula N f = some φ →
    ∀ y ∈ φ.fv, VarIn N (Efc.F.allVars f) y
  | .mk f _, φ, h, y, hy => by simpa [Efc.F.allVars] using form_all f h y hy

theorem conjv_all : ∀ (fs : List (Efc.F ν Unit)) {φ : UFormula S.voc}, conj N fs = some φ →
    ∀ y ∈ φ.fv, VarIn N (Efc.F.allVarsL fs) y
  | [], φ, h, y, hy => by simp only [conj, Option.some.injEq] at h; subst h; simp [Draft.Formula.fv] at hy
  | [f], φ, h, y, hy => by simpa [Efc.F.allVarsL] using formula_all f h y hy
  | f :: g :: fs, φ, h, y, hy => by
    simp only [conj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Draft.Formula.fv, Set.mem_union] at hy
    rcases hy with hy | hy
    · exact (formula_all f hx y hy).mono fun x hx => by simp [Efc.F.allVarsL, hx]
    · exact (conjv_all (g :: fs) hz y hy).mono fun x hx => by
        simp only [Efc.F.allVarsL, List.mem_append] at hx ⊢; tauto

theorem disjv_all : ∀ (fs : List (Efc.F ν Unit)) {φ : UFormula S.voc}, disj N fs = some φ →
    ∀ y ∈ φ.fv, VarIn N (Efc.F.allVarsL fs) y
  | [], φ, h, y, hy => by
    simp only [disj, Option.some.injEq] at h; subst h; simp [UFormula.bot, Draft.Formula.fv] at hy
  | [f], φ, h, y, hy => by simpa [Efc.F.allVarsL] using formula_all f h y hy
  | f :: g :: fs, φ, h, y, hy => by
    simp only [disj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [UFormula.or, Draft.Formula.fv, Set.mem_union] at hy
    rcases hy with hy | hy
    · exact (formula_all f hx y hy).mono fun x hx => by simp [Efc.F.allVarsL, hx]
    · exact (disjv_all (g :: fs) hz y hy).mono fun x hx => by
        simp only [Efc.F.allVarsL, List.mem_append] at hx ⊢; tauto
end

/-- **A formula of the compiler holds alike under valuations that agree on its variables.** -/
theorem formula_congr_all {f : Efc.F ν Unit} {φ : UFormula S.voc} (h : formula N f = some φ)
    (σ : Draft.Str S.voc) {v w : (S.voc.𝕍 → S.voc.𝔻)} (i : ℕ)
    (hvw : ∀ x ∈ Efc.F.allVars f, v (N.var x) = w (N.var x)) : φ.sat σ v i ↔ φ.sat σ w i :=
  Mean.sat_congr φ σ v w i fun y hy => by obtain ⟨x, hx, rfl⟩ := formula_all f h y hy; exact hvw x hx

end EnfflashVerified
