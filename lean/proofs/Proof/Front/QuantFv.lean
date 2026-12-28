/-
  The free variables of the formula of the compiler's formula `f` are numbers of variables of
  `Efc.fv f`, the compiler's free variables (`formula_efv`), given that variables of the same
  name have the same number (`hid`; so for `liftN`).
-/
import Proof.Compiler.FormVars

namespace EnfflashVerified.Front
open Draft (Vocabulary Term Formula Str Interval)
open Efc

set_option linter.unusedSectionVars false

variable {V : Type} {S : EnfflashCore.Sem V} {ν : Type} [VarLike ν] [LawfulBEq ν] {N : Names ν V}

/-- `y` is the number of a variable of `l`. -/
def InV (N : Names ν V) (l : List ν) (y : Aeneas.Std.U32) : Prop := ∃ x ∈ l, N.var x = y

theorem mem_setOfList (x : ν) (l : List ν) : x ∈ setOfList l ↔ x ∈ l := by
  simp [setOfList, List.mem_eraseDups, List.mem_mergeSort]

theorem mem_setUnion (x : ν) (a b : List ν) : x ∈ setUnion a b ↔ x ∈ a ∨ x ∈ b := by
  simp [setUnion, mem_setOfList]

theorem inV_mono {N : Names ν V} {l l' : List ν} (h : ∀ x ∈ l, x ∈ l') {y} : InV N l y → InV N l' y :=
  fun ⟨x, hx, e⟩ => ⟨x, h x hx, e⟩

theorem fvList_cons (t : Efc.Term ν) (ts : List (Efc.Term ν)) :
    Term.fvList (t :: ts) = Term.fvList [t] ++ Term.fvList ts := by
  cases t <;> simp [Term.fvList]

mutual
theorem term_efv : ∀ (t : Efc.Term ν), ∀ y ∈ (term (S := S) N t).vars S.voc, InV N (Term.fvList [t]) y
  | .var x, y, hy => by
    simp only [term, Term.vars, Set.mem_singleton_iff] at hy
    exact ⟨x, by simp [Term.fvList], hy.symm⟩
  | .const _, y, hy => by simp [term, Term.vars] at hy
  | .app _ ts, y, hy => by
    simp only [term, Term.vars, Set.mem_setOf_eq] at hy
    obtain ⟨t, ht, hy⟩ := hy
    exact inV_mono (by simp [Term.fvList]) (terms_efv ts y ⟨t, ht, hy⟩)

theorem terms_efv : ∀ (ts : List (Efc.Term ν)), ∀ y ∈ {x | ∃ t ∈ terms (S := S) N ts, x ∈ t.vars S.voc},
    InV N (Term.fvList ts) y
  | [], y, hy => by simp [terms] at hy
  | t :: ts, y, hy => by
    simp only [terms, List.mem_cons, exists_eq_or_imp, Set.mem_setOf_eq] at hy
    rcases hy with hy | hy
    · exact inV_mono (by intro x hx; rw [fvList_cons]; exact List.mem_append_left _ hx)
        (term_efv t y hy)
    · exact inV_mono (by intro x hx; rw [fvList_cons]; exact List.mem_append_right _ hx)
        (terms_efv ts y hy)
end

theorem fvList_allVars : ∀ (ts : List (Efc.Term ν)), ∀ x ∈ Term.fvList ts, x ∈ Term.allVarsL ts
  | [], x, hx => by simp [Term.fvList] at hx
  | .var y :: ts, x, hx => by
    simp only [Term.fvList, List.mem_append, List.mem_singleton] at hx
    simp only [Term.allVarsL, Term.allVars, List.mem_append, List.mem_singleton]
    rcases hx with hx | hx
    · exact .inl hx
    · exact .inr (fvList_allVars ts x hx)
  | .const _ :: ts, x, hx => by
    simp only [Term.fvList, List.nil_append] at hx
    simp only [Term.allVarsL, Term.allVars, List.nil_append]
    exact fvList_allVars ts x hx
  | .app _ us :: ts, x, hx => by
    simp only [Term.fvList, List.mem_append] at hx
    simp only [Term.allVarsL, Term.allVars, List.mem_append]
    rcases hx with hx | hx
    · exact .inl (fvList_allVars us x hx)
    · exact .inr (fvList_allVars ts x hx)

mutual
theorem fv_allVars : ∀ (f : Efc.F ν Unit), ∀ x ∈ Efc.fv f, x ∈ F.allVars f
  | .mk f _, x, hx => by rw [Efc.fv] at hx; rw [F.allVars]; exact fvForm_allVars f x hx

theorem fvForm_allVars : ∀ (f : Efc.Form ν Unit), ∀ x ∈ Efc.fvForm f, x ∈ Form.allVars f
  | .TT, x, hx | .FF, x, hx => by simp [fvForm] at hx
  | .eqConst t _, x, hx => by
    rw [fvForm, mem_setOfList] at hx
    have := fvList_allVars [t] x hx
    simpa [Form.allVars, Term.allVarsL] using this
  | .pred _ ts, x, hx => by
    rw [fvForm, mem_setOfList] at hx; rw [Form.allVars]; exact fvList_allVars ts x hx
  | .pred' _ ts f, x, hx => by
    rw [fvForm, mem_setUnion] at hx; rw [Form.allVars, List.mem_append]
    exact hx.imp (fvList_allVars ts x) (fv_allVars f x)
  | .flet _ _ ps f g, x, hx | .flet' _ _ ps f g, x, hx => by
    rw [fvForm] at hx; rw [Form.allVars, List.mem_append]; exact .inr (fv_allVars g x hx)
  | .agg s _ t ys f, x, hx => by
    rw [fvForm, mem_setOfList] at hx
    simp only [Form.allVars, List.mem_append, List.mem_cons] at hx ⊢
    tauto
  | .top ss _ ts ys f, x, hx => by
    rw [fvForm, mem_setOfList] at hx
    simp only [Form.allVars, List.mem_append] at hx ⊢
    tauto
  | .neg f, x, hx | .prev _ f, x, hx | .next _ f, x, hx | .once _ f, x, hx
  | .eventually _ f, x, hx | .historically _ f, x, hx | .always _ f, x, hx | .type f _, x, hx
  | .label _ f, x, hx => by rw [fvForm] at hx; rw [Form.allVars]; exact fv_allVars f x hx
  | .and _ fs, x, hx | .or _ fs, x, hx => by
    rw [fvForm, mem_setOfList] at hx; rw [Form.allVars]; exact fvs_allVars fs x hx
  | .imp _ f g, x, hx | .since _ _ f g, x, hx | .until _ _ f g, x, hx => by
    rw [fvForm, mem_setUnion] at hx; rw [Form.allVars, List.mem_append]
    exact hx.imp (fv_allVars f x) (fv_allVars g x)
  | .exists y f, x, hx | .forall y f, x, hx => by
    rw [fvForm, List.mem_filter] at hx; rw [Form.allVars]
    exact List.mem_cons_of_mem _ (fv_allVars f x hx.1)

theorem fvs_allVars : ∀ (fs : List (Efc.F ν Unit)), ∀ x ∈ Efc.fvs fs, x ∈ F.allVarsL fs
  | [], x, hx => by simp [fvs] at hx
  | f :: fs, x, hx => by
    rw [fvs, List.mem_append] at hx; rw [F.allVarsL, List.mem_append]
    exact hx.imp (fv_allVars f x) (fvs_allVars fs x)
end

variable (hid : ∀ x y : ν, VarLike.ident x = VarLike.ident y → N.var x = N.var y)
include hid

mutual
theorem formula_efv : ∀ (f : Efc.F ν Unit) {φ : UFormula S.voc}, formula N f = some φ →
    ∀ y ∈ φ.fv, InV N (Efc.fv f) y
  | .mk f _, φ, h, y, hy => by rw [Efc.fv]; exact form_efv f h y hy

theorem form_efv : ∀ (f : Efc.Form ν Unit) {φ : UFormula S.voc}, form N f = some φ →
    ∀ y ∈ φ.fv, InV N (Efc.fvForm f) y
  | .TT, φ, h, y, hy => by simp only [form, Option.some.injEq] at h; subst h; simp [Formula.fv] at hy
  | .FF, φ, h, y, hy => by
    simp only [form, Option.some.injEq] at h; subst h; simp [UFormula.bot, Formula.fv] at hy
  | .eqConst t d, φ, h, y, hy => by
    simp only [form, Option.some.injEq] at h; subst h
    exact inV_mono (fun x hx => by rw [fvForm, mem_setOfList]; exact hx) (term_efv t y hy)
  | .pred e ts, φ, h, y, hy => by
    simp only [form, Option.some.injEq] at h; subst h
    exact inV_mono (fun x hx => by rw [fvForm, mem_setOfList]; exact hx) (terms_efv ts y hy)
  | .pred' e ts _, φ, h, y, hy => by
    simp only [form, Option.some.injEq] at h; subst h
    exact inV_mono (fun x hx => by rw [fvForm, mem_setUnion]; exact .inl hx) (terms_efv ts y hy)
  | .flet e _ ps a b, φ, h, y, hy | .flet' e _ ps a b, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    rw [fvForm]; exact formula_efv b hz y hy
  | .agg yv op t gs a, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Formula.fv, Set.mem_union, Set.mem_setOf_eq, List.mem_map, List.mem_singleton] at hy
    rw [fvForm]
    rcases hy with ⟨g, hg, rfl⟩ | rfl
    · exact ⟨g, by rw [mem_setOfList]; exact List.mem_cons_of_mem _ hg, rfl⟩
    · exact ⟨yv, by rw [mem_setOfList]; exact List.mem_cons_self, rfl⟩
  | .top ys op ts gs a, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Formula.fv, Set.mem_union, Set.mem_setOf_eq, List.mem_map] at hy
    rw [fvForm]
    rcases hy with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
    · exact ⟨g, by rw [mem_setOfList]; exact List.mem_append_right _ hg, rfl⟩
    · exact ⟨g, by rw [mem_setOfList]; exact List.mem_append_left _ hg, rfl⟩
  | .neg a, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    rw [fvForm]; exact formula_efv a hx y hy
  | .and _ fs, φ, h, y, hy => by
    rw [fvForm]; exact inV_mono (fun x hx => by rw [mem_setOfList]; exact hx) (conj_efv fs h y hy)
  | .or _ fs, φ, h, y, hy => by
    rw [fvForm]; exact inV_mono (fun x hx => by rw [mem_setOfList]; exact hx) (disj_efv fs h y hy)
  | .imp _ a b, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [UFormula.imp, Formula.fv, Set.mem_union] at hy
    rw [fvForm]
    rcases hy with hy | hy
    · exact inV_mono (fun x hx => by rw [mem_setUnion]; exact .inl hx) (formula_efv a hx y hy)
    · exact inV_mono (fun x hx => by rw [mem_setUnion]; exact .inr hx) (formula_efv b hz y hy)
  | .exists xv a, φ, h, y, hy | .forall xv a, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [UFormula.all, Formula.fv, Set.mem_sdiff, Set.mem_singleton_iff] at hy
    obtain ⟨x', hx', e⟩ := formula_efv a hx y hy.1
    refine ⟨x', ?_, e⟩
    rw [fvForm, List.mem_filter]
    refine ⟨hx', ?_⟩
    simp only [bne_iff_ne, ne_eq]
    intro hi; exact hy.2 (e ▸ hid _ _ hi)
  | .prev i a, φ, h, y, hy | .next i a, φ, h, y, hy | .once i a, φ, h, y, hy
  | .eventually i a, φ, h, y, hy | .historically i a, φ, h, y, hy | .always i a, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [UFormula.once, UFormula.historically, UFormula.alwaysI, UFormula.eventually,
      Formula.fv, Set.mem_union, Set.mem_empty_iff_false, false_or] at hy
    rw [fvForm]; exact formula_efv a hx y hy
  | .since _ i a b, φ, h, y, hy | .until _ i a b, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Formula.fv, Set.mem_union] at hy
    rw [fvForm]
    rcases hy with hy | hy
    · exact inV_mono (fun x hx => by rw [mem_setUnion]; exact .inl hx) (formula_efv a hx y hy)
    · exact inV_mono (fun x hx => by rw [mem_setUnion]; exact .inr hx) (formula_efv b hz y hy)
  | .type a _, φ, h, y, hy | .label _ a, φ, h, y, hy => by rw [fvForm]; exact formula_efv a h y hy

theorem conj_efv : ∀ (fs : List (Efc.F ν Unit)) {φ : UFormula S.voc}, conj N fs = some φ →
    ∀ y ∈ φ.fv, InV N (Efc.fvs fs) y
  | [], φ, h, y, hy => by simp only [conj, Option.some.injEq] at h; subst h; simp [Formula.fv] at hy
  | [f], φ, h, y, hy => inV_mono (fun x hx => by simp only [fvs, List.append_nil]; exact hx)
      (formula_efv f h y hy)
  | f :: g :: fs, φ, h, y, hy => by
    simp only [conj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Formula.fv, Set.mem_union] at hy
    rcases hy with hy | hy
    · exact inV_mono (fun x hx => by rw [fvs]; exact List.mem_append_left _ hx) (formula_efv f hx y hy)
    · exact inV_mono (fun x hx => by rw [fvs]; exact List.mem_append_right _ hx) (conj_efv (g :: fs) hz y hy)

theorem disj_efv : ∀ (fs : List (Efc.F ν Unit)) {φ : UFormula S.voc}, disj N fs = some φ →
    ∀ y ∈ φ.fv, InV N (Efc.fvs fs) y
  | [], φ, h, y, hy => by
    simp only [disj, Option.some.injEq] at h; subst h; simp [UFormula.bot, Formula.fv] at hy
  | [f], φ, h, y, hy => inV_mono (fun x hx => by simp only [fvs, List.append_nil]; exact hx)
      (formula_efv f h y hy)
  | f :: g :: fs, φ, h, y, hy => by
    simp only [disj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [UFormula.or, Formula.fv, Set.mem_union] at hy
    rcases hy with hy | hy
    · exact inV_mono (fun x hx => by rw [fvs]; exact List.mem_append_left _ hx) (formula_efv f hx y hy)
    · exact inV_mono (fun x hx => by rw [fvs]; exact List.mem_append_right _ hx) (disj_efv (g :: fs) hz y hy)
end

end EnfflashVerified.Front
