/-
  Without `pred'` (whose translation forgets its expansion), the compiler's free variables are
  free in the translation (`formula_efv_rev`), when variables of different names have different
  numbers; with `formula_efv`, they are exactly its free variables.
-/
import Proof.Front.QuantFv
import Efc.Normalize

namespace EnfflashVerified.Front
open Draft (Vocabulary Term Formula Str Interval)
open Efc

set_option linter.unusedSectionVars false

variable {V : Type} {S : EnfflashCore.Sem V} {ν : Type} [VarLike ν] [LawfulBEq ν] {N : Names ν V}

theorem fvList_term : ∀ (ts : List (Efc.Term ν)), ∀ x ∈ Term.fvList ts,
    N.var x ∈ {x | ∃ t ∈ terms (S := S) N ts, x ∈ t.vars S.voc}
  | [], x, hx => by simp [Term.fvList] at hx
  | .var y :: ts, x, hx => by
    simp only [Term.fvList, List.mem_append, List.mem_singleton] at hx
    simp only [terms, term, Term.vars, List.mem_cons, exists_eq_or_imp, Set.mem_setOf_eq, Set.mem_singleton_iff]
    rcases hx with rfl | hx
    · exact .inl rfl
    · exact .inr (fvList_term ts x hx)
  | .const _ :: ts, x, hx => by
    simp only [Term.fvList, List.nil_append] at hx
    simp only [terms, List.mem_cons, exists_eq_or_imp, Set.mem_setOf_eq]
    exact .inr (fvList_term ts x hx)
  | .app _ us :: ts, x, hx => by
    simp only [Term.fvList, List.mem_append] at hx
    simp only [terms, term, Term.vars, List.mem_cons, exists_eq_or_imp, Set.mem_setOf_eq]
    rcases hx with hx | hx
    · obtain ⟨t, ht, h⟩ := fvList_term us x hx
      exact .inl ⟨t, ht, h⟩
    · exact .inr (fvList_term ts x hx)

variable {X : Set ν} (hdi : ∀ x ∈ X, ∀ y ∈ X, N.var x = N.var y → VarLike.ident x = VarLike.ident y)
include hdi

mutual
theorem formula_efv_rev : ∀ (f : Efc.F ν Unit) {φ : UFormula S.voc}, (∀ x ∈ F.allVars f, x ∈ X) → F.hasPrime f = false →
    formula N f = some φ → ∀ x ∈ Efc.fv f, N.var x ∈ φ.fv
  | .mk f _, φ, hX, hp, h, x, hx => by
    rw [Efc.fv] at hx; rw [F.hasPrime] at hp
    exact form_efv_rev f (fun z hz => hX z (by simpa [F.allVars] using hz)) hp h x hx

theorem form_efv_rev : ∀ (f : Efc.Form ν Unit) {φ : UFormula S.voc}, (∀ x ∈ Form.allVars f, x ∈ X) → Form.hasPrime f = false →
    form N f = some φ → ∀ x ∈ Efc.fvForm f, N.var x ∈ φ.fv
  | .TT, φ, _, _, h, x, hx | .FF, φ, _, _, h, x, hx => by simp [fvForm] at hx
  | .pred' .., _, _, hp, _, _, _ | .flet' .., _, _, hp, _, _, _ => by simp [Form.hasPrime] at hp
  | .eqConst t d, φ, _, _, h, x, hx => by
    simp only [form, Option.some.injEq] at h; subst h
    rw [fvForm, mem_setOfList] at hx
    have := fvList_term (S := S) (N := N) [t] x hx
    simpa [terms, Formula.fv] using this
  | .pred e ts, φ, _, _, h, x, hx => by
    simp only [form, Option.some.injEq] at h; subst h
    rw [fvForm, mem_setOfList] at hx
    exact fvList_term ts x hx
  | .flet e _ ps a b, φ, hX, hp, h, x, hx => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨y, hy, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Form.hasPrime, Bool.or_eq_false_iff] at hp
    rw [fvForm] at hx; exact formula_efv_rev b (fun z hz => hX z (by simp [Form.allVars, hz])) hp.2 hz x hx
  | .agg yv op t gs a, φ, _, _, h, x, hx => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨y, hy, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    rw [fvForm, mem_setOfList] at hx
    simp only [Formula.fv, Set.mem_union, Set.mem_setOf_eq, List.mem_map, List.mem_singleton]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inr rfl
    · exact .inl ⟨x, hx, rfl⟩
  | .top ys op ts gs a, φ, _, _, h, x, hx => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨y, hy, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    rw [fvForm, mem_setOfList] at hx
    simp only [Formula.fv, Set.mem_union, Set.mem_setOf_eq, List.mem_map]
    rcases List.mem_append.1 hx with hx | hx
    · exact .inr ⟨x, hx, rfl⟩
    · exact .inl ⟨x, hx, rfl⟩
  | .neg a, φ, hX, hp, h, x, hx => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨y, hy, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Form.hasPrime] at hp
    rw [fvForm] at hx; exact formula_efv_rev a (fun z hz => hX z (by simp [Form.allVars, hz])) hp hy x hx
  | .and _ fs, φ, hX, hp, h, x, hx => by
    simp only [Form.hasPrime] at hp
    rw [fvForm, mem_setOfList] at hx; exact conj_efv_rev fs (fun z hz => hX z (by simp [Form.allVars, hz])) hp h x hx
  | .or _ fs, φ, hX, hp, h, x, hx => by
    simp only [Form.hasPrime] at hp
    rw [fvForm, mem_setOfList] at hx; exact disj_efv_rev fs (fun z hz => hX z (by simp [Form.allVars, hz])) hp h x hx
  | .imp _ a b, φ, hX, hp, h, x, hx => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨y, hy, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Form.hasPrime, Bool.or_eq_false_iff] at hp
    rw [fvForm, mem_setUnion] at hx
    simp only [UFormula.imp, Formula.fv, Set.mem_union]
    rcases hx with hx | hx
    · exact .inl (formula_efv_rev a (fun z hz => hX z (by simp [Form.allVars, hz])) hp.1 hy x hx)
    · exact .inr (formula_efv_rev b (fun z hz => hX z (by simp [Form.allVars, hz])) hp.2 hz x hx)
  | .exists xv a, φ, hX, hp, h, x, hx | .forall xv a, φ, hX, hp, h, x, hx => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨y, hy, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Form.hasPrime] at hp
    rw [fvForm, List.mem_filter] at hx
    simp only [UFormula.all, Formula.fv, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨formula_efv_rev a (fun z hz => hX z (by simp [Form.allVars, hz])) hp hy x hx.1, fun e => ?_⟩
    have := hdi x (hX x (List.mem_cons_of_mem _ (fv_allVars a x hx.1))) xv (hX xv List.mem_cons_self) e
    simp [this] at hx
  | .prev i a, φ, hX, hp, h, x, hx | .next i a, φ, hX, hp, h, x, hx | .once i a, φ, hX, hp, h, x, hx
  | .eventually i a, φ, hX, hp, h, x, hx | .historically i a, φ, hX, hp, h, x, hx | .always i a, φ, hX, hp, h, x, hx => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨y, hy, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Form.hasPrime] at hp
    rw [fvForm] at hx
    simp only [UFormula.once, UFormula.historically, UFormula.alwaysI, UFormula.eventually,
      Formula.fv, Set.mem_union, Set.mem_empty_iff_false, false_or]
    exact formula_efv_rev a (fun z hz => hX z (by simp [Form.allVars, hz])) hp hy x hx
  | .since _ i a b, φ, hX, hp, h, x, hx | .until _ i a b, φ, hX, hp, h, x, hx => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨y, hy, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Form.hasPrime, Bool.or_eq_false_iff] at hp
    rw [fvForm, mem_setUnion] at hx
    simp only [Formula.fv, Set.mem_union]
    rcases hx with hx | hx
    · exact .inl (formula_efv_rev a (fun z hz => hX z (by simp [Form.allVars, hz])) hp.1 hy x hx)
    · exact .inr (formula_efv_rev b (fun z hz => hX z (by simp [Form.allVars, hz])) hp.2 hz x hx)
  | .type a _, φ, hX, hp, h, x, hx | .label _ a, φ, hX, hp, h, x, hx => by
    simp only [Form.hasPrime] at hp
    rw [fvForm] at hx; exact formula_efv_rev a (fun z hz => hX z (by simp [Form.allVars, hz])) hp h x hx

theorem conj_efv_rev : ∀ (fs : List (Efc.F ν Unit)) {φ : UFormula S.voc}, (∀ x ∈ F.allVarsL fs, x ∈ X) → F.hasPrimeL fs = false →
    conj N fs = some φ → ∀ x ∈ Efc.fvs fs, N.var x ∈ φ.fv
  | [], φ, _, _, h, x, hx => by simp [fvs] at hx
  | [f], φ, hX, hp, h, x, hx => by
    simp only [F.hasPrimeL, Bool.or_false] at hp
    simp only [fvs, List.append_nil] at hx
    exact formula_efv_rev f (fun z hz => hX z (by rw [F.allVarsL, List.mem_append]; exact .inl hz)) hp h x hx
  | f :: g :: fs, φ, hX, hp, h, x, hx => by
    simp only [conj, Option.bind_eq_bind] at h
    obtain ⟨y, hy, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [F.hasPrimeL, Bool.or_eq_false_iff] at hp
    rw [fvs, List.mem_append] at hx
    simp only [Formula.fv, Set.mem_union]
    rcases hx with hx | hx
    · exact .inl (formula_efv_rev f (fun z hz => hX z (by rw [F.allVarsL, List.mem_append]; exact .inl hz)) hp.1 hy x hx)
    · exact .inr (conj_efv_rev (g :: fs) (fun z hz => hX z (by rw [F.allVarsL, List.mem_append]; exact .inr hz)) (by simp [F.hasPrimeL, hp.2.1, hp.2.2]) hz x hx)

theorem disj_efv_rev : ∀ (fs : List (Efc.F ν Unit)) {φ : UFormula S.voc}, (∀ x ∈ F.allVarsL fs, x ∈ X) → F.hasPrimeL fs = false →
    disj N fs = some φ → ∀ x ∈ Efc.fvs fs, N.var x ∈ φ.fv
  | [], φ, _, _, h, x, hx => by simp [fvs] at hx
  | [f], φ, hX, hp, h, x, hx => by
    simp only [F.hasPrimeL, Bool.or_false] at hp
    simp only [fvs, List.append_nil] at hx
    exact formula_efv_rev f (fun z hz => hX z (by rw [F.allVarsL, List.mem_append]; exact .inl hz)) hp h x hx
  | f :: g :: fs, φ, hX, hp, h, x, hx => by
    simp only [disj, Option.bind_eq_bind] at h
    obtain ⟨y, hy, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [F.hasPrimeL, Bool.or_eq_false_iff] at hp
    rw [fvs, List.mem_append] at hx
    simp only [UFormula.or, Formula.fv, Set.mem_union]
    rcases hx with hx | hx
    · exact .inl (formula_efv_rev f (fun z hz => hX z (by rw [F.allVarsL, List.mem_append]; exact .inl hz)) hp.1 hy x hx)
    · exact .inr (disj_efv_rev (g :: fs) (fun z hz => hX z (by rw [F.allVarsL, List.mem_append]; exact .inr hz)) (by simp [F.hasPrimeL, hp.2.1, hp.2.2]) hz x hx)
end

end EnfflashVerified.Front
