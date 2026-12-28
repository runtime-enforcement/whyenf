/-
  The names a translated formula reads or binds are those the compiler's `fNames` lists
  (`formula_names`).
-/
import Proof.Compiler.FormVars
import Proof.Logic.Agree

namespace EnfflashVerified
open Draft (Vocabulary Term Formula Str Interval)

variable {V : Type} {S : EnfflashCore.Sem V} {ν : Type} {N : Names ν V}

/-- `e` is the number of a name of `l`. -/
def InN (N : Names ν V) (l : List String) (e : Aeneas.Std.U32) : Prop := ∃ n ∈ l, e = N.ev n

theorem InN.mono {l l' : List String} {e : Aeneas.Std.U32} (h : InN N l e) (hs : ∀ n ∈ l, n ∈ l') : InN N l' e :=
  let ⟨n, hn, he⟩ := h; ⟨n, hs n hn, he⟩

mutual
theorem formula_names : ∀ (f : Efc.F ν Unit) {φ : UFormula S.voc}, formula N f = some φ →
    ∀ e ∈ φ.names, InN N (Efc.fNames f) e
  | .mk f _, φ, h, e, he => by rw [Efc.fNames]; exact form_names f h e he

theorem form_names : ∀ (f : Efc.Form ν Unit) {φ : UFormula S.voc}, form N f = some φ →
    ∀ e ∈ φ.names, InN N (Efc.formNames f) e
  | .TT, φ, h, e, he => by simp only [form, Option.some.injEq] at h; subst h; simp [Formula.names] at he
  | .FF, φ, h, e, he => by
    simp only [form, Option.some.injEq] at h; subst h; simp [UFormula.bot, Formula.names] at he
  | .eqConst t d, φ, h, e, he => by
    simp only [form, Option.some.injEq] at h; subst h; simp [Formula.names] at he
  | .pred n ts, φ, h, e, he => by
    simp only [form, Option.some.injEq] at h; subst h
    simp only [Formula.names, Set.mem_singleton_iff] at he
    exact ⟨n, by simp [Efc.formNames], he⟩
  | .pred' n ts _, φ, h, e, he => by
    simp only [form, Option.some.injEq] at h; subst h
    simp only [Formula.names, Set.mem_singleton_iff] at he
    exact ⟨n, by simp [Efc.formNames], he⟩
  | .flet n _ ps a b, φ, h, e, he | .flet' n _ ps a b, φ, h, e, he => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Formula.names, Set.mem_union, Set.mem_singleton_iff] at he
    rcases he with (he | he) | he
    · exact ⟨n, by simp [Efc.formNames], he⟩
    · exact (formula_names a hx e he).mono fun k hk => by simp [Efc.formNames, hk]
    · exact (formula_names b hz e he).mono fun k hk => by simp [Efc.formNames, hk]
  | .agg yv op t gs a, φ, h, e, he => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Formula.names] at he
    exact (formula_names a hx e he).mono fun k hk => by simp [Efc.formNames, hk]
  | .top ys op ts gs a, φ, h, e, he => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Formula.names] at he
    exact (formula_names a hx e he).mono fun k hk => by simp [Efc.formNames, hk]
  | .neg a, φ, h, e, he => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Formula.names] at he
    exact (formula_names a hx e he).mono fun k hk => by simp [Efc.formNames, hk]
  | .and _ fs, φ, h, e, he => (conj_names fs h e he).mono fun k hk => by simp [Efc.formNames, hk]
  | .or _ fs, φ, h, e, he => (disj_names fs h e he).mono fun k hk => by simp [Efc.formNames, hk]
  | .imp _ a b, φ, h, e, he => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [UFormula.imp, Formula.names, Set.mem_union] at he
    rcases he with he | he
    · exact (formula_names a hx e he).mono fun k hk => by simp [Efc.formNames, hk]
    · exact (formula_names b hz e he).mono fun k hk => by simp [Efc.formNames, hk]
  | .exists xv a, φ, h, e, he | .forall xv a, φ, h, e, he => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [UFormula.all, Formula.names] at he
    exact (formula_names a hx e he).mono fun k hk => by simp [Efc.formNames, hk]
  | .prev i a, φ, h, e, he | .next i a, φ, h, e, he | .once i a, φ, h, e, he
  | .eventually i a, φ, h, e, he | .historically i a, φ, h, e, he | .always i a, φ, h, e, he => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [UFormula.once, UFormula.historically, UFormula.alwaysI, UFormula.eventually,
      Formula.names, Set.mem_union, Set.mem_empty_iff_false, false_or] at he
    exact (formula_names a hx e he).mono fun k hk => by simp [Efc.formNames, hk]
  | .since _ i a b, φ, h, e, he | .until _ i a b, φ, h, e, he => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Formula.names, Set.mem_union] at he
    rcases he with he | he
    · exact (formula_names a hx e he).mono fun k hk => by simp [Efc.formNames, hk]
    · exact (formula_names b hz e he).mono fun k hk => by simp [Efc.formNames, hk]
  | .type a _, φ, h, e, he | .label _ a, φ, h, e, he =>
    (formula_names a h e he).mono fun k hk => by simp [Efc.formNames, hk]

theorem conj_names : ∀ (fs : List (Efc.F ν Unit)) {φ : UFormula S.voc}, conj N fs = some φ →
    ∀ e ∈ φ.names, InN N (Efc.fNamesL fs) e
  | [], φ, h, e, he => by simp only [conj, Option.some.injEq] at h; subst h; simp [Formula.names] at he
  | [f], φ, h, e, he => (formula_names f h e he).mono fun k hk => by simp [Efc.fNamesL, hk]
  | f :: g :: fs, φ, h, e, he => by
    simp only [conj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Formula.names, Set.mem_union] at he
    rcases he with he | he
    · exact (formula_names f hx e he).mono fun k hk => by simp [Efc.fNamesL, hk]
    · exact (conj_names (g :: fs) hz e he).mono fun k hk => List.mem_append_right _ hk

theorem disj_names : ∀ (fs : List (Efc.F ν Unit)) {φ : UFormula S.voc}, disj N fs = some φ →
    ∀ e ∈ φ.names, InN N (Efc.fNamesL fs) e
  | [], φ, h, e, he => by
    simp only [disj, Option.some.injEq] at h; subst h; simp [UFormula.bot, Formula.names] at he
  | [f], φ, h, e, he => (formula_names f h e he).mono fun k hk => by simp [Efc.fNamesL, hk]
  | f :: g :: fs, φ, h, e, he => by
    simp only [disj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [UFormula.or, Formula.names, Set.mem_union] at he
    rcases he with he | he
    · exact (formula_names f hx e he).mono fun k hk => by simp [Efc.fNamesL, hk]
    · exact (disj_names (g :: fs) hz e he).mono fun k hk => List.mem_append_right _ hk
end

end EnfflashVerified
