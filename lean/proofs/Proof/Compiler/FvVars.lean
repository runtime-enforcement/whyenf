/-
  The free variables of the formula of a compiler formula `f` are numbers of the variables of
  `Efc.fv f`, when the numbers of variables depend only on their identifiers (`IdentVar`, true of
  `namesOf`): `formula_fvc`. The compiler's `fv` removes a bound variable by its identifier.
-/
import Proof.Compiler.AllVars

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)


theorem loop_acc {α : Type} (r : α → α → Bool) :
    ∀ (l acc : List α), ∀ b ∈ acc, b ∈ List.eraseDupsBy.loop r l acc
  | [], acc, b, hb => by rw [List.eraseDupsBy.loop.eq_def]; exact List.mem_reverse.2 hb
  | a :: l, acc, b, hb => by
    rw [List.eraseDupsBy.loop.eq_def]
    simp only
    split
    · exact loop_acc r l acc b hb
    · exact loop_acc r l _ b (List.mem_cons_of_mem _ hb)

theorem loop_mem {α : Type} (r : α → α → Bool) :
    ∀ (l acc : List α) (x : α), x ∈ l → ∃ z ∈ List.eraseDupsBy.loop r l acc, z = x ∨ r x z = true
  | [], acc, x, h => by simp at h
  | a :: l, acc, x, h => by
    rw [List.eraseDupsBy.loop.eq_def]
    simp only
    rcases List.mem_cons.1 h with rfl | h
    · split
      · rename_i hany
        obtain ⟨b, hb, hr⟩ := List.any_eq_true.1 hany
        exact ⟨b, loop_acc r l acc b hb, .inr hr⟩
      · exact ⟨x, loop_acc r l _ x (List.mem_cons_self ..), .inl rfl⟩
    · split
      · exact loop_mem r l acc x h
      · exact loop_mem r l _ x h

theorem loop_sub {α : Type} (r : α → α → Bool) :
    ∀ (l acc : List α) (z : α), z ∈ List.eraseDupsBy.loop r l acc → z ∈ l ∨ z ∈ acc
  | [], acc, z, h => by simp only [List.eraseDupsBy.loop, List.mem_reverse] at h; exact .inr h
  | x :: l, acc, z, h => by
    unfold List.eraseDupsBy.loop at h
    split at h
    · rcases loop_sub r l acc z h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr h
    · rcases loop_sub r l _ z h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inl List.mem_cons_self
        · exact .inr h

/-- An element of `setOfList xs` is an element of `xs`. -/
theorem setOfList_sub {xs : List Efc.TVar} {z : Efc.TVar} (h : z ∈ Efc.setOfList xs) : z ∈ xs := by
  unfold Efc.setOfList List.eraseDups List.eraseDupsBy at h
  rcases loop_sub _ _ [] z h with h | h
  · exact List.mem_mergeSort.1 h
  · cases h

theorem mem_eraseDups_beq {α : Type} [BEq α] {l : List α} {x : α} (h : x ∈ l) :
    ∃ z ∈ l.eraseDups, z = x ∨ (x == z) = true := by
  rw [List.eraseDups, List.eraseDupsBy]
  exact loop_mem _ l [] x h

theorem mem_setOfList {xs : List Efc.TVar} {x : Efc.TVar} (h : x ∈ xs) :
    ∃ z ∈ Efc.setOfList xs, z.1 = x.1 := by
  unfold Efc.setOfList
  obtain ⟨z, hz, h'⟩ := mem_eraseDups_beq (List.mem_mergeSort.2 h)
  refine ⟨z, hz, ?_⟩
  rcases h' with rfl | h'
  · rfl
  · change (x.1 == z.1 && x.2 == z.2) = true at h'
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    exact h'.1.symm

variable {V : Type} {S : EnfflashCore.Sem V} {N : Names Efc.TVar V}

/-- The number of a variable depends only on its identifier. -/
def IdentVar (N : Names Efc.TVar V) : Prop := ∀ x y : Efc.TVar, x.1 = y.1 → N.var x = N.var y

section
variable (hid : IdentVar N)
include hid

theorem varIn_set {xs : List Efc.TVar} {y : Aeneas.Std.U32} (h : VarIn N xs y) : VarIn N (Efc.setOfList xs) y := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨z, hz, he⟩ := mem_setOfList hx
  exact ⟨z, hz, hid x z he.symm⟩

theorem varIn_union {xs ys : List Efc.TVar} {y : Aeneas.Std.U32} (h : VarIn N xs y ∨ VarIn N ys y) :
    VarIn N (Efc.setUnion xs ys) y := by
  unfold Efc.setUnion
  apply varIn_set hid
  rcases h with h | h
  · exact h.mono fun x hx => List.mem_append_left _ hx
  · exact h.mono fun x hx => List.mem_append_right _ hx

omit hid in
mutual
theorem term_fvl : ∀ (t : Efc.Term Efc.TVar), ∀ y ∈ (term (S := S) N t).vars, VarIn N (Efc.Term.fvList [t]) y
  | .var x, y, hy => by
    simp only [term, Term.vars, Set.mem_singleton_iff] at hy
    exact ⟨x, by simp [Efc.Term.fvList], hy⟩
  | .const _, y, hy => by simp [term, Term.vars] at hy
  | .app _ ts, y, hy => by
    simp only [term, Term.vars_app] at hy
    simpa [Efc.Term.fvList] using terms_fvl ts y hy

theorem terms_fvl : ∀ (ts : List (Efc.Term Efc.TVar)), ∀ y ∈ Term.varsList (terms (S := S) N ts),
    VarIn N (Efc.Term.fvList ts) y
  | [], y, hy => by simp [terms, Term.varsList] at hy
  | t :: ts, y, hy => by
    simp only [terms, Term.varsList, Set.mem_setOf_eq, List.mem_cons, exists_eq_or_imp] at hy
    have e : Efc.Term.fvList (t :: ts) = Efc.Term.fvList [t] ++ Efc.Term.fvList ts := by
      rw [Efc.Term.fvList.eq_def]; conv_rhs => rw [Efc.Term.fvList.eq_def]
      simp only [List.cons.injEq]
      conv_rhs => rw [Efc.Term.fvList.eq_def]
      simp
    rw [e]
    rcases hy with hy | hy
    · exact (term_fvl t y hy).mono fun x hx => List.mem_append_left _ hx
    · exact (terms_fvl ts y hy).mono fun x hx => List.mem_append_right _ hx
end

mutual
theorem form_fvc : ∀ (f : Efc.Form Efc.TVar Unit) {φ : UFormula S.voc}, form N f = some φ →
    ∀ y ∈ φ.fv, VarIn N (Efc.fvForm f) y
  | .TT, φ, h, y, hy => by simp only [form, Option.some.injEq] at h; subst h; simp [Draft.Formula.fv] at hy
  | .FF, φ, h, y, hy => by
    simp only [form, Option.some.injEq] at h; subst h; simp [UFormula.bot, Draft.Formula.fv] at hy
  | .eqConst t d, φ, h, y, hy => by
    simp only [form, Option.some.injEq] at h; subst h
    simp only [Draft.Formula.fv, Term.vars, Set.union_empty] at hy
    simpa [Efc.fvForm] using varIn_set hid (term_fvl t y hy)
  | .pred e ts, φ, h, y, hy => by
    simp only [form, Option.some.injEq] at h; subst h
    simpa [Efc.fvForm] using varIn_set hid (terms_fvl ts y hy)
  | .pred' e ts _, φ, h, y, hy => by
    simp only [form, Option.some.injEq] at h; subst h
    simpa [Efc.fvForm] using varIn_union hid (.inl (terms_fvl ts y hy))
  | .flet e _ ps a b, φ, h, y, hy | .flet' e _ ps a b, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simpa [Efc.fvForm] using formula_fvc b hz y hy
  | .agg yv op t gs a, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Draft.Formula.fv, Set.mem_union, Set.mem_setOf_eq, List.mem_map, List.mem_singleton] at hy
    simp only [Efc.fvForm]
    apply varIn_set hid
    rcases hy with ⟨g, hg, rfl⟩ | rfl
    · exact ⟨g, by simp [hg], rfl⟩
    · exact ⟨yv, by simp, rfl⟩
  | .top ys op ts gs a, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Draft.Formula.fv, Set.mem_union, Set.mem_setOf_eq, List.mem_map] at hy
    simp only [Efc.fvForm]
    apply varIn_set hid
    rcases hy with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
    · exact ⟨g, by simp [hg], rfl⟩
    · exact ⟨g, by simp [hg], rfl⟩
  | .neg a, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simpa [Efc.fvForm] using formula_fvc a hx y hy
  | .and _ fs, φ, h, y, hy => by simpa [Efc.fvForm] using varIn_set hid (conjv_fvc fs h y hy)
  | .or _ fs, φ, h, y, hy => by simpa [Efc.fvForm] using varIn_set hid (disjv_fvc fs h y hy)
  | .imp _ a b, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [UFormula.imp, Draft.Formula.fv, Set.mem_union] at hy
    simp only [Efc.fvForm]
    rcases hy with hy | hy
    · exact varIn_union hid (.inl (formula_fvc a hx y hy))
    · exact varIn_union hid (.inr (formula_fvc b hz y hy))
  | .exists xv a, φ, h, y, hy | .forall xv a, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [UFormula.all, Draft.Formula.fv, Set.mem_sdiff, Set.mem_singleton_iff] at hy
    obtain ⟨z, hz, rfl⟩ := formula_fvc a hx _ hy.1
    refine ⟨z, ?_, rfl⟩
    simp only [Efc.fvForm, List.mem_filter, bne_iff_ne, ne_eq]
    refine ⟨hz, fun he => hy.2 (hid z xv he)⟩
  | .prev i a, φ, h, y, hy | .next i a, φ, h, y, hy | .once i a, φ, h, y, hy
  | .eventually i a, φ, h, y, hy | .historically i a, φ, h, y, hy | .always i a, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [UFormula.once, UFormula.historically, UFormula.alwaysI, UFormula.eventually,
      Draft.Formula.fv, Set.mem_union, Set.mem_empty_iff_false, false_or] at hy
    simpa [Efc.fvForm] using formula_fvc a hx y hy
  | .since _ i a b, φ, h, y, hy | .until _ i a b, φ, h, y, hy => by
    simp only [form, Option.bind_eq_bind] at h
    obtain ⟨I, hI, h⟩ := bind_some h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Draft.Formula.fv, Set.mem_union] at hy
    simp only [Efc.fvForm]
    rcases hy with hy | hy
    · exact varIn_union hid (.inl (formula_fvc a hx y hy))
    · exact varIn_union hid (.inr (formula_fvc b hz y hy))
  | .type a _, φ, h, y, hy | .label _ a, φ, h, y, hy => by
    simpa [Efc.fvForm] using formula_fvc a h y hy

theorem formula_fvc : ∀ (f : Efc.F Efc.TVar Unit) {φ : UFormula S.voc}, formula N f = some φ →
    ∀ y ∈ φ.fv, VarIn N (Efc.fv f) y
  | .mk f _, φ, h, y, hy => by simpa [Efc.fv] using form_fvc f h y hy

theorem conjv_fvc : ∀ (fs : List (Efc.F Efc.TVar Unit)) {φ : UFormula S.voc}, conj N fs = some φ →
    ∀ y ∈ φ.fv, VarIn N (Efc.fvs fs) y
  | [], φ, h, y, hy => by simp only [conj, Option.some.injEq] at h; subst h; simp [Draft.Formula.fv] at hy
  | [f], φ, h, y, hy => (formula_fvc f h y hy).mono fun x hx => by simp [Efc.fvs, hx]
  | f :: g :: fs, φ, h, y, hy => by
    simp only [conj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [Draft.Formula.fv, Set.mem_union] at hy
    rcases hy with hy | hy
    · exact (formula_fvc f hx y hy).mono fun x hx => by simp [Efc.fvs, hx]
    · exact (conjv_fvc (g :: fs) hz y hy).mono fun x hx => by
        simp only [Efc.fvs, List.mem_append] at hx ⊢; tauto

theorem disjv_fvc : ∀ (fs : List (Efc.F Efc.TVar Unit)) {φ : UFormula S.voc}, disj N fs = some φ →
    ∀ y ∈ φ.fv, VarIn N (Efc.fvs fs) y
  | [], φ, h, y, hy => by
    simp only [disj, Option.some.injEq] at h; subst h; simp [UFormula.bot, Draft.Formula.fv] at hy
  | [f], φ, h, y, hy => (formula_fvc f h y hy).mono fun x hx => by simp [Efc.fvs, hx]
  | f :: g :: fs, φ, h, y, hy => by
    simp only [disj, Option.bind_eq_bind] at h
    obtain ⟨x, hx, h⟩ := bind_some h
    obtain ⟨z, hz, h⟩ := bind_some h
    simp only [Option.some.injEq] at h; subst h
    simp only [UFormula.or, Draft.Formula.fv, Set.mem_union] at hy
    rcases hy with hy | hy
    · exact (formula_fvc f hx y hy).mono fun x hx => by simp [Efc.fvs, hx]
    · exact (disjv_fvc (g :: fs) hz y hy).mono fun x hx => by
        simp only [Efc.fvs, List.mem_append] at hx ⊢; tauto
end

end

end EnfflashVerified
