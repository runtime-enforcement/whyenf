/-
  The definitions of the program read back bind what their meanings need (`Mean.Binds`,
  `Mean.FBinds`, `Mean.ABinds`), when the compiler's program passes `Efc.Check.meaningOk`.
-/
import Proof.Flows
import Proof.Meaning

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable {V : Type} [Vals V]

variable (S : Sem V)

theorem args_abs_vars : ∀ {args : List Efc.Core.Arg} {args' : List (eval.Arg V)},
    List.Forall₂ (fun a a' => liftArg a = some a') args args' → ∀ x : U32,
    (∃ a ∈ args'.map (Arg.abs S), x ∈ a.term.vars) ↔ ∃ n ∈ Efc.Check.argVars args, u32 n = some x
  | [], [], .nil, x => by simp [Efc.Check.argVars]
  | a :: args, a' :: args', .cons h hs, x => by
    have ih := args_abs_vars hs x
    simp only [List.map_cons, List.mem_cons, exists_eq_or_imp]
    rw [ih]
    cases a with
    | var y =>
      simp only [liftArg, Option.map_eq_map, Option.map_eq_some_iff] at h
      obtain ⟨y', hy, rfl⟩ := h
      simp only [Arg.abs, Draft.GArg.term, Draft.Term.vars, Set.mem_singleton_iff, Efc.Check.argVars, List.mem_cons,
        exists_eq_or_imp]
      constructor
      · rintro (rfl | h); exact .inl hy; exact .inr h
      · rintro (h | h)
        · exact .inl ((u32_inj h hy).2 rfl)
        · exact .inr h
    | val v =>
      simp only [liftArg, Option.some.injEq] at h
      subst h
      simp only [Arg.abs, Draft.GArg.term, Draft.Term.vars, Set.mem_empty_iff_false, false_or, Efc.Check.argVars]

theorem atom_vars_lift {a₀ : Efc.Core.Atom} {a' : eval.Atom V} (h : liftAtom a₀ = some a') (x : U32) :
    x ∈ (Atom.abs S a').vars ↔ ∃ n ∈ Efc.Check.atomVars a₀, u32 n = some x := by
  cases a₀ with
  | pred p args =>
    simp only [liftAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨p', _, args', hargs, rfl⟩ := h
    simp only [Atom.abs, Draft.Atom.vars, Set.mem_setOf_eq, Efc.Check.atomVars]
    exact args_abs_vars S (liftList_some hargs) x
  | eq y v =>
    simp only [liftAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y', hy, rfl⟩ := h
    simp only [Atom.abs, Draft.Atom.vars, Set.mem_singleton_iff, Efc.Check.atomVars, List.mem_singleton,
      exists_eq_left]
    constructor
    · rintro rfl; exact hy
    · intro h; exact (u32_inj h hy).2 rfl

theorem guard_vars_lift {k₀ : List Efc.Core.Atom} {k' : alloc.vec.Vec (eval.Atom V)}
    (hk : liftList liftAtom k₀ = some k') {κ : Draft.EGuard S.voc.toNames}
    (hκ : κ.toList = k'.val.map (Atom.abs S)) (x : U32) :
    x ∈ Fin.guardVars κ ↔ ∃ n ∈ k₀.flatMap Efc.Check.atomVars, u32 n = some x := by
  have hf := liftList_some hk
  simp only [Fin.guardVars, Set.mem_setOf_eq, hκ, List.mem_map, List.mem_flatMap]
  constructor
  · rintro ⟨_, ⟨a', ha', rfl⟩, hx⟩
    obtain ⟨a₀, ha₀, hl⟩ := forall₂_mem_right hf ha'
    obtain ⟨n, hn, hu⟩ := (atom_vars_lift S hl x).1 hx
    exact ⟨n, ⟨a₀, ha₀, hn⟩, hu⟩
  · rintro ⟨n, ⟨a₀, ha₀, hn⟩, hu⟩
    obtain ⟨a', ha', hl⟩ := forall₂_mem_left hf ha₀
    exact ⟨_, ⟨a', ha', rfl⟩, (atom_vars_lift S hl x).2 ⟨n, hn, hu⟩⟩

theorem names_colsBack : ∀ xs : List U32, (colsBack S xs).map Draft.Col.var = xs
  | [] => rfl
  | x :: xs => by
    simp only [colsBack, List.map_cons, List.cons.injEq, true_and] at *
    exact names_colsBack xs

theorem filter_abs_vars {c₀ : Efc.Core.Clause} {c' : eval.Clause V} (hc : liftClause c₀ = some c')
    {x : U32} (hx : x ∈ (Filter.abs S c'.filter).fv) : ∃ n ∈ Efc.Check.filterVars c₀.filter, u32 n = some x :=
  filter_vars S (liftClause_some hc).2 x hx

/-- **A let, table or lagged table read back binds its columns.** -/
theorem binds_back {c₀ : Efc.Core.Clause} {c' : eval.Clause V} (hc : liftClause c₀ = some c')
    (hconj : ConjOk c') {cols : List ℕ} {xs : alloc.vec.Vec U32} (hxs : liftList u32 cols = some xs)
    (hb : Efc.Check.bindsCols cols c₀ = true) : Mean.Binds (clauseBack S c') xs.val := by
  have hf := liftList_some hxs
  rcases clauseBack_eq S hconj with ⟨hg, he⟩ | ⟨π, he, _⟩
  · rw [he]
    have h0 := guards_nil hc hg
    simp only [Efc.Check.bindsCols, h0, List.isEmpty_nil, if_true, Bool.and_eq_true,
      List.isEmpty_iff] at hb
    refine ⟨Set.eq_empty_of_forall_notMem fun x hx => ?_, ?_⟩
    · obtain ⟨n, hn, _⟩ := filter_abs_vars S hc hx
      rw [hb.2] at hn; cases hn
    · rw [hb.1] at hf; exact List.forall₂_nil_left_iff.1 hf
  · rw [he]
    intro κ hκ
    obtain ⟨k₀, hk₀, k', hk', hκ'⟩ := guard_src S hc hconj he hκ
    have hne : c₀.guards.isEmpty = false := by
      cases h : c₀.guards with
      | nil => rw [h] at hk₀; cases hk₀
      | cons => rfl
    simp only [Efc.Check.bindsCols, hne, Bool.false_eq_true, if_false, List.all_eq_true,
      Bool.and_eq_true, List.contains_iff_mem] at hb
    refine ⟨fun x hx => ?_, fun f hf x hx => ?_⟩
    · obtain ⟨n, hn, hu⟩ := forall₂_mem_right hf hx
      exact (guard_vars_lift S hk' hκ' x).2 ⟨n, (hb k₀ hk₀).1 n hn, hu⟩
    · rw [Option.mem_def, Option.some.injEq] at hf
      subst hf
      obtain ⟨n, hn, hu⟩ := filter_abs_vars S hc hx
      exact (guard_vars_lift S hk' hκ' x).2 ⟨n, (hb k₀ hk₀).2 n hn, hu⟩

theorem param_back {args : List Efc.Core.Arg} {a' : alloc.vec.Vec (eval.Arg V)}
    (ha : liftList liftArg args = some a') {n : ℕ} {x : U32} (hn : n ∈ Efc.Check.argVars args)
    (hu : u32 n = some x) : x ∈ (a'.val.map (argCol S)).map Draft.Col.var := by
  have := (args_vars ha x).2 ⟨n, hn, hu⟩
  rw [List.map_map, List.mem_map]
  exact ⟨_, this, rfl⟩

/-- **A filter let read back binds its filter.** -/
theorem fbinds_back {args : List Efc.Core.Arg} {c₀ : Efc.Core.Clause} {a' : alloc.vec.Vec (eval.Arg V)}
    {c' : eval.Clause V} (ha : liftList liftArg args = some a') (hc : liftClause c₀ = some c')
    (hconj : ConjOk c') (hb : Efc.Check.bindsFilter (Efc.Check.argVars args) c₀ = true) :
    Mean.FBinds (clauseBack S c') ((a'.val.map (argCol S)).map Draft.Col.var) := by
  rcases clauseBack_eq S hconj with ⟨hg, he⟩ | ⟨π, he, _⟩
  · rw [he]
    have h0 := guards_nil hc hg
    simp only [Efc.Check.bindsFilter, h0, List.isEmpty_nil, if_true, List.all_eq_true,
      List.contains_iff_mem] at hb
    intro x hx
    obtain ⟨n, hn, hu⟩ := filter_abs_vars S hc hx
    exact param_back S ha (hb n hn) hu
  · rw [he]
    intro κ hκ f hf x hx
    obtain ⟨k₀, hk₀, k', hk', hκ'⟩ := guard_src S hc hconj he hκ
    have hne : c₀.guards.isEmpty = false := by
      cases h : c₀.guards with
      | nil => rw [h] at hk₀; cases hk₀
      | cons => rfl
    simp only [Efc.Check.bindsFilter, hne, Bool.false_eq_true, if_false, List.all_eq_true,
      Bool.or_eq_true, List.contains_iff_mem] at hb
    rw [Option.mem_def, Option.some.injEq] at hf
    subst hf
    obtain ⟨n, hn, hu⟩ := filter_abs_vars S hc hx
    rcases hb k₀ hk₀ n hn with h | h
    · exact .inl (param_back S ha h hu)
    · exact .inr ((guard_vars_lift S hk' hκ' x).2 ⟨n, h, hu⟩)

/-- **An aggregation read back binds exactly its variables in each conjunction of guards.** -/
theorem abinds_back {c₀ : Efc.Core.Clause} {c' : eval.Clause V} (hc : liftClause c₀ = some c')
    (hconj : ConjOk c') (hne : c₀.guards ≠ []) {vars : List ℕ}
    (hx : Efc.Check.bindsExactly vars c₀ = true) (hb : Efc.Check.bindsCols [] c₀ = true) :
    Mean.ABinds (clauseBack S c') {x | ∃ n ∈ vars, u32 n = some x} := by
  rcases clauseBack_eq S hconj with ⟨hg, _⟩ | ⟨π, he, _⟩
  · exact absurd (guards_nil hc hg) hne
  rw [he]
  intro κ hκ
  obtain ⟨k₀, hk₀, k', hk', hκ'⟩ := guard_src S hc hconj he hκ
  have hne' : c₀.guards.isEmpty = false := by
    cases h : c₀.guards with
    | nil => exact absurd h hne
    | cons => rfl
  simp only [Efc.Check.bindsCols, hne', Bool.false_eq_true, if_false, List.all_eq_true,
    Bool.and_eq_true, List.contains_iff_mem, List.all_nil, true_and] at hb
  simp only [Efc.Check.bindsExactly, hne', Bool.not_false, true_and, List.all_eq_true,
    Bool.and_eq_true, List.contains_iff_mem] at hx
  have hV : Fin.guardVars κ = {x | ∃ n ∈ vars, u32 n = some x} := by
    ext x
    rw [guard_vars_lift S hk' hκ' x]
    constructor
    · rintro ⟨n, hn, hu⟩; exact ⟨n, (hx k₀ hk₀).1 n hn, hu⟩
    · rintro ⟨n, hn, hu⟩; exact ⟨n, (hx k₀ hk₀).2 n hn, hu⟩
  refine ⟨hV, fun f hf y hy => ?_⟩
  rw [Option.mem_def, Option.some.injEq] at hf
  subst hf
  rw [← hV]
  obtain ⟨n, hn, hu⟩ := filter_abs_vars S hc hy
  exact (guard_vars_lift S hk' hκ' y).2 ⟨n, hb k₀ hk₀ n hn, hu⟩

end EnfflashVerified
