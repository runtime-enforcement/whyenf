/-
  The program read back keeps its rules: the conditions of `saturate_keeps_pn` hold when the
  compiler's program passes `Efc.Check.ruleOk`. Part 1: the polarities of the program read
  back are within those that the check computes (`clausePN_back`, `itemPN_back`).
-/
import Proof.KeepPN
import Proof.ReadMean

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore Mono

variable (S : Sem V)

/-- The names of a list of numbers. -/
def up (L : List ℕ) : Set U32 := {x | x.val ∈ L}

theorem up_append (A B : List ℕ) : up (A ++ B) = up A ∪ up B := by
  ext x; simp [up]

theorem filterPN_back : ∀ {f : Efc.Core.Filter} {f' : eval.Filter V}, liftFilter f = some f' →
    (filterPN (Filter.abs S f')).1 ⊆ up (Efc.Check.filterPN f).1 ∧
      (filterPN (Filter.abs S f')).2 ⊆ up (Efc.Check.filterPN f).2
  | .tt, f', h => by
    simp only [liftFilter, Option.some.injEq] at h; subst h
    exact ⟨by simp [Filter.abs, filterPN], by simp [Filter.abs, filterPN]⟩
  | .ff, f', h => by
    simp only [liftFilter, Option.some.injEq] at h; subst h
    exact ⟨by simp [Filter.abs, filterPN], by simp [Filter.abs, filterPN]⟩
  | .pred p ts, f', h => by
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨p', hp, ts', _, rfl⟩ := h
    refine ⟨?_, by simp [Filter.abs, filterPN]⟩
    simp only [Filter.abs, filterPN, Efc.Check.filterPN, Set.singleton_subset_iff, up,
      Set.mem_setOf_eq, List.mem_singleton]
    exact (u32_some hp).1
  | .and a b, f', h | .or a b, f', h => by
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    have h1 := filterPN_back ha
    have h2 := filterPN_back hb
    simp only [Filter.abs, filterPN, Efc.Check.filterPN, up_append]
    exact ⟨Set.union_subset_union h1.1 h2.1, Set.union_subset_union h1.2 h2.2⟩
  | .not a, f', h => by
    simp only [liftFilter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a', ha, rfl⟩ := h
    have h1 := filterPN_back ha
    simp only [Filter.abs, filterPN, Efc.Check.filterPN]
    exact ⟨h1.2, h1.1⟩

theorem atomReads_back {a₀ : Efc.Core.Atom} {a' : eval.Atom V} (h : liftAtom a₀ = some a') :
    atomReads (Atom.abs S a') ⊆ up (Efc.Check.atomReads a₀) := by
  cases a₀ with
  | pred p args =>
    simp only [liftAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨p', hp, _, _, rfl⟩ := h
    simp only [Atom.abs, atomReads, Efc.Check.atomReads, Set.singleton_subset_iff, up,
      Set.mem_setOf_eq, List.mem_singleton]
    exact (u32_some hp).1
  | eq y v =>
    simp only [liftAtom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    simp [Atom.abs, atomReads]

theorem clausePN_back {c₀ : Efc.Core.Clause} {c' : eval.Clause V} (hc : liftClause c₀ = some c')
    (hconj : ConjOk c') :
    (clausePN (clauseBack S c')).1 ⊆ up (Efc.Check.clausePN c₀).1 ∧
      (clausePN (clauseBack S c')).2 ⊆ up (Efc.Check.clausePN c₀).2 := by
  have hf := filterPN_back S (liftClause_some hc).2
  rcases clauseBack_eq S hconj with ⟨hg, he⟩ | ⟨π, he, _⟩
  · rw [he]
    simp only [clausePN, Efc.Check.clausePN, guards_nil hc hg, List.flatMap_nil, List.nil_append]
    exact hf
  · rw [he]
    simp only [clausePN, optPN, Efc.Check.clausePN, up_append]
    refine ⟨Set.union_subset ?_ (hf.1.trans Set.subset_union_right), hf.2⟩
    rintro p ⟨κ, hκ, γ, hγ, hp⟩
    obtain ⟨k₀, hk₀, k', hk', hκ'⟩ := guard_src S hc hconj he hκ
    rw [hκ', List.mem_map] at hγ
    obtain ⟨a', ha', rfl⟩ := hγ
    obtain ⟨a₀, ha₀, hl⟩ := forall₂_mem_right (liftList_some hk') ha'
    have := atomReads_back S hl hp
    simp only [up, Set.mem_setOf_eq, List.mem_flatMap] at this ⊢
    exact .inl ⟨k₀, hk₀, a₀, ha₀, this⟩


theorem optPN_back {r₀ : Option Efc.Core.Clause} {r' : Option (eval.Clause V)}
    (h : liftOpt liftClause r₀ = some r') (hconj : ∀ c ∈ r', ConjOk c) :
    (optClausePN (r'.map (clauseBack S))).1 ⊆ up (match r₀ with | some r => (Efc.Check.clausePN r).1 | none => []) ∧
      (optClausePN (r'.map (clauseBack S))).2 ⊆ up (match r₀ with | some r => (Efc.Check.clausePN r).2 | none => []) := by
  cases r₀ with
  | none => simp [liftOpt] at h; subst h; simp [optClausePN]
  | some r₀ =>
    simp only [liftOpt, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨r'', hr'', rfl⟩ := h
    exact clausePN_back S hr'' (hconj r'' rfl)

/-- The polarities of a definition read back are within those of the check. -/
theorem defPN_back {d₀ : Efc.Core.Def} {d' : engine.Def V} (win : U32 → ℕ × ℕ∞) (h : DefLift d₀ d')
    (hconj : ∀ c ∈ Efc.Check.defClauses d₀, Efc.Check.conjOk c = true) :
    (itemPN (defBack S win d')).1 ⊆ up (Efc.Check.defPN d₀).1 ∧
      (itemPN (defBack S win d')).2 ⊆ up (Efc.Check.defPN d₀).2 := by
  cases h with
  | @table p₀ cols a r p' cols' a' r' h1 h2 h3 h4 =>
    have ha := clausePN_back S h3 (conjOk_lift h3 (hconj a (by cases r <;> simp [Efc.Check.defClauses])))
    have hr := optPN_back S h4 (fun c hc => by
      cases r with
      | none => simp [liftOpt] at h4; subst h4; cases hc
      | some r₀ =>
        simp only [liftOpt, Option.map_eq_map, Option.map_eq_some_iff] at h4
        obtain ⟨r'', hr'', rfl⟩ := h4
        cases hc
        exact conjOk_lift hr'' (hconj r₀ (by simp [Efc.Check.defClauses])))
    cases r with
    | none =>
      simp only [defBack, itemPN, Efc.Check.defPN] at hr ⊢
      simp only [up, Set.subset_def, Set.mem_setOf_eq] at hr
      exact ⟨Set.union_subset ha.1 fun x hx => absurd (hr.2 x hx) (by simp),
        Set.union_subset ha.2 fun x hx => absurd (hr.1 x hx) (by simp)⟩
    | some r₀ =>
      simp only [defBack, itemPN, Efc.Check.defPN, up_append] at hr ⊢
      exact ⟨Set.union_subset_union ha.1 hr.2, Set.union_subset_union ha.2 hr.1⟩
  | lagged => simp [defBack, itemPN]
  | @let_ p₀ cols c p' cols' c' h1 h2 h3 =>
    simpa [defBack, itemPN, Efc.Check.defPN] using
      clausePN_back S h3 (conjOk_lift h3 (hconj c (by simp [Efc.Check.defClauses])))
  | @agg p₀ f args groups vars c p' f' args' groups' vars' c' h1 h2 h3 h4 h5 h6 =>
    have hc := clausePN_back S h6 (conjOk_lift h6 (hconj c (by simp [Efc.Check.defClauses])))
    simp only [defBack, itemPN, Efc.Check.defPN, up_append]
    exact ⟨Set.union_subset_union hc.1 hc.2, Set.union_subset_union hc.1 hc.2⟩

section
variable {R : Type} (table : ℕ → table.Table V R) {l : Efc.Core.Loaded} {prog : engine.Program V}
  {kinds : List (eval.Relation V R)} {ws : List (U32 × U64 × Option U64)}
  (hok : Efc.Check.ok l = true) (hA : AggArity S l) (hp : liftProgram l.prog = some prog)
  (hk : liftRels table l.rels = some kinds)

include hok hA hp hk in
/-- Each definition read back has an item of the check, with its name and wider polarities. -/
theorem itemsPN_back : ∀ x ∈ (readback S l prog kinds ws).prog.defs, ∃ e ∈ Efc.Check.itemsPN l,
    x.1.val = e.1 ∧ (itemPN x.2).1 ⊆ up e.2.1 ∧ (itemPN x.2).2 ⊆ up e.2.2 := by
  have P := passes hok
  rintro ⟨q, it⟩ hx
  have hq := (EnfflashCore.mem_defs.1 hx).2
  rcases defs_back S table hok hA hp hk _ hx with ⟨d₀, hd₀, d', hl, he⟩ | ⟨t, ht, he⟩
  · simp only at he
    subst he
    have hL := defLift hl
    have hn := hL.name
    have hq' : q = defName d' := by
      cases d' <;> simp only [defBack, Paper.Item.defName?, Option.some.injEq] at hq <;>
        exact hq.symm
    subst hq'
    refine ⟨(Efc.Check.defName d₀, Efc.Check.defPN d₀), ?_, (u32_some hn).1, ?_⟩
    · simp only [Efc.Check.itemsPN, List.mem_append, List.mem_map]
      exact .inl ⟨d₀, hd₀, rfl⟩
    · exact defPN_back S _ hL (P.conjDefs d₀ hd₀)
  · simp only at he
    subst he
    obtain ⟨args, c₀, a', h1, hc, ha, hta⟩ := test_core hk ht
    simp only [testBack, Paper.Item.defName?, Option.some.injEq] at hq
    subst hq
    refine ⟨(t.1.val, Efc.Check.clausePN c₀), ?_, rfl, ?_⟩
    · simp only [Efc.Check.itemsPN, List.mem_append, List.mem_filterMap, List.mem_range]
      refine .inr ⟨t.1.val, (List.getElem?_eq_some_iff.1 h1).1, ?_⟩
      rw [h1]
    · simpa [testBack, itemPN] using clausePN_back S hc (conjOk_lift hc (P.conjTests _ _ _ h1))

end

end EnfflashVerified
