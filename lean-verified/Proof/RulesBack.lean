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

end EnfflashVerified
