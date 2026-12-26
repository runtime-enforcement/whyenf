/-
  A clause of the engine and the clause of the paper that it reads back as (`clauseBack`)
  have the same meaning, are satisfied together, and the latter reads no more.
-/
import Proof.Rules
import Spec.Readback

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.eval enfflash_core.engine EnfflashCore

variable {V : Type} [Vals V]

variable (S : Sem V)

/-- No conjunction of guards is empty. -/
def ConjOk (c : eval.Clause V) : Prop := ∀ κ ∈ c.guards.val, κ.val ≠ []

theorem conjOk_lift {c₀ : Efc.Core.Clause} {c : eval.Clause V} (h : liftClause c₀ = some c)
    (hc : Efc.Check.conjOk c₀ = true) : ConjOk c := by
  intro κ hκ hnil
  obtain ⟨hg, _⟩ := liftClause_some h
  obtain ⟨κ₀, hκ₀, hl⟩ := forall₂_mem_right hg hκ
  have hf := liftList_some hl
  rw [hnil] at hf
  have : κ₀ = [] := List.forall₂_nil_right_iff.1 hf
  simp only [Efc.Check.conjOk, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
  exact hc κ₀ hκ₀ this

theorem nlist_toList {α : Type} (d : α) {l : List α} (h : l ≠ []) : (nlist d l).toList = l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => rfl

/-- The guards of the clause read back. -/
theorem clauseBack_eq {c : eval.Clause V} (h : ConjOk c) :
    (c.guards.val = [] ∧ clauseBack S c = .filter (Filter.abs S c.filter)) ∨
    ∃ π, clauseBack S c = .guarded π (some (Filter.abs S c.filter)) ∧
      π.toList.map Paper.NList.toList = c.guards.val.map fun κ => κ.val.map (Atom.abs S) := by
  unfold clauseBack
  split
  · rename_i hm
    exact .inl ⟨by simpa using hm, rfl⟩
  · rename_i k ks hm
    refine .inr ⟨⟨k, ks⟩, rfl, ?_⟩
    show (k :: ks).map Paper.NList.toList = _
    rw [← hm, List.map_map]
    refine List.map_congr_left fun κ hκ => ?_
    exact nlist_toList _ (by simpa using h κ hκ)

theorem clauseIs_back {c : eval.Clause V} (h : ConjOk c) : ClauseIs S c (clauseBack S c) := by
  intro RI
  rcases clauseBack_eq S h with ⟨hn, he⟩ | ⟨π, he, hπ⟩
  · rw [he, clauseSem_filter RI c hn]
  · rw [he, clauseSem_guarded RI c π hπ]

/-- What a conjunction of guards means, from `E` or from nothing. -/
theorem eguard_sem (RI : Paper.Interpretation S.voc) (κ : Paper.EGuard S.voc) (bs : List (eval.Atom V))
    (hκ : κ.toList = bs.map (Atom.abs S)) : κ.sem RI = joinAll RI {fun _ => none} bs := by
  have he : ∀ A : Set (Paper.Val S.voc), Paper.join {Paper.Val.empty} A = A := by
    intro A; ext u
    constructor
    · rintro ⟨v, rfl, w, hw, _, rfl⟩
      have : Paper.Val.union (Voc := S.voc) Paper.Val.empty w = w := by
        funext x; simp [Paper.Val.union, Paper.Val.empty]
      rw [this]; exact hw
    · intro hu
      refine ⟨Paper.Val.empty, rfl, u, hu, ?_, ?_⟩
      · intro x a b ha; cases ha
      · funext x; simp [Paper.Val.union, Paper.Val.empty]
  cases bs with
  | nil => simp [Paper.NList.toList] at hκ
  | cons a bs =>
    simp only [Paper.NList.toList, List.map_cons, List.cons.injEq] at hκ
    unfold Paper.EGuard.sem joinAll
    rw [List.foldl_cons, hκ.1, hκ.2, List.foldl_map]
    congr 1
    exact (he _).symm

theorem join_single (E : Val V) (A : Set (Paper.Val S.voc)) :
    Paper.join (Voc := S.voc) {E} A = extensions S E A := by
  ext u
  constructor
  · rintro ⟨v, hv, w, hw, hc, rfl⟩
    rw [Set.mem_singleton_iff] at hv; subst hv
    exact ⟨w, hw, hc, rfl⟩
  · rintro ⟨w, hw, hc, rfl⟩
    exact ⟨E, rfl, w, hw, hc, rfl⟩

theorem satIs_back {c : eval.Clause V} (h : ConjOk c) : SatIs S c (clauseBack S c) := by
  intro RI E
  rcases clauseBack_eq S h with ⟨hn, he⟩ | ⟨π, he, hπ⟩
  · rw [he]; unfold Sat; rw [if_pos hn]; rfl
  · rw [he]
    have hne : c.guards.val ≠ [] := by
      intro h0; rw [h0] at hπ; simp [Paper.NList.toList] at hπ
    unfold Sat satFrom
    rw [if_neg hne]
    simp only [Option.mem_def, Option.some.injEq, forall_eq']
    constructor
    · rintro ⟨κ', hκ', u, hu, hf⟩
      have : κ'.toList ∈ c.guards.val.map fun κ => κ.val.map (Atom.abs S) := by
        rw [← hπ]; exact List.mem_map_of_mem hκ'
      obtain ⟨κ, hκ, he⟩ := List.mem_map.1 this
      refine ⟨κ, hκ, u, ?_, hf⟩
      rw [joinAll_from, ← eguard_sem S RI κ' κ.val he.symm, ← join_single]; exact hu
    · rintro ⟨κ, hκ, u, hu, hf⟩
      have : κ.val.map (Atom.abs S) ∈ π.toList.map Paper.NList.toList := by
        rw [hπ]; exact List.mem_map_of_mem hκ
      obtain ⟨κ', hκ', he⟩ := List.mem_map.1 this
      refine ⟨κ', hκ', u, ?_, hf⟩
      rw [joinAll_from, ← eguard_sem S RI κ' κ.val he] at hu
      rw [join_single]; exact hu

theorem filterReads_abs : ∀ (f : eval.Filter V), filterReads (Filter.abs S f) = freads f
  | .True | .False => rfl
  | .Pred p ts => rfl
  | .And f g | .Or f g => by
    simp only [Filter.abs, filterReads, freads, filterReads_abs f, filterReads_abs g]
  | .Not f => by simp only [Filter.abs, filterReads, freads, filterReads_abs f]

theorem clauseReads_back {c : eval.Clause V} (h : ConjOk c) : clauseReads (clauseBack S c) ⊆ creads c := by
  intro p hp
  rcases clauseBack_eq S h with ⟨_, he⟩ | ⟨π, he, hπ⟩
  · rw [he] at hp
    simp only [clauseReads, filterReads_abs] at hp
    exact .inr hp
  · rw [he] at hp
    simp only [clauseReads, Set.mem_setOf_eq, Option.mem_def, Option.some.injEq, exists_eq_left',
      filterReads_abs] at hp
    rcases hp with ⟨κ', hκ', γ, hγ, hp⟩ | hp
    · have : κ'.toList ∈ c.guards.val.map fun κ => κ.val.map (Atom.abs S) := by
        rw [← hπ]; exact List.mem_map_of_mem hκ'
      obtain ⟨κ, hκ, he⟩ := List.mem_map.1 this
      rw [← he] at hγ
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hγ
      cases a with
      | Pred q args =>
        simp only [Atom.abs, atomReads, Set.mem_singleton_iff] at hp
        subst hp
        exact .inl ⟨κ, hκ, args, ha⟩
      | Eq x v => simp [Atom.abs, atomReads] at hp
    · exact .inr hp

end EnfflashVerified
