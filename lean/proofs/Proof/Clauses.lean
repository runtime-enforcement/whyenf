/-
  A clause of the engine and the clause of OneEF that it reads back as (`clauseBack`)
  have the same meaning if the variables of its filter are bound (`Bound`, from the checks), are satisfied together, and
  the latter reads no more.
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
      π.toList.map Draft.NList.toList = c.guards.val.map fun κ => κ.val.map (Atom.abs S) := by
  unfold clauseBack
  split
  · rename_i hm
    exact .inl ⟨by simpa using hm, rfl⟩
  · rename_i k ks hm
    refine .inr ⟨⟨k, ks⟩, rfl, ?_⟩
    show (k :: ks).map Draft.NList.toList = _
    rw [← hm, List.map_map]
    refine List.map_congr_left fun κ hκ => ?_
    exact nlist_toList _ (by simpa using h κ hκ)

/-- **The checks give `Bound`**: each variable of the filter is a parameter or in each conjunction of guards. -/
theorem bound_lift {c₀ : Efc.Core.Clause} {c : eval.Clause V} (h : liftClause c₀ = some c) {ps : List ℕ} {X : Set U32}
    (hb : Efc.Check.bindsFilter ps c₀ = true) (hX : ∀ n ∈ ps, ∀ x, u32 n = some x → x ∈ X) : Bound S X c := by
  obtain ⟨hg, hf⟩ := liftClause_some h
  unfold Efc.Check.bindsFilter at hb
  constructor
  · intro hn x hx
    rw [hn] at hg
    have h0 : c₀.guards = [] := List.forall₂_nil_right_iff.1 hg
    simp only [h0, List.isEmpty_nil, if_true, List.all_eq_true, List.contains_iff_mem] at hb
    obtain ⟨n, hn, hu⟩ := filter_vars S hf x hx
    exact hX n (hb n hn) x hu
  · intro κ hκ x hx
    obtain ⟨k, hk, hkk⟩ := forall₂_mem_right hg hκ
    have h0 : c₀.guards.isEmpty = false := List.isEmpty_eq_false_iff.2 (List.ne_nil_of_mem hk)
    simp only [h0, Bool.false_eq_true, if_false, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hb
    obtain ⟨n, hn, hu⟩ := filter_vars S hf x hx
    exact (hb k hk n hn).imp (fun h => hX n h x hu) fun h => (guard_vars hkk x).2 ⟨n, h, hu⟩

theorem bindsFilter_of_cols {cols : List ℕ} {c : Efc.Core.Clause} (h : Efc.Check.bindsCols cols c = true) :
    Efc.Check.bindsFilter [] c = true := by
  unfold Efc.Check.bindsCols at h
  unfold Efc.Check.bindsFilter
  split at h
  · rename_i hg
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    rw [if_pos hg, h.2]; rfl
  · rename_i hg
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    rw [if_neg hg]
    simp only [List.all_eq_true, Bool.or_eq_true]
    exact fun k hk x hx => .inr ((h k hk).2 x hx)

/-- As above, without parameters. -/
theorem bound_filter {c₀ : Efc.Core.Clause} {c : eval.Clause V} (h : liftClause c₀ = some c)
    (hb : Efc.Check.bindsFilter [] c₀ = true) : Bound S ∅ c :=
  bound_lift S h hb fun _ hn => absurd hn List.not_mem_nil

/-- As above, for the clauses of definitions and rules. -/
theorem bound_cols {c₀ : Efc.Core.Clause} {c : eval.Clause V} (h : liftClause c₀ = some c) {cols : List ℕ}
    (hb : Efc.Check.bindsCols cols c₀ = true) : Bound S ∅ c :=
  bound_filter S h (bindsFilter_of_cols hb)

theorem clauseIs_back {c : eval.Clause V} (h : ConjOk c) (hb : Bound S ∅ c) : ClauseIs S c (clauseBack S c) := by
  intro RI
  rcases clauseBack_eq S h with ⟨hn, he⟩ | ⟨π, he, hπ⟩
  · rw [he, clauseSem_filter RI c hn]
  · rw [he, clauseSem_guarded RI c π hπ hb]

theorem satIs_back {c : eval.Clause V} {xs : List U32} (h : ConjOk c) (hb : Bound S {x | x ∈ xs} c) :
    SatIs S xs c (clauseBack S c) := by
  intro RI E hE
  have hb : Bound S {x | E x ≠ none} c := by
    rw [show {x | E x ≠ none} = {x | x ∈ xs} from Set.ext hE]; exact hb
  rcases clauseBack_eq S h with ⟨hn, he⟩ | ⟨π, he, hπ⟩
  · rw [he]; exact (sat_filter RI E c hn hb).symm
  · rw [he]; exact (sat_guarded RI E c π hπ hb).symm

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
