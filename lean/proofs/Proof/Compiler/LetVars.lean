/-
  **The variable facts of a let**, from the compiler's check `letVarsOne` and a numbering that
  gives the parameters' names numbers no other name has: the side conditions on variables of
  `now_let_body_means`, `once_let_body_means` and `since_let_body_means`.
-/
import Proof.Compiler.Rebuilt
import Proof.Compiler.FvVars
import Proof.Front.Erase

namespace EnfflashVerified
open Efc Front

variable {V : Type} [Vals V]

variable {S : EnfflashCore.Sem V} {N : Names String V}

theorem nmem_of_contains {α : Type} [BEq α] [LawfulBEq α] {l : List α} {x : α} (h : l.contains x = false) :
    x ∉ l := fun hm => by simp_all

theorem nmem_map_of_contains {α β : Type} [BEq β] [LawfulBEq β] {l : List α} {f : α → β} {x : β}
    (h : (l.map f).contains x = false) : ∀ a ∈ l, f a ≠ x :=
  fun a ha e => nmem_of_contains h (List.mem_map.2 ⟨a, ha, e⟩)

/-- What `letVarsOne` checks. -/
theorem letVarsOne_spec {args : List (TVar × Option Ty)} {body : Enf.TF} {tl : Enf.TLet}
    (h : EF.letVarsOne args body tl = true) :
    (∀ z ∈ fv body, ∃ a ∈ args, a.1 = z) ∧ (∀ z ∈ (allExists body).1, ∀ a ∈ args, EF.san z.1 ≠ EF.san a.1.1) ∧
    (∀ t, (tl.switchPos = some (.now t) ∨ (∃ i, tl.switchPos = some (.once i t)) ∨
        ∃ i, tl.switchPos = some (.prev i t)) →
      ∀ z ∈ fv (t.toFormula true), (∃ a ∈ args, a.1 = z) ∨ ∀ a ∈ args, EF.san z.1 ≠ EF.san a.1.1) ∧
    (∀ i l r, tl.switchPos = some (.since i l r) →
      (∀ z ∈ fv (r.toFormula true), (∃ a ∈ args, a.1 = z) ∨ ∀ a ∈ args, EF.san z.1 ≠ EF.san a.1.1) ∧
      ∀ z ∈ fv (l.toFormula false), ∃ a ∈ args, a.1 = z) := by
  unfold EF.letVarsOne at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := h
  refine ⟨h1, fun z hz a ha e => ?_, fun t ht z hz => ?_, fun i l r ht => ?_⟩
  · have := h2 z hz
    simp only [Bool.not_eq_true'] at this
    exact nmem_map_of_contains this a ha e.symm
  · rcases ht with ht | ⟨i, ht⟩ | ⟨i, ht⟩ <;> rw [ht] at h3 <;> simp only [List.all_eq_true, Bool.or_eq_true,
      List.any_eq_true, beq_iff_eq, Bool.not_eq_true'] at h3 <;> rcases h3 z hz with h | h
    all_goals first | exact .inl h | exact .inr fun a ha e => nmem_map_of_contains h a ha e.symm
  · rw [ht] at h3
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq,
      Bool.not_eq_true'] at h3
    refine ⟨fun z hz => ?_, h3.2⟩
    rcases h3.1 z hz with h | h
    · exact .inl h
    · exact .inr fun a ha e => nmem_map_of_contains h a ha e.symm

/-- What `letVarsOne` checks of a negative `.now` switch. -/
theorem letVarsOne_neg {args : List (TVar × Option Ty)} {body : Enf.TF} {tl : Enf.TLet}
    (h : EF.letVarsOne args body tl = true) {t : Enf.Trigger} (ht : tl.switchNeg = some (.now t)) :
    ∀ z ∈ fv (t.toFormula true), (∃ a ∈ args, a.1 = z) ∨ ∀ a ∈ args, EF.san z.1 ≠ EF.san a.1.1 := by
  unfold EF.letVarsOne at h
  rw [ht] at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at h
  intro z hz
  rcases h.1.1.1 z hz with h | h
  · exact .inl h
  · exact .inr fun a ha e => nmem_map_of_contains h a ha e.symm

/-- What `letVarsOne` checks of the best-effort trigger of a let without a switch. -/
theorem letVarsOne_none {args : List (TVar × Option Ty)} {body : Enf.TF} {tl : Enf.TLet}
    (h : EF.letVarsOne args body tl = true) (hs : tl.switchPos = none) {t : Enf.Trigger}
    (ht : tl.filterTrigger = some t) :
    ∀ z ∈ fv (t.toFormula true), (∃ a ∈ args, a.1 = z) ∨ ∀ a ∈ args, EF.san z.1 ≠ EF.san a.1.1 := by
  unfold EF.letVarsOne at h
  rw [hs, ht] at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at h
  intro z hz
  rcases h.2 z hz with h | h
  · exact .inl h
  · exact .inr fun a ha e => nmem_map_of_contains h a ha e.symm

/-- Parameters and other variables apart: their numbers differ. -/
theorem args_disj {args : List (TVar × Option Ty)} {zs : List TVar}
    (hun : ∀ a ∈ args, ∀ y : String, EF.san y ≠ EF.san a.1.1 → N.var y ≠ N.var a.1.1)
    (hz : ∀ z ∈ zs, ∀ a ∈ args, EF.san z.1 ≠ EF.san a.1.1) :
    ∀ y ∈ args.map (fun a => (liftN N).var a.1), y ∉ zs.map (liftN N).var := by
  intro y hy hy'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
  obtain ⟨z, hz', e⟩ := List.mem_map.1 hy'
  exact hun a ha z.1 (hz z hz' a ha) e

/-- The closed variables of a switch (not parameters) are apart from the parameters. -/
theorem closed_disj {args : List (TVar × Option Ty)} {f : Enf.TF}
    (hun : ∀ a ∈ args, ∀ y : String, EF.san y ≠ EF.san a.1.1 → N.var y ≠ N.var a.1.1)
    (hz : ∀ z ∈ fv f, (∃ a ∈ args, a.1 = z) ∨ ∀ a ∈ args, EF.san z.1 ≠ EF.san a.1.1) :
    ∀ y ∈ args.map (fun a => (liftN N).var a.1),
      y ∉ ((fv f).filter (fun x => !(args.map (·.1)).contains x)).map (liftN N).var := by
  refine args_disj hun fun z hz' => ?_
  obtain ⟨hzf, hna⟩ := List.mem_filter.1 hz'
  rcases hz z hzf with ⟨a, ha, rfl⟩ | h
  · simp only [Bool.not_eq_true'] at hna
    exact absurd rfl (nmem_map_of_contains hna a ha)
  · exact h

/-- A formula whose free variables are parameters has its free variables among theirs. -/
theorem fv_args {args : List (TVar × Option Ty)} {f : Enf.TF} {φ : UFormula S.voc}
    (hf : formula (liftN N) f = some φ) (hz : ∀ z ∈ fv f, ∃ a ∈ args, a.1 = z) :
    φ.fv ⊆ {y | y ∈ args.map fun a => (liftN N).var a.1} := by
  intro y hy
  obtain ⟨z, hz', rfl⟩ := formula_fvc (fun x y e => by show N.var x.1 = N.var y.1; rw [e]) f hf y hy
  obtain ⟨a, ha, rfl⟩ := hz z hz'
  exact List.mem_map.2 ⟨a, ha, rfl⟩

end EnfflashVerified
