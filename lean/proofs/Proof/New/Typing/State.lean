/-
  **`aux` only adds held LETs to the state** (C11): what still holds with a further LET called `Held<n>` (`n`: the next number), holds after it.
-/
import Proof.New.InOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Efc Efc.Enf EnfflashVerified.LetMapOrder
namespace Keeps
variable {I : St → Prop} {ctx : Ctx} {m : LetMap}
  (hI : ∀ s h, I s → h.name = heldName (start ctx + s.held.length) → I { s with held := s.held ++ [h] })
include hI

theorem held {i : Interval} {f : TF} : Post I (fun _ => True) (heldOf ctx m i f) := by
  unfold heldOf
  refine post_bind lift_true fun o _ => ?_
  split
  · exact pure_true
  · refine post_bind post_get fun st hst => ?_
    dsimp only
    split
    · exact post_bind pure_true fun _ _ => pure_true
    · exact post_bind (post_set (hI _ _ hst rfl)) fun _ _ => post_bind pure_true fun _ _ => pure_true

attribute [local irreducible] heldOf in
theorem aux : ∀ (k : Nat) (f : TF) (t : Enftype), F.size f ≤ k → Post I (fun _ => True) (Enf.aux ctx m t f) := by
  intro k
  induction k with
  | zero => intro f t hk; rw [F.size_form] at hk; omega
  | succ k ih =>
    intro f t hk
    have hs := F.size_form f
    have L : ∀ (fs : List TF) t, F.sizeL fs ≤ k → Post I (fun _ => True) (auxL ctx m t fs) := by
      intro fs
      induction fs with
      | nil => intro t _; rw [auxL]; exact pure_true
      | cons f fs il =>
        intro t hk; rw [F.sizeL] at hk; rw [auxL]
        exact post_bind (ih f t (by omega)) fun _ _ => post_bind (il t (by omega)) fun _ _ => pure_true
    have O : ∀ (fs l : List TF) t, F.sizeL fs ≤ k → Post I (fun _ => True) (runOr ctx m t l fs) := by
      intro fs
      induction fs with
      | nil => intro l t _; rw [runOr]; exact pure_true
      | cons f fs il =>
        intro l t hk; rw [F.sizeL] at hk; rw [runOr]
        exact post_bind (il _ t (by omega)) fun _ _ => post_bind (ih f t (by omega)) fun _ _ => pure_true
    have A : ∀ (fs l : List TF) t, F.sizeL fs ≤ k → Post I (fun _ => True) (runAnd ctx m t l fs) := by
      intro fs
      induction fs with
      | nil => intro l t _; rw [runAnd]; exact pure_true
      | cons f fs il =>
        intro l t hk; rw [F.sizeL] at hk; rw [runAnd]
        exact post_bind (il _ t (by omega)) fun _ _ => post_bind (ih f t (by omega)) fun _ _ => pure_true
    rw [Enf.aux]
    dsimp only
    repeat' first
      | exact pure_true
      | exact lift_true
      | exact held hI
      | refine post_bind (Q := fun _ => True) ?_ (fun _ _ => ?_)
      | split
    all_goals
      have e := ‹F.form f = _›
      rw [e] at hs
      simp only [Form.size, F.sizeL] at hs
    all_goals first
      | exact ih _ _ (by omega)
      | exact L _ _ (by omega)
      | exact O _ _ _ (by omega)
      | exact A _ _ _ (by omega)
      | exact ih _ _ (by have := size_lastNext ‹TF›; omega)
      | exact ih _ _ (by have := F.size_lt_sizeL (List.mem_of_getLast? ‹List.getLast? _ = _›); omega)
      | exact ih _ _ (by have := size_subst _ _ ‹subst _ _ = _›; omega)
      | exact ih _ _ (by simp only [F.size, Form.size]; omega)
      | exact ih _ _ (by simp only [F.size, Form.size, F.sizeL]; omega)

theorem auxSols {ld : LetD} : Post I (fun _ => True) (typeLetAuxSols ctx m ld) := by
  unfold typeLetAuxSols
  refine post_bind (aux hI _ _ _ (Nat.le_refl _)) fun _ _ => ?_
  refine post_bind (post_get.weak) fun _ _ => ?_
  refine post_bind lift_true fun _ _ => ?_
  refine post_bind (aux hI _ _ _ (Nat.le_refl _)) fun _ _ => ?_
  refine post_bind (post_get.weak) fun _ _ => ?_
  refine post_bind lift_true fun _ _ => ?_
  exact pure_true

/-- Nothing is unguarded, and the held LETs are called `Held<n>`, with numbers from the first free one on. -/
def Ok (ctx : Ctx) (s : St) : Prop := s.unguarded = [] ∧ ∀ d ∈ s.held, ∃ j, start ctx ≤ j ∧ d.name = heldName j
omit hI in
theorem ok_next : ∀ s h, Ok ctx s → h.name = heldName (start ctx + s.held.length) → Ok ctx { s with held := s.held ++ [h] } := fun s h hs hn =>
  ⟨hs.1, fun d hd => (List.mem_append.1 hd).elim (hs.2 d) fun hd => by rw [List.mem_singleton.1 hd]; exact ⟨_, Nat.le_add_right _ _, hn⟩⟩
end Keeps
