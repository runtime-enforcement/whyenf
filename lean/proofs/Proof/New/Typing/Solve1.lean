/-
  **D1: the one answer of `Constr.solve`.** The constraints of the compiler have no `disj`, so `solve` has at most one answer; if the types `v` satisfy
  the constraint, it has one, `v` meets its bounds, and it entails the answer of every part of the constraint (`compileLets` asks that of a LET's solution).
-/
import Proof.New.Typing.Sat
set_option linter.unusedVariables false
open Efc Efc.Enf
namespace Sat

mutual
/-- No `disj` in the constraint. -/
def Plain : Constr → Prop
  | .TT | .FF | .geq _ _ | .leq _ _ => True
  | .conj cs => PlainL cs
  | .disj _ => False
def PlainL : List Constr → Prop
  | [] => True
  | c :: cs => Plain c ∧ PlainL cs
end
theorem plainL_iff : ∀ {cs : List Constr}, PlainL cs ↔ ∀ c ∈ cs, Plain c
  | [] => by simp [PlainL]
  | c :: cs => by simp [PlainL, plainL_iff (cs := cs)]

/-- `v` satisfies the constraint, and it has no `disj`: the condition on constraints for `aux`. -/
def ccP (v : String → Enftype) : AuxRules.CC where
  C c := Sat v c ∧ Plain c
  tt := ⟨by simp only [Sat], by simp only [Plain]⟩
  conj := by
    intro cs h
    simp only [Sat, Plain, all_iff, plainL_iff]
    exact ⟨fun c hc => (h c hc).1, fun c hc => (h c hc).2⟩

mutual
theorem flat_plain : ∀ c : Constr, Plain c → Plain (Constr.acFlatten c)
  | .TT, h | .FF, h | .geq _ _, h | .leq _ _, h => by unfold Constr.acFlatten; exact h
  | .disj _, h => by simp only [Plain] at h
  | .conj cs, h => by
    simp only [Plain] at h
    unfold Constr.acFlatten
    dsimp only
    generalize hG : List.flatMap _ (cs.map Constr.acFlatten) = l
    have key : PlainL l := by
      refine plainL_iff.2 fun c hc => ?_
      rw [← hG] at hc
      obtain ⟨d, hd, hc⟩ := List.mem_flatMap.1 hc
      have hd := flat_plainL cs h d hd
      split at hc
      · simp only [Plain] at hd; exact plainL_iff.1 hd c hc
      · cases hc
      · rw [List.mem_singleton.1 hc]; exact hd
    split
    · simp only [Plain]
    · simp only [PlainL, and_true] at key; exact key
    · simpa only [Plain] using key
theorem flat_plainL : ∀ cs : List Constr, PlainL cs → ∀ d ∈ cs.map Constr.acFlatten, Plain d
  | [], _, d, hd => by simp at hd
  | c :: cs, h, d, hd => by
    simp only [PlainL] at h
    rw [List.map_cons] at hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact flat_plain c h.1
    · exact flat_plainL cs h.2 d hd
end

mutual
theorem simp_plain : ∀ c : Constr, Plain c → Plain (Constr.acSimplify c)
  | .TT, h | .FF, h | .geq _ _, h | .leq _ _, h => by unfold Constr.acSimplify; exact h
  | .disj _, h => by simp only [Plain] at h
  | .conj cs, h => by
    simp only [Plain] at h
    unfold Constr.acSimplify
    have h1 := simp_plainL cs h
    dsimp only
    split
    · simp only [Plain]
    · have h2 := flat_plain (.conj (cs.map Constr.acSimplify)) (by simpa only [Plain] using h1)
      split
      · rename_i e
        rw [e] at h2
        simp only [Plain] at h2 ⊢
        obtain ⟨r, e1, h3, -⟩ := drop_eq _ _
        rw [e1]
        exact plainL_iff.2 fun c hc => plainL_iff.1 h2 c (h3 c hc)
      · exact h2
theorem simp_plainL : ∀ cs : List Constr, PlainL cs → PlainL (cs.map Constr.acSimplify)
  | [], h => h
  | c :: cs, h => by simp only [PlainL, List.map_cons] at h ⊢; exact ⟨simp_plain c h.1, simp_plainL cs h.2⟩
end

theorem cart_len {α β : Type} (a : List α) : ∀ b : List β, (cartesian2 a b).length = a.length * b.length
  | [] => by simp [cartesian2]
  | h :: t => by rw [cartesian2, List.length_append, List.length_map, cart_len a t, List.length_cons, Nat.mul_succ, Nat.add_comm]

mutual
/-- At most one answer. -/
theorem solve_le : ∀ c : Constr, Plain c → (Constr.solve c).length ≤ 1
  | .TT, _ | .FF, _ | .geq _ _, _ | .leq _ _, _ | .conj [], _ => by simp [Constr.solve]
  | .disj _, h => by simp only [Plain] at h
  | .conj (c :: cs), h => by
    simp only [Plain, PlainL] at h
    unfold Constr.solve
    exact solve_leL cs _ (solve_le c h.1) h.2
theorem solve_leL : ∀ (cs : List Constr) (sol : List BMap), sol.length ≤ 1 → PlainL cs → (Constr.solveConj sol cs).length ≤ 1
  | [], sol, h, _ => by unfold Constr.solveConj; exact h
  | c :: cs, sol, h, hs => by
    simp only [PlainL] at hs
    unfold Constr.solveConj
    refine solve_leL cs _ (Nat.le_trans (List.length_filterMap_le _ _) ?_) hs.2
    rw [cart_len]
    exact Nat.le_trans (Nat.mul_le_mul h (solve_le c hs.1)) (Nat.le_refl _)
end

/-- **The compiler's question has exactly one answer, which `v` meets.** -/
theorem solve_one (hb : EtEq) {v : String → Enftype} {c : Constr} (h : Sat v c) (hp : Plain c) :
    ∃ m, Constr.solve (Constr.acSimplify c) = [m] ∧ Fits v m := by
  obtain ⟨m, hm, hf⟩ := solve_ok hb h
  have := solve_le _ (simp_plain c hp)
  match e : Constr.solve (Constr.acSimplify c), this with
  | [], _ => rw [e] at hm; cases hm
  | [x], _ => rw [e] at hm; rw [List.mem_singleton.1 hm] at hf; exact ⟨x, rfl, hf⟩
end Sat
