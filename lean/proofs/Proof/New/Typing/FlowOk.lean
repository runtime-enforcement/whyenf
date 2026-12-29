/- **No violation if there are levels** (D4): the search doesn't refuse a solution whose flows have levels, whatever Tarjan's algorithm says. -/
import Efc.Extract
import Proof.LevelsComplete
set_option autoImplicit false
namespace Efc.Enf
open Efc.Check

theorem noViolation {sg : Sig} {lets : LetMap} {clauses : List Clause} (L : String × Nat → Nat)
    (h : ∀ e ∈ flowEdges sg lets clauses, L e.1 + (if e.2.2 then 1 else 0) ≤ L e.2.1) : dataflowViolation sg lets clauses = false := by
  unfold dataflowViolation
  dsimp only
  rw [Bool.and_eq_false_iff]
  right
  rw [Bool.not_eq_false', levelsOk_levels]
  generalize hE : flowEdges sg lets clauses = E at h
  generalize hN : (E.flatMap fun x => [x.1, x.2.1]).eraseDups = N
  have key : ∀ n ∈ N, N[(N.findIdx? (· == n)).getD 0]? = some n := fun n hn => by
    cases hi : N.findIdx? (· == n) with
    | none => exact absurd (List.findIdx?_eq_none_iff.1 hi n hn) (by simp)
    | some i =>
      obtain ⟨h1, h2, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
      rw [Option.getD_some, List.getElem?_eq_getElem h1, eq_of_beq h2]
  refine ⟨fun q => ((N[q.1]?).map L).getD 0, fun f hf => ?_⟩
  obtain ⟨⟨u, v, fr⟩, he, rfl⟩ := List.mem_map.1 hf
  have hu : u ∈ N := by rw [← hN, List.mem_eraseDups]; exact List.mem_flatMap.2 ⟨_, he, by simp⟩
  have hv : v ∈ N := by rw [← hN, List.mem_eraseDups]; exact List.mem_flatMap.2 ⟨_, he, by simp⟩
  have := h _ he
  simp only [Flow.w, key u hu, key v hv, Option.map_some, Option.getD_some]
  exact this
end Efc.Enf
