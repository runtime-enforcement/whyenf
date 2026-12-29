/-
  **`Enf.aux` and `replay` agree**, for formulas without quantifiers and future (`Total`): `aux` never fails, all its solutions have the
  clauses that `replay` rebuilds from their derivations, and every derivation by the rules (`By`) is among them.
-/
import Proof.New.Typing.RuleClauses
open Efc Efc.Enf

namespace AuxRules
variable {cc : CC}
variable {ctx : Ctx} {m : LetMap}

local macro "stepC" ht:term : tactic => `(tactic| (unfold aux; simp only [($ht).cau.1, ($ht).cau.2, F.form]))
local macro "stepS" ht:term : tactic => `(tactic| (unfold aux; simp only [($ht).sup.1, ($ht).sup.2, F.form]))
local macro "backC" ht:term : tactic => `(tactic| (unfold replay; simp only [($ht).cau.1, ($ht).cau.2, F.form]))
local macro "backS" ht:term : tactic => `(tactic| (unfold replay; simp only [($ht).sup.1, ($ht).sup.2, F.form]))

local macro "peel" h:ident l:term : tactic => `(tactic| (replace $h := ($l).1 $h; obtain ⟨_, $h, e⟩ := $h; subst e))

theorem flat_map {α β} (ss : List α) (f : α → List β) : ss.flatMap f = (ss.map f).flatten := by rw [List.flatMap_def]

/-- `AND` to cause, `OR` to suppress: what `aux` makes of the parts' solutions. -/
theorem in_tensor {vs : List Sols} {cs d} (h : ∃ ss : List Sol, List.Forall₂ Pk ss vs ∧ cs = (ss.map (·.1)).flatten ∧ d = .all (ss.map (·.2.2))) :
    In ((Verdict.all vs).map fun ls => (cartesian ls).map tensorSol) cs d := by
  obtain ⟨ss, h1, rfl, rfl⟩ := h
  obtain ⟨h1, hC⟩ := pk_iff.1 h1
  cases h : Verdict.all vs with
  | impossible e => exact (all_not h h1).elim
  | possible ls =>
    rw [Verdict.map, in_possible]
    simp only [List.mem_map, all_in h, tensorSol, flat_map]
    refine ⟨_, ⟨ss, h1, rfl⟩, CC.conj fun c hc => ?_⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hc; exact hC s hs

theorem of_tensor {vs : List Sols} {cs d} (h : InT ((Verdict.all vs).map fun ls => (cartesian ls).map tensorSol) cs d) :
    ∃ ss : List Sol, List.Forall₂ (@Pk CC.trivial) ss vs ∧ cs = (ss.map (·.1)).flatten ∧ d = .all (ss.map (·.2.2)) := by
  cases h' : Verdict.all vs with
  | impossible e => rw [h'] at h; exact (not_in_imp h).elim
  | possible ls =>
    rw [h', Verdict.map, InT, in_possible] at h
    simp only [List.mem_map, all_in h', tensorSol, flat_map] at h
    obtain ⟨c, ⟨ss, h1, h2⟩, -⟩ := h; cases h2
    exact ⟨ss, pk_iff.2 ⟨h1, fun _ _ => True.intro⟩, rfl, rfl⟩

theorem in_tensor' {vs : List Sols} {cs d} :
    In ((Verdict.all vs).bind fun ls => Verdict.disjs ((cartesian ls).map fun ss => .possible [tensorSol ss])) cs d ↔
      In ((Verdict.all vs).map fun ls => (cartesian ls).map tensorSol) cs d := by
  cases Verdict.all vs with
  | impossible e => rfl
  | possible ls =>
    rw [Verdict.map, Verdict.bind, in_disjs, in_possible]
    simp only [List.mem_map]
    constructor
    · rintro ⟨_, ⟨ss, h, rfl⟩, h'⟩
      obtain ⟨c, h', hC⟩ := in_possible.1 h'
      exact ⟨c, ⟨ss, h, (List.mem_singleton.1 h').symm⟩, hC⟩
    · rintro ⟨c, ⟨ss, h, h'⟩, hC⟩
      exact ⟨_, ⟨ss, h, rfl⟩, in_possible.2 ⟨c, by rw [h']; simp, hC⟩⟩

theorem in_leaf {cs : List Clause} {c cs' d'} :
    In ((Verdict.possible [(cs, c, Deriv.leaf)] : Sols).map (fixSols m)) cs' d' → cs' = fixC m cs ∧ d' = .leaf := fun h => by
  peel h in_fix
  obtain ⟨-, rfl, rfl⟩ := in_single.1 h
  exact ⟨rfl, rfl⟩

end AuxRules
