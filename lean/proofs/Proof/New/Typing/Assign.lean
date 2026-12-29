/-
  **D1, second half: the types that satisfy the constraints.** An event has the type of the signature, a LET the one type with which it is
  used (`cau` or `sup`), and any other name (the tags `e#cau0`, … of `tagOptions`) the top type. Then the constraint that `aux` puts on each
  caused or suppressed event is satisfied, and each constraint that is put on the solutions of a LET.
-/
import Proof.New.Typing.ByOf
import Proof.New.Typing.Solve1
set_option linter.unusedVariables false
open Efc Efc.Enf
namespace Sat

theorem self (a : Enftype) : Ge a a := ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem ev_cau {v : String → Enftype} {e et} (h : v e = et) (hc : et.isCausable = true) : Sat v (AuxRules.evC e et Enftype.caubot) := by
  obtain ⟨a, b⟩ := et
  simp only [AuxRules.evC, Sat, All, h, and_true]
  refine ⟨self _, ?_⟩
  cases a <;> cases b <;> first | (exact absurd hc (by decide)) | (constructor <;> decide)

theorem ev_sup {v : String → Enftype} {e et} (h : v e = et) (hc : et.isSuppressable = true) : Sat v (AuxRules.evC e et Enftype.sup) := by
  obtain ⟨a, b⟩ := et
  simp only [AuxRules.evC, Sat, All, h, and_true]
  refine ⟨self _, ?_⟩
  cases a <;> cases b <;> first | (exact absurd hc (by decide)) | (constructor <;> decide)

/-- What `typeLetAuxSols` puts on the solutions of the LET `e`, for its type `t`. -/
theorem let_ok (hb : EtEq) {v : String → Enftype} {e t c} (h : v e = t) (hc : Sat v c) :
    Sat v (Constr.acSimplify (.conj [c, .geq e t, .leq e t])) :=
  simp_sat hb _ (by simp only [Sat, All, h, and_true]; exact ⟨hc, self _, self _⟩)

/-- What `tagOptions` puts on them. -/
theorem tag_ok (hb : EtEq) {v : String → Enftype} {nm} (hn : ∀ i : Nat, Ge (v s!"{nm}{i}") Enftype.obs) {sols : List Sol} {cs c d}
    (h : (cs, c, d) ∈ sols) (hc : Sat v c) : ∃ c', (cs, c', d) ∈ tagOptions nm sols ∧ Sat v c' := by
  unfold tagOptions
  split
  · cases h
  · exact ⟨c, h, hc⟩
  · obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 h
    refine ⟨Constr.acSimplify (.conj [c, .geq s!"{nm}{i}" Enftype.obs]), List.mem_map.2 ⟨((cs, c, d), i), ?_, rfl⟩,
      simp_sat hb _ (by simp only [Sat, All, and_true]; exact ⟨hc, hn i⟩)⟩
    exact List.mem_iff_getElem.2 ⟨i, by simpa using hi, by simp [e]⟩

theorem tensor_ok {v : String → Enftype} {ss : List Sol} (h : ∀ s ∈ ss, Sat v s.2.1) : Sat v (tensorSol ss).2.1 := by
  unfold tensorSol
  simp only [Sat]
  exact all_iff.2 fun c hc => by obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hc; exact h s hs

/-- The types: `lets` gives the one type of each LET, `evs` the type of each event. -/
def types (lets evs : String → Option Enftype) (e : String) : Enftype :=
  match lets e with
  | some t => t
  | none => (evs e).getD (.Abs, .Itl)
theorem types_let {lets evs e t} (h : lets e = some t) : types lets evs e = t := by unfold types; rw [h]
theorem types_ev {lets evs e t} (h : lets e = none) (h' : evs e = some t) : types lets evs e = t := by unfold types; rw [h, h']; rfl
theorem types_top {lets evs e} (h : lets e = none) (h' : evs e = none) (t : Enftype) : Ge (types lets evs e) t := by
  unfold types; rw [h, h']
  obtain ⟨a, b⟩ := t
  cases a <;> cases b <;> constructor <;> decide
/-! ### The same for `ccP`, with "no `disj`" -/
section
variable {v : String → Enftype}
theorem ev_cau' {e et} (h : v e = et) (hc : et.isCausable = true) : (ccP v).C (AuxRules.evC e et Enftype.caubot) :=
  ⟨ev_cau h hc, by simp only [AuxRules.evC, Plain, PlainL, and_true]⟩
theorem ev_sup' {e et} (h : v e = et) (hc : et.isSuppressable = true) : (ccP v).C (AuxRules.evC e et Enftype.sup) :=
  ⟨ev_sup h hc, by simp only [AuxRules.evC, Plain, PlainL, and_true]⟩
theorem let_ok' (hb : EtEq) {e t c} (h : v e = t) (hc : (ccP v).C c) : (ccP v).C (Constr.acSimplify (.conj [c, .geq e t, .leq e t])) :=
  ⟨let_ok hb h hc.1, simp_plain _ (by simp only [Plain, PlainL, and_true]; exact hc.2)⟩
theorem tag_ok' (hb : EtEq) {nm} (hn : ∀ i : Nat, Ge (v s!"{nm}{i}") Enftype.obs) {sols : List Sol} {cs c d}
    (h : (cs, c, d) ∈ sols) (hc : (ccP v).C c) : ∃ c', (cs, c', d) ∈ tagOptions nm sols ∧ (ccP v).C c' := by
  unfold tagOptions
  split
  · cases h
  · exact ⟨c, h, hc⟩
  · obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 h
    refine ⟨Constr.acSimplify (.conj [c, .geq s!"{nm}{i}" Enftype.obs]), List.mem_map.2 ⟨((cs, c, d), i), ?_, rfl⟩,
      simp_sat hb _ (by simp only [Sat, All, and_true]; exact ⟨hc.1, hn i⟩), simp_plain _ (by simp only [Plain, PlainL, and_true]; exact hc.2)⟩
    exact List.mem_iff_getElem.2 ⟨i, by simpa using hi, by simp [e]⟩
end
end Sat
