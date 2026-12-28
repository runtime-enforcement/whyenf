/-
  **The termination check finds levels whenever there are some** (`levelsOk_levels`): `Check.levels` is complete, so a list of
  flows passes the check iff some levels do not decrease along a flow and increase along a fresh one. Hence fewer flows, or
  flows that are fresh less often, pass whenever more do (`levelsOk_mono`).
-/
import Efc.Check
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Lattice
import Mathlib.Tactic

namespace Efc.Check

abbrev Pos := Nat × Nat

def Flow.w (f : Flow) : ℕ := if f.fresh then 1 else 0

/-- The levels `L` are as the check asks. -/
def Valid (fs : List Flow) (L : Pos → ℕ) : Prop := ∀ f ∈ fs, L f.src + f.w ≤ L f.dst

theorem levelsOk_iff {fs : List Flow} {lv : List (Pos × Nat)} : levelsOk fs lv = true ↔ Valid fs (levelOf lv) := by
  unfold levelsOk Valid Flow.w
  simp only [List.all_eq_true, decide_eq_true_eq]

def relax (lv : List (Pos × Nat)) (f : Flow) : List (Pos × Nat) :=
  let n := levelOf lv f.src + (if f.fresh then 1 else 0)
  if levelOf lv f.dst < n then (f.dst, n) :: lv else lv

def round (fs : List Flow) (lv : List (Pos × Nat)) : List (Pos × Nat) := fs.foldl relax lv

theorem levelOf_cons (p q : Pos) (n : ℕ) (lv : List (Pos × Nat)) : levelOf ((p, n) :: lv) q = if p = q then n else levelOf lv q := by
  unfold levelOf
  rw [List.find?_cons]
  by_cases h : p = q
  · subst h; simp
  · rw [if_neg h]; simp only [beq_eq_false_iff_ne.2 h]

theorem relax_level (lv : List (Pos × Nat)) (f : Flow) (q : Pos) :
    levelOf (relax lv f) q = if f.dst = q then max (levelOf lv q) (levelOf lv f.src + f.w) else levelOf lv q := by
  unfold relax Flow.w
  simp only
  by_cases h : levelOf lv f.dst < levelOf lv f.src + (if f.fresh then 1 else 0)
  · rw [if_pos h, levelOf_cons]
    by_cases hq : f.dst = q
    · subst hq; rw [if_pos rfl, if_pos rfl, max_eq_right h.le]
    · rw [if_neg hq, if_neg hq]
  · rw [if_neg h]
    by_cases hq : f.dst = q
    · subst hq; rw [if_pos rfl, max_eq_left (not_lt.1 h)]
    · rw [if_neg hq]

theorem relax_ge (lv : List (Pos × Nat)) (f : Flow) (q : Pos) : levelOf lv q ≤ levelOf (relax lv f) q := by
  rw [relax_level]; split
  · exact le_max_left _ _
  · exact le_rfl

theorem round_ge : ∀ (fs : List Flow) (lv : List (Pos × Nat)) (q : Pos), levelOf lv q ≤ levelOf (round fs lv) q
  | [], _, _ => le_rfl
  | f :: fs, lv, q => (relax_ge lv f q).trans (round_ge fs (relax lv f) q)

/-- After a round, each flow has moved the level that its source had before. -/
theorem round_flow : ∀ (fs : List Flow) (lv : List (Pos × Nat)), ∀ f ∈ fs, levelOf lv f.src + f.w ≤ levelOf (round fs lv) f.dst
  | f' :: fs, lv, f, h => by
    rcases List.mem_cons.1 h with rfl | h
    · refine le_trans ?_ (round_ge fs (relax lv f) f.dst)
      rw [relax_level, if_pos rfl]; exact le_max_right _ _
    · exact (Nat.add_le_add_right (relax_ge lv f' f.src) _).trans (round_flow fs (relax lv f') f h)

theorem round_le {L : Pos → ℕ} : ∀ (fs : List Flow), Valid fs L → ∀ lv : List (Pos × Nat), (∀ q, levelOf lv q ≤ L q) →
    ∀ q, levelOf (round fs lv) q ≤ L q
  | [], _, _, h => h
  | f :: fs, hL, lv, h => by
    refine round_le fs (fun f' h' => hL f' (.tail _ h')) (relax lv f) fun q => ?_
    rw [relax_level]
    split
    · rename_i hq; subst hq
      exact max_le (h _) ((Nat.add_le_add_right (h _) _).trans (hL f (.head _)))
    · exact h q

/-- The least levels. -/
noncomputable def least (fs : List Flow) (q : Pos) : ℕ := sInf {n | ∃ L, Valid fs L ∧ L q = n}

theorem least_le {fs : List Flow} {L : Pos → ℕ} (h : Valid fs L) (q : Pos) : least fs q ≤ L q := Nat.sInf_le ⟨L, h, rfl⟩

theorem least_valid {fs : List Flow} (h : ∃ L, Valid fs L) : Valid fs (least fs) := by
  intro f hf
  obtain ⟨L0, h0⟩ := h
  obtain ⟨L, hL, he⟩ := Nat.sInf_mem (s := {n | ∃ L, Valid fs L ∧ L f.dst = n}) ⟨_, L0, h0, rfl⟩
  have e : least fs f.dst = L f.dst := he.symm
  rw [e]
  exact (Nat.add_le_add_right (least_le hL _) _).trans (hL f hf)

open Classical in
/-- The places whose level is still too small. -/
noncomputable def low (fs : List Flow) (lv : List (Pos × Nat)) : Finset Pos :=
  (fs.map (·.dst)).toFinset.filter fun q => levelOf lv q < least fs q

theorem mem_low {fs : List Flow} {lv : List (Pos × Nat)} {q : Pos} : q ∈ low fs lv ↔ (∃ f ∈ fs, f.dst = q) ∧ levelOf lv q < least fs q := by
  simp [low]

open Classical in
theorem least_zero {fs : List Flow} (h : ∃ L, Valid fs L) {q : Pos} (hq : ∀ f ∈ fs, f.dst ≠ q) : least fs q = 0 := by
  have hv := least_valid h
  have := least_le (L := fun p => if p = q then 0 else least fs p) (fun f hf => by
    simp only [if_neg (hq f hf)]
    refine le_trans (Nat.add_le_add_right ?_ _) (hv f hf)
    split <;> omega) q
  simpa using this

theorem not_low {fs : List Flow} (h : ∃ L, Valid fs L) {lv : List (Pos × Nat)} (hle : ∀ q, levelOf lv q ≤ least fs q) {q : Pos} (hq : q ∉ low fs lv) :
    levelOf lv q = least fs q := by
  refine le_antisymm (hle q) ?_
  by_cases hd : ∃ f ∈ fs, f.dst = q
  · by_contra hlt
    exact hq (mem_low.2 ⟨hd, not_le.1 hlt⟩)
  · rw [least_zero h fun f hf he => hd ⟨f, hf, he⟩]; exact Nat.zero_le _

open Classical in
/-- **A round raises some place to its level**, if one is too small. -/
theorem round_low {fs : List Flow} (h : ∃ L, Valid fs L) {lv : List (Pos × Nat)} (hle : ∀ q, levelOf lv q ≤ least fs q)
    (hne : (low fs lv).Nonempty) : (low fs (round fs lv)).card < (low fs lv).card := by
  have hsub : low fs (round fs lv) ⊆ low fs lv := fun q hq => by
    obtain ⟨h1, h2⟩ := mem_low.1 hq
    exact mem_low.2 ⟨h1, (round_ge fs lv q).trans_lt h2⟩
  refine Finset.card_lt_card ⟨hsub, fun hsup => ?_⟩
  obtain ⟨q0, hq0⟩ := hne
  have hv := least_valid h
  -- otherwise all levels that are too small could be one smaller
  have hL : Valid fs fun q => if q ∈ low fs lv then least fs q - 1 else least fs q := by
    intro f hf
    have hvf := hv f hf
    by_cases hd : f.dst ∈ low fs lv
    · have hd2 := (mem_low.1 (hsup hd)).2
      by_cases hs : f.src ∈ low fs lv
      · have := (mem_low.1 hs).2
        simp only [if_pos hd, if_pos hs]; omega
      · have := round_flow fs lv f hf
        rw [not_low h hle hs] at this
        simp only [if_pos hd, if_neg hs]; omega
    · simp only [if_neg hd]
      refine le_trans (Nat.add_le_add_right ?_ _) hvf
      split <;> omega
  have h1 := least_le hL q0
  have h2 := (mem_low.1 hq0).2
  simp only [if_pos hq0] at h1
  omega

theorem levels_eq (fs : List Flow) : levels fs = (List.range (fs.length + 1)).foldl (fun lv _ => round fs lv) [] := rfl

theorem levels_low {fs : List Flow} (h : ∃ L, Valid fs L) : ∀ k : ℕ,
    let lv := (List.range k).foldl (fun lv _ => round fs lv) []
    (∀ q, levelOf lv q ≤ least fs q) ∧ (low fs lv).card ≤ fs.length - k
  | 0 => by
    refine ⟨fun q => Nat.zero_le _, ?_⟩
    refine (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans ?_)
    simp
  | k + 1 => by
    obtain ⟨h1, h2⟩ := levels_low h k
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h1 h2 ⊢
    refine ⟨round_le fs (least_valid h) _ h1, ?_⟩
    rcases (low fs ((List.range k).foldl (fun lv _ => round fs lv) [])).eq_empty_or_nonempty with h0 | h0
    · refine le_trans (Finset.card_le_card (t := ∅) fun q hq => ?_) (by simp)
      obtain ⟨h3, h4⟩ := mem_low.1 hq
      rw [← h0]
      exact mem_low.2 ⟨h3, (round_ge fs _ q).trans_lt h4⟩
    · have := round_low h h1 h0; omega

/-- **The check finds levels if there are any.** -/
theorem levelsOk_levels {fs : List Flow} : levelsOk fs (levels fs) = true ↔ ∃ L, Valid fs L := by
  refine ⟨fun h => ⟨_, levelsOk_iff.1 h⟩, fun h => levelsOk_iff.2 fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := levels_low h (fs.length + 1)
  rw [levels_eq]
  have h0 : low fs ((List.range (fs.length + 1)).foldl (fun lv _ => round fs lv) []) = ∅ := Finset.card_eq_zero.1 (by omega)
  rw [not_low h h1 (q := f.dst) (by rw [h0]; exact Finset.notMem_empty _)]
  exact (Nat.add_le_add_right (h1 _) _).trans (least_valid h f hf)

/-- Fewer flows, or flows that are fresh less often, pass whenever more do. -/
theorem levelsOk_mono {fs gs : List Flow} (h : ∀ f ∈ fs, ∃ g ∈ gs, g.src = f.src ∧ g.dst = f.dst ∧ (f.fresh = true → g.fresh = true))
    (hg : levelsOk gs (levels gs) = true) : levelsOk fs (levels fs) = true := by
  obtain ⟨L, hL⟩ := levelsOk_levels.1 hg
  refine levelsOk_levels.2 ⟨L, fun f hf => ?_⟩
  obtain ⟨g, hgm, h1, h2, h3⟩ := h f hf
  have := hL g hgm
  rw [h1, h2] at this
  refine le_trans (Nat.add_le_add_left ?_ _) this
  unfold Flow.w
  split <;> rename_i hfr
  · rw [if_pos (h3 hfr)]
  · exact Nat.zero_le _

end Efc.Check
#print axioms Efc.Check.levelsOk_levels
#print axioms Efc.Check.levelsOk_mono
