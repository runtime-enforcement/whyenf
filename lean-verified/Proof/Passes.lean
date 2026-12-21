/-
  What a program that passes the check (`Efc.Check.ok`) satisfies, as propositions.
-/
import Proof.Basics

namespace EnfflashVerified
open Efc.Core Efc.Check

structure Passes (l : Loaded) : Prop where
  small : l.rels.length < 2 ^ 32
  ordered : ∀ q args c, l.rels[q]? = some (.test args c) → ∀ p ∈ clauseReads c, p < q
  names : ∀ d ∈ l.prog.defs, (width l.rels (defName d)).isSome = true
  nodup : (l.prog.defs.map defName).Nodup
  readersLen : l.prog.readers.length = l.rels.length
  readDefs : ∀ i d, l.prog.defs[i]? = some d → ∀ p ∈ defReads d, i ∈ readersOf l.prog p
  readTests : ∀ q args c, l.rels[q]? = some (.test args c) → ∀ p ∈ clauseReads c,
    ∀ i ∈ readersOf l.prog q, i ∈ readersOf l.prog p
  later : ∀ i d, l.prog.defs[i]? = some d → isLagged d = false → ∀ j ∈ readersOf l.prog (defName d),
    ∀ d', l.prog.defs[j]? = some d' → isLagged d' = false → i < j
  defOk : ∀ d ∈ l.prog.defs, defOk l.rels d = true
  winNodup : (l.windows.map (·.1)).Nodup
  winTables : ∀ w ∈ l.windows, (∃ d ∈ l.prog.defs, ∃ cols a r, d = .table w.1 cols a r) ∧
    ∀ b ∈ w.2.2, w.2.1 ≤ b
  rules : ∀ r ∈ rules l.prog, clauseOk r.trigger = true ∧ width l.rels r.event = some r.args.length ∧
    ∀ d ∈ l.prog.defs, defName d ≠ r.event

theorem passes {l : Loaded} (h : ok l = true) : Passes l := by
  simp only [ok, conds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨h1, _, _, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq,
    List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem, Option.all_eq_true_iff_get,
    bne_iff_ne, ne_eq] at *
  refine ⟨by simpa [big] using h1, ?_, h5, h6, h7, ?_, ?_, ?_, h11, h12, ?_, ?_⟩
  · intro q args c hq p hp
    have := h4 q (List.getElem?_eq_some_iff.1 hq).1
    rw [hq] at this; simp only [List.all_eq_true, decide_eq_true_eq] at this; exact this p hp
  · intro i d hi p hp
    have := h8 i (List.getElem?_eq_some_iff.1 hi).1
    rw [hi] at this; simp only [List.all_eq_true, List.contains_iff_mem] at this
    exact this p hp
  · intro q args c hq p hp i hi
    have := h9 q (List.getElem?_eq_some_iff.1 hq).1
    rw [hq] at this
    simp only [List.all_eq_true, List.contains_iff_mem] at this
    exact this p hp i hi
  · intro i d hi hl j hj d' hj' hl'
    have := h10 i (List.getElem?_eq_some_iff.1 hi).1
    rw [hi] at this
    simp only [hl, Bool.false_or, List.all_eq_true, List.contains_iff_mem] at this
    have := this j hj; rw [hj'] at this
    simpa [hl'] using this
  · intro w hw
    obtain ⟨⟨d, hd, hq⟩, hb⟩ := h13 w hw
    refine ⟨⟨d, hd, ?_⟩, fun b hb' => by
      rw [Option.mem_def] at hb'; have := hb (by rw [hb']; rfl); simpa [hb'] using this⟩
    cases d <;> simp_all
  · intro r hr
    exact ⟨(h14 r hr).1.1, (h14 r hr).1.2, (h14 r hr).2⟩

end EnfflashVerified
