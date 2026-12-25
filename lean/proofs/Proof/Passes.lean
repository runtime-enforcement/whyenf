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
  order : orderOk l (evalOrder l) = true
  conjDefs : ∀ d ∈ l.prog.defs, ∀ c ∈ defClauses d, conjOk c = true
  conjTests : ∀ (q : ℕ) args c, l.rels[q]? = some (Rel.test args c) → conjOk c = true
  conjRules : ∀ r ∈ Efc.Check.rules l.prog, conjOk r.trigger = true
  conjExcuses : ∀ cs ∈ l.prog.excuses, ∀ c ∈ cs, conjOk c = true
  testVars : ∀ (q : ℕ) args c, l.rels[q]? = some (Rel.test args c) → ∀ a ∈ args, ∃ x, a = .var x
  excuseReads : ∀ cs ∈ l.prog.excuses, ∀ c ∈ cs, ∀ p ∈ clauseReads c,
    isCheck l.rels p = true ∨ ∃ d ∈ l.prog.defs, isTable d = true ∧ defName d = p
  guardsDefs : ∀ d ∈ l.prog.defs, ∀ c ∈ defClauses d, guardsRows l.rels c = true
  guardsTests : ∀ (q : ℕ) args c, l.rels[q]? = some (Rel.test args c) → guardsRows l.rels c = true
  guardsExcuses : ∀ cs ∈ l.prog.excuses, ∀ c ∈ cs, guardsRows l.rels c = true
  guardsRules : ∀ r ∈ Efc.Check.rules l.prog, guardsRows l.rels r.trigger = true
  readsDefs : ∀ d ∈ l.prog.defs, ∀ p ∈ defReads d, p < l.rels.length
  readsRules : ∀ r ∈ Efc.Check.rules l.prog, ∀ p ∈ clauseReads r.trigger, p < l.rels.length
  ruleExcuse : ∀ r ∈ Efc.Check.rules l.prog, ∀ n e, r.when = .delay n e ∨ r.when = .next n e →
    e < l.prog.excuses.length
  readersOk : ∀ rs ∈ l.prog.readers, ∀ j ∈ rs, j < l.prog.defs.length
  aggVars : ∀ p f args groups vars c, .agg p f args groups vars c ∈ l.prog.defs →
    (∀ x ∈ groups, x ∈ vars) ∧ ∀ x ∈ termsVars args, x ∈ vars

theorem passes {l : Loaded} (h : ok l = true) : Passes l := by
  simp only [ok, conds, readbackConds, returnConds, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨h1, _, _, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, r1, ⟨⟨⟨r2, r3⟩, r4⟩, r4'⟩, r5, r6,
    _, ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, ⟨g5, g6⟩, g7, g8, g9⟩ := h
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq,
    List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem, Option.all_eq_true_iff_get,
    bne_iff_ne, ne_eq] at *
  refine ⟨by simpa [big] using h1, ?_, h5, h6, h7, ?_, ?_, ?_, h11, h12, ?_, ?_, r1, r2, ?_, r4, r4', ?_, ?_,
    g1, ?_, g3, g4, g5, g6, ?_, g8, ?_⟩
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
  · intro q args c hq
    have := r3 _ (List.mem_of_getElem? hq); simpa using this
  · intro q args c hq a ha
    have := r5 _ (List.mem_of_getElem? hq)
    simp only [List.all_eq_true] at this
    have := this a ha
    cases a with
    | var x => exact ⟨x, rfl⟩
    | val v => cases this
  · intro cs hcs c hc p hp
    have := r6 cs hcs c hc p hp
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    exact this
  · intro q args c hq
    have := g2 _ (List.mem_of_getElem? hq); simpa using this
  · intro r hr n e he
    have := g7 r hr
    rcases he with he | he <;> · rw [he] at this; simpa using this
  · intro p f args groups vars c hd
    have := g9 _ hd
    simpa only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] using this

end EnfflashVerified
