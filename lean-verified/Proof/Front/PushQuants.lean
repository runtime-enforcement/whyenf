/-
  **`pushQuants` keeps the meaning** (`push_equiv`): `pushQuants qs f` is equivalent to the
  quantifiers `qs` applied to `f`.  `sortQuants` splits the innermost block of quantifiers of one
  kind (`sortQuants_spec`) into those over a variable free in exactly one of the formulas (pushed
  into it) and the others; mini-scoping (`Front/Quant.lean`) does the rest.
-/
import Proof.Front.Quant
import Proof.Front.QuantFv

namespace EnfflashVerified.Front
open Paper Efc

set_option linter.unusedSectionVars false

variable {ν : Type} [VarLike ν] [LawfulBEq ν]

/-- The number of formulas of `fs` with `x` free. -/
def cnt (fs : List (G ν)) (x : ν) : ℕ := (fs.filter fun f => (fv f).contains x).length

/-- What `sortQuants` returns: the quantifiers `P ++ Bl`, `Bl` of one kind `b` (that of `only`),
    split into those over variables free in two formulas or more (kept, after `P`) and those
    free in one (pushed). -/
def SortSpec (onl : Option Bool) (quants : List (Bool × ν)) (fs : List (G ν))
    (g o : List (Bool × ν)) : Prop :=
  ∃ b P Bl, quants = P ++ Bl ∧ (∀ q ∈ Bl, q.1 = b) ∧ (∀ c, onl = some c → c = b) ∧
    g = P ++ Bl.filter (fun q => 2 ≤ cnt fs q.2) ∧ o = Bl.filter (fun q => cnt fs q.2 = 1)

theorem sortQuants_fold (onl : Option Bool) (fs : List (G ν)) : ∀ (qs : List (Bool × ν)),
    let r := qs.foldr (fun (b, x) (glob, one, cont, bOpt) =>
      let bOpt := some (bOpt.getD b)
      if cont && bOpt == some b then
        match (fs.filter fun f => (fv f).contains x).length with
        | 0 => (glob, one, true, bOpt)
        | 1 => (glob, (b, x) :: one, true, bOpt)
        | _ => ((b, x) :: glob, one, true, bOpt)
      else ((b, x) :: glob, one, false, bOpt)) ([], [], true, onl)
    ∃ b P Bl, qs = P ++ Bl ∧ (∀ q ∈ Bl, q.1 = b) ∧ (∀ c, onl = some c → c = b) ∧
      r.1 = P ++ Bl.filter (fun q => 2 ≤ cnt fs q.2) ∧ r.2.1 = Bl.filter (fun q => cnt fs q.2 = 1) ∧
      (r.2.2.1 = true → P = [] ∧ ((Bl = [] ∧ r.2.2.2 = onl) ∨ r.2.2.2 = some b))
  | [] => by
    refine ⟨onl.getD false, [], [], rfl, by simp, fun c h => by simp [h], rfl, rfl, fun _ => ⟨rfl, .inl ⟨rfl, rfl⟩⟩⟩
  | (b0, x) :: qs => by
    obtain ⟨b, P, Bl, hq, hb, honly, h1, h2, h3⟩ := sortQuants_fold onl fs qs
    simp only [List.foldr_cons]
    generalize qs.foldr _ _ = r at h1 h2 h3
    obtain ⟨g, o, c, bo⟩ := r
    simp only at h1 h2 h3
    subst h1 h2
    by_cases hc : (c && some (bo.getD b0) == some b0) = true
    · simp only [hc, if_true]
      simp only [Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at hc
      obtain ⟨hc, hbo⟩ := hc
      obtain ⟨hP, hB⟩ := h3 hc
      subst hP
      -- the block grows, of kind `b0`
      have key : (∀ q ∈ Bl, q.1 = b0) ∧ (∀ c', onl = some c' → c' = b0) := by
        rcases hB with ⟨rfl, rfl⟩ | rfl
        · refine ⟨by simp, fun c' h => ?_⟩
          rw [h] at hbo; simpa using hbo
        · simp only [Option.getD_some] at hbo; subst hbo; exact ⟨hb, honly⟩
      have hcnt : cnt fs x = (fs.filter fun f => (fv f).contains x).length := rfl
      refine ⟨b0, [], (b0, x) :: Bl, by simp [hq], ?_, key.2, ?_⟩
      · intro q hq'; rcases List.mem_cons.1 hq' with rfl | hq'
        · rfl
        · exact key.1 q hq'
      · split
        · rename_i h0
          refine ⟨?_, ?_, fun _ => ⟨rfl, .inr (by rw [hbo])⟩⟩
          · have : cnt fs x = 0 := hcnt.trans h0
            simp [List.filter_cons, this]
          · have : cnt fs x = 0 := hcnt.trans h0
            simp [List.filter_cons, this]
        · rename_i h0
          refine ⟨?_, ?_, fun _ => ⟨rfl, .inr (by rw [hbo])⟩⟩
          · have : cnt fs x = 1 := hcnt.trans h0
            simp [List.filter_cons, this]
          · have : cnt fs x = 1 := hcnt.trans h0
            simp [List.filter_cons, this]
        · rename_i n h0 h1'
          have h2' : 2 ≤ cnt fs x := by
            rw [hcnt]
            rcases Nat.lt_or_ge (List.filter (fun f => (fv f).contains x) fs).length 2 with h | h
            · interval_cases hl : (List.filter (fun f => (fv f).contains x) fs).length
              · exact absurd rfl h0
              · exact absurd rfl h1'
            · exact h
          refine ⟨?_, ?_, fun _ => ⟨rfl, .inr (by rw [hbo])⟩⟩
          · simp [List.filter_cons, h2']
          · simp only [List.filter_cons]; rw [if_neg (by simp; omega)]
    · simp only [hc, if_false, Bool.false_eq_true]
      exact ⟨b, (b0, x) :: P, Bl, by simp [hq], hb, honly, rfl, rfl, fun h => absurd h (by simp)⟩

theorem sortQuants_spec (onl : Option Bool) (quants : List (Bool × ν)) (fs : List (G ν)) :
    SortSpec onl quants fs (sortQuants onl quants fs).1 (sortQuants onl quants fs).2 := by
  obtain ⟨b, P, Bl, h1, h2, h3, h4, h5, -⟩ := sortQuants_fold onl fs quants
  exact ⟨b, P, Bl, h1, h2, h3, h4, h5⟩

end EnfflashVerified.Front
