import Proof.New.Checks.Loader
import Proof.New.Checks.Numbers

/-!
  **Check 13 of `Fragment.checks`, from numbers to names** (`functional_of`). A number gets one arity if
  - no name gets two (`one`),
  - a name that the program declares, defines or tests has there the arity that it is given (`same`), and
  - each name has a number of its own: the loader's, or a place in `StaticCheck.relD` (`has`).
-/
namespace EnfflashVerified.Checks
open Efc Efc.Load LoadProof

variable {sg : Efc.Sig} {f0 : TyFormula} {sf : St} {l : Core.Loaded} {pg : EF.Program} {tnf' : Enf.TNFormula} {lf : LFormula TVar}

/-- Two names with numbers of their own have the same number only if they are equal. -/
theorem evNum_inj {D : List String} (ho : Ok sf) {s s' : String} (h : (sf.numbers.find s).isSome ∨ s ∈ D)
    (h' : (sf.numbers.find s').isSome ∨ s' ∈ D) (e : Arity.evNumD sf D s = Arity.evNumD sf D s') : s = s' := by
  have lt : ∀ {x p}, sf.numbers.find x = some p → p < sf.names.size := fun hx => (Array.getElem?_eq_some_iff.1 (ho.numName _ _ hx)).1
  have hsan : ∀ x : String, EF.san x = x := fun _ => rfl
  unfold Arity.evNumD Arity.numOfF at e
  rw [hsan, hsan] at e
  cases h1 : sf.numbers.find s with
  | some p =>
    cases h2 : sf.numbers.find s' with
    | some q =>
      simp only [h1, h2] at e
      have a := ho.numName _ _ h1; have b := ho.numName _ _ h2
      rw [e, b] at a; exact (Option.some.inj a).symm
    | none => simp only [h1, h2] at e; have := lt h1; omega
  | none =>
    cases h2 : sf.numbers.find s' with
    | some q => simp only [h1, h2] at e; have := lt h2; omega
    | none =>
      simp only [h1, h2] at e
      have m : s ∈ D := h.resolve_left (by simp [h1])
      have m' : s' ∈ D := h'.resolve_left (by simp [h2])
      exact (List.idxOf_inj m).1 (by omega)

/-- **From numbers to names.** `C`: the names with arities besides those of the relations. -/
theorem functional_of {C : List (String × ℕ)} (ho : Ok sf) (hgo : (loadGo pg).run {} = .ok (l, sf)) (hr : l.rels = sf.rels.toList)
    {L : List (ℕ × ℕ)} (hL : ∀ p ∈ L, p ∈ Arity.relClaims l ∨
      ∃ c ∈ C, p = (Arity.evNumD sf (StaticCheck.relD sf sg tnf' pg f0) c.1, c.2))
    (one : ∀ c ∈ C, ∀ d ∈ C, c.1 = d.1 → c.2 = d.2) (same : ∀ c ∈ C, ∀ a, SourceAr pg c.1 a → c.2 = a)
    (has : ∀ c ∈ C, (sf.numbers.find c.1).isSome ∨ c.1 ∈ StaticCheck.relD sf sg tnf' pg f0) : Arity.functional L = true := by
  have rel : ∀ p ∈ Arity.relClaims l, ∃ r, sf.rels[p.1]? = some r ∧ p.2 = relAr r := by
    intro p hp
    obtain ⟨⟨r, i⟩, hx, hc⟩ := List.mem_filterMap.1 hp
    rw [List.mem_zipIdx_iff_getElem?, hr, Array.getElem?_toList] at hx
    cases r <;> (cases hc; exact ⟨_, hx, rfl⟩)
  have mix : ∀ p ∈ Arity.relClaims l, ∀ c ∈ C, p.1 = Arity.evNumD sf (StaticCheck.relD sf sg tnf' pg f0) c.1 → c.2 = p.2 := by
    intro p hp c hc e
    obtain ⟨r, h1, h2⟩ := rel p hp
    have hlt : p.1 < sf.names.size := ho.names ▸ (Array.getElem?_eq_some_iff.1 h1).1
    have hsan : EF.san c.1 = c.1 := rfl
    unfold Arity.evNumD Arity.numOfF at e
    rw [hsan] at e
    cases hf : sf.numbers.find c.1 with
    | some q =>
      simp only [hf] at e
      have hn := ho.numName _ _ hf
      rw [← e] at hn
      rw [h2]; exact same c hc _ (widths_load hgo hn h1)
    | none => simp only [hf] at e; omega
  unfold Arity.functional
  simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  intro p hp q hq
  by_cases e : p.1 = q.1
  · refine .inr ?_
    rcases hL p hp with hp | ⟨c, hc, rfl⟩ <;> rcases hL q hq with hq | ⟨d, hd, rfl⟩
    · obtain ⟨r, h1, h2⟩ := rel p hp
      obtain ⟨r', h3, h4⟩ := rel q hq
      rw [e, h3] at h1; cases h1; rw [h2, h4]
    · exact (mix p hp d hd e).symm
    · exact mix q hq c hc e.symm
    · exact one c hc d hd (evNum_inj ho (has c hc) (has d hd) e)
  · exact .inl e

#print axioms functional_of
end EnfflashVerified.Checks
