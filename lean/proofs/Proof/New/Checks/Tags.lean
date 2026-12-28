import Proof.New.Checks.Names

/-! # After `renameLets`, no let has a `#` in its name (`front_noHash`): the names `e#cau0`, `e#sup0`, … that `types` gives the
solutions of a let `e` are not names of lets, nor of deadline tables (`tag_new`) -/
namespace EnfflashVerified.Checks
open Efc Efc.EF
open FrontNames (Of)

theorem num_noHash (k : ℕ) : '#' ∉ (toString k).toList := fun h => by
  have := LetMapOrder.digits k _ h; simp at this

/-- `renameLets` leaves no `#`. -/
theorem lets_noHash {evs : List String} {φ φ' : MFOTL} (h : Efc.Pol.renameLets evs φ = some φ') {r : String} (hr : r ∈ Efc.Pol.lets φ') :
    '#' ∉ r.toList := by
  rcases FreshNames.lets_renamed h hr with ⟨k, -, rfl⟩ | ⟨-, h1⟩
  · simpa [String.toList_append] using num_noHash k
  · unfold Efc.Pol.rename at h1
    simp only [Bool.or_eq_false_iff] at h1
    simpa using h1.2

theorem of_noHash {r x : String} (h : '#' ∉ r.toList) (ho : Of r x) : '#' ∉ x.toList := by
  obtain ⟨y, rfl | ⟨k, rfl⟩, rfl | rfl⟩ := ho
  · exact h
  · simpa [ddName, String.toList_append] using h
  · rw [show (s!"{r}_{k}" : String) = r ++ "_" ++ toString k from rfl]
    have := num_noHash k; simp_all [String.toList_append]
  · rw [show (s!"{r}_{k}" : String) = r ++ "_" ++ toString k from rfl]
    have := num_noHash k; simp_all [ddName, String.toList_append]

/-- **No let of the front end has a `#` in its name.** -/
theorem front_noHash {evs : List String} {sg : Efc.Sig} {φ φ' : MFOTL} {f : Formula} {f0 : TyFormula} {m fs : Bool} {lf : LFormula TVar}
    (hr : Efc.Pol.renameLets evs φ = some φ') (hs : Efc.Pol.resugar φ' = .ok f) (h1 : typedCopy sg (firstPass m f) = .ok f0)
    (hc : frontChecks fs false f0 (sg.usedNames f0) = .ok ()) (h2 : lformula fs false f0 (sg.usedNames f0) = .ok lf) :
    ∀ d ∈ lf.lets, '#' ∉ d.name.toList := by
  intro d hd
  rcases lets_of hc h2 d hd with ⟨r, hr', ho⟩ | ⟨_, _, stem, hst, k, -, -, e⟩
  · exact of_noHash (lets_noHash hr ((TypeNames.front0_names hs h1).2 r hr')) ho
  · have hst := LetOrder.own_stems hst
    simp only [stems, List.mem_cons, List.not_mem_nil, or_false] at hst
    rw [e, String.toList_append]
    rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simpa using num_noHash k

/-- **The name of a tagged solution** is not that of a let, nor that of a deadline table. -/
theorem tag_new {lets : List (LetDef TVar)} (h : ∀ d ∈ lets, '#' ∉ d.name.toList) (n k : String) (hk : k = "#cau" ∨ k = "#sup") (i : ℕ) :
    s!"{n ++ k}{i}" ∉ lets.map (·.name) ∧ ∀ j : ℕ, s!"{n ++ k}{i}" ≠ s!"Held{j}" := by
  have hm : '#' ∈ (s!"{n ++ k}{i}" : String).toList := by
    rw [show (s!"{n ++ k}{i}" : String) = n ++ k ++ toString i from rfl]
    rcases hk with rfl | rfl <;> simp [String.toList_append]
  refine ⟨fun hc => ?_, fun j e => ?_⟩
  · obtain ⟨d, hd, e⟩ := List.mem_map.1 hc
    exact h d hd (e ▸ hm)
  · rw [e, show (s!"Held{j}" : String) = "Held" ++ toString j from rfl] at hm
    simp only [String.toList_append, List.mem_append] at hm
    exact hm.elim (by simp) (num_noHash j)

#print axioms front_noHash
#print axioms tag_new
end EnfflashVerified.Checks
