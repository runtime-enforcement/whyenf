import Proof.Named.EfLoaded
import Proof.ArityOf

/-!
  **Check 13 of `Fragment.checks` (`Arity.ok`), the numbers and the obligations.** `claims_lt`: if there are fewer than `2³²`
  names (`Arity.fewNames`; otherwise the compiler refuses with the message for sizes), every number is below `2³²`.
  `ok_of`: what is left of the check is that no number gets two arities, and that each let with an obligation gets one.
-/
namespace EnfflashVerified.Checks
open Efc Efc.Load LoadProof

variable {sg : Efc.Sig} {f0 : TyFormula} {sf : St} {l : Core.Loaded} {pg : EF.Program} {tnf' : Enf.TNFormula} {lf : LFormula TVar}

/-- The number of a name is below that of the names. -/
theorem evNum_lt (ho : Ok sf) (hf : Arity.fewNames sg f0 sf pg tnf' = true) (s : String) :
    Arity.evNumD sf (StaticCheck.relD sf sg tnf' pg f0) s < 4294967296 := by
  have hf : sf.names.size + (StaticCheck.relD sf sg tnf' pg f0).length < 4294967296 := of_decide_eq_true hf
  unfold Arity.evNumD Arity.numOfF
  split
  · rename_i k hk
    have := (Array.getElem?_eq_some_iff.1 (ho.numName _ _ hk)).1
    omega
  · have := List.idxOf_le_length (a := EF.san s) (l := StaticCheck.relD sf sg tnf' pg f0)
    dsimp only; omega

/-- **Every number of the claims is below `2³²`.** -/
theorem claims_lt (ho : Ok sf) (hr : l.rels = sf.rels.toList) (hf : Arity.fewNames sg f0 sf pg tnf' = true) :
    ∀ p ∈ Arity.claims sg f0 sf l pg tnf' lf, p.1 < 4294967296 := by
  have hN := evNum_lt ho hf
  have hf' : sf.names.size + (StaticCheck.relD sf sg tnf' pg f0).length < 4294967296 := of_decide_eq_true hf
  intro p hp
  unfold Arity.claims Arity.claimsD Arity.baseClaimsD at hp
  simp only [List.mem_append] at hp
  rcases hp with (((hp | hp) | hp) | hp) | hp
  · obtain ⟨⟨r, i⟩, hx, hc⟩ := List.mem_filterMap.1 hp
    rw [List.mem_zipIdx_iff_getElem?, hr, Array.getElem?_toList] at hx
    have hi := (Array.getElem?_eq_some_iff.1 hx).1
    have : p.1 = i := by cases r <;> (cases hc; rfl)
    have := ho.names
    dsimp only at hi
    omega
  · obtain ⟨d, -, rfl⟩ := List.mem_map.1 hp; exact hN _
  · obtain ⟨d, -, rfl⟩ := List.mem_map.1 hp; exact hN _
  · unfold Arity.droppedClaimsD at hp
    split at hp
    · obtain ⟨it, -, h⟩ := List.mem_filterMap.1 hp
      split at h
      · split at h
        · cases h
        · cases h
          have := List.idxOf_le_length (a := (‹EF.LetDef›).name) (l := StaticCheck.relD sf sg tnf' pg f0)
          dsimp only; omega
      · cases h
    · cases hp
  · obtain ⟨x, -, h⟩ := List.mem_flatMap.1 hp
    obtain ⟨b, -, h⟩ := List.mem_filterMap.1 h
    obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact hN _

/-- **Check 13**, if no number has two claims and every let with an obligation has one. -/
theorem ok_of (ho : Ok sf) (hr : l.rels = sf.rels.toList) (hf : Arity.fewNames sg f0 sf pg tnf' = true)
    (h1 : Arity.functional (Arity.claims sg f0 sf l pg tnf' lf) = true)
    (h2 : ∀ x ∈ tnf'.letNames, ∃ a, (Arity.evNum sg f0 sf pg tnf' x, a) ∈
      Arity.baseClaimsD sg f0 sf l pg tnf' lf (StaticCheck.relD sf sg tnf' pg f0)) :
    Arity.ok sg f0 sf l pg tnf' lf = true := by
  have hN := evNum_lt ho hf
  unfold Arity.ok Arity.okD
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨h1, claims_lt ho hr hf⟩, fun x hx b hb => ⟨⟨?_, hN _⟩, hN _⟩⟩
  obtain ⟨a, ha⟩ := h2 x hx
  obtain ⟨c, hc⟩ : ∃ c, (Arity.baseClaimsD sg f0 sf l pg tnf' lf (StaticCheck.relD sf sg tnf' pg f0)).lookup
      (Arity.evNum sg f0 sf pg tnf' x) = some c := by
    cases h : (Arity.baseClaimsD sg f0 sf l pg tnf' lf (StaticCheck.relD sf sg tnf' pg f0)).lookup
      (Arity.evNum sg f0 sf pg tnf' x) with
    | some c => exact ⟨c, rfl⟩
    | none => exact absurd (List.lookup_eq_none_iff.1 h _ ha) (by simp)
  have hx1 : (Arity.evNum sg f0 sf pg tnf' x, c) ∈ Arity.claims sg f0 sf l pg tnf' lf := by
    unfold Arity.claims Arity.claimsD
    refine List.mem_append_left _ ?_
    obtain ⟨l1, l2, h, -⟩ := List.lookup_eq_some_iff.1 hc
    rw [h]; simp
  have hx2 : (Arity.evNumD sf (StaticCheck.relD sf sg tnf' pg f0) ((if b then "Cau_" else "Sup_") ++ x), c) ∈
      Arity.claims sg f0 sf l pg tnf' lf := by
    unfold Arity.claims Arity.claimsD
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, List.mem_filterMap.2 ⟨b, hb, ?_⟩⟩)
    show Option.map _ (List.lookup (Arity.evNum sg f0 sf pg tnf' x) _) = _
    rw [hc]; rfl
  exact (lookup_functional h1 hx2).trans (lookup_functional h1 hx1).symm

#print axioms claims_lt
#print axioms ok_of
end EnfflashVerified.Checks
