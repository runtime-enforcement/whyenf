import Proof.New.Example.Policy
/-! Decidable equality of the compiler's data (on floats, only classically). -/
namespace EnfflashVerified.New.Example
open Efc
set_option linter.unusedSimpArgs false

unsafe def floatEqImpl (a b : Float) : Decidable (a = b) := if a.toBits == b.toBits then .isTrue lcProof else .isFalse lcProof
@[implemented_by floatEqImpl] def floatEq (a b : Float) : Decidable (a = b) := Classical.propDecidable _
instance : DecidableEq Float := floatEq

deriving instance DecidableEq for SigParse.Tok
deriving instance DecidableEq for Efc.TTT
deriving instance DecidableEq for Efc.PredKind
deriving instance DecidableEq for Efc.Sup
deriving instance DecidableEq for Efc.Cau
deriving instance DecidableEq for Efc.FunKind
deriving instance DecidableEq for Efc.Pred
deriving instance DecidableEq for Efc.Func
deriving instance DecidableEq for Efc.SigEntry
deriving instance DecidableEq for Efc.Dom
deriving instance DecidableEq for Efc.Root
deriving instance DecidableEq for Efc.UEntry
instance : DecidableEq Efc.UF := fun a b => decidable_of_iff (a.map = b.map)
  ⟨fun h => by cases a; cases b; cases h; rfl, congrArg _⟩
deriving instance DecidableEq for Efc.Ctxt

mutual
def eqX : Efc.Sexp → Efc.Sexp → Bool
  | .atom a0, b => match b with | .atom b0 => decide (a0 = b0) | _ => false
  | .list a0, b => match b with | .list b0 => eqXs a0 b0 | _ => false
def eqXs : List (Efc.Sexp) → List (Efc.Sexp) → Bool
  | [], b => b.isEmpty
  | x :: xs, b => match b with | y :: ys => eqX x y && eqXs xs ys | [] => false
end

mutual
theorem eqX_iff : ∀ a b : Efc.Sexp, eqX a b = true ↔ a = b
  | .atom a0, b => by cases b <;> simp [eqX, and_assoc]
  | .list a0, b => by cases b <;> simp [eqX, eqXs_iff a0, and_assoc]
theorem eqXs_iff : ∀ a b : List (Efc.Sexp), eqXs a b = true ↔ a = b
  | [], b => by cases b <;> simp [eqXs]
  | x :: xs, b => by cases b <;> simp [eqXs, eqX_iff x, eqXs_iff xs]
end
instance : DecidableEq (Efc.Sexp) := fun a b => decidable_of_iff _ (eqX_iff a b)

mutual
def eqT {ν : Type} [DecidableEq ν] : Efc.Term ν → Efc.Term ν → Bool
  | .var a0, b => match b with | .var b0 => decide (a0 = b0) | _ => false
  | .const a0, b => match b with | .const b0 => decide (a0 = b0) | _ => false
  | .app a0 a1, b => match b with | .app b0 b1 => decide (a0 = b0) && eqTs a1 b1 | _ => false
def eqTs {ν : Type} [DecidableEq ν] : List (Efc.Term ν) → List (Efc.Term ν) → Bool
  | [], b => b.isEmpty
  | x :: xs, b => match b with | y :: ys => eqT x y && eqTs xs ys | [] => false
end

mutual
theorem eqT_iff {ν : Type} [DecidableEq ν] : ∀ a b : Efc.Term ν, eqT a b = true ↔ a = b
  | .var a0, b => by cases b <;> simp [eqT, and_assoc]
  | .const a0, b => by cases b <;> simp [eqT, and_assoc]
  | .app a0 a1, b => by cases b <;> simp [eqT, eqTs_iff a1, and_assoc]
theorem eqTs_iff {ν : Type} [DecidableEq ν] : ∀ a b : List (Efc.Term ν), eqTs a b = true ↔ a = b
  | [], b => by cases b <;> simp [eqTs]
  | x :: xs, b => by cases b <;> simp [eqTs, eqT_iff x, eqTs_iff xs]
end
instance {ν : Type} [DecidableEq ν] : DecidableEq (Efc.Term ν) := fun a b => decidable_of_iff _ (eqT_iff a b)

mutual
def eqC : Enf.Constr → Enf.Constr → Bool
  | .TT , b => match b with | .TT  => true | _ => false
  | .FF , b => match b with | .FF  => true | _ => false
  | .geq a0 a1, b => match b with | .geq b0 b1 => decide (a0 = b0) && decide (a1 = b1) | _ => false
  | .leq a0 a1, b => match b with | .leq b0 b1 => decide (a0 = b0) && decide (a1 = b1) | _ => false
  | .conj a0, b => match b with | .conj b0 => eqCs a0 b0 | _ => false
  | .disj a0, b => match b with | .disj b0 => eqCs a0 b0 | _ => false
def eqCs : List (Enf.Constr) → List (Enf.Constr) → Bool
  | [], b => b.isEmpty
  | x :: xs, b => match b with | y :: ys => eqC x y && eqCs xs ys | [] => false
end

mutual
theorem eqC_iff : ∀ a b : Enf.Constr, eqC a b = true ↔ a = b
  | .TT , b => by cases b <;> simp [eqC, and_assoc]
  | .FF , b => by cases b <;> simp [eqC, and_assoc]
  | .geq a0 a1, b => by cases b <;> simp [eqC, and_assoc]
  | .leq a0 a1, b => by cases b <;> simp [eqC, and_assoc]
  | .conj a0, b => by cases b <;> simp [eqC, eqCs_iff a0, and_assoc]
  | .disj a0, b => by cases b <;> simp [eqC, eqCs_iff a0, and_assoc]
theorem eqCs_iff : ∀ a b : List (Enf.Constr), eqCs a b = true ↔ a = b
  | [], b => by cases b <;> simp [eqCs]
  | x :: xs, b => by cases b <;> simp [eqCs, eqC_iff x, eqCs_iff xs]
end
instance : DecidableEq (Enf.Constr) := fun a b => decidable_of_iff _ (eqC_iff a b)

mutual
def eqF {ν : Type} {ι : Type} [DecidableEq ν] [DecidableEq ι] : Efc.Form ν ι → Efc.Form ν ι → Bool
  | .TT , b => match b with | .TT  => true | _ => false
  | .FF , b => match b with | .FF  => true | _ => false
  | .eqConst a0 a1, b => match b with | .eqConst b0 b1 => decide (a0 = b0) && decide (a1 = b1) | _ => false
  | .pred a0 a1, b => match b with | .pred b0 b1 => decide (a0 = b0) && decide (a1 = b1) | _ => false
  | .pred' a0 a1 a2, b => match b with | .pred' b0 b1 b2 => decide (a0 = b0) && decide (a1 = b1) && eqFm a2 b2 | _ => false
  | .flet a0 a1 a2 a3 a4, b => match b with | .flet b0 b1 b2 b3 b4 => decide (a0 = b0) && decide (a1 = b1) && decide (a2 = b2) && eqFm a3 b3 && eqFm a4 b4 | _ => false
  | .flet' a0 a1 a2 a3 a4, b => match b with | .flet' b0 b1 b2 b3 b4 => decide (a0 = b0) && decide (a1 = b1) && decide (a2 = b2) && eqFm a3 b3 && eqFm a4 b4 | _ => false
  | .agg a0 a1 a2 a3 a4, b => match b with | .agg b0 b1 b2 b3 b4 => decide (a0 = b0) && decide (a1 = b1) && decide (a2 = b2) && decide (a3 = b3) && eqFm a4 b4 | _ => false
  | .top a0 a1 a2 a3 a4, b => match b with | .top b0 b1 b2 b3 b4 => decide (a0 = b0) && decide (a1 = b1) && decide (a2 = b2) && decide (a3 = b3) && eqFm a4 b4 | _ => false
  | .neg a0, b => match b with | .neg b0 => eqFm a0 b0 | _ => false
  | .and a0 a1, b => match b with | .and b0 b1 => decide (a0 = b0) && eqFs a1 b1 | _ => false
  | .or a0 a1, b => match b with | .or b0 b1 => decide (a0 = b0) && eqFs a1 b1 | _ => false
  | .imp a0 a1 a2, b => match b with | .imp b0 b1 b2 => decide (a0 = b0) && eqFm a1 b1 && eqFm a2 b2 | _ => false
  | .«exists» a0 a1, b => match b with | .«exists» b0 b1 => decide (a0 = b0) && eqFm a1 b1 | _ => false
  | .«forall» a0 a1, b => match b with | .«forall» b0 b1 => decide (a0 = b0) && eqFm a1 b1 | _ => false
  | .prev a0 a1, b => match b with | .prev b0 b1 => decide (a0 = b0) && eqFm a1 b1 | _ => false
  | .next a0 a1, b => match b with | .next b0 b1 => decide (a0 = b0) && eqFm a1 b1 | _ => false
  | .once a0 a1, b => match b with | .once b0 b1 => decide (a0 = b0) && eqFm a1 b1 | _ => false
  | .eventually a0 a1, b => match b with | .eventually b0 b1 => decide (a0 = b0) && eqFm a1 b1 | _ => false
  | .historically a0 a1, b => match b with | .historically b0 b1 => decide (a0 = b0) && eqFm a1 b1 | _ => false
  | .always a0 a1, b => match b with | .always b0 b1 => decide (a0 = b0) && eqFm a1 b1 | _ => false
  | .since a0 a1 a2 a3, b => match b with | .since b0 b1 b2 b3 => decide (a0 = b0) && decide (a1 = b1) && eqFm a2 b2 && eqFm a3 b3 | _ => false
  | .until a0 a1 a2 a3, b => match b with | .until b0 b1 b2 b3 => decide (a0 = b0) && decide (a1 = b1) && eqFm a2 b2 && eqFm a3 b3 | _ => false
  | .type a0 a1, b => match b with | .type b0 b1 => eqFm a0 b0 && decide (a1 = b1) | _ => false
  | .label a0 a1, b => match b with | .label b0 b1 => decide (a0 = b0) && eqFm a1 b1 | _ => false
def eqFm {ν : Type} {ι : Type} [DecidableEq ν] [DecidableEq ι] : Efc.F ν ι → Efc.F ν ι → Bool
  | .mk f i, b => match b with | .mk g j => eqF f g && decide (i = j)
def eqFs {ν : Type} {ι : Type} [DecidableEq ν] [DecidableEq ι] : List (Efc.F ν ι) → List (Efc.F ν ι) → Bool
  | [], b => b.isEmpty
  | x :: xs, b => match b with | y :: ys => eqFm x y && eqFs xs ys | [] => false
end

mutual
theorem eqF_iff {ν : Type} {ι : Type} [DecidableEq ν] [DecidableEq ι] : ∀ a b : Efc.Form ν ι, eqF a b = true ↔ a = b
  | .TT , b => by cases b <;> simp [eqF, and_assoc]
  | .FF , b => by cases b <;> simp [eqF, and_assoc]
  | .eqConst a0 a1, b => by cases b <;> simp [eqF, and_assoc]
  | .pred a0 a1, b => by cases b <;> simp [eqF, and_assoc]
  | .pred' a0 a1 a2, b => by cases b <;> simp [eqF, eqFm_iff a2, and_assoc]
  | .flet a0 a1 a2 a3 a4, b => by cases b <;> simp [eqF, eqFm_iff a3, eqFm_iff a4, and_assoc]
  | .flet' a0 a1 a2 a3 a4, b => by cases b <;> simp [eqF, eqFm_iff a3, eqFm_iff a4, and_assoc]
  | .agg a0 a1 a2 a3 a4, b => by cases b <;> simp [eqF, eqFm_iff a4, and_assoc]
  | .top a0 a1 a2 a3 a4, b => by cases b <;> simp [eqF, eqFm_iff a4, and_assoc]
  | .neg a0, b => by cases b <;> simp [eqF, eqFm_iff a0, and_assoc]
  | .and a0 a1, b => by cases b <;> simp [eqF, eqFs_iff a1, and_assoc]
  | .or a0 a1, b => by cases b <;> simp [eqF, eqFs_iff a1, and_assoc]
  | .imp a0 a1 a2, b => by cases b <;> simp [eqF, eqFm_iff a1, eqFm_iff a2, and_assoc]
  | .«exists» a0 a1, b => by cases b <;> simp [eqF, eqFm_iff a1, and_assoc]
  | .«forall» a0 a1, b => by cases b <;> simp [eqF, eqFm_iff a1, and_assoc]
  | .prev a0 a1, b => by cases b <;> simp [eqF, eqFm_iff a1, and_assoc]
  | .next a0 a1, b => by cases b <;> simp [eqF, eqFm_iff a1, and_assoc]
  | .once a0 a1, b => by cases b <;> simp [eqF, eqFm_iff a1, and_assoc]
  | .eventually a0 a1, b => by cases b <;> simp [eqF, eqFm_iff a1, and_assoc]
  | .historically a0 a1, b => by cases b <;> simp [eqF, eqFm_iff a1, and_assoc]
  | .always a0 a1, b => by cases b <;> simp [eqF, eqFm_iff a1, and_assoc]
  | .since a0 a1 a2 a3, b => by cases b <;> simp [eqF, eqFm_iff a2, eqFm_iff a3, and_assoc]
  | .until a0 a1 a2 a3, b => by cases b <;> simp [eqF, eqFm_iff a2, eqFm_iff a3, and_assoc]
  | .type a0 a1, b => by cases b <;> simp [eqF, eqFm_iff a0, and_assoc]
  | .label a0 a1, b => by cases b <;> simp [eqF, eqFm_iff a1, and_assoc]
theorem eqFm_iff {ν : Type} {ι : Type} [DecidableEq ν] [DecidableEq ι] : ∀ a b : Efc.F ν ι, eqFm a b = true ↔ a = b
  | .mk f i, .mk g j => by simp [eqFm, eqF_iff f]
theorem eqFs_iff {ν : Type} {ι : Type} [DecidableEq ν] [DecidableEq ι] : ∀ a b : List (Efc.F ν ι), eqFs a b = true ↔ a = b
  | [], b => by cases b <;> simp [eqFs]
  | x :: xs, b => by cases b <;> simp [eqFs, eqFm_iff x, eqFs_iff xs]
end
instance {ν : Type} {ι : Type} [DecidableEq ν] [DecidableEq ι] : DecidableEq (Efc.F ν ι) := fun a b => decidable_of_iff _ (eqFm_iff a b)

mutual
def eqE : Enf.Err → Enf.Err → Bool
  | .cast a0 a1 a2, b => match b with | .cast b0 b1 b2 => decide (a0 = b0) && decide (a1 = b1) && decide (a2 = b2) | _ => false
  | .formula a0 a1 a2, b => match b with | .formula b0 b1 b2 => decide (a0 = b0) && decide (a1 = b1) && decide (a2 = b2) | _ => false
  | .conj a0, b => match b with | .conj b0 => eqEs a0 b0 | _ => false
  | .disj a0, b => match b with | .disj b0 => eqEs a0 b0 | _ => false
  | .rule a0, b => match b with | .rule b0 => decide (a0 = b0) | _ => false
def eqEs : List (Enf.Err) → List (Enf.Err) → Bool
  | [], b => b.isEmpty
  | x :: xs, b => match b with | y :: ys => eqE x y && eqEs xs ys | [] => false
end

mutual
theorem eqE_iff : ∀ a b : Enf.Err, eqE a b = true ↔ a = b
  | .cast a0 a1 a2, b => by cases b <;> simp [eqE, and_assoc]
  | .formula a0 a1 a2, b => by cases b <;> simp [eqE, and_assoc]
  | .conj a0, b => by cases b <;> simp [eqE, eqEs_iff a0, and_assoc]
  | .disj a0, b => by cases b <;> simp [eqE, eqEs_iff a0, and_assoc]
  | .rule a0, b => by cases b <;> simp [eqE, and_assoc]
theorem eqEs_iff : ∀ a b : List (Enf.Err), eqEs a b = true ↔ a = b
  | [], b => by cases b <;> simp [eqEs]
  | x :: xs, b => by cases b <;> simp [eqEs, eqE_iff x, eqEs_iff xs]
end
instance : DecidableEq (Enf.Err) := fun a b => decidable_of_iff _ (eqE_iff a b)

deriving instance DecidableEq for Enf.Trigger
deriving instance DecidableEq for Enf.Held
deriving instance DecidableEq for Enf.Effect
deriving instance DecidableEq for Enf.Clause

mutual
def eqD : Enf.Deriv → Enf.Deriv → Bool
  | .leaf , b => match b with | .leaf  => true | _ => false
  | .one a0, b => match b with | .one b0 => eqD a0 b0 | _ => false
  | .all a0, b => match b with | .all b0 => eqDs a0 b0 | _ => false
  | .pick a0 a1, b => match b with | .pick b0 b1 => decide (a0 = b0) && eqD a1 b1 | _ => false
  | .ev a0 a1, b => match b with | .ev b0 b1 => decide (a0 = b0) && eqD a1 b1 | _ => false
def eqDs : List (Enf.Deriv) → List (Enf.Deriv) → Bool
  | [], b => b.isEmpty
  | x :: xs, b => match b with | y :: ys => eqD x y && eqDs xs ys | [] => false
end

mutual
theorem eqD_iff : ∀ a b : Enf.Deriv, eqD a b = true ↔ a = b
  | .leaf , b => by cases b <;> simp [eqD, and_assoc]
  | .one a0, b => by cases b <;> simp [eqD, eqD_iff a0, and_assoc]
  | .all a0, b => by cases b <;> simp [eqD, eqDs_iff a0, and_assoc]
  | .pick a0 a1, b => by cases b <;> simp [eqD, eqD_iff a1, and_assoc]
  | .ev a0 a1, b => by cases b <;> simp [eqD, eqD_iff a1, and_assoc]
theorem eqDs_iff : ∀ a b : List (Enf.Deriv), eqDs a b = true ↔ a = b
  | [], b => by cases b <;> simp [eqDs]
  | x :: xs, b => by cases b <;> simp [eqDs, eqD_iff x, eqDs_iff xs]
end
instance : DecidableEq (Enf.Deriv) := fun a b => decidable_of_iff _ (eqD_iff a b)
deriving instance DecidableEq for Enf.Verdict
deriving instance DecidableEq for Enf.AggInfo
deriving instance DecidableEq for Enf.TopInfo
deriving instance DecidableEq for Enf.Switch
deriving instance DecidableEq for Enf.LetD
deriving instance DecidableEq for Enf.LetPart
deriving instance DecidableEq for Enf.LetRecipe
deriving instance DecidableEq for Enf.Ctx
instance : DecidableEq (Span × Bool × List Enf.LetD) := inferInstance
instance : DecidableEq Enf.LetMap := inferInstanceAs (DecidableEq (List (String × Enf.LetD)))
instance : DecidableEq TVar := inferInstance
instance : DecidableEq (Option (List TVar)) := inferInstance
instance : DecidableEq Enf.TF := inferInstance
instance : DecidableEq (Option (List TVar) × Enf.TF) := inferInstance
instance : DecidableEq (Enf.LetMap × Option (List TVar) × Enf.TF) := inferInstance
instance : DecidableEq Enf.NowReplay :=
  inferInstanceAs (DecidableEq (String × (Span × Bool × List Enf.LetD) × Enf.LetMap × Option (List TVar) × Enf.TF))
deriving instance DecidableEq for Enf.St
deriving instance DecidableEq for Enf.TLet
instance : DecidableEq (Option ((Span × Bool × List Enf.LetD) × Enf.LetMap × Enf.TF × Enf.Deriv)) := inferInstance
deriving instance DecidableEq for Enf.TNFormula
deriving instance DecidableEq for EF.EventDecl
deriving instance DecidableEq for Convert.St

theorem map_inj {α β : Type} (f : α → β) (hf : ∀ a b, f a = f b → a = b) : ∀ l k : List α, l.map f = k.map f → l = k
  | [], k, h => by simpa using h.symm
  | a :: l, [], h => by simp at h
  | a :: l, b :: k, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf a b h.1, map_inj f hf l k h.2]

/-- What a hash map is, without the proof. -/
def mapKey (m : Enf.SMap) : Nat × List (List (String × List String)) :=
  (m.inner.1.size, m.inner.1.buckets.toList.map (·.toList.map fun p => (p.1, p.2)))
theorem assoc_inj : ∀ a b : Std.DHashMap.Internal.AssocList String (fun _ => List String),
    a.toList.map (fun p => (p.1, p.2)) = b.toList.map (fun p => (p.1, p.2)) → a = b
  | .nil, .nil, _ => rfl
  | .nil, .cons .., h => by simp [Std.DHashMap.Internal.AssocList.toList] at h
  | .cons .., .nil, h => by simp [Std.DHashMap.Internal.AssocList.toList] at h
  | .cons k v a, .cons k' v' b, h => by
    simp only [Std.DHashMap.Internal.AssocList.toList, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    rw [h.1.1, h.1.2, assoc_inj a b h.2]
theorem mapKey_inj {a b : Enf.SMap} (h : mapKey a = mapKey b) : a = b := by
  obtain ⟨⟨⟨n, ⟨l⟩⟩, hl⟩⟩ := a
  obtain ⟨⟨⟨m, ⟨k⟩⟩, hk⟩⟩ := b
  simp only [mapKey, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  obtain rfl : l = k := map_inj _ (fun a b h => assoc_inj a b h) _ _ h
  rfl
instance : DecidableEq Enf.SMap := fun a b => decidable_of_iff (mapKey a = mapKey b) ⟨mapKey_inj, fun h => h ▸ rfl⟩

end EnfflashVerified.New.Example
