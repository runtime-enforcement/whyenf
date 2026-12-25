/-
  **What the meaning of a formula reads of its names** (`items`): the events with their numbers of
  arguments, the lets with their numbers of parameters, the functions and operators.  (The second
  argument of `pred'`, which has no part in the meaning, is left out.)  α-equivalent formulas have
  the same (`alpha_items`), so the formula given and its typed copy have (`front_items`), and they
  are among the names and uses that the compiler's checks go through.
-/
import Efc.Rename
import Efc.Normalize
import Mathlib.Data.Nat.Notation

namespace EnfflashVerified.Named
open Efc

inductive Item where
  | ev (e : String) (n : ℕ)
  | letd (e : String) (n : ℕ)
  | use (u : Use)

mutual
def items {ν ι : Type} : F ν ι → List Item
  | .mk f _ => itemsF f
def itemsF {ν ι : Type} : Form ν ι → List Item
  | .TT | .FF => []
  | .eqConst t _ => (Term.uses t).map .use
  | .pred e ts | .pred' e ts _ => .ev e ts.length :: (Term.usesL ts).map .use
  | .flet e _ ps f g | .flet' e _ ps f g => .letd e ps.length :: (items f ++ items g)
  | .agg _ op t _ f => .use (.agg op) :: ((Term.uses t).map .use ++ items f)
  | .top ys op ts _ f => .use (.top op ts.length ys.length) :: ((Term.usesL ts).map .use ++ items f)
  | .neg f | .prev _ f | .next _ f | .once _ f | .eventually _ f | .historically _ f
  | .always _ f | .type f _ | .label _ f | .exists _ f | .forall _ f => items f
  | .and _ fs | .or _ fs => itemsL fs
  | .imp _ f g | .since _ _ f g | .until _ _ f g => items f ++ items g
def itemsL {ν ι : Type} : List (F ν ι) → List Item
  | [] => []
  | f :: fs => items f ++ itemsL fs
end

section
variable {ν : Type} [VarLike ν]

mutual
theorem alpha_uses (env : List (ν × ν)) : ∀ (t t' : Term ν), Term.alpha env t t' = true → Term.uses t = Term.uses t'
  | .var _, t', h => by cases t' <;> simp [Term.alpha] at h <;> rfl
  | .const _, t', h => by cases t' <;> simp [Term.alpha] at h <;> rfl
  | .app f ts, t', h => by
    cases t' <;> simp only [Term.alpha, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [Term.uses, (alpha_usesL env ts _ h).1]
theorem alpha_usesL (env : List (ν × ν)) : ∀ (ts ts' : List (Term ν)), Term.alphaList env ts ts' = true →
    Term.usesL ts = Term.usesL ts' ∧ ts.length = ts'.length
  | [], ts', h => by cases ts' <;> simp [Term.alphaList] at h <;> exact ⟨rfl, rfl⟩
  | t :: ts, ts', h => by
    cases ts' <;> simp only [Term.alphaList, Bool.false_eq_true, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := alpha_usesL env ts _ h.2
    simp only [Term.usesL, alpha_uses env t _ h.1, h1, List.length_cons, h2, and_self]
end

mutual
theorem alpha_itemsF : ∀ (env : List (ν × ν)) (f g : Form ν Unit), Form.alpha env f g = true → itemsF f = itemsF g
  | env, .TT, g, h | env, .FF, g, h => by cases g <;> simp [Form.alpha] at h <;> rfl
  | env, .eqConst t d, g, h => by
    cases g <;> simp only [Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [itemsF, alpha_uses env t _ h.1]
  | env, .pred p ts, g, h | env, .pred' p ts _, g, h => by
    cases g <;> simp only [Form.alpha, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := alpha_usesL env ts _ h
    simp only [itemsF, h1, h2]
  | env, .flet n ty vs a b, g, h | env, .flet' n ty vs a b, g, h => by
    cases g <;> simp only [Form.alpha, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, hl⟩, -⟩, -⟩, -⟩, -⟩, ha⟩, hb⟩ := h
    simp only [List.length_map] at hl
    simp only [itemsF, alpha_items _ a _ ha, alpha_items _ b _ hb, hl]
  | env, .agg y op t gs a, g, h => by
    cases g <;> simp only [Form.alpha, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, ht⟩, ha⟩ := h
    simp only [itemsF, alpha_uses _ t _ ht, alpha_items _ a _ ha]
  | env, .top ys op ts gs a, g, h => by
    cases g <;> simp only [Form.alpha, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, hy⟩, -⟩, -⟩, -⟩, -⟩, -⟩, ht⟩, ha⟩ := h
    simp only [pairsRel, Bool.and_eq_true, beq_iff_eq] at hy
    obtain ⟨h1, h2⟩ := alpha_usesL _ ts _ ht
    simp only [itemsF, h1, h2, hy.1, alpha_items _ a _ ha]
  | env, .neg a, g, h | env, .type a _, g, h | env, .label _ a, g, h => by
    cases g <;> simp only [Form.alpha, Bool.false_eq_true] at h
    simp only [itemsF, alpha_items _ a _ h]
  | env, .exists x a, g, h | env, .forall x a, g, h => by
    cases g <;> simp only [Form.alpha, Bool.false_eq_true] at h
    simp only [itemsF, alpha_items _ a _ h]
  | env, .and _ fs, g, h | env, .or _ fs, g, h => by
    cases g <;> simp only [Form.alpha, Bool.false_eq_true] at h
    simp only [itemsF, alpha_itemsL _ fs _ h]
  | env, .imp _ a b, g, h => by
    cases g <;> simp only [Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [itemsF, alpha_items _ a _ h.1, alpha_items _ b _ h.2]
  | env, .prev i a, g, h | env, .next i a, g, h | env, .once i a, g, h | env, .eventually i a, g, h
  | env, .historically i a, g, h | env, .always i a, g, h => by
    cases g <;> simp only [Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [itemsF, alpha_items _ a _ h.2]
  | env, .since _ i a b, g, h | env, .until _ i a b, g, h => by
    cases g <;> simp only [Form.alpha, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [itemsF, alpha_items _ a _ h.1.2, alpha_items _ b _ h.2]
theorem alpha_items : ∀ (env : List (ν × ν)) (f g : F ν Unit), F.alpha env f g = true → items f = items g
  | env, .mk f _, .mk g _, h => by simp only [items]; exact alpha_itemsF env f g h
theorem alpha_itemsL : ∀ (env : List (ν × ν)) (fs gs : List (F ν Unit)), F.alphaList env fs gs = true → itemsL fs = itemsL gs
  | env, [], gs, h => by cases gs <;> simp [F.alphaList] at h; rfl
  | env, f :: fs, gs, h => by
    cases gs <;> simp only [F.alphaList, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [itemsL, alpha_items env f _ h.1, alpha_itemsL env fs _ h.2]
end
end

section
variable {ν μ ι : Type} (r : ν → μ)

mutual
theorem uses_mapV : ∀ t : Term ν, Term.uses (Term.mapV r t) = Term.uses t
  | .var _ | .const _ => rfl
  | .app f ts => by simp only [Term.mapV, Term.uses, (usesL_mapV ts).1]
theorem usesL_mapV : ∀ ts : List (Term ν), Term.usesL (Term.mapVList r ts) = Term.usesL ts ∧
    (Term.mapVList r ts).length = ts.length
  | [] => ⟨rfl, rfl⟩
  | t :: ts => by simp only [Term.mapVList, Term.usesL, uses_mapV t, usesL_mapV ts, List.length_cons, and_self]
end

mutual
theorem itemsF_mapV : ∀ f : Form ν ι, itemsF (Form.mapV r f) = itemsF f
  | .TT | .FF => rfl
  | .eqConst t _ => by simp only [Form.mapV, itemsF, uses_mapV r t]
  | .pred _ ts | .pred' _ ts _ => by simp only [Form.mapV, itemsF, usesL_mapV r ts]
  | .flet _ _ _ a b | .flet' _ _ _ a b => by simp only [Form.mapV, itemsF, items_mapV a, items_mapV b, List.length_map]
  | .agg _ _ t _ a => by simp only [Form.mapV, itemsF, uses_mapV r t, items_mapV a]
  | .top _ _ ts _ a => by simp only [Form.mapV, itemsF, usesL_mapV r ts, items_mapV a, List.length_map]
  | .neg a | .prev _ a | .next _ a | .once _ a | .eventually _ a | .historically _ a
  | .always _ a | .type a _ | .label _ a | .exists _ a | .forall _ a => by simp only [Form.mapV, itemsF, items_mapV a]
  | .and _ fs | .or _ fs => by simp only [Form.mapV, itemsF, itemsL_mapV fs]
  | .imp _ a b | .since _ _ a b | .until _ _ a b => by simp only [Form.mapV, itemsF, items_mapV a, items_mapV b]
theorem items_mapV : ∀ f : F ν ι, items (F.mapV r f) = items f
  | .mk f _ => by simp only [F.mapV, items, itemsF_mapV f]
theorem itemsL_mapV : ∀ fs : List (F ν ι), itemsL (F.mapVList r fs) = itemsL fs
  | [] => rfl
  | f :: fs => by simp only [F.mapVList, itemsL, items_mapV f, itemsL_mapV fs]
end
end

/-- The formula given and its typed copy have the same. -/
theorem front_items {f : Formula} {f0 : TyFormula} (h : frontOk f f0 = true) : items f = items f0 := by
  rw [alpha_items [] f (erase f0) h]; exact items_mapV _ f0

/-- The names, lets and uses that the checks go through have the item. -/
def Known (ns : List String) (ls : List (String × ℕ)) (us : List Use) : Item → Prop
  | .ev e _ => e ∈ ns
  | .letd e n => e ∈ ns ∧ (e, n) ∈ ls
  | .use u => u ∈ us

theorem Known.mono {ns ns' ls ls' us us'} (h1 : ns ⊆ ns') (h2 : ls ⊆ ls') (h3 : us ⊆ us') {i : Item}
    (h : Known ns ls us i) : Known ns' ls' us' i := by
  cases i with
  | ev => exact h1 h
  | letd => exact ⟨h1 h.1, h2 h.2⟩
  | use => exact h3 h

mutual
theorem itemsF_known {ν ι : Type} : ∀ (f : Form ν ι), ∀ i ∈ itemsF f, Known (formNames f) (Form.letArs f) (Form.uses f) i
  | .TT, i, h | .FF, i, h => by simp [itemsF] at h
  | .eqConst t _, i, h => by
    simp only [itemsF, List.mem_map] at h
    obtain ⟨u, hu, rfl⟩ := h; simpa [Known, Form.uses] using hu
  | .pred e ts, i, h | .pred' e ts _, i, h => by
    simp only [itemsF, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨u, hu, rfl⟩
    · simp [Known, formNames]
    · simp [Known, Form.uses, hu]
  | .flet e _ ps a b, i, h | .flet' e _ ps a b, i, h => by
    simp only [itemsF, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · simp [Known, formNames, Form.letArs]
    · exact (items_known a i h).mono (fun _ h => by simp [formNames, h]) (fun _ h => by simp [Form.letArs, h])
        (fun _ h => by simp [Form.uses, h])
    · exact (items_known b i h).mono (fun _ h => by simp [formNames, h]) (fun _ h => by simp [Form.letArs, h])
        (fun _ h => by simp [Form.uses, h])
  | .agg _ op t _ a, i, h => by
    simp only [itemsF, List.mem_cons, List.mem_append, List.mem_map] at h
    rcases h with rfl | ⟨u, hu, rfl⟩ | h
    · simp [Known, Form.uses]
    · simp [Known, Form.uses, hu]
    · exact (items_known a i h).mono (fun _ h => by simp [formNames, h]) (fun _ h => by simp [Form.letArs, h])
        (fun _ h => by simp [Form.uses, h])
  | .top _ op ts _ a, i, h => by
    simp only [itemsF, List.mem_cons, List.mem_append, List.mem_map] at h
    rcases h with rfl | ⟨u, hu, rfl⟩ | h
    · simp [Known, Form.uses]
    · simp [Known, Form.uses, hu]
    · exact (items_known a i h).mono (fun _ h => by simp [formNames, h]) (fun _ h => by simp [Form.letArs, h])
        (fun _ h => by simp [Form.uses, h])
  | .neg a, i, h | .prev _ a, i, h | .next _ a, i, h | .once _ a, i, h | .eventually _ a, i, h
  | .historically _ a, i, h | .always _ a, i, h | .type a _, i, h | .label _ a, i, h | .exists _ a, i, h
  | .forall _ a, i, h => by
    simp only [itemsF] at h
    simpa only [formNames, Form.letArs, Form.uses] using items_known a i h
  | .and _ fs, i, h | .or _ fs, i, h => by
    simp only [itemsF] at h
    simpa only [formNames, Form.letArs, Form.uses] using itemsL_known fs i h
  | .imp _ a b, i, h | .since _ _ a b, i, h | .until _ _ a b, i, h => by
    simp only [itemsF, List.mem_append] at h
    rcases h with h | h
    · exact (items_known a i h).mono (fun _ h => by simp [formNames, h]) (fun _ h => by simp [Form.letArs, h])
        (fun _ h => by simp [Form.uses, h])
    · exact (items_known b i h).mono (fun _ h => by simp [formNames, h]) (fun _ h => by simp [Form.letArs, h])
        (fun _ h => by simp [Form.uses, h])
theorem items_known {ν ι : Type} : ∀ (f : F ν ι), ∀ i ∈ items f, Known (fNames f) (F.letArs f) (F.uses f) i
  | .mk f _, i, h => by simpa only [fNames, F.letArs, F.uses] using itemsF_known f i (by simpa only [items] using h)
theorem itemsL_known {ν ι : Type} : ∀ (fs : List (F ν ι)), ∀ i ∈ itemsL fs, Known (fNamesL fs) (F.letArsL fs) (F.usesL fs) i
  | [], i, h => by simp [itemsL] at h
  | f :: fs, i, h => by
    simp only [itemsL, List.mem_append] at h
    rcases h with h | h
    · exact (items_known f i h).mono (fun _ h => by simp [fNamesL, h]) (fun _ h => by simp [F.letArsL, h])
        (fun _ h => by simp [F.usesL, h])
    · exact (itemsL_known fs i h).mono (fun _ h => by simp [fNamesL, h]) (fun _ h => by simp [F.letArsL, h])
        (fun _ h => by simp [F.usesL, h])
end

end EnfflashVerified.Named
