/-
  **A pass that passes the check keeps the meaning** (`pass_equiv`): `passOk a b` says that `b`
  is α-equivalent to `a` without types, `pred'` and `flet'` (`F.spec`), which the translation
  ignores (`formula_spec`).  And `pushQuants [] f` means what `f` means (`push_top`), when the
  names of the variables of `f` have one type each (`oneTypeEach`).
-/
import Proof.Front.Erase
import Proof.Front.PushQuants
import Efc.Normalize

namespace EnfflashVerified.Front
open Draft (Vocabulary Term Formula Str Interval)

variable {V : Type} {S : EnfflashCore.Sem V} {ν : Type} {N : Names ν V}

mutual
theorem formula_spec : ∀ (f : Efc.F ν Unit), formula (S := S) N (Efc.F.spec f) = formula N f
  | .mk f () => form_spec f

theorem form_spec : ∀ (f : Efc.Form ν Unit), form (S := S) N (Efc.Form.spec f) = form N f
  | .TT | .FF | .eqConst .. | .pred .. | .pred' .. => by simp [Efc.Form.spec, form]
  | .flet .. | .flet' .. | .agg .. | .top .. | .neg .. | .imp .. | .exists .. | .forall ..
  | .prev .. | .next .. | .once .. | .eventually .. | .historically .. | .always .. | .since ..
  | .until .. | .type .. | .label .. => by
    simp only [Efc.Form.spec, form, formula_spec]
  | .and _ fs => by simp only [Efc.Form.spec, form]; exact conj_spec fs
  | .or _ fs => by simp only [Efc.Form.spec, form]; exact disj_spec fs

theorem conj_spec : ∀ (fs : List (Efc.F ν Unit)), conj (S := S) N (Efc.F.specList fs) = conj N fs
  | [] => rfl
  | [f] => by simp only [Efc.F.specList, conj]; exact formula_spec f
  | f :: g :: fs => by
    have := conj_spec (g :: fs)
    simp only [Efc.F.specList] at this ⊢
    simp only [conj, formula_spec, this]

theorem disj_spec : ∀ (fs : List (Efc.F ν Unit)), disj (S := S) N (Efc.F.specList fs) = disj N fs
  | [] => rfl
  | [f] => by simp only [Efc.F.specList, disj]; exact formula_spec f
  | f :: g :: fs => by
    have := disj_spec (g :: fs)
    simp only [Efc.F.specList] at this ⊢
    simp only [disj, formula_spec, this]
end

/-- The numbering of variable names is injective on `X`. -/
def VarInj (N : Names String V) (X : Set String) : Prop := ∀ x ∈ X, ∀ y ∈ X, N.var x = N.var y → x = y

/-- **A pass that passes the check keeps the meaning**, when the numbering is injective on the
    names of the variables of both formulas as the check reads them. -/
theorem pass_equiv {N : Names String V} {X : Set String} (hinj : VarInj N X) (hfl : ∀ a b : Efc.Dom, Efc.Dom.beq a b = true → N.dom a = N.dom b) {a b : Efc.TyFormula}
    (haX : ∀ x ∈ Efc.F.allVars (Efc.F.spec (Efc.erase a)), x ∈ X)
    (hbX : ∀ x ∈ Efc.F.allVars (Efc.F.spec (Efc.erase b)), x ∈ X)
    (h : Efc.passOk a b = true) {φ : UFormula S.voc} (ha : formula (liftN N) a = some φ) :
    ∃ ψ, formula (liftN N) b = some ψ ∧ Equiv φ ψ := by
  rw [formula_erase, ← formula_spec] at ha
  obtain ⟨ψ, hb, he⟩ := convert_equiv hinj hfl haX hbX h ha
  rw [formula_spec, Efc.erase, ← formula_erase] at hb
  exact ⟨ψ, hb, he⟩

/-- The equality of typed variables is lawful. -/
instance lawfulTVar : @LawfulBEq Efc.TVar Efc.VarLike.toBEq where
  eq_of_beq {a b} h := by
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
    change (a1 == b1 && a2 == b2) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]
  rfl {a} := by
    obtain ⟨a1, a2⟩ := a
    change (a1 == a1 && a2 == a2) = true
    simp

theorem typesOf_one : ∀ (xs acc : List Efc.TVar), (∀ a ∈ acc, ∀ b ∈ acc, a.1 = b.1 → a = b) →
    (Efc.typesOf acc xs).isSome = true → ∀ x ∈ acc ++ xs, ∀ y ∈ acc ++ xs, x.1 = y.1 → x = y
  | [], acc, hacc, _ => by simpa using hacc
  | x :: xs, acc, hacc, h => by
    unfold Efc.typesOf at h
    split at h
    · rename_i y hy
      obtain ⟨hy1, hy2⟩ := List.find?_eq_some_iff_append.1 hy |>.1 |> fun h1 => (⟨List.mem_of_find?_eq_some hy, h1⟩ : y ∈ acc ∧ _)
      split at h
      · rename_i hty
        have hyx : y = x := by
          have e1 : y.1 = x.1 := by simpa using hy2
          exact Prod.ext e1 (by simpa using hty)
        have ih := typesOf_one xs acc hacc h
        have hsub : ∀ z ∈ acc ++ x :: xs, z ∈ acc ++ xs := by
          intro z hz
          simp only [List.mem_append, List.mem_cons] at hz ⊢
          rcases hz with hz | rfl | hz
          · exact .inl hz
          · exact .inl (hyx ▸ hy1)
          · exact .inr hz
        exact fun a ha b hb => ih a (hsub a ha) b (hsub b hb)
      · cases h
    · rename_i hn
      have hne : ∀ a ∈ acc, a.1 ≠ x.1 := by
        intro a ha e
        have := List.find?_eq_none.1 hn a ha
        simp [e] at this
      have hacc' : ∀ a ∈ x :: acc, ∀ b ∈ x :: acc, a.1 = b.1 → a = b := by
        intro a ha b hb e
        simp only [List.mem_cons] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · rfl
        · exact absurd e.symm (hne b hb)
        · exact absurd e (hne a ha)
        · exact hacc a ha b hb e
      have ih := typesOf_one xs (x :: acc) hacc' h
      have hsub : ∀ z ∈ acc ++ x :: xs, z ∈ (x :: acc) ++ xs := by
        intro z hz
        simp only [List.mem_append, List.mem_cons] at hz ⊢
        tauto
      exact fun a ha b hb => ih a (hsub a ha) b (hsub b hb)

theorem oneType {f : Efc.TyFormula} (h : Efc.oneTypeEach f = true) {x y : Efc.TVar}
    (hx : x ∈ Efc.F.allVars f) (hy : y ∈ Efc.F.allVars f) (e : x.1 = y.1) : x = y :=
  typesOf_one _ [] (by simp) h x (by simpa using hx) y (by simpa using hy) e

/-- **`pushQuants [] f` means what `f` means**, when the names of the variables of `f` have one
    type each. -/
theorem push_top {N : Names String V} {X : Set String} (hinj : VarInj N X) {f : Efc.TyFormula}
    (hfX : ∀ x ∈ Efc.F.allVars f, x.1 ∈ X) (hone : Efc.oneTypeEach f = true) {φ : UFormula S.voc} (hf : formula (liftN N) f = some φ) :
    ∃ ψ, formula (liftN N) (Efc.pushQuants [] f) = some ψ ∧ Equiv φ ψ := by
  haveI : Nonempty S.voc.𝔻 := ⟨N.dom (.int 0)⟩
  obtain ⟨ψ, hψ, he⟩ := push_equiv (liftN N) (fun x y (e : x.1 = y.1) => by simp [liftN, e])
    {x | x ∈ Efc.F.allVars f} (fun x hx y hy e => oneType hone hx hy (hinj _ (hfX x hx) _ (hfX y hy) e)) f [] φ hf
    (by simp) (fun x hx => hx)
  exact ⟨ψ, hψ, he.symm⟩

end EnfflashVerified.Front
