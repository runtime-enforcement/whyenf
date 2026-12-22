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
open Paper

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

/-- **A pass that passes the check keeps the meaning.** -/
theorem pass_equiv {N : Names String V} (hinj : Function.Injective N.var) {a b : Efc.TyFormula}
    (h : Efc.passOk a b = true) {φ : UFormula S.voc} (ha : formula (liftN N) a = some φ) :
    ∃ ψ, formula (liftN N) b = some ψ ∧ Equiv φ ψ := by
  rw [formula_erase, ← formula_spec] at ha
  obtain ⟨ψ, hb, he⟩ := convert_equiv hinj h ha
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

theorem oneType {f : Efc.TyFormula} (h : Efc.oneTypeEach f = true) {x y : Efc.TVar}
    (hx : x ∈ Efc.F.allVars f) (hy : y ∈ Efc.F.allVars f) (e : x.1 = y.1) : x = y := by
  simp only [Efc.oneTypeEach, List.all_eq_true] at h
  have := h x hx y hy
  simp only [e, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at this
  exact Prod.ext e this

/-- **`pushQuants [] f` means what `f` means**, when the names of the variables of `f` have one
    type each. -/
theorem push_top {N : Names String V} (hinj : Function.Injective N.var) {f : Efc.TyFormula}
    (hone : Efc.oneTypeEach f = true) {φ : UFormula S.voc} (hf : formula (liftN N) f = some φ) :
    ∃ ψ, formula (liftN N) (Efc.pushQuants [] f) = some ψ ∧ Equiv φ ψ := by
  haveI : Nonempty S.voc.𝔻 := ⟨N.dom (.int 0)⟩
  obtain ⟨ψ, hψ, he⟩ := push_equiv (liftN N) (fun x y (e : x.1 = y.1) => by simp [liftN, e])
    {x | x ∈ Efc.F.allVars f} (fun x hx y hy e => oneType hone hx hy (hinj e)) f [] φ hf
    (by simp) (fun x hx => hx)
  exact ⟨ψ, hψ, he.symm⟩

end EnfflashVerified.Front
