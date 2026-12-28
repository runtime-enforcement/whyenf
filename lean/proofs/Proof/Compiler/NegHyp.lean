/-
  **Negative switches** (`hyp_neg`). A let `x` with a negative switch is renamed in the
  triggers: to `x_neg` where it occurs positively, to `x_pos` where negatively
  (`fixPredicateNames`). The renaming is sound on the structures where `x_neg` holds wherever
  `x` does and `x` wherever `x_pos` does (`NegP`), for the lets `G` of the compiler's
  `negLets`. `Hyp` then follows for any map whose negative switches are those of `G`, as `negOk`
  checks, since `G` has no obligation names and no renamed names.
-/
import Proof.Compiler.NoNeg
import Proof.Compiler.OblGuard

namespace EnfflashVerified
open Draft (Vocabulary Program Item Clause Interpretation Tables REv Eval Interp rows window Col Sign SecKind DKind Term Atom Filter Val EGuard EGuards GArg Label Formula Str
  WorkingSet evalList? Enforcer DB DBOf InDB shown Event repeatUntilUnchanged)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Efc Logic

variable {V : Type} {S : EnfflashCore.Sem V}

/-- `x_neg` holds where `x` does and `x` where `x_pos` does, for the lets `x ∈ G`. -/
def NegP (N : Names Efc.TVar V) (G : List String) (σ : Draft.Str S.voc) : Prop :=
  ∀ x ∈ G, ∀ ts w i,
    ((Draft.Formula.pred (N.ev x) ts).sat σ w i → (Draft.Formula.pred (N.ev (x ++ "_neg")) ts).sat σ w i) ∧
    ((Draft.Formula.pred (N.ev (x ++ "_pos")) ts).sat σ w i → (Draft.Formula.pred (N.ev x) ts).sat σ w i)

/-- The negative switches of `m` are those of lets of `G`. -/
def NegIn (m : Enf.LetMap) (G : List String) : Prop :=
  ∀ e df, AMap.find m e = some df → df.switchNeg.isSome = true → e ∈ G

/-- No let of `G` names an obligation or another let's renamed name. -/
def NegClean (G : List String) : Prop :=
  ∀ x ∈ G, EF.isPrefix x "Cau_" = false ∧ EF.isPrefix x "Sup_" = false ∧ x ++ "_pos" ∉ G ∧ x ++ "_neg" ∉ G

theorem fix_notIn {m : Enf.LetMap} {G : List String} (hG : NegIn m G) {e : String} (he : e ∉ G) (b : Bool) :
    Enf.fixPredicateNames m b e = e := by
  cases hf : AMap.find m e with
  | none => simp only [Enf.fixPredicateNames, hf]
  | some ld =>
    cases hs : ld.switchNeg with
    | none => simp only [Enf.fixPredicateNames, hf]; split <;> simp_all
    | some s => exact absurd (hG _ _ hf (by simp [hs])) he

theorem fix_cases {m : Enf.LetMap} {G : List String} (hG : NegIn m G) (b : Bool) (e : String) :
    Enf.fixPredicateNames m b e = e ∨
      (e ∈ G ∧ Enf.fixPredicateNames m b e = e ++ (if b then "_pos" else "_neg")) := by
  cases hf : AMap.find m e with
  | none => exact .inl (by simp only [Enf.fixPredicateNames, hf])
  | some ld =>
    cases hs : ld.switchNeg with
    | none => exact .inl (by simp only [Enf.fixPredicateNames, hf]; split <;> simp_all)
    | some s =>
      refine .inr ⟨hG _ _ hf (by simp [hs]), ?_⟩
      cases ld; simp only at hs; subst hs; simp only [Enf.fixPredicateNames, hf]

theorem cau_notIn {G : List String} (hc : NegClean G) (e : String) : s!"Cau_{e}" ∉ G := fun h => by
  have := (hc _ h).1
  rw [show s!"Cau_{e}" = "Cau_" ++ e by rfl, isPrefix_append] at this
  cases this

theorem sup_notIn {G : List String} (hc : NegClean G) (e : String) : s!"Sup_{e}" ∉ G := fun h => by
  have := (hc _ h).2.1
  rw [show s!"Sup_{e}" = "Sup_" ++ e by rfl, isPrefix_append] at this
  cases this

/-- **`Hyp` with negative switches**: the obligations of the lets of `m`, for a `P` under which
    the renaming of the lets `G` is sound. -/
theorem hyp_neg {P : Draft.Str S.voc → Prop} {Γ : Set (Obl S.voc)} {N : Names Efc.TVar V}
    {m : Enf.LetMap} {G : List String} (hN : DomOk N) (hP : ∀ σ, P σ → NegP (S := S) N G σ)
    (hG : NegIn m G) (hc : NegClean G)
    (hC : ∀ (e : String) df, AMap.find m e = some df → (N.ev e, N.ev s!"Cau_{e}", Sign.plus) ∈ Γ)
    (hS : ∀ (e : String) df, AMap.find m e = some df → (N.ev e, N.ev s!"Sup_{e}", Sign.minus) ∈ Γ) :
    Hyp P Γ N m where
  dom := hN
  ren σ hσ := by
    intro r ts w i
    by_cases hr : r ∈ G
    · rcases fix_cases hG false r with h0 | ⟨-, h0⟩ <;> rcases fix_cases hG true r with h1 | ⟨-, h1⟩ <;>
        simp only [h0, h1, Bool.false_eq_true, ↓reduceIte] <;> first
        | exact ⟨id, id⟩
        | exact ⟨(hP σ hσ r hr ts w i).1, id⟩
        | exact ⟨id, (hP σ hσ r hr ts w i).2⟩
        | exact hP σ hσ r hr ts w i
    · rw [fix_notIn hG hr, fix_notIn hG hr]
      exact ⟨id, id⟩
  letC := hC
  letS := hS
  fixCau e b := fix_notIn hG (cau_notIn hc e) b
  fixSup e b := fix_notIn hG (sup_notIn hc e) b
  fixIdem b e := by
    rcases fix_cases hG b e with h | ⟨he, h⟩
    · rw [h, h]
    · rw [h]
      apply fix_notIn hG
      cases b
      · exact (hc e he).2.2.2
      · exact (hc e he).2.2.1

end EnfflashVerified
