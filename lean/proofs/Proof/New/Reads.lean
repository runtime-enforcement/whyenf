import Proof.New.LetMore
import Efc.Reads

/-! # A condition that is never true changes nothing (`reads_holds`) -/
namespace EnfflashVerified.Reads
open Draft.Formula Efc.Pol EnfflashVerified.Sharpen
variable {M : Meaning}

theorem twice_sat {es : List String} {t : String} {g : MFOTL} {σ : Read} {v j} : (twice es t g).On M σ v j ↔ g.On M σ v j := by
  induction es with
  | nil => exact Iff.rfl
  | cons e es ih =>
    have h : (twice (e :: es) t g).On M σ v j ↔ (((neverRead t e).On M σ v j → g.On M σ v j) ∧ (twice es t g).On M σ v j) := by
      simp only [twice, List.foldr_cons, imp, ops]; tauto
    rw [h, ih]; tauto

theorem readIn_sat {es : List String} {t : String} : ∀ (φ : MFOTL) (σ : Read) (v j), (readIn es t φ).On M σ v j ↔ φ.On M σ v j := by
  intro φ
  fun_induction readIn es t φ with
  | case1 h e xs α β ih => intro σ v j; simp only [ops]; exact ih _ v j
  | case2 h φ ψ ih1 ih2 => intro σ v j; simp only [ops]; exact and_congr (ih1 σ v j) (ih2 σ v j)
  | case3 φ ψ ih1 ih2 => intro σ v j; simp only [ops]; exact and_congr (ih1 σ v j) (ih2 σ v j)
  | case4 h φ ih => intro σ v j; simp only [ops, ih]
  | case5 => intro σ v j; exact twice_sat
  | case6 => intro σ v j; exact Iff.rfl

/-- **`reads` keeps the meaning.** -/
theorem reads_holds {φ φ' : MFOTL} (h : reads φ = some φ') :
    φ.fv = ∅ ∧ ∀ {σ : Trace} {v i}, φ'.sat M σ v i ↔ φ.sat M σ v i := by
  unfold reads at h
  simp only at h
  split at h
  · cases h
  · rename_i hc
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, List.isEmpty_iff] at hc
    cases h
    exact ⟨Set.eq_empty_iff_forall_notMem.2 fun x hx => by simpa [hc.2] using mem_fvL.2 hx,
      fun {σ v i} => readIn_sat φ σ.toRead v i⟩

#print axioms reads_holds
end EnfflashVerified.Reads
