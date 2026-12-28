import Proof.New.Sharpen
import Proof.New.Pull
import Efc.Firm

/-! # Equations for the constants in the LETs keep the meaning (`firm_holds`) -/
namespace EnfflashVerified.Firm
open Draft.Formula Efc.Pol EnfflashVerified.Sharpen
variable {M : Meaning}

theorem firms_frees : ∀ (b : Bool) (φ : MFOTL), (firms b φ).frees = φ.frees := by
  intro b φ
  fun_induction firms b φ <;> simp_all [ops, zeroEq]

theorem firms_sat : ∀ (b : Bool) (φ : MFOTL) (σ : Read) (v j), (firms b φ).On M σ v j ↔ φ.On M σ v j := by
  intro b φ
  fun_induction firms b φ with
  | case1 | case2 | case3 | case4 => intros; simp [ops, zeroEq]
  | case5 | case6 | case7 => intros; exact Iff.rfl
  | case8 b h φ _ _ ih => intro σ v j; simp only [ops]; exact ih σ v j
  | case9 b φ ih => intro σ v j; simp only [ops]; exact not_congr (ih σ v j)
  | case10 b x φ ih => intro σ v j; simp only [ops]; exact exists_congr fun _ => ih σ _ j
  | case11 b i φ ih => intro σ v j; simp only [ops, ih]
  | case12 b i φ ih => intro σ v j; simp only [ops, ih]
  | case13 b zs op ts gs φ ih => intro σ v j; simp only [ops, Group, ih, firms_frees]
  | case14 b φ ψ ih1 ih2 => intro σ v j; simp only [ops]; exact and_congr (ih1 σ v j) (ih2 σ v j)
  | case15 b i φ ψ ih1 ih2 => intro σ v j; simp only [ops, ih1, ih2]
  | case16 b i φ ψ ih1 ih2 => intro σ v j; simp only [ops, ih1, ih2]
  | case17 b f xs φ ψ ih1 ih2 => intro σ v j; simp only [ops, ih1, ih2]

/-- **`firm` keeps the meaning.** -/
theorem firm_holds {φ φ' : MFOTL} (h : firm φ = some φ') : φ.fv = ∅ ∧ ∀ {σ : Trace} {v i}, φ'.sat M σ v i ↔ φ.sat M σ v i := by
  unfold firm at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
    cases h
    exact ⟨Set.eq_empty_iff_forall_notMem.2 fun x hx => by simpa [hc.1] using mem_fvL.2 hx, fun {σ v i} => firms_sat false φ σ.toRead v i⟩
  · cases h

end EnfflashVerified.Firm
