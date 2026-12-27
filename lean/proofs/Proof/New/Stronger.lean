import Proof.New.SharpenPol
import Proof.New.Pull
import Proof.New.Simple
import Efc.Pol

/-! # The policy of the second attempt (`stronger_holds`) -/
namespace EnfflashVerified.Sharpen
variable {M : Meaning}

theorem sharpen_pull {can n ψ φ'} (h : (Efc.Pol.sharpen can n ψ).or (Efc.Pol.pull ψ) = some φ') {σ : Trace}
    (hσ : Named (Efc.Pol.builtins ++ can.map (·.1)) σ) : ψ.fv = ∅ ∧ ((∀ v i, φ'.sat M σ v i) → ∀ v i, ψ.sat M σ v i) := by
  rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
  · exact sharpen_holds h hσ
  · have := Pull.pull_sat h
    exact ⟨this.1, fun g v i => this.2.1 (g v i)⟩

/-- **If the new policy holds at every time-point, the old one does**, on a trace with events of the signature, `tp`, `ts` and `tick`. -/
theorem stronger_holds {can n φ φ'} (h : Efc.Pol.stronger can n φ = some φ') {σ : Trace}
    (hσ : Named (Efc.Pol.builtins ++ can.map (·.1)) σ) : φ.fv = ∅ ∧ ((∀ v i, φ'.sat M σ v i) → ∀ v i, φ.sat M σ v i) := by
  unfold Efc.Pol.stronger at h
  dsimp only at h
  rcases h1 : Efc.Pol.simple φ with _ | ψ
  · rw [h1, Option.or_none] at h
    exact sharpen_pull h hσ
  · obtain ⟨hf, h2⟩ := Simple.simple_sat h1
    rw [h1] at h
    rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
    · exact ⟨hf, fun g v i => h2.1 ((sharpen_pull h hσ).2 g v i)⟩
    · cases h
      exact ⟨hf, fun g v i => h2.1 (g v i)⟩
end EnfflashVerified.Sharpen
#print axioms EnfflashVerified.Sharpen.stronger_holds
