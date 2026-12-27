import Proof.New.SharpenPol
import Proof.New.Pull
import Proof.New.Choose
import Efc.Pol

/-! # The policies of the further attempts (`candidates_hold`) -/
namespace EnfflashVerified.Sharpen
variable {M : Meaning}

/-- `φ'` can stand for `φ`: if it holds at every time-point of `σ`, `φ` does. -/
def For (M : Meaning) (σ : Trace) (φ φ' : MFOTL) : Prop :=
  (φ' = φ ∨ φ.fv = ∅) ∧ ((∀ v i, φ'.sat M σ v i) → ∀ v i, φ.sat M σ v i)

theorem For.trans {σ φ ψ ω} (h1 : For M σ φ ψ) (h2 : For M σ ψ ω) : For M σ φ ω :=
  ⟨h1.1.elim (fun e => e ▸ h2.1) .inr, fun g => h1.2 (h2.2 g)⟩

theorem For.of {can n σ ψ φ'} (hσ : Named (Efc.Pol.builtins ++ can.map (·.1)) σ)
    (h : φ' ∈ (Efc.Pol.sharpen can n ψ).toList ++ (Efc.Pol.pull ψ).toList ++ [ψ]) : For M σ ψ φ' := by
  simp only [List.mem_append, Option.mem_toList, List.mem_singleton, Option.mem_def] at h
  rcases h with (h | h) | rfl
  · obtain ⟨h1, h2⟩ := sharpen_holds h hσ
    exact ⟨.inr h1, h2⟩
  · have := Pull.pull_sat h
    exact ⟨.inr this.1, fun g v i => this.2.1 (g v i)⟩
  · exact ⟨.inl rfl, id⟩

/-- **If one of the candidates holds at every time-point, the policy does**, on a trace with events of the signature, `tp`,
    `ts` and `tick`. -/
theorem candidates_hold {can T n φ φ'} (h : φ' ∈ Efc.Pol.candidates can T n φ) {σ : Trace}
    (hσ : Named (Efc.Pol.builtins ++ can.map (·.1)) σ) : φ.fv = ∅ ∧ ((∀ v i, φ'.sat M σ v i) → ∀ v i, φ.sat M σ v i) := by
  unfold Efc.Pol.candidates at h
  simp only [List.mem_eraseDups, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append (s := _ ++ _ ++ [_])] at h
  obtain ⟨h, hne⟩ := h
  have h1 : For M σ φ ((Efc.Pol.prepare φ).getD φ) := by
    rcases h1 : Efc.Pol.prepare φ with _ | ψ
    · exact ⟨.inl rfl, id⟩
    · obtain ⟨hf, h2⟩ := Lift.prepare_sat h1
      exact ⟨.inr hf, fun g v i => h2.1 (g v i)⟩
  have h2 : For M σ φ φ' := by
    rcases h with h | h
    · exact h1.trans (.of hσ h)
    · rcases h2 : Efc.Pol.choose Efc.Pol.zero can T ((Efc.Pol.prepare φ).getD φ) with _ | ω
      · simp [h2] at h
      · rw [h2, Option.map_some, Option.getD_some] at h
        obtain ⟨hf, h3⟩ := Choose.choose_holds (M := M) h2
        exact h1.trans (For.trans ⟨.inr hf, fun g v i => h3 (g v i)⟩ (.of hσ h))
  exact ⟨h2.1.resolve_left hne, h2.2⟩
end EnfflashVerified.Sharpen
#print axioms EnfflashVerified.Sharpen.candidates_hold
