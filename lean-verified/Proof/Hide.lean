/-
  **Hiding events** (`hideTrace`): a trace without the events of the names `H` satisfies the same
  formulas that name none of `H` (`hide_sat`).
-/
import Proof.OutAgree

namespace EnfflashVerified
open Paper

/-- `σ` without the events whose name is in `H`. -/
noncomputable def hideTrace {Sig : Signature} (σ : Trace Sig) (H : Set Sig.ℰ) (hσ : σ.length = ⊤) : Trace Sig where
  seq := .inf fun j => (σ.τ j, {ev | ev ∈ σ.D j ∧ ev.e ∉ H})
  finite := by
    rintro j p hp
    cases hp
    refine Set.Finite.subset (s := σ.D j) ?_ fun ev h => h.1
    cases h : σ.seq.get? j with
    | none => rw [Trace.D, h]; exact Set.finite_empty
    | some p => rw [Trace.D, h]; exact σ.finite j p h
  mono := by
    rintro j p q hp hq
    cases hp; cases hq
    obtain ⟨seq, hfin, hmono, hprog⟩ := σ
    cases seq with
    | fin l => exact absurd hσ (ENat.coe_ne_top _)
    | inf s => exact hmono j (s j) (s (j + 1)) rfl rfl
  progress := by
    intro _ t
    obtain ⟨j, p, hp, ht⟩ := σ.progress hσ t
    refine ⟨j, _, rfl, ?_⟩
    show t < σ.τ j
    rw [Trace.τ, hp]; exact ht

theorem hide_spec {Sig : Signature} (σ : Trace Sig) (H : Set Sig.ℰ) (hσ : σ.length = ⊤) :
    (hideTrace σ H hσ).length = ⊤ ∧ ∀ j, (hideTrace σ H hσ).τ j = σ.τ j ∧
      (hideTrace σ H hσ).D j = {ev | ev ∈ σ.D j ∧ ev.e ∉ H} :=
  ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem hide_sat {Voc : Vocabulary} (φ : UFormula Voc) (σ : Trace Voc.toSignature) (H : Set Voc.ℰ)
    (hσ : σ.length = ⊤) (hφ : ∀ e ∈ φ.names, e ∉ H) (v : Val Voc) (i : ℕ) :
    φ.satTr (hideTrace σ H hσ) v i ↔ φ.satTr σ v i := by
  have h := sat_agree φ (hideTrace σ H hσ).toStr σ.toStr {e | e ∉ H} rfl
    (fun j ev he => ⟨fun h => h.1, fun h => ⟨h, he⟩⟩) hφ v i
  exact ⟨fun hs => ⟨hσ, h.1 hs.2⟩, fun hs => ⟨rfl, h.2 hs.2⟩⟩

end EnfflashVerified
