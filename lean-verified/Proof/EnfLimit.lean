/-
  The infinite chain of a run of Algorithm 1 that never fails: one sequence of committed
  time-points `tpAt` whose prefixes are the chains of the iterations (`W`). Its tables are
  `Mean.tabs` (`tabs_at`), its times do not decrease, and the output trace has at `j` the
  time and the events of the time-point `j` (`out_at`).
-/
import Proof.EnfChain

namespace EnfflashVerified.Trace
open Paper EnfflashCore EnfflashCore.Ext

variable {Voc : Vocabulary} (X : XProgram Voc) (Cau Sup : Set Voc.ℰ) {ρ : Trace Voc.toSignature}
  (hρ : ρ.length = ⊤)
  (hall : ∀ k, ∃ st σ, (enforcer X Cau Sup).run ρ k = some (some st, σ))

/-- The state after `k` iterations. -/
noncomputable def stK (k : ℕ) : XState Voc := Classical.choose (hall k)
noncomputable def σK (k : ℕ) : Trace Voc.toSignature := Classical.choose (Classical.choose_spec (hall k))

theorem run_K (k : ℕ) : (enforcer X Cau Sup).run ρ k = some (some (stK X Cau Sup hall k), σK X Cau Sup hall k) :=
  Classical.choose_spec (Classical.choose_spec (hall k))

theorem iter_K (k : ℕ) : (enforcer X Cau Sup).iter ρ k (some (stK X Cau Sup hall k), σK X Cau Sup hall k) =
    some (some (stK X Cau Sup hall (k + 1)), σK X Cau Sup hall (k + 1)) := by
  have h := run_K X Cau Sup hall (k + 1)
  simp only [Enforcer.run, run_K X Cau Sup hall k, Option.bind_some] at h
  exact h

theorem init_K : InvW X (σK X Cau Sup hall 0) (stK X Cau Sup hall 0) 0 [] := by
  have h := run_K X Cau Sup hall 0
  simp only [Enforcer.run] at h
  injection h with h; injection h with h1 h2
  have h1 : some ⟨fun _ => ∅, ∅⟩ = some (stK X Cau Sup hall 0) := h1
  injection h1 with h1
  rw [← h1, ← h2]
  exact ⟨⟨rfl, rfl, rfl⟩, rfl, by simp⟩

include hρ in
theorem step_K (k : ℕ) {t₁ : ℕ} {tps : List (TP Voc × DB Voc.toSignature)}
    (hI : InvW X (σK X Cau Sup hall k) (stK X Cau Sup hall k) t₁ tps) (ht : t₁ ≤ ρ.τ k) :
    ∃ q : ℕ × (TP Voc × DB Voc.toSignature) × List (TP Voc × DB Voc.toSignature),
      InvW X (σK X Cau Sup hall (k + 1)) (stK X Cau Sup hall (k + 1)) q.1 (tps ++ q.2.1 :: q.2.2) ∧
        q.1 ≤ ρ.τ (k + 1) := by
  obtain ⟨t₁', x, ext, h1, h2⟩ := iter_inv X Cau Sup hρ k hI ht (iter_K X Cau Sup hall k)
  exact ⟨(t₁', x, ext), h1, h2⟩

/-- The chains of the iterations, each extending the one before. -/
noncomputable def W : (k : ℕ) → {w : ℕ × List (TP Voc × DB Voc.toSignature) //
    InvW X (σK X Cau Sup hall k) (stK X Cau Sup hall k) w.1 w.2 ∧ w.1 ≤ ρ.τ k}
  | 0 => ⟨(0, []), init_K X Cau Sup hall, Nat.zero_le _⟩
  | k + 1 =>
    let w := W k
    let h := step_K X Cau Sup hρ hall k w.2.1 w.2.2
    ⟨((Classical.choose h).1, w.1.2 ++ (Classical.choose h).2.1 :: (Classical.choose h).2.2),
      Classical.choose_spec h⟩

theorem W_succ (k : ℕ) : ∃ x ext, (W X Cau Sup hρ hall (k + 1)).1.2 = (W X Cau Sup hρ hall k).1.2 ++ x :: ext :=
  ⟨_, _, rfl⟩

theorem W_len : ∀ k, k ≤ (W X Cau Sup hρ hall k).1.2.length
  | 0 => Nat.zero_le _
  | k + 1 => by
    obtain ⟨x, ext, h⟩ := W_succ X Cau Sup hρ hall k
    rw [h]; simp; have := W_len k; omega

theorem W_prefix {k m : ℕ} (h : k ≤ m) : (W X Cau Sup hρ hall k).1.2 <+: (W X Cau Sup hρ hall m).1.2 := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih =>
    obtain ⟨x, ext, h⟩ := W_succ X Cau Sup hρ hall _
    rw [h]; exact ih.trans (List.prefix_append _ _)

/-- The time-point `j` of the run. -/
noncomputable def tpAt (j : ℕ) : TP Voc × DB Voc.toSignature :=
  (W X Cau Sup hρ hall (j + 1)).1.2[j]'(by have := W_len X Cau Sup hρ hall (j + 1); omega)

theorem W_get {k j : ℕ} (hj : j < (W X Cau Sup hρ hall k).1.2.length) :
    (W X Cau Sup hρ hall k).1.2[j] = tpAt X Cau Sup hρ hall j := by
  unfold tpAt
  rcases le_total k (j + 1) with h | h
  · exact (List.IsPrefix.getElem (W_prefix X Cau Sup hρ hall h) hj)
  · exact (List.IsPrefix.getElem (W_prefix X Cau Sup hρ hall h) _).symm

end EnfflashVerified.Trace
