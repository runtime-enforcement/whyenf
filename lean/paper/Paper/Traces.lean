/-
  §2.1 Traces (main.tex l.469–511).

  Every definition carries the paper line it transcribes.  Formalization
  choices and the remaining differences with the paper are listed in
  `NOTES.md`.
-/
import Paper.Algorithm1

namespace EnfflashVerified.EfNew.Trace
open Draft (Signature DB)

variable {Sig : Signature}

/-- The last timestamp of a finite, non-empty trace. -/
def lastTs? (σ : Trace Sig) : Option ℕ :=
  match σ.seq with
  | .fin l => l.getLast?.map Prod.fst
  | .inf _ => none

/-- Can `(τ, D)` be appended to `σ` such that the result is again a trace?
    (`σ` finite, `D` finite, `τ` not smaller than the last timestamp.) -/
def CanSnoc (σ : Trace Sig) (τ : ℕ) (D : DB Sig) : Prop :=
  (∃ l, σ.seq = .fin l) ∧ D.Finite ∧ ∀ τ' ∈ σ.lastTs?, τ' ≤ τ

/-- `σ · (τ, D)`: append one element to a finite trace (Algorithm 1, l.662/664). -/
noncomputable def snoc (σ : Trace Sig) (τ : ℕ) (D : DB Sig) (h : σ.CanSnoc τ D) : Trace Sig :=
  have hs := Classical.choose_spec h.1
  have hτ : ∀ τ' ∈ (Classical.choose h.1).getLast?.map Prod.fst, τ' ≤ τ := by
    intro τ' h'; exact h.2.2 τ' (by unfold lastTs?; rw [hs]; exact h')
  have hok : ∀ (l : List (ℕ × DB Sig)), (∀ i p, (Seq.fin l).get? i = some p → p.2.Finite) →
      (∀ i p q, (Seq.fin l).get? i = some p → (Seq.fin l).get? (i + 1) = some q → p.1 ≤ q.1) →
      (∀ τ' ∈ l.getLast?.map Prod.fst, τ' ≤ τ) →
      (∀ i p, (Seq.fin (l ++ [(τ, D)])).get? i = some p → p.2.Finite) ∧
      (∀ i p q, (Seq.fin (l ++ [(τ, D)])).get? i = some p →
        (Seq.fin (l ++ [(τ, D)])).get? (i + 1) = some q → p.1 ≤ q.1) := by
    intro l hfin hmono hτ
    have hD := h.2.1
    simp only [Seq.get?] at *
    have key : ∀ i p, (l ++ [(τ, D)])[i]? = some p →
        (i < l.length ∧ l[i]? = some p) ∨ (i = l.length ∧ p = (τ, D)) := by
      intro i p hp
      by_cases h : i < l.length
      · left; exact ⟨h, by rw [List.getElem?_append_left h] at hp; exact hp⟩
      · right
        rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at hp
        split_ifs at hp with h'
        · exact ⟨by omega, (Option.some.inj hp).symm⟩
    constructor
    · intro i p hp
      rcases key i p hp with ⟨_, h⟩ | ⟨_, rfl⟩
      · exact hfin i p h
      · exact hD
    · intro i p q hp hq
      rcases key i p hp with ⟨hi, h⟩ | ⟨hi, rfl⟩ <;> rcases key (i + 1) q hq with ⟨hi', h'⟩ | ⟨hi', rfl⟩
      · exact hmono i p q h h'
      · have hl : l.getLast? = some p := by
          rw [List.getLast?_eq_getElem?, show l.length - 1 = i by omega]; exact h
        exact hτ p.1 (by simp [hl])
      · omega
      · omega
  have hok := hok (Classical.choose h.1) (hs ▸ σ.finite) (hs ▸ σ.mono) hτ
  { seq := .fin (Classical.choose h.1 ++ [(τ, D)])
    finite := hok.1
    mono := hok.2
    progress := fun h => absurd h (by rw [Seq.length]; exact ENat.coe_ne_top _) }

end EnfflashVerified.EfNew.Trace

namespace Paper
open Draft (Signature Vocabulary Names Term Formula Interval Str Event DB DBOf Enforcer Val)
open EnfflashVerified.EfNew (Seq Trace runA)

variable (Sig : Signature)

/-- The set of all traces `𝒯` (l.497) is the type `Trace Sig`. -/
abbrev Traces := Trace Sig

end Paper
