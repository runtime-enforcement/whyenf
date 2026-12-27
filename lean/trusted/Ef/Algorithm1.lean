/-
  **Enforcers and Algorithm 1** (§2.3 of the paper). Appending a time-point is partial
  (`Trace.snoc?`), so the algorithm is too (`Option`).
-/
import trusted.Ef.Traces

namespace Paper

variable (Sig : Signature)

/-- `𝔻𝔹_E ≔ {D ∈ 𝔻𝔹 ∣ ∀ (e, d̄) ∈ D. e ∈ E}`. -/
def DBOf (E : Set Sig.ℰ) : Set (DB Sig) := {D | ∀ ev ∈ D, ev.e ∈ E}

namespace Trace
variable {Sig}

/-- The empty trace `ε`. -/
def empty : Trace Sig where
  seq := .fin []
  finite := by simp [Seq.get?]
  mono := by simp [Seq.get?]
  progress := by simp [Seq.length]

/-- `|σ|` as a natural number, for finite `σ`. -/
def len (σ : Trace Sig) : ℕ := σ.length.toNat

open Classical in
/-- `σ · (τ, D)`: the trace that is `σ` followed by `(τ, D)`, if `σ` is finite and there is one.
    (There is at most one, and one exists if `D` is finite and `τ` is not before the end of `σ`:
    `snoc?_unique` and `snoc?_isSome` in the proofs.) -/
noncomputable def snoc? (σ : Trace Sig) (τ : ℕ) (D : DB Sig) : Option (Trace Sig) :=
  if h : ∃ σ' : Trace Sig, ∃ l, σ.seq = .fin l ∧ σ'.seq = .fin (l ++ [(τ, D)]) then some h.choose else none

end Trace

variable {Sig}

/-- A proactive enforcer `ℰ = (𝒮, s₀, μ, ν)` for the fixed sets
    `ℂ ⊆ ℰ` of causable and `𝕊 ⊆ ℰ` of suppressable event names:
    `μ : 𝒮 × 𝒯 × ℕ × 𝔻𝔹 → 𝒮 × 𝔻𝔹_ℂ × 𝔻𝔹_𝕊` and
    `ν : 𝒮 × 𝒯 × ℕ → 𝒮 × (𝔻𝔹_ℂ ∪ {⊥})` (`⊥` is `none`). -/
structure Enforcer (Sig : Signature) (Cau Sup : Set Sig.ℰ) where
  𝒮 : Type
  s₀ : 𝒮
  μ : 𝒮 → Trace Sig → ℕ → DB Sig → 𝒮 × DBOf Sig Cau × DBOf Sig Sup
  ν : 𝒮 → Trace Sig → ℕ → 𝒮 × Option (DBOf Sig Cau)

namespace Enforcer

variable {Cau Sup : Set Sig.ℰ} (E : Enforcer Sig Cau Sup)

/-- Lines 5 and 6: `for t ∈ {τ_i, …, τ_{i+1} − 1}: (s, C') ← ν(s, σ, t);
    if C' ≠ ⊥ then σ ← σ · (t, C')`. -/
noncomputable def proLoop : List ℕ → E.𝒮 × Trace Sig → Option (E.𝒮 × Trace Sig)
  | [], st => some st
  | t :: ts, (s, σ) =>
    match E.ν s σ t with
    | (s', none) => proLoop ts (s', σ)
    | (s', some C') => (σ.snoc? t C'.1).bind fun σ' => proLoop ts (s', σ')

/-- `{τ_i, …, τ_{i+1} − 1}` in increasing order; empty if `i = |ρ| − 1`. -/
def proRange (ρ : Trace Sig) (i : ℕ) : List ℕ :=
  if ((i + 1 : ℕ) : ℕ∞) < ρ.length then List.range' (ρ.τ i) (ρ.τ (i + 1) - ρ.τ i) else []

/-- One iteration `i ∈ {0, …, |ρ| − 1}` of the outer loop of Algorithm 1:
    `(s, C, S) ← μ(s, σ, τᵢ, Dᵢ); σ ← σ · (τᵢ, (Dᵢ ∖ S) ∪ C)`, then lines 5 and 6. -/
noncomputable def iter (ρ : Trace Sig) (i : ℕ) : E.𝒮 × Trace Sig → Option (E.𝒮 × Trace Sig)
  | (s, σ) =>
    match E.μ s σ (ρ.τ i) (ρ.D i) with
    | (s', C, S) => (σ.snoc? (ρ.τ i) ((ρ.D i \ S.1) ∪ C.1)).bind fun σ' =>
        E.proLoop (proRange ρ i) (s', σ')

/-- The state of Algorithm 1 after the first `k` iterations of the outer loop,
    starting from `s ← s₀; σ ← ε`. -/
noncomputable def run (ρ : Trace Sig) : ℕ → Option (E.𝒮 × Trace Sig)
  | 0 => some (E.s₀, Trace.empty)
  | k + 1 => (run ρ k).bind (E.iter ρ k)

end Enforcer

end Paper
