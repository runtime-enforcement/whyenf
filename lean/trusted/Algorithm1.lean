/-
  **Enforcers and Algorithm 1** (§2.3 of the paper, l.631–677). Appending a time-point is partial
  (`Trace.snoc?`), so the algorithm is too (`Option`).
-/
import trusted.Traces

namespace Paper

variable {Sig : Signature}

/-- A proactive enforcer `ℰ = (𝒮, s₀, μ, ν)` (l.644–651) for the fixed sets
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

/-- Line 4: `for t ∈ {τ_i, …, τ_{i+1} − 1}: (s, C') ← ν(s, σ, t);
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
    `(s, C, S) ← μ(s, σ, τᵢ, Dᵢ); σ ← σ · (τᵢ, (Dᵢ ∖ S) ∪ C)`, then line 4. -/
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
