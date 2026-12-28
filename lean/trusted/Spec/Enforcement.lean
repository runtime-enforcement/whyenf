/-
  **Enforcement**, in general (§2.1, §2.3 of the paper; nothing here is about EF): events, databases, enforcers,
  traces, and Algorithm 1 (`runA`) for an enforcer that reads `|σ|` (ℰ need not be finite).
  The text is the approved one (OneEF), cut by whole lines (alice/one/layout.py); see OneEF for the departures.
-/
import trusted.Spec.Semantics

noncomputable section
namespace Draft

section Enf
variable (Sig : Signature)

@[ext] structure Event where
  e : Sig.ℰ
  args : List Sig.𝔻
  arity : args.length = Sig.ι e

abbrev DB := Set (Event Sig)
def DBOf (E : Set Sig.ℰ) : Set (DB Sig) := {D | ∀ ev ∈ D, ev.e ∈ E}

/-- `ℰ = (𝒮, s₀, μ, ν)`. In the paper `μ` and `ν` take the trace `σ`; here they take `|σ|`, which is all that EF
    reads of `σ`. -/
structure Enforcer (Cau Sup : Set Sig.ℰ) where
  𝒮 : Type
  s₀ : 𝒮
  μ : 𝒮 → ℕ → ℕ → DB Sig → 𝒮 × DBOf Sig Cau × DBOf Sig Sup
  ν : 𝒮 → ℕ → ℕ → 𝒮 × Option (DBOf Sig Cau)
end Enf

end Draft

namespace EnfflashVerified.EfNew

/-! ## 1. Algorithm 1 (§2.1 and §2.3 of the paper; names need not be finitely many) -/

section Alg
variable {Sig : Draft.Signature}

/-- Finite or infinite sequences. -/
inductive Seq (α : Type) where
  | fin : List α → Seq α
  | inf : (ℕ → α) → Seq α

namespace Seq
variable {α : Type}
def length : Seq α → ℕ∞
  | fin l => l.length
  | inf _ => ⊤
def get? : Seq α → ℕ → Option α
  | fin l, i => l[i]?
  | inf s, i => some (s i)
end Seq

variable (Sig) in
/-- A trace: timestamps that grow and progress if it is infinite, with finite databases. -/
structure Trace where
  seq : Seq (ℕ × Draft.DB Sig)
  finite : ∀ i p, seq.get? i = some p → p.2.Finite
  mono : ∀ i p q, seq.get? i = some p → seq.get? (i + 1) = some q → p.1 ≤ q.1
  progress : seq.length = ⊤ → ∀ τ : ℕ, ∃ i p, seq.get? i = some p ∧ τ < p.1

namespace Trace
def length (σ : Trace Sig) : ℕ∞ := σ.seq.length
def τ (σ : Trace Sig) (i : ℕ) : ℕ := ((σ.seq.get? i).map Prod.fst).getD 0
def D (σ : Trace Sig) (i : ℕ) : Draft.DB Sig := ((σ.seq.get? i).map Prod.snd).getD ∅
def empty : Trace Sig where
  seq := .fin []
  finite := by simp [Seq.get?]
  mono := by simp [Seq.get?]
  progress := by simp [Seq.length]
def len (σ : Trace Sig) : ℕ := σ.length.toNat
open Classical in
def snoc? (σ : Trace Sig) (τ : ℕ) (D : Draft.DB Sig) : Option (Trace Sig) :=
  if h : ∃ σ' : Trace Sig, ∃ l, σ.seq = .fin l ∧ σ'.seq = .fin (l ++ [(τ, D)]) then some h.choose else none
end Trace

variable {Cau Sup : Set Sig.ℰ} (E : Draft.Enforcer Sig Cau Sup)

/-- Lines 5 and 6. -/
def proLoop : List ℕ → E.𝒮 × Trace Sig → Option (E.𝒮 × Trace Sig)
  | [], st => some st
  | t :: ts, (s, σ) =>
    match E.ν s σ.len t with
    | (s', none) => proLoop ts (s', σ)
    | (s', some C') => (σ.snoc? t C'.1).bind fun σ' => proLoop ts (s', σ')

def proRange (ρ : Trace Sig) (i : ℕ) : List ℕ :=
  if ((i + 1 : ℕ) : ℕ∞) < ρ.length then List.range' (ρ.τ i) (ρ.τ (i + 1) - ρ.τ i) else []

/-- One iteration of the outer loop. -/
def iter (ρ : Trace Sig) (i : ℕ) : E.𝒮 × Trace Sig → Option (E.𝒮 × Trace Sig)
  | (s, σ) =>
    match E.μ s σ.len (ρ.τ i) (ρ.D i) with
    | (s', C, S) => (σ.snoc? (ρ.τ i) ((ρ.D i \ S.1) ∪ C.1)).bind fun σ' => proLoop E (proRange ρ i) (s', σ')

/-- **Algorithm 1**: the state after `k` iterations of the outer loop. -/
def runA (ρ : Trace Sig) : ℕ → Option (E.𝒮 × Trace Sig)
  | 0 => some (E.s₀, Trace.empty)
  | k + 1 => (runA ρ k).bind (iter E ρ k)

end Alg

end EnfflashVerified.EfNew

end
