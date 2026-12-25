/-
  **Traces** (§2.1 of the paper). Two differences are noted below: databases are finite, and the
  domain may be empty.
-/
import Mathlib

namespace Paper

/-- A signature `Σ = (𝔻, ℰ, ι)`: a domain `𝔻` (not empty in the paper), a *finite* set of
    event names `ℰ`, and an arity function `ι : ℰ → ℕ`. -/
structure Signature where
  𝔻 : Type
  ℰ : Type
  [finE : Finite ℰ]
  ι : ℰ → ℕ

variable (Sig : Signature)

/-- An event `(e, d̄)` with `e ∈ ℰ` and `d̄ ∈ 𝔻^{ι(e)}`. -/
@[ext] structure Event where
  e : Sig.ℰ
  args : List Sig.𝔻
  arity : args.length = Sig.ι e

/-- `𝔻𝔹 ≔ 𝒫({(e, d̄) ∣ e ∈ ℰ, d̄ ∈ 𝔻^{ι(e)}})`. -/
abbrev DB := Set (Event Sig)

/-- `𝔻𝔹_E ≔ {D ∈ 𝔻𝔹 ∣ ∀ (e, d̄) ∈ D. e ∈ E}`. -/
def DBOf (E : Set Sig.ℰ) : Set (DB Sig) := {D | ∀ ev ∈ D, ev.e ∈ E}

/-- Finite or infinite sequences (of length `k ∈ ℕ ∪ {∞}`). -/
inductive Seq (α : Type) where
  | fin : List α → Seq α
  | inf : (ℕ → α) → Seq α

namespace Seq
variable {α : Type}

/-- `|σ|`. -/
def length : Seq α → ℕ∞
  | fin l => l.length
  | inf _ => ⊤

/-- The `i`-th element, if `i < |σ|`. -/
def get? : Seq α → ℕ → Option α
  | fin l, i => l[i]?
  | inf s, i => some (s i)

end Seq

/-- A trace: a sequence `(τᵢ, Dᵢ)` of timestamps `τᵢ ∈ ℕ` and databases `Dᵢ ∈ 𝔻𝔹`, whose timestamps grow
    monotonically (`τᵢ ≤ τᵢ₊₁` for all `i` with `i + 1 < |σ|`) and progress if the trace is infinite.
    The databases must be finite here, not in the paper. -/
structure Trace where
  seq : Seq (ℕ × DB Sig)
  finite : ∀ i p, seq.get? i = some p → p.2.Finite
  mono : ∀ i p q, seq.get? i = some p → seq.get? (i + 1) = some q → p.1 ≤ q.1
  progress : seq.length = ⊤ → ∀ τ : ℕ, ∃ i p, seq.get? i = some p ∧ τ < p.1

variable {Sig}

namespace Trace

/-- `|σ|`. -/
def length (σ : Trace Sig) : ℕ∞ := σ.seq.length

/-- `τᵢ` (junk `0` if `i ≥ |σ|`). -/
def τ (σ : Trace Sig) (i : ℕ) : ℕ := ((σ.seq.get? i).map Prod.fst).getD 0

/-- `Dᵢ` (junk `∅` if `i ≥ |σ|`). -/
def D (σ : Trace Sig) (i : ℕ) : DB Sig := ((σ.seq.get? i).map Prod.snd).getD ∅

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

end Paper
