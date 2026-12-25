/-
  **Traces** (§2.1 of the paper). The numbers `l.…` are the lines of the paper's source.
-/
import Mathlib

namespace Paper

/-- A signature `Σ = (𝔻, ℰ, ι)` (l.471–473): a domain `𝔻`, a *finite* set of
    event names `ℰ`, and an arity function `ι : ℰ → ℕ`. -/
structure Signature where
  𝔻 : Type
  ℰ : Type
  [finE : Finite ℰ]
  ι : ℰ → ℕ

variable (Sig : Signature)

/-- An event `(e, d̄) ∈ ℰ × 𝔻^{ι(e)}` (l.472). -/
@[ext] structure Event where
  e : Sig.ℰ
  args : List Sig.𝔻
  arity : args.length = Sig.ι e

/-- `𝔻𝔹 ≔ 𝒫({(e, d̄) ∣ e ∈ ℰ, d̄ ∈ 𝔻^{ι(e)}})` (l.474). -/
abbrev DB := Set (Event Sig)

/-- `𝔻𝔹_E ≔ {D ∈ 𝔻𝔹 ∣ ∀ (e, d̄) ∈ D. e ∈ E}` (l.475). -/
def DBOf (E : Set Sig.ℰ) : Set (DB Sig) := {D | ∀ ev ∈ D, ev.e ∈ E}

/-- Finite or infinite sequences (l.493: `k ∈ ℕ ∪ {∞}`). -/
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

/-- A trace (l.492–495): a sequence `(τᵢ, Dᵢ)` of timestamps `τᵢ ∈ ℕ` and *finite*
    databases `Dᵢ ∈ 𝔻𝔹`, whose timestamps grow monotonically and progress if
    the trace is infinite: `τᵢ ≤ τᵢ₊₁` for all `i` with `i + 1 < |σ|`. -/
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

/-- The empty trace `ε` (l.497). -/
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
