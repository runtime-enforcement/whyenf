/-
  §2.3 Enforcers (main.tex l.631–677, Algorithm 1).
-/
import Paper.MFOTL
import trusted.Algorithm1

namespace Paper

variable {Sig : Signature}

namespace Enforcer

variable {Cau Sup : Set Sig.ℰ} (E : Enforcer Sig Cau Sup)

/-! ### The output trace `ℰ(ρ)` -/

/-- For an infinite input, the outer loop does not terminate; the output trace
    is the limit of the traces `σ` built by the loop (NOTES.md, N4).  Its
    `j`-th element is the `j`-th element of `σ` after `j + 1` iterations,
    which has at least `j + 1` elements. -/
noncomputable def limitElem (ρ : Trace Sig) (hall : ∀ k, (E.run ρ k).isSome) (j : ℕ) :
    ℕ × DB Sig :=
  ((E.run ρ (j + 1)).get (hall _)).2.seq.get? j |>.getD (0, ∅)

/-- `ℰ(ρ)`: the output trace of Algorithm 1 (the `σ` of `return σ`).
    `none` if some `σ · (τ, D)` of the run is undefined.  For an
    infinite input, it is the infinite trace whose `j`-th element is
    `limitElem j` (NOTES.md, N4); such a trace always exists
    (`Enforcer.limit`, `Paper/Proof/Enforcer.lean`). -/
noncomputable def out (ρ : Trace Sig) : Option (Trace Sig) :=
  match ρ.seq with
  | .fin l => (E.run ρ l.length).map Prod.snd
  | .inf _ =>
    open Classical in
    if hall : ∀ k, (E.run ρ k).isSome then
      if h : ∃ σ : Trace Sig, σ.seq = .inf (E.limitElem ρ hall) then some h.choose else none
    else none

/-- **Soundness** (l.674–677): `ℰ` is sound w.r.t. a closed `φ` if for any
    system trace `σ ∈ 𝒯`, `∅, 0 ⊨_{ℰ(σ)} φ`.  Figure 1 gives a semantics on
    infinite traces only, so `σ` ranges over the infinite traces, and
    `ℰ(σ)` must be defined (NOTES.md, N4). -/
def Sound {Voc : Vocabulary} {Cau Sup : Set Voc.ℰ} (φ : Formula Voc) (E : Enforcer Voc.toSignature Cau Sup) : Prop :=
  φ.fv = ∅ → ∀ σ : Trace Voc.toSignature, σ.length = ⊤ →
    ∃ σ', E.out σ = some σ' ∧ φ.satTr σ' Val.empty 0

end Enforcer

end Paper
