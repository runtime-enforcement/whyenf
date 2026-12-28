/-
  Soundness of an EF program for an MFOTL formula. The enforcer is OneEF's (`Draft.Program.enforcer`,
  `../../trusted/Ef/Enforcer.lean`), run by Algorithm 1 (`runA`, `../../trusted/Spec/Enforcement.lean`): `TP n` are the events that the
  time-point `n` has besides those of the trace (the tool's `_tp(n)`), and `H` the names that the output leaves out.
  With `TP = noTP` and `H = ∅` it is the paper's (`Draft.Program.SoundEnforcer`, `../../paper/Paper/Compile.lean`, for `□φ`).
-/
import Spec.UFormula
import Paper.EFSemantics

namespace EnfflashVerified
open Draft (Vocabulary REv)
open EnfflashVerified.EfNew (Trace runA)

variable {Voc : Vocabulary}

/-- `P` is a sound enforcer of the closed formula `φ` on the input traces `Adm`: on every
    such infinite input, Algorithm 1 never fails, and its output satisfies `φ` at every time-point. -/
def SoundEnforcer (P : Draft.Program Voc.toNames) (TP : ℕ → Set (REv Voc)) (H Cau Sup : Set Voc.ℰ)
    (Adm : Trace Voc.toSignature → Prop) (φ : UFormula Voc) : Prop :=
  φ.fv = ∅ → ∀ σ : Trace Voc.toSignature, σ.length = ⊤ → Adm σ →
    (∀ k st, runA (P.enforcer TP H Cau Sup) σ k = some st → st.1.isSome) ∧
    ∃ σ', (P.enforcer TP H Cau Sup).out σ = some σ' ∧ ∀ v i, φ.satTr σ' v i

end EnfflashVerified
