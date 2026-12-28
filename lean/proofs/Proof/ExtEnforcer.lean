/-
  INTERNAL, like `Ext` (`../../engine/EnfflashCore/Ext.lean`), and to be removed with it: the enforcer of the program
  that the engine runs. It is Algorithm 1 (`runA`) with the `μ` and `ν` of `Ext`, as `Draft.Program.enforcer`
  (`../../trusted/Ef/Enforcer.lean`) is with those of OneEF. The end theorems are not about it.

  The engine adds to every time-point the rows of the relations that never change, such as comparisons (`inputOf` in
  `../../engine/EnfflashCore/EngineRun.lean`), and its caller adds `_tp(n)` to the `n`-th time-point of the output
  (`Ext.XProgram.outTp`). Together they are `fixedEvents`; they are not events of the trace. An inserted time-point
  (`ν`) has the events caused.
-/
import Spec.MFOTL
import Spec.Enforce

namespace EnfflashVerified
open Draft (Vocabulary REv InDB shown DBOf)
open EnfflashVerified.EfNew (Trace runA)
open EnfflashCore

variable {Voc : Vocabulary}

open Classical

/-- The rows of the relations that never change, as events, and those the caller adds to the
    time-point `n` of the output. -/
def fixedEvents (P : Ext.XProgram Voc) (n : Ext.Place) : Set (REv Voc) := {x | x.2 ∈ P.fixed x.1} ∪ P.outTp n

/-- The enforcer `(𝒮, s₀, μ, ν)` that `P` defines for the causable events `Cau` and the
    suppressable events `Sup`. It fails (`none`) if `P` does, or causes or suppresses other
    events. -/
noncomputable def enforcer (P : Ext.XProgram Voc) (Cau Sup : Set Voc.ℰ) :
    Draft.Enforcer Voc.toSignature Cau Sup where
  𝒮 := Option (Ext.XState Voc)
  s₀ := some ⟨fun _ => ∅, ∅⟩
  μ s n τ D :=
    let fail : Option (Ext.XState Voc) × DBOf Voc.toSignature Cau × DBOf Voc.toSignature Sup :=
      (none, ⟨∅, fun _ h => absurd h (Set.notMem_empty _)⟩,
        ⟨∅, fun _ h => absurd h (Set.notMem_empty _)⟩)
    match s with
    | none => fail
    | some st =>
      match Ext.mu P st n τ ((fun ev => (ev.e, ev.args)) '' D ∪ fixedEvents P (false, n, τ)) with
      | some (st', C, S) =>
        if h : InDB ∅ Cau C ∧ InDB ∅ Sup S then (some st', shown ∅ Cau C h.1, shown ∅ Sup S h.2) else fail
      | none => fail
  ν s n τ :=
    match s with
    | none => (none, none)
    | some st =>
      match Ext.nu P st n τ (fixedEvents P (true, n, τ)) with
      | some (st', none) => (some st', none)
      | some (st', some (C, _)) =>
        if h : InDB ∅ Cau C then (some st', some (shown ∅ Cau C h)) else (none, none)
      | none => (none, none)

/-- As `SoundEnforcer`, for the program that the engine runs. -/
def SoundExt (P : Ext.XProgram Voc) (Cau Sup : Set Voc.ℰ) (Adm : Trace Voc.toSignature → Prop) (φ : UFormula Voc) :
    Prop :=
  φ.fv = ∅ → ∀ σ : Trace Voc.toSignature, σ.length = ⊤ → Adm σ →
    (∀ k st, runA (enforcer P Cau Sup) σ k = some st → st.1.isSome) ∧
    ∃ σ', (enforcer P Cau Sup).out σ = some σ' ∧ ∀ v i, φ.satTr σ' v i

end EnfflashVerified
