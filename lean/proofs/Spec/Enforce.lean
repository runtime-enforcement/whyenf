/-
  Enforcement by an EF program of the engine (`Ext.XProgram`): Algorithm 1 of the paper
  (`Paper.Enforcer`, `../paper/Paper/Algorithm1.lean`) with the `μ` and `ν` of `Ext`, as
  `Paper.Program.enforcer` (`../paper/Paper/Compile.lean`) does with those of the paper.

  The engine adds to every time-point the rows of the relations that never change, such as
  comparisons (`inputOf` in `../engine/EnfflashCore/EngineRun.lean`), and its caller adds
  `_tp(n)` to the `n`-th time-point of the output (`Ext.XProgram.outTp`, `lean/trusted/Program/Rust/core_engine.rs`).
  Together they are `fixedEvents`; they are not events of the trace.  An inserted
  time-point (`ν`) has the events caused.
-/
import Spec.MFOTL
import Paper.Compile

namespace EnfflashVerified
open Paper EnfflashCore

variable {Voc : Vocabulary}

open Classical

/-- The rows of the relations that never change, as events, and those the caller adds to the
    time-point `n` of the output. -/
def fixedEvents (P : Ext.XProgram Voc) (n : Ext.Place) : Set (REv Voc) := {x | x.2 ∈ P.fixed x.1} ∪ P.outTp n

/-- The enforcer `(𝒮, s₀, μ, ν)` that `P` defines for the causable events `Cau` and the
    suppressable events `Sup`. It fails (`none`) if `P` does, or causes or suppresses other
    events. -/
noncomputable def enforcer (P : Ext.XProgram Voc) (Cau Sup : Set Voc.ℰ) :
    Enforcer Voc.toSignature Cau Sup where
  𝒮 := Option (Ext.XState Voc)
  s₀ := some ⟨fun _ => ∅, ∅⟩
  μ s σ τ D :=
    let fail : Option (Ext.XState Voc) × DBOf Voc.toSignature Cau × DBOf Voc.toSignature Sup :=
      (none, ⟨∅, fun _ h => absurd h (Set.notMem_empty _)⟩,
        ⟨∅, fun _ h => absurd h (Set.notMem_empty _)⟩)
    match s with
    | none => fail
    | some st =>
      match Ext.mu P st σ.len τ (Paper.Event.raw '' D ∪ fixedEvents P (false, σ.len, τ)) with
      | some (st', C, S) =>
        if h : REv.InDB C Cau ∧ REv.InDB S Sup then
          (some st', ⟨REv.toDB C, fun _ hev => (h.1 _ hev).1⟩, ⟨REv.toDB S, fun _ hev => (h.2 _ hev).1⟩)
        else fail
      | none => fail
  ν s σ τ :=
    match s with
    | none => (none, none)
    | some st =>
      match Ext.nu P st σ.len τ (fixedEvents P (true, σ.len, τ)) with
      | some (st', none) => (some st', none)
      | some (st', some (C, _)) =>
        if h : REv.InDB C Cau then (some st', some ⟨REv.toDB C, fun _ hev => (h _ hev).1⟩)
        else (none, none)
      | none => (none, none)

/-- `P` is a sound enforcer of the closed formula `φ` on the input traces `Adm`: on every
    such infinite input, Algorithm 1 never fails, and its output satisfies `φ`
    at every time-point (`Paper.Program.SoundEnforcer`, for `□φ`). -/
def SoundEnforcer (P : Ext.XProgram Voc) (Cau Sup : Set Voc.ℰ)
    (Adm : Trace Voc.toSignature → Prop) (φ : UFormula Voc) : Prop :=
  φ.fv = ∅ → ∀ σ : Trace Voc.toSignature, σ.length = ⊤ → Adm σ →
    (∀ k st, (enforcer P Cau Sup).run σ k = some st → st.1.isSome) ∧
    ∃ σ', (enforcer P Cau Sup).out σ = some σ' ∧ ∀ i, φ.satTr σ' Val.empty i

end EnfflashVerified
