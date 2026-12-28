/-
  **The ideal enforcer** (`ideal`): Algorithm 1 over the named vocabulary, with the `μ` and `ν` of
  the program `X` over numbers.  It stands between the engine as an enforcer
  (`OnLoaded.enforcer`, `Spec/OnLoaded.lean`), which it equals as long as the engine's calls return,
  and the enforcer of `X` over numbers (`EnfflashVerified.enforcer`, `Spec/Enforce.lean`).
-/
import Spec.OnLoaded
import Proof.Named.Rename
import Proof.AlgRun

namespace EnfflashVerified.Gen.OnLoaded
open Draft (Vocabulary Signature DB DBOf REv InDB shown Enforcer Str)
open EnfflashVerified.EfNew (Trace Seq runA proLoop proRange iter)
open Named Aeneas Aeneas.Std enfflash_core EnfflashCore
open Classical

variable {V : Type} [Vals V]

section
variable (M : Meaning V) (E : Finset (String × ℕ)) (sg : Efc.Sig) (l : Efc.Core.Loaded)

/-- The events of `D` that the program has, by number. -/
def numD (D : DB (voc M E).toSignature) : Set (U32 × List V) := {x | ∃ ev ∈ D, Is M E l ev x}

/-- Algorithm 1 with the `μ` and `ν` of `X` (`none`: `X` fails, or has an effect on other events). -/
noncomputable def ideal {S : Sem V} (X : Ext.XProgram S.voc) (Cau Sup : Set U32) :
    Enforcer (voc M E).toSignature (Causable M E sg) (Suppressable M E sg) where
  𝒮 := Option (Ext.XState S.voc)
  s₀ := some ⟨fun _ => ∅, ∅⟩
  μ s n τ D :=
    match s with
    | none => (none, visible M E l _ ∅, visible M E l _ ∅)
    | some st =>
      match Ext.mu X st n τ (numD M E l D ∪ fixedEvents X (false, n, τ)) with
      | some (st', C, N) =>
        if InDB ∅ Cau C ∧ InDB ∅ Sup N then (some st', visible M E l _ C, visible M E l _ N)
        else (none, visible M E l _ ∅, visible M E l _ ∅)
      | none => (none, visible M E l _ ∅, visible M E l _ ∅)
  ν s n τ :=
    match s with
    | none => (none, none)
    | some st =>
      match Ext.nu X st n τ (fixedEvents X (true, n, τ)) with
      | some (st', none) => (some st', none)
      | some (st', some (C, _)) => if InDB ∅ Cau C then (some st', some (visible M E l _ C)) else (none, none)
      | none => (none, none)

/-- `ρN` is `ρ` by numbers, without the events that the program does not have. -/
def IsNum {S : Sem V} (ρ : Trace (voc M E).toSignature) (ρN : Trace S.voc.toSignature) : Prop :=
  ρN.length = ⊤ ∧ ρN.τ = ρ.τ ∧ ∀ i, raw '' ρN.D i = numD M E l (ρ.D i)

end

end EnfflashVerified.Gen.OnLoaded
