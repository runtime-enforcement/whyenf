/-
  **EF: the enforcer of a program** (§5 of OneEF) and the paper's instance (§6). Enforcers in general are in
  `../Spec/Enforcement.lean`.
  The text is the approved one (OneEF), cut by whole lines (alice/one/layout.py); see OneEF for the departures.
-/
import trusted.Ef.Algorithm2
import trusted.Spec.Enforcement

noncomputable section
namespace Draft

/-! # §5 The enforcer of a program (§2.3 of the paper) -/
section Enf
variable {V : Vocabulary}

/-- `A ∈ 𝔻𝔹_E` up to the names `H`: every element with a name outside `H` is an event (right arity) with name in `E`. -/
def InDB (H E : Set V.ℰ) (A : Set (REv V)) : Prop := ∀ x ∈ A, x.1 ∉ H → x.1 ∈ E ∧ x.2.length = V.ι x.1

/-- The events of `C` with a name outside `H`, as a database over `E`.
    DEPARTURE (E9): events with a name in `H` are left out of the output. The tool's programs cause their own obligation
    events `Cau_…` and `Sup_…`, which its output leaves out; the paper hides nothing (`H = ∅`). Any other event outside `E`
    makes the enforcer fail, as in the paper's Lean. -/
def shown (H E : Set V.ℰ) (C : Set (REv V)) (h : InDB H E C) : DBOf V.toSignature E :=
  ⟨{ev | ev.e ∉ H ∧ (ev.e, ev.args) ∈ C}, fun _ hev => (h _ hev.2 hev.1).1⟩

open Classical in
/-- The enforcer of `P`, hiding the names `H` (the state `none`: a `fixpoint` section has not ended, or an event outside
    `ℂ`/`𝕊` and `H` was caused or suppressed). -/
noncomputable def Program.enforcer (P : Program V.toNames) (TP : ℕ → Set (REv V)) (H Cau Sup : Set V.ℰ) :
    Enforcer V.toSignature Cau Sup where
  𝒮 := Option (EState V)
  s₀ := some ⟨fun _ => ∅, fun _ => ∅, ∅⟩
  μ st n τ D :=
    let fail : Option (EState V) × DBOf V.toSignature Cau × DBOf V.toSignature Sup :=
      (none, ⟨∅, fun _ h => absurd h (Set.notMem_empty _)⟩, ⟨∅, fun _ h => absurd h (Set.notMem_empty _)⟩)
    match st.bind (mu P TP · n τ ((fun ev => (ev.e, ev.args)) '' D)) with
    | some (st, C, S) => if h : InDB H Cau C ∧ InDB H Sup S then (some st, shown H Cau C h.1, shown H Sup S h.2) else fail
    | none => fail
  ν st n τ := match st.bind (nu P TP · n τ) with
    | some (st, none) => (some st, none)
    | some (st, some C) => if h : InDB H Cau C then (some st, some (shown H Cau C h)) else (none, none)
    | none => (none, none)

end Enf

/-! # §6 The two instances -/

/-- **The paper**: any vocabulary whose constants are its values (`𝕂 = 𝔻`, `val = id`), and no time-point events. -/
def noTP {V : Vocabulary} : ℕ → Set (REv V) := fun _ => ∅

/- **The tool**: `Meaning.voc` of `Spec/Tool.lean` (names are strings, values are the engine's); its `_tp` events are
    in the statement for `.ef` files. -/

end Draft

end
