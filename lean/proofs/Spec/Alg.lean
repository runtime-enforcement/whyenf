/-
  **The engine as the enforcer of Algorithm 1** (`EnforcesTraces`): for every infinite trace of events of the
  signature, whether or not it is the trace of a log, Algorithm 1 of the paper (OneEF, `runA`, `../../trusted/Spec/Enforcement.lean`) with the engine's
  `react` as `μ` and `act` as `ν` outputs only prefixes of infinite traces that satisfy the policy at every time-point.

  The theorems to read (`../../trusted/Spec/Tool.lean`) are about the tool and its log. This one is a step on the way,
  proved (`Gen.enforces_traces`, `Proof/Named/Bytes/Final.lean`). It says more
  in one respect: `tp` and `ts` are events of the input as the others, with any arguments. It says nothing of an engine that
  stops (`s ≠ .stopped →`), and the loop around the engine is written by hand here.
-/
import Spec.Loaded
import Spec.Tool
import Paper.Algorithm1

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core EnfflashCore

namespace Gen
open Named
open Draft (DB DBOf Enforcer)
open EnfflashVerified.EfNew (Trace runA)

variable {V : Type} [Vals V]

variable (M : Meaning V) (E : Finset (String × ℕ)) (H : Host V) (sg : Efc.Sig) (c : Efc.Core.Compiled)

/-- The state of the enforcer: the engine runs, or a call did not return, or it had an effect that
    the signature does not allow (which `Enforces` excludes). -/
inductive State (V : Type) where
  | running (prog : engine.Program V) (e : engine.Engine V (Row V))
  | stopped
  | illegal

/-- The number of the event `n` in the program (`numbers.get(name)`). -/
def number (c : Efc.Core.Compiled) (n : String) : Option U32 := if n ∈ c.names then u32 (c.names.idxOf n) else none

/-- The event `_tp(n)`, if the program reads it (`builtins[2]`). -/
def outTpEv (c : Efc.Core.Compiled) (n : ℕ) : List (U32 × List V) :=
  if c.builtins.2.2 then ((number c "_tp").map fun p => (p, [Vals.of (Efc.EF.domToEf (.int n))])).toList else []

/-- Each event of `C` is hidden or one of `A`. -/
def Legal (A : Set (voc M E).ℰ) (C : Set (U32 × List V)) : Prop :=
  ∀ x ∈ C, (∃ n, c.names[x.1.val]? = some n ∧ hidden n = true) ∨ ∃ ev, Is M E c ev x ∧ ev.e ∈ A

/-- The events of `C` that are not hidden, as events of `A`. -/
def visible (A : Set (voc M E).ℰ) (C : Set (U32 × List V)) : DBOf (voc M E).toSignature A :=
  ⟨{ev | ev.e ∈ A ∧ hidden ev.e.1.1 = false ∧ ∃ x ∈ C, Is M E c ev x}, fun _ h => h.1⟩

/-- What the engine gets: the events of `evs` that the program knows and, if it reads `_tp`, the
    number `n` of time-points output so far. -/
def input (n : ℕ) (evs : List (Draft.Event (voc M E).toSignature)) : Result (alloc.vec.Vec (U32 × (Row V))) := do
  let xs := evs.filterMap fun ev => (number c ev.e.1.1).map (·, ev.args)
  let rows ← (xs ++ outTpEv c n).mapM fun x : U32 × List V => do
    let row ← vecOf x.2
    .ok (x.1, row)
  vecOf rows

/-- The events in the engine's tables of effects: one set of rows for each number of an event. -/
def events (tables : List (Finset (Row V))) : Set (U32 × List V) :=
  {x | ∃ rows, tables[x.1.val]? = some rows ∧ ∃ r ∈ rows, r.val = x.2}

/-- `react` and `act` of the engine, at time `τ`, after `n` time-points of the output. -/
noncomputable def react (prog : engine.Program V) (e : engine.Engine V (Row V)) (n τ : ℕ) (evs : List (Draft.Event (voc M E).toSignature)) :
    Result (engine.Engine V (Row V)) := do
  let now ← u64Of τ
  let D ← input M E c n evs
  engine.Engine.react H.key H.row H.calls e prog H.funs now D

noncomputable def act (prog : engine.Program V) (e : engine.Engine V (Row V)) (n τ : ℕ) : Result (Bool × engine.Engine V (Row V)) := do
  let now ← u64Of τ
  let D ← input M E c n []
  engine.Engine.act H.key H.row H.calls e prog H.funs now D

open Classical in
/-- **The engine as an enforcer** `(𝒮, s₀, μ, ν)`: `μ` is `react`, `ν` is `act`. The events of a
    time-point reach the engine in any order (`ord`). If `act` inserts a time-point without visible
    events, it is in the trace here, but the tool prints the same as if it had inserted none. -/
noncomputable def enforcer (ord : ℕ → DB (voc M E).toSignature → List (Draft.Event (voc M E).toSignature)) :
    Enforcer (voc M E).toSignature (Causable M E sg) (Suppressable M E sg) where
  𝒮 := (State V)
  s₀ := match value? (create H c) with
    | some (prog, e) => .running prog e
    | none => .stopped
  μ s n τ D :=
    match s with
    | .running prog e =>
      match value? (react M E H c prog e n τ (ord n D)) with
      | some e' =>
        let C := events e'.caused.val
        let S := events e'.suppressed.val
        if Legal M E c (Causable M E sg) C ∧ Legal M E c (Suppressable M E sg) S
        then (.running prog e', visible M E c _ C, visible M E c _ S)
        else (.illegal, visible M E c _ ∅, visible M E c _ ∅)
      | none => (.stopped, visible M E c _ ∅, visible M E c _ ∅)
    | s => (s, visible M E c _ ∅, visible M E c _ ∅)
  ν s n t :=
    match s with
    | .running prog e =>
      match value? (act M E H c prog e n t) with
      | some (true, e') =>
        let C := events e'.caused.val
        if Legal M E c (Causable M E sg) C then (.running prog e', some (visible M E c _ C)) else (.illegal, none)
      | some (false, e') => (.running prog e', none)
      | none => (.stopped, none)
    | s => (s, none)

variable (V) in
/-- **The compiler and the engine enforce the policy, for every trace.** -/
def EnforcesTraces : Prop :=
  ∀ (py : Option String) (fixSince : Bool) (sg : Efc.Sig) (f : Efc.Formula) (c : Efc.Core.Compiled),
  -- the compiler accepts the policy `f` and gives `c`
  Efc.Compiles py fixSince sg f c →
  -- the tool reads from the bytes `c.tables` what `c` says of the numbers in the program
  (∃ v t, vecOf (bytes c.tables) = .ok v ∧ load.tables v.slice = .ok (some t) ∧ Same t c) ∧
  -- the functions; Lean's floats with the same bits are equal (`Float` is opaque in Lean)
  ∀ M : (Meaning V), M.Ok sg → M.Geq → ConstsOk V →
  -- the policy is a closed formula `φ`, over events `E` that include the signature's
  ∃ E : Finset (String × ℕ), (∀ n p, sg.find? n = some (.pred p) → (n, p.arity) ∈ E) ∧
  ∃ φ : UFormula (voc M E), formula M E f = some φ ∧ φ.fv = ∅ ∧
  -- the numbers by which the engine calls the user's functions
  ∃ num : Numbers, num.Of c ∧
  ∀ H : (Host V), Behaves M H c num → H.Ok →
  ∀ ord : ℕ → DB (voc M E).toSignature → List (Draft.Event (voc M E).toSignature),
    (∀ n D, D.Finite → ∀ ev, ev ∈ ord n D ↔ ev ∈ D) →
  -- every infinite input trace of events that the signature declares, with that number of arguments
  ∀ ρ : Trace (voc M E).toSignature, ρ.length = ⊤ →
    (∀ i, ∀ ev ∈ ρ.D i, ∃ p, sg.find? ev.e.1.1 = some (.pred p) ∧ p.arity = ev.e.1.2) →
  -- Algorithm 1, as long as the engine's calls return, outputs a prefix of a trace that satisfies `φ`
  -- at every time-point
  ∃ σ' : Trace (voc M E).toSignature, (∀ v i, φ.satTr σ' v i) ∧
    ∀ k, ∃ s σ, runA (enforcer M E H sg c ord) ρ k = some (s, σ) ∧ s ≠ .illegal ∧
      (s ≠ .stopped → ∀ i x, σ.seq.get? i = some x → σ'.seq.get? i = some x)

end Gen

end EnfflashVerified
