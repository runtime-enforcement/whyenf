/-
  **The driver loop, trusted**: a model, written by hand, of the Rust code that calls the
  engine, `CoreEngine::process_one` and `CoreEngine::act` in `enfflash/src/core_engine.rs`.
  The engine's functions (`engine.Engine.new`, `react`, `act`) are the code that Aeneas
  translated from `enfflash-core`; only the loop around them is modelled here.

  What it does, as the Rust code does:
  * `now` is the largest timestamp received so far; before a time-point with timestamp `τ`,
    `act(t)` runs for every `t` from the previous `now` to `τ - 1` (the proactive steps);
  * a time-point whose events are exactly `tick()` advances time only: no `react`;
  * otherwise the events of the time-point are numbered by their name in the program's table
    of names (`numbers`, built from `names` as `from_compiled` does), events with other names
    are dropped, and `tp(i)` (`i` the index of the time-point received), `ts(now)` and
    `_tp(n)` (`n` the number of time-points output so far) are added if the program reads
    them (`l.builtins`); then `react(now, events)`;
  * `act(t)` gets `_tp(n)` if the program reads it, and outputs a time-point if it returns
    `true`.

  An output time-point is the timestamp and the database the consumer gets by applying the
  commands to what was received: `(D ∖ S) ∪ C`, with `D` the numbered events of the input with
  `tp` and `ts`, `S` the suppressed and `C` the caused events of the engine (`commands` gives
  `C ∖ D` to cause and `(S ∩ D) ∖ C` to suppress), without the events whose name is internal
  (`Cau_…`, `Sup_…`: obligations, which `commands` leaves out, `is_internal`); for `act`, `C`
  without them.

  Input events whose name is not in the program's table are dropped (`numbered`): the policy
  does not mention them, and they are not in the model's output, while the real consumer still
  sees them.

  Not modelled: `CoreEngine::finish` (the steps after the end of a finite input: the theorem is
  about infinite inputs); the counters are `i64` in Rust (unbounded here: the model is about
  runs of fewer than `2⁶³` time-points); timestamps are `u64` (the model fails on larger ones);
  `Vec`s longer than `Usize.max` (the model fails).
-/
import Spec.Final

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core enfflash_core.engine EnfflashCore

/-- A time-point as the driver receives it: a timestamp and events, by name, in order. -/
structure TimePoint where
  ts : ℕ
  events : List (String × List V)

/-- The driver's state: the engine, and the fields `now`, `received`, `output`. -/
structure Driver (R : Type) where
  engine : engine.Engine V R
  now : Option ℕ
  received : ℕ
  output : ℕ

/-- An output time-point. -/
structure OutTP where
  ts : ℕ
  db : Set (U32 × List V)

section
variable {R F : Type} (K : coll.Key V) (I : coll.Tuple R V) (J : coll.Functions F V)
  (cells : R → List V) (l : Efc.Core.Loaded) (prog : engine.Program V) (funs : F)

/-- `numbers.get(name)`. -/
def number (n : String) : Option U32 := if n ∈ l.names then u32 (l.names.idxOf n) else none

/-- The input's events with a number, as the driver numbers them. -/
def numbered (tp : TimePoint) : List (U32 × List V) :=
  tp.events.filterMap fun (n, args) => (number l n).map fun p => (p, args)

/-- The builtin events `tp(i)` and `ts(τ)` that the driver adds (`builtins[0]`, `builtins[1]`). -/
def tpTs (i τ : ℕ) : List (U32 × List V) :=
  (if l.builtins.1 then ((number l "tp").map fun p => (p, [Efc.EF.domToEf (.int i)])).toList else []) ++
  (if l.builtins.2.1 then ((number l "ts").map fun p => (p, [Efc.EF.domToEf (.int τ)])).toList else [])

/-- `_tp(n)`, if the program reads it (`builtins[2]`). -/
def outTpEv (n : ℕ) : List (U32 × List V) :=
  if l.builtins.2.2 then ((number l "_tp").map fun p => (p, [Efc.EF.domToEf (.int n)])).toList else []

def vecOf {α : Type} (xs : List α) : Result (alloc.vec.Vec α) :=
  if h : xs.length ≤ Usize.max then .ok (alloc.vec.Vec.from xs h) else .fail .maximumSizeExceeded

def u64Of (n : ℕ) : Result U64 := Result.ofOption (u64 n) .integerOverflow

/-- The rows of the events, made by `coll::Tuple::make` (`CRow::make`). -/
def rows : List (U32 × List V) → Result (List (U32 × R))
  | [] => .ok []
  | x :: xs => do
    let v ← vecOf x.2
    let r ← I.make v
    let rs ← rows xs
    .ok ((x.1, r) :: rs)

/-- The events that the driver outputs: not those of internal names. -/
def visible (A : Set (U32 × List V)) : Set (U32 × List V) :=
  {x | x ∈ A ∧ ∀ n, l.names[x.1.val]? = some n → Efc.Arity.isInternal n = false}

/-- The time-point is exactly `tick()`. -/
def isTick (tp : TimePoint) : Bool :=
  match tp.events with
  | [(n, [])] => n == "tick"
  | _ => false

/-- `CoreEngine::act(t)`. -/
noncomputable def driverAct (d : Driver R) (t : ℕ) : Result (Driver R × List OutTP) := do
  let now ← u64Of t
  let rs ← rows I (outTpEv l d.output)
  let evs ← vecOf rs
  let (b, e) ← engine.Engine.act K I J d.engine prog funs now evs
  if b then .ok ({ d with engine := e, output := d.output + 1 }, [⟨t, visible l (evSet cells e.caused.val)⟩])
  else .ok ({ d with engine := e }, [])

/-- `act(t)` for each `t` of `ts`, in order. -/
noncomputable def driverActs : List ℕ → Driver R → Result (Driver R × List OutTP)
  | [], d => .ok (d, [])
  | t :: ts, d => do
    let (d, o) ← driverAct K I J cells l prog funs d t
    let (d, o') ← driverActs ts d
    .ok (d, o ++ o')

/-- `CoreEngine::process_one(tp)`. -/
noncomputable def processOne (d : Driver R) (tp : TimePoint) : Result (Driver R × List OutTP) := do
  let now := match d.now with | none => tp.ts | some t => max t tp.ts
  let (d, o) ← driverActs K I J cells l prog funs
    (match d.now with | none => [] | some t => List.range' t (now - t)) d
  let index := d.received
  let d := { d with now := some now, received := d.received + 1 }
  if isTick tp then .ok (d, o)
  else
    let D := numbered l tp ++ tpTs l index now
    let nowU ← u64Of now
    let rs ← rows I (D ++ outTpEv l d.output)
    let evs ← vecOf rs
    let e ← engine.Engine.react K I J d.engine prog funs nowU evs
    .ok ({ d with engine := e, output := d.output + 1 },
      o ++ [⟨now, visible l (({x | x ∈ D} \ evSet cells e.suppressed.val) ∪ evSet cells e.caused.val)⟩])

/-- The time-points `tps`, in order. -/
noncomputable def processAll : List TimePoint → Driver R → Result (Driver R × List OutTP)
  | [], d => .ok (d, [])
  | tp :: tps, d => do
    let (d, o) ← processOne K I J cells l prog funs d tp
    let (d, o') ← processAll tps d
    .ok (d, o ++ o')

/-- `CoreEngine::from_compiled`, then the first `k` time-points of the input `inp`. -/
noncomputable def driverRun (rels : alloc.vec.Vec (eval.Relation V R))
    (windows : alloc.vec.Vec (U32 × U64 × Option U64)) (inp : ℕ → TimePoint) (k : ℕ) :
    Result (List OutTP) := do
  let e ← engine.Engine.new K I prog rels windows
  let (_, o) ← processAll K I J cells l prog funs ((List.range k).map inp) ⟨e, none, 0, 0⟩
  .ok o

end

/-- The driver's `now` after the first `n + 1` time-points: the largest timestamp so far. -/
def nowAt (inp : ℕ → TimePoint) (n : ℕ) : ℕ := ((List.range (n + 1)).map fun m => (inp m).ts).foldl max 0

/-- The trace `ρ` is what the driver sees of the input `inp`: its time-points are those of the
    input that are not exactly `tick()` (`ν j` is the place of the `j`-th in the input), at the
    driver's `now`, with as events the input's numbered events and `tp(ν j)` and `ts(now)` as
    the driver adds them.  (`ρ` infinite: the input has infinitely many time-points that are
    not `tick()`.) -/
def Sees {S : Sem V} (l : Efc.Core.Loaded) (inp : ℕ → TimePoint) (ρ : Paper.Trace S.voc.toSignature) : Prop :=
  ∃ ν : ℕ → ℕ, StrictMono ν ∧ (∀ n, isTick (inp n) = false ↔ ∃ j, ν j = n) ∧
    ∀ j, ρ.τ j = nowAt inp (ν j) ∧
      Paper.Event.raw '' ρ.D j = {x | x ∈ numbered l (inp (ν j)) ++ tpTs l (ν j) (ρ.τ j)}

end EnfflashVerified
