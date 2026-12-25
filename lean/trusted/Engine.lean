/-
  **The engine as the enforcer of Algorithm 1.** The engine's functions (`react`, `act`) and the functions that
  read the compiler's bytes (`load.tables`, `load.program`) are the Rust code of `enfflash/core`, translated by
  Aeneas. What is around them is written here by hand and trusted to match the Rust code:
  * part 1: the tool gives the two blocks of bytes unchanged to these functions, and `constant` is
    `impl Constant for Value`;
  * part 2 is what `enfflash/src/core_engine.rs` does around the engine.
-/
import EnfflashCore.Extracted.Funs
import trusted.Algorithm1
import trusted.Policy

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core EnfflashCore

def u8 (b : UInt8) : U8 := UScalar.ofNatCore b.toNat b.toNat_lt
def u32 (n : ℕ) : Option U32 := if h : n < 2 ^ 32 then some (UScalar.ofNatCore n h) else none
def u64 (n : ℕ) : Option U64 := if h : n < 2 ^ 64 then some (UScalar.ofNatCore n h) else none

def vecOf {α : Type} (xs : List α) : Result (alloc.vec.Vec α) :=
  if h : xs.length ≤ Usize.max then .ok (alloc.vec.Vec.from xs h) else .fail .maximumSizeExceeded

def u64Of (n : ℕ) : Result U64 := Result.ofOption (u64 n) .integerOverflow

/-! ## 1. What the tool reads from the compiler's bytes -/

namespace Named
open Paper

/-- Bytes, and the bytes of a string in UTF-8. -/
def bytes (l : List UInt8) : List U8 := l.map u8
def utf8 (s : String) : List U8 := bytes s.toByteArray.data.toList

def readCmp : load.Cmp → Efc.EF.Cmp
  | .Eq => .eq | .Neq => .neq | .Lt => .lt | .Le => .le | .Gt => .gt | .Ge => .ge

def readAggOp : load.AggOp → Efc.EF.AggOp
  | .Sum => .sum | .Avg => .avg | .Med => .med | .Cnt => .cnt | .Min => .min | .Max => .max | .Std => .std

/-- The same operator. -/
def SameOp : load.Operator → Efc.Core.Operator → Prop
  | .Builtin a, .builtin b => readAggOp a = b
  | .Python v, .python s => v.val = utf8 s
  | _, _ => False

/-- The tables `t` that the tool reads say the same as `c`. -/
structure Same (t : load.Tables) (c : Efc.Core.Compiled) : Prop where
  names : t.names.val.map (·.val) = c.names.map utf8
  calls : t.calls.val.map (fun x => (x.1.val, x.2.val)) = c.calls.map fun x => (utf8 x.1, x.2)
  tests : t.tests.val.map readCmp = c.tests
  operators : List.Forall₂ (fun a b => SameOp a.1 b.1 ∧ a.2.1.val = b.2.1 ∧ a.2.2.val = b.2.2) t.operators.val c.operators
  builtins : (t.tp, t.ts, t.out_tp) = c.builtins
  declared : t.declared.val.map (fun x => (x.1.val, x.2.val)) = c.declared.map fun x => (utf8 x.1, x.2)

open Classical in
/-- The value that satisfies `p`, if there is one. -/
noncomputable def the {α : Type} (p : α → Prop) : Option α := if h : ∃ a, p a then some h.choose else none

/-- The constants of the program: an integer, a truth value, the float with these bits, the string with these bytes. -/
noncomputable def constant : load.Constant V where
  int i := .ok (.int i.val)
  bool b := .ok (.bool b)
  float u := .ok ((the fun x : Float => x.toBits.toNat = u.val).map .float)
  str v := .ok ((the fun s : String => utf8 s = v.val).map .str)

abbrev Row := alloc.vec.Vec V

/-- What the engine calls: comparison and hashing of values and rows (any), and the functions. -/
structure Host where
  F : Type
  funs : F
  key : coll.Key V
  rowKey : coll.Key Row
  calls : coll.Functions F V

/-- Rows are vectors of values. -/
def Host.row (H : Host) : coll.Tuple Row V := ⟨H.rowKey, fun v => .ok v.deref, .ok⟩

/-- The engine's program and its initial state, read from the bytes. -/
noncomputable def create (H : Host) (c : Efc.Core.Compiled) : Result (engine.Program V × engine.Engine V Row) := do
  let v ← vecOf (bytes c.program)
  let r ← load.program H.key constant H.row v.slice
  Result.ofOption r .panic

/-! ## 2. The enforcer -/

variable (M : Meaning) (E : Finset (String × ℕ)) (H : Host) (sg : Efc.Sig) (c : Efc.Core.Compiled)

/-- The state of the enforcer: the engine runs, or a call did not return, or it had an effect that
    the signature does not allow (which `Enforces` excludes). -/
inductive State where
  | running (prog : engine.Program V) (e : engine.Engine V Row)
  | stopped
  | illegal

/-- The events of the signature with a property of their enforcement type. -/
def allowed (ok : Efc.Enftype → Bool) : Set (voc M E).ℰ :=
  {e | ∃ p, sg.find? e.1.1 = some (.pred p) ∧ ok p.enftype = true}

/-- The program's own events (obligations), which the output leaves out. -/
def hidden (n : String) : Bool := n.startsWith "Cau_" || n.startsWith "Sup_"

/-- The number of the event `n` in the program (`numbers.get(name)`). -/
def number (c : Efc.Core.Compiled) (n : String) : Option U32 := if n ∈ c.names then u32 (c.names.idxOf n) else none

/-- The event `_tp(n)`, if the program reads it (`builtins[2]`). -/
def outTpEv (c : Efc.Core.Compiled) (n : ℕ) : List (U32 × List V) :=
  if c.builtins.2.2 then ((number c "_tp").map fun p => (p, [Efc.EF.domToEf (.int n)])).toList else []

/-- `ev` is the event `x` of the engine. -/
def Is (ev : Event (voc M E).toSignature) (x : U32 × List V) : Prop :=
  c.names[x.1.val]? = some ev.e.1.1 ∧ ev.args = x.2

/-- Each event of `C` is hidden or one of `A`. -/
def Legal (A : Set (voc M E).ℰ) (C : Set (U32 × List V)) : Prop :=
  ∀ x ∈ C, (∃ n, c.names[x.1.val]? = some n ∧ hidden n = true) ∨ ∃ ev, Is M E c ev x ∧ ev.e ∈ A

/-- The events of `C` that are not hidden, as events of `A`. -/
def visible (A : Set (voc M E).ℰ) (C : Set (U32 × List V)) : DBOf (voc M E).toSignature A :=
  ⟨{ev | ev.e ∈ A ∧ hidden ev.e.1.1 = false ∧ ∃ x ∈ C, Is M E c ev x}, fun _ h => h.1⟩

/-- What the engine gets: the events of `evs` that the program knows and, if it reads `_tp`, the
    number `n` of time-points output so far. -/
def input (n : ℕ) (evs : List (Event (voc M E).toSignature)) : Result (alloc.vec.Vec (U32 × Row)) := do
  let xs := evs.filterMap fun ev => (number c ev.e.1.1).map (·, ev.args)
  let rows ← (xs ++ outTpEv c n).mapM fun x : U32 × List V => do
    let row ← vecOf x.2
    .ok (x.1, row)
  vecOf rows

/-- The events in the engine's tables of effects: one set of rows for each number of an event. -/
def events (tables : List (Finset Row)) : Set (U32 × List V) :=
  {x | ∃ rows, tables[x.1.val]? = some rows ∧ ∃ r ∈ rows, r.val = x.2}

/-- `react` and `act` of the engine, at time `τ`, after `n` time-points of the output. -/
noncomputable def react (prog : engine.Program V) (e : engine.Engine V Row) (n τ : ℕ) (evs : List (Event (voc M E).toSignature)) :
    Result (engine.Engine V Row) := do
  let now ← u64Of τ
  let D ← input M E c n evs
  engine.Engine.react H.key H.row H.calls e prog H.funs now D

noncomputable def act (prog : engine.Program V) (e : engine.Engine V Row) (n τ : ℕ) : Result (Bool × engine.Engine V Row) := do
  let now ← u64Of τ
  let D ← input M E c n []
  engine.Engine.act H.key H.row H.calls e prog H.funs now D

open Classical in
/-- The value that `m` returns, if it returns. -/
noncomputable def value? {α : Type} (m : Result α) : Option α := if h : ∃ a, m = .ok a then some h.choose else none

abbrev Causable := allowed M E sg Efc.Enftype.isCausable
abbrev Suppressable := allowed M E sg Efc.Enftype.isSuppressable

open Classical in
/-- **The engine as an enforcer** `(𝒮, s₀, μ, ν)`: `μ` is `react`, `ν` is `act`. The events of a
    time-point reach the engine in any order (`ord`). If `act` inserts a time-point without visible
    events, it is in the trace here, but the tool prints the same as if it had inserted none. -/
noncomputable def enforcer (ord : ℕ → DB (voc M E).toSignature → List (Event (voc M E).toSignature)) :
    Enforcer (voc M E).toSignature (Causable M E sg) (Suppressable M E sg) where
  𝒮 := State
  s₀ := match value? (create H c) with
    | some (prog, e) => .running prog e
    | none => .stopped
  μ s σ τ D :=
    match s with
    | .running prog e =>
      match value? (react M E H c prog e σ.len τ (ord σ.len D)) with
      | some e' =>
        let C := events e'.caused.val
        let S := events e'.suppressed.val
        if Legal M E c (Causable M E sg) C ∧ Legal M E c (Suppressable M E sg) S
        then (.running prog e', visible M E c _ C, visible M E c _ S)
        else (.illegal, visible M E c _ ∅, visible M E c _ ∅)
      | none => (.stopped, visible M E c _ ∅, visible M E c _ ∅)
    | s => (s, visible M E c _ ∅, visible M E c _ ∅)
  ν s σ t :=
    match s with
    | .running prog e =>
      match value? (act M E H c prog e σ.len t) with
      | some (true, e') =>
        let C := events e'.caused.val
        if Legal M E c (Causable M E sg) C then (.running prog e', some (visible M E c _ C)) else (.illegal, none)
      | some (false, e') => (.running prog e', none)
      | none => (.stopped, none)
    | s => (s, none)

end Named

end EnfflashVerified
