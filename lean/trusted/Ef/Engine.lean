/-
  **The tool as a loop over the log** (`turn`). The engine and the enforcer around it are the Rust code of
  `enfflash/core`, translated by Aeneas: `Enforcer.new`, `begin` (it takes the next entry of the log) and `step`
  (one proactive step, or the reaction). What is around them is written here by hand and trusted to match the Rust code:
  * part 1: the tool gives the two blocks of bytes unchanged to `load.tables` and `load.program`, and `constant` is
    `impl Constant for Value`;
  * part 2: the loop of `enfflash/src/core_engine.rs` (`process_one`), and `impl Event for EventInstance` (`logEvent`).
-/
import EnfflashCore.Extracted.Funs
import trusted.Ef.Traces
import trusted.Ef.Meaning

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core

def u8 (b : UInt8) : U8 := UScalar.ofNatCore b.toNat b.toNat_lt
def u64? (n : ℕ) : Option U64 := if h : n < 2 ^ 64 then some (UScalar.ofNatCore n h) else none

def vecOf {α : Type} (xs : List α) : Result (alloc.vec.Vec α) :=
  if h : xs.length ≤ Usize.max then .ok (alloc.vec.Vec.from xs h) else .fail .maximumSizeExceeded

def u64Of (n : ℕ) : Result U64 := Result.ofOption (u64? n) .integerOverflow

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

/-- What a value is in the state file (`impl Inspect for Value`): the inverse of `constant`. The Rust code has no
    integers beyond 64 bits. -/
noncomputable def inspect : save.Inspect V where
  view
    | .int i => do let i ← IScalar.tryMk .I64 i; .ok (.Int i)
    | .bool b => .ok (.Bool b)
    | .float x => do let u ← u64Of x.toBits.toNat; .ok (.Float u)
    | .str s => do let v ← vecOf (utf8 s); .ok (.Str v)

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

/-! ## 2. The loop -/

open Classical in
/-- The value that `m` returns, if it returns. -/
noncomputable def value? {α : Type} (m : Result α) : Option α := if h : ∃ a, m = .ok a then some h.choose else none

/-- An entry of the log: a timestamp, and events (name in UTF-8, arguments). -/
structure Entry where
  ts : ℕ
  events : List (List U8 × List V)

/-- The events of the log as the Rust code gets them. -/
def logEvent : enforcer.Event (alloc.vec.Vec U8 × Row) Row := ⟨fun x => .ok x.1.deref, fun x => .ok x.2⟩

/-- The tool while it runs: the enforcer, how many entries it has begun, and the outputs, each with its entry. -/
structure Tool where
  enf : enforcer.Enforcer V Row
  begun : ℕ
  outs : List (ℕ × enforcer.Out Row)

/-- Why the tool stops: it refuses entry `m` (in a step of `m`, or before it begins it), it refuses to save its state or
    refuses the state file, or a call fails (`none`: it runs forever). -/
inductive Stop where
  | refused (m : ℕ) (r : enforcer.Refusal)
  | state
  | failed (why : Option Error)

/-- The value that `m` returns, or why it returns none. -/
noncomputable def outcome {α : Type} (m : Result α) : Except Stop α :=
  match value? m with
  | some a => .ok a
  | none => .error (.failed (the fun e => m = .fail e))

variable (H : Host) (c : Efc.Core.Compiled) (log : Bool)

/-- The enforcer at the start, from the compiler's bytes. `log`: it notes which rules apply, for `--label`. -/
noncomputable def start : Result (enforcer.Enforcer V Row) := do
  let (prog, e) ← create H c
  let v ← vecOf (bytes c.tables)
  let r ← load.tables v.slice
  let t ← Result.ofOption r .panic
  enforcer.Enforcer.new H.key constant H.row prog e t log

/-- `Enforcer.begin` with the entry `e`. -/
noncomputable def begin (enf : enforcer.Enforcer V Row) (e : Entry) :
    Result (core.result.Result Unit enforcer.Refusal × enforcer.Enforcer V Row) := do
  let time ← u64Of e.ts
  let evs ← e.events.mapM fun x : List U8 × List V => do
    let n ← vecOf x.1
    let args ← vecOf x.2
    .ok (n, args)
  let evs ← vecOf evs
  enforcer.Enforcer.begin H.key constant H.row logEvent enf time evs

/-- The tool is stopped and resumed: `save` gives the bytes of the state file, and `restore` reads them into a new
    enforcer, made from the same program. -/
noncomputable def resume (enf : enforcer.Enforcer V Row) : Except Stop (enforcer.Enforcer V Row) :=
  match outcome (do
    let b ← save.save H.key constant inspect H.row enf
    match b with
    | none => .ok none
    | some b =>
      let new ← start H c log
      let (r, enf) ← restore.restore H.key constant H.row new b.slice
      .ok (r.map fun _ => enf)) with
  | .error s => .error s
  | .ok none => .error .state
  | .ok (some enf) => .ok enf

/-- This, `k` times in a row. -/
noncomputable def resumes : ℕ → enforcer.Enforcer V Row → Except Stop (enforcer.Enforcer V Row)
  | 0, enf => .ok enf
  | k + 1, enf => resume H c log enf >>= resumes k

/-- **One turn of the loop**: a step, whose output is given out at once, or the next entry if no step is left. Before
    entry `m`, the tool is stopped and resumed `stops m` times. -/
noncomputable def turn (stops : ℕ → ℕ) (inp : ℕ → Entry) (d : Tool) : Except Stop Tool :=
  match outcome (enforcer.Enforcer.step H.key constant H.row H.calls d.enf H.funs) with
  | .error s => .error s
  | .ok (.Err r, _) => .error (.refused (d.begun - 1) r)
  | .ok (.Ok (some o), enf) => .ok { d with enf, outs := d.outs ++ [(d.begun - 1, o)] }
  | .ok (.Ok none, enf) =>
    match resumes H c log (stops d.begun) enf >>= fun enf => outcome (begin H enf (inp d.begun)) with
    | .error s => .error s
    | .ok (.Err r, _) => .error (.refused d.begun r)
    | .ok (.Ok _, enf) => .ok { d with enf, begun := d.begun + 1 }

/-- The tool after `n` turns, or why it stopped before. -/
noncomputable def turns (stops : ℕ → ℕ) (inp : ℕ → Entry) : ℕ → Except Stop Tool
  | 0 => match outcome (start H c log) with
    | .error s => .error s
    | .ok enf => .ok ⟨enf, 0, []⟩
  | n + 1 => match turns stops inp n with
    | .error s => .error s
    | .ok d => turn H c log stops inp d

end Named

end EnfflashVerified
