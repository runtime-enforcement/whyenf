/-
  **What the proofs say of the bytes that the tool reads** (`Same`), why the tool stops (`Stop`), the numbers of the functions
  (`Numbers`), the events of the log (`IsEvent`), and the signature of an `.ef` file (`sigOf`).
-/
import EnfflashCore.Extracted.Funs
import Efc.Export
import Efc.EfLoad

namespace EnfflashVerified
open Aeneas Aeneas.Std enfflash_core

def u8 (b : UInt8) : U8 := UScalar.ofNatCore b.toNat b.toNat_lt
def u64? (n : ℕ) : Option U64 := if h : n < 2 ^ 64 then some (UScalar.ofNatCore n h) else none

def vecOf {α : Type} (xs : List α) : Result (alloc.vec.Vec α) :=
  if h : xs.length ≤ Usize.max then .ok (alloc.vec.Vec.from xs h) else .fail .maximumSizeExceeded

def u64Of (n : ℕ) : Result U64 := Result.ofOption (u64? n) .integerOverflow

/-- The values of the compiler's constants. -/
abbrev V := Efc.EF.Val

/-- The function of the formulas that a comparison stands for. -/
def opFn : Efc.EF.Cmp → String
  | .eq => "eq" | .neq => "neq" | .lt => "lt" | .le => "leq" | .gt => "gt" | .ge => "geq"

namespace Named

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

open Classical in
/-- The value that `m` returns, if it returns. -/
noncomputable def value? {α : Type} (m : Result α) : Option α := if h : ∃ a, m = .ok a then some h.choose else none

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

section
variable (sg : Efc.Sig) (c : Efc.Core.Compiled)

/-- What the numbers of the engine's functions and operators stand for: the name and the number of
    arguments of each function, and the numbers of columns that each operator takes and gives. -/
structure Numbers where
  fn : ℕ → String × ℕ
  op : ℕ → ℕ × ℕ

/-- `num` is what the program says: the tables of functions and of operators. (It is free on the numbers that `c`
    does not have.) -/
structure Numbers.Of (num : Numbers) : Prop where
  fn : ∀ k x, c.calls[k]? = some x → num.fn k = x
  op : ∀ k x, c.operators[k]? = some x → num.op k = x.2

/-- `n` with `k` arguments is an event of the log: one that the signature declares, `tp`, `ts` or `tick`. (The names
    left out are those that the signature has for the compiler's use.) -/
def IsEvent (n : String) (k : ℕ) : Prop :=
  (∃ p, sg.find? n = some (.pred p) ∧ p.kind = .Trace ∧ p.argTtts.length = k ∧ n ∉ ["~tp", "_tp", "tp", "ts", "tick"]) ∨
  (n, k) ∈ [("tp", 1), ("ts", 1), ("tick", 0)]

end

open Efc.EF.Src Efc.EfLoad

/-- The program's own events, which the log may not contain and the output leaves out. -/
def hidden (n : String) : Bool := n.startsWith "Cau_" || n.startsWith "Sup_"

/-- The function `f` is stable: declared with `sfun`, or one of these built-in ones. (What this means: `Meaning.Ok`.) -/
def stable (s : Source) (f : String) : Bool :=
  (s.stable ++ ["eq", "neq", "lt", "leq", "gt", "geq", "usub", "ufsub", "not"]).any (· = f)

/-- The signature of a file: its functions, and the events that the log may contain and rules may cause and suppress. -/
def sigOf (s : Source) : Efc.Sig :=
  let args := List.map fun t => ("", Efc.TTT.const t)
  (s.events.filter (!hidden ·.1)).map (fun (p, ts) => (p, .pred ⟨ts.length, args ts, (.Sup, .Cau), 0, .Trace⟩)) ++
    s.funs.map fun (f, ts, t) => (f, .func ⟨ts.length, args ts, [.const t], .External, stable s f⟩)

end Named

end EnfflashVerified
