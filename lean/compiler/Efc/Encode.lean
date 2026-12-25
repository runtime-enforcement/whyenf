/-
  **The bytes of a program** (`enfflash/core/src/load.rs` reads them). One function for each type,
  made only of the functions of `Bytes.lean`; a constructor is its number in the order of the type's
  constructors, followed by its fields in order.

  Two blocks are read by the engine and covered by the theorem: `tables` (what the numbers stand
  for) and `program` (the program, its relations and windows). A third, `python`, gives the driver
  the Python declarations and the events of the signature; the theorem does not use it.
-/
import Efc.Bytes
import Efc.Arity
import Efc.Compile

namespace Efc

/-! ### Integer constants that do not fit in 64 bits (the engine's integers): the policy is refused. -/
namespace Fits
def val : EF.Val → Bool
  | .int i => decide (-2 ^ 63 ≤ i ∧ i < 2 ^ 63)
  | _ => true
mutual
def term : Core.Term → Bool
  | .var _ => true
  | .const v => val v
  | .app _ ts => terms ts
def terms : List Core.Term → Bool
  | [] => true
  | t :: ts => term t && terms ts
end
def arg : Core.Arg → Bool | .var _ => true | .val v => val v
def atom : Core.Atom → Bool | .pred _ args => args.all arg | .eq _ v => val v
def filter : Core.Filter → Bool
  | .pred _ ts => terms ts
  | .and a b | .or a b => filter a && filter b
  | .not a => filter a
  | _ => true
def clause (c : Core.Clause) : Bool := c.guards.all (·.all atom) && filter c.filter
def def_ : Core.Def → Bool
  | .table _ _ a r => clause a && (r.all clause)
  | .lagged _ _ _ _ c | .let_ _ _ c => clause c
  | .agg _ _ args _ _ c => terms args && clause c
def rel : Core.Rel → Bool | .test args c => args.all arg && clause c | _ => true
def loaded (l : Core.Loaded) : Bool :=
  l.prog.defs.all def_ && l.prog.sections.all (·.rules.all fun r => terms r.args && clause r.trigger) &&
    l.prog.excuses.all (·.all clause) && l.rels.all rel
end Fits

namespace Encode
open Bytes

def val : EF.Val → List UInt8
  | .int i => 0 :: int i
  | .str s => 1 :: str s
  | .float f => 2 :: float f
  | .bool b => 3 :: bool b

mutual
def term : Core.Term → List UInt8
  | .var x => 0 :: nat 4 x
  | .const v => 1 :: val v
  | .app f ts => 2 :: (nat 4 f ++ terms ts)
def terms : List Core.Term → List UInt8
  | [] => [0]
  | t :: ts => 1 :: (term t ++ terms ts)
end

def arg : Core.Arg → List UInt8
  | .var x => 0 :: nat 4 x
  | .val v => 1 :: val v

def atom : Core.Atom → List UInt8
  | .pred p args => 0 :: (nat 4 p ++ list arg args)
  | .eq x v => 1 :: (nat 4 x ++ val v)

def filter : Core.Filter → List UInt8
  | .tt => [0]
  | .ff => [1]
  | .pred p ts => 2 :: (nat 4 p ++ terms ts)
  | .and a b => 3 :: (filter a ++ filter b)
  | .or a b => 4 :: (filter a ++ filter b)
  | .not a => 5 :: filter a

def clause (c : Core.Clause) : List UInt8 := list (list atom) c.guards ++ filter c.filter

def when : Core.When → List UInt8
  | .now => [0]
  | .delay n e => 1 :: (nat 8 n ++ nat 4 e)
  | .next n e => 2 :: (nat 8 n ++ nat 4 e)

def rule (r : Core.Rule) : List UInt8 :=
  bool r.cause ++ (nat 4 r.event ++ (terms r.args ++ (when r.when ++ clause r.trigger)))

def section_ (s : Core.Section) : List UInt8 := bool s.fixpoint ++ list rule s.rules

def def_ : Core.Def → List UInt8
  | .table p cols a r => 0 :: (nat 4 p ++ (list (nat 4) cols ++ (clause a ++ opt clause r)))
  | .lagged p cols a b c => 1 :: (nat 4 p ++ (list (nat 4) cols ++ (nat 8 a ++ (opt (nat 8) b ++ clause c))))
  | .let_ p cols c => 2 :: (nat 4 p ++ (list (nat 4) cols ++ clause c))
  | .agg p f args groups vars c =>
    3 :: (nat 4 p ++ (nat 4 f ++ (terms args ++ (list (nat 4) groups ++ (list (nat 4) vars ++ clause c)))))

def rel : Core.Rel → List UInt8
  | .rows w sparse => 0 :: (nat 4 w ++ bool sparse)
  | .test args c => 1 :: (list arg args ++ clause c)
  | .check f => 2 :: nat 4 f

def window (w : Nat × Nat × Option Nat) : List UInt8 := nat 4 w.1 ++ (nat 8 w.2.1 ++ opt (nat 8) w.2.2)

/-- The program block: the program (definitions, sections, readers, excuses), the relations, the windows. -/
def program (l : Core.Loaded) : List UInt8 :=
  list def_ l.prog.defs ++ (list section_ l.prog.sections ++ (list (list (nat 4)) l.prog.readers ++
    (list (list clause) l.prog.excuses ++ (list rel l.rels ++ list window l.windows))))

def cmp : EF.Cmp → List UInt8
  | .eq => [0] | .neq => [1] | .lt => [2] | .le => [3] | .gt => [4] | .ge => [5]

def aggOp : EF.AggOp → List UInt8
  | .sum => [0] | .avg => [1] | .med => [2] | .cnt => [3] | .min => [4] | .max => [5] | .std => [6]

def operator : Core.Operator → List UInt8
  | .builtin op => 0 :: aggOp op
  | .python fn => 1 :: str fn

/-- The tables block: the names of the relations, the functions with their numbers of arguments, the comparisons,
    the operators with their columns, whether `tp`, `ts`, `_tp` are read, the events of
    the signature with their numbers of arguments. -/
def tablesOf (names : List String) (calls : List (String × Nat)) (tests : List EF.Cmp)
    (operators : List (Core.Operator × Nat × Nat)) (builtins : Bool × Bool × Bool) (declared : List (String × Nat)) :
    List UInt8 :=
  list str names ++ (list (fun x : String × Nat => str x.1 ++ nat 4 x.2) calls ++ (list cmp tests ++
    (list (fun x : Core.Operator × Nat × Nat => operator x.1 ++ (nat 4 x.2.1 ++ nat 4 x.2.2)) operators ++
      (bool builtins.1 ++ (bool builtins.2.1 ++ (bool builtins.2.2 ++
        list (fun x : String × Nat => str x.1 ++ nat 4 x.2) declared))))))

def compiled (sg : Sig) (l : Core.Loaded) : Core.Compiled :=
  let calls := l.calls.map fun n => (n, (Arity.sigArity sg n).getD 0)
  let operators := l.operators.map fun op => (op, Arity.opOf l op)
  let declared := (EF.eventDecls sg).map fun e => (e.name, e.types.length)
  { program := program l, tables := tablesOf l.names calls l.tests operators l.builtins declared
    names := l.names, calls, tests := l.tests, operators, builtins := l.builtins, declared }

def below (n : Nat) : Bool := decide (n < 2 ^ 32)

/-- The bytes of the program, if the engine can read them: integer constants of 64 bits, the numbers of the tables
    below `2³²`, and blocks shorter than `2³²` bytes. -/
def checked (sg : Sig) (l : Core.Loaded) : Except String Core.Compiled :=
  let c := compiled sg l
  if !Fits.loaded l then .error "an integer constant is too large (beyond 64 bits)"
  else if !(c.calls.all (below ·.2) && c.operators.all (fun x => below x.2.1 && below x.2.2) &&
      c.declared.all (below ·.2)) then
    .error "a function, an aggregation or an event has too many arguments"
  else if !(below c.program.length && below c.tables.length) then .error "the program is too large"
  else .ok c

/-- The Python block, which the theorem does not use: the preamble, the functions (name, parameters, body),
    the table functions (name, body). -/
def python (preamble : String) (funs : List EF.FunDecl) (tfuns : List EF.TFunDecl) : List UInt8 :=
  str preamble ++ (list (fun f : EF.FunDecl => str f.name ++ (list str f.paramNames ++ str f.body)) funs ++
    list (fun f : EF.TFunDecl => str f.name ++ str f.body) tfuns)

end Encode
end Efc
