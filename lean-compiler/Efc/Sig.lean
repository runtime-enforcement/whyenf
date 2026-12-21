import Efc.Formula
import Efc.Lexer

/-! Signatures: the lexer and parser of `.sig` files (`src/other_lexer.mll`,
`src/other_parser.ml`), and the table of predicates and functions (`src/sig.ml`,
`src/funcs.ml`). -/

namespace Efc

/-! ### Types with variables (`Ctxt.ttt`) -/

inductive TTT where
  | const : Ty → TTT
  | named : String → TTT
  | tvar : String → TTT
  deriving BEq, Inhabited, Repr

instance : BEq Ty := ⟨fun a b => reprStr a == reprStr b⟩

/-! ### Enforcement types -/

def Sup.value : Efc.Sup → Nat
  | .NonObs => 0 | .Obs => 1 | .Sup => 2 | .TSup => 3 | .Itl => 4 | .Abs => 5

def Cau.value : Efc.Cau → Nat
  | .NonCau => 0 | .Cau => 1 | .TCau => 2 | .Itl => 3

namespace Enftype
def caubot : Enftype := (.NonObs, .Cau)
def isCausable (a : Enftype) : Bool := Cau.value a.2 ≥ Cau.value .Cau
def isSuppressable (a : Enftype) : Bool := Sup.value a.1 ≥ Sup.value .Sup
def isObservable (a : Enftype) : Bool := Sup.value a.1 ≥ Sup.value .Obs
end Enftype

/-! ### The table -/

inductive PredKind where
  | Trace | Predicate | External | Builtin | Let
  deriving BEq, Inhabited, Repr

structure Pred where
  arity : Nat
  argTtts : List (String × TTT)
  enftype : Enftype
  rank : Nat
  kind : PredKind
  deriving Inhabited

inductive FunKind where
  | Builtin | Table | External
  deriving BEq, Inhabited, Repr

structure Func where
  arity : Nat
  argTtts : List (String × TTT)
  retTtts : List TTT
  kind : FunKind
  strict : Bool
  deriving Inhabited

inductive SigEntry where
  | pred : Pred → SigEntry
  | func : Func → SigEntry
  deriving Inhabited

/-- The table, in the order of insertion. -/
abbrev Sig := List (String × SigEntry)

namespace Sig

def find? (s : Sig) (k : String) : Option SigEntry := (List.find? (·.1 == k) s).map (·.2)

def addExn (s : Sig) (k : String) (e : SigEntry) : Except String Sig :=
  if (s.find? k).isSome then .error s!"duplicate entry {k}" else .ok (s ++ [(k, e)])

def builtinFunc (name : String) (args : List (String × TTT)) (ret : TTT) (strict : Bool) :
    String × SigEntry :=
  (name, .func { arity := args.length, argTtts := args, retTtts := [ret], kind := .Builtin, strict := strict })

/-- `Funcs.builtins`. -/
def builtins : List (String × SigEntry) :=
  let a := TTT.tvar "a"
  let I := TTT.const .int
  let Fl := TTT.const .float
  let S := TTT.const .str
  [ builtinFunc "eq" [("x", a), ("y", a)] I true, builtinFunc "neq" [("x", a), ("y", a)] I true,
    builtinFunc "lt" [("x", a), ("y", a)] I true, builtinFunc "leq" [("x", a), ("y", a)] I true,
    builtinFunc "gt" [("x", a), ("y", a)] I true, builtinFunc "geq" [("x", a), ("y", a)] I true,
    builtinFunc "add" [("x", I), ("y", I)] I false, builtinFunc "sub" [("x", I), ("y", I)] I false,
    builtinFunc "usub" [("x", I)] I true, builtinFunc "not" [("x", I)] I true,
    builtinFunc "mul" [("x", I), ("y", I)] I false, builtinFunc "div" [("x", I), ("y", I)] I false,
    builtinFunc "pow" [("x", I), ("y", I)] I false,
    builtinFunc "fadd" [("x", Fl), ("y", Fl)] Fl false, builtinFunc "fsub" [("x", Fl), ("y", Fl)] Fl false,
    builtinFunc "ufsub" [("x", Fl)] Fl true,
    builtinFunc "fmul" [("x", Fl), ("y", Fl)] Fl false, builtinFunc "fdiv" [("x", Fl), ("y", Fl)] Fl false,
    builtinFunc "fpow" [("x", Fl), ("y", Fl)] Fl false,
    builtinFunc "conc" [("x", S), ("y", S)] S false,
    builtinFunc "substr" [("x", S), ("start", I), ("end", I)] S false,
    builtinFunc "match" [("x", S), ("r", S)] I false,
    builtinFunc "string_of_int" [("x", I)] S false, builtinFunc "string_of_float" [("x", Fl)] S false,
    builtinFunc "int_of_float" [("x", Fl)] I false, builtinFunc "float_of_int" [("x", I)] Fl false ]

/-- The initial table (`Sig.table`). -/
def initial : Sig :=
  builtins ++
  [ ("~tp", .pred { arity := 0, argTtts := [], enftype := Enftype.cau, rank := 0, kind := .Trace }),
    ("tick", .pred { arity := 0, argTtts := [], enftype := Enftype.obs, rank := 0, kind := .Trace }),
    ("tp", .pred { arity := 1, argTtts := [("i", .const .int)], enftype := Enftype.obs, rank := 0, kind := .Builtin }),
    ("ts", .pred { arity := 1, argTtts := [("t", .const .int)], enftype := Enftype.obs, rank := 0, kind := .Builtin }) ]

def addPred (s : Sig) (p : String) (args : List (String × Ty)) (e : Enftype) (rank : Nat) (kind : PredKind) :
    Except String Sig :=
  let ttts := args.map fun (x, t) => (x, TTT.const t)
  if kind == .Predicate then
    s.addExn p (.func { arity := args.length, argTtts := ttts, retTtts := [.const .int], kind := .External, strict := false })
  else
    s.addExn p (.pred { arity := args.length, argTtts := ttts, enftype := e, rank := rank, kind := kind })

def constArgs (args : List (String × Ty)) : List (String × TTT) := args.map fun (x, t) => (x, TTT.const t)

def addFunc (s : Sig) (f : String) (args : List (String × Ty)) (ret : Ty) (kind : FunKind) (strict : Bool) :
    Except String Sig :=
  s.addExn f (.func { arity := args.length, argTtts := constArgs args, retTtts := [.const ret], kind := kind, strict := strict })

def addTfunc (s : Sig) (f : String) (args : List (String × Ty)) (rets : List Ty) : Except String Sig :=
  s.addExn f (.func { arity := args.length, argTtts := constArgs args, retTtts := rets.map .const, kind := .Table, strict := false })

def findExn (s : Sig) (k : String) : Except String SigEntry :=
  match s.find? k with
  | some e => .ok e
  | none => .error s!"Not_found: {k}"

def unpred : SigEntry → Except String Pred
  | .pred p => .ok p
  | .func _ => .error "unpred is undefined for Funs"

def unfunc : SigEntry → Except String Func
  | .func f => .ok f
  | .pred _ => .error "unfunc is undefined for Preds"

def arity : SigEntry → Nat | .pred p => p.arity | .func f => f.arity

end Sig

/-! ### The lexer and parser of signatures -/

namespace SigParse

inductive Tok where
  | AT | FUN | SFUN | TFUN | PRD | EXT | LPA | RPA | LAN | RAN | COM | SEP | COL | EOF
  | ADD | SUB | QST | EXC
  | STR (s : String)
  deriving Inhabited, BEq

open Lexer in
def isStrChar (c : UInt8) : Bool := isLetter c || isDigit c || c == 95 || c == 33 || c == 46 || c == 45

open Lexer in
partial def tokens (b : ByteArray) (i : Nat) (acc : Array Tok) : Except String (Array Tok) := do
  if i ≥ b.size then return acc.push .EOF
  let lits : List (String × Option Tok) :=
    [("\r\n", none), ("\r", none), ("\n", none), ("@", some .AT), ("fun", some .FUN),
     ("sfun", some .SFUN), ("afun", some .TFUN), ("pred", some .PRD), ("ext", some .EXT),
     ("(", some .LPA), (")", some .RPA), (">", some .LAN), ("<", some .RAN), (",", some .COM),
     (";", some .SEP), ("#", none), (":", some .COL), ("+", some .ADD), ("-", some .SUB),
     ("?", some .QST), ("!", some .EXC)]
  -- (end, rule, token, is a comment)
  let mut cands : List (Nat × Nat × Option Tok × Bool) := []
  let j := span b i isBlank
  if j > i then cands := (j, 1, none, false) :: cands
  let mut k := 2
  for (lit, t) in lits do
    if startsWith b i lit then cands := (i + lit.toUTF8.size, k, t, lit == "#") :: cands
    k := k + 1
  if b[i]! == 34 then
    let mut p := i + 1
    let mut closed := false
    while p < b.size && !closed do
      if b[p]! == 34 then closed := true
      else if b[p]! == 92 then p := p + 2
      else p := p + 1
    if closed && p < b.size then cands := (p + 1, 100, some (.STR (str b (i + 1) p)), false) :: cands
  let e := span b i isStrChar
  if e > i then
    let e := span b e (· == 39)
    cands := (e, 101, some (.STR (str b i e)), false) :: cands
  match cands with
  | [] => throw s!"unexpected character: `{str b i (i + 1)}'"
  | c :: cs =>
    let (e, _, t, comment) := cs.foldl (fun best x =>
      if x.1 > best.1 || (x.1 == best.1 && x.2.1 < best.2.1) then x else best) c
    if comment then
      let j := span b e (fun c => c != 10 && c != 13)
      tokens b j acc
    else match t with
      | none => tokens b e acc
      | some t => tokens b e (acc.push t)

abbrev P := StateT (Array Tok × Nat) (Except String)

def peek : P Tok := do let (ts, i) ← get; return ts.getD i .EOF
def next : P Unit := modify fun (ts, i) => (ts, i + 1)
def expect (t : Tok) : P Unit := do
  if (← peek) == t then next else throw "unexpected token"
def str : P String := do
  match ← peek with
  | .STR s => next; return s
  | _ => throw "expected a string"
def ty (s : String) : P Ty := match Ty.ofString s with | .ok t => pure t | .error e => throw e

def argTt : P (String × Ty) := do
  let s ← str
  expect .COL
  return (s, ← ty (← str))

partial def argTts : P (List (String × Ty)) := do
  expect .LPA
  match ← peek with
  | .RPA => next; return []
  | .STR _ =>
    let first ← argTt
    let rec more (acc : List (String × Ty)) : P (List (String × Ty)) := do
      match ← peek with
      | .COM => next; more (acc ++ [← argTt])
      | .RPA => next; return acc
      | _ => throw "expected ',' or ')'"
    more [first]
  | _ => throw "expected a string or ')'"

def retTt : P String := do expect .COL; str

partial def retTts : P (List String) := do
  expect .COL
  expect .LPA
  match ← peek with
  | .RPA => next; return []
  | .STR s =>
    next
    let rec more (acc : List String) : P (List String) := do
      match ← peek with
      | .COM => next; more (acc ++ [← str])
      | .RPA => next; return acc
      | _ => throw "expected ',' or ')'"
    more [s]
  | _ => throw "expected a string or ')'"

def enftype : P Enftype := do
  match ← peek with
  | .ADD =>
    next
    match ← peek with
    | .SUB => next; return Enftype.causup
    | .QST => next; return Enftype.caubot
    | _ => return Enftype.cau
  | .SUB =>
    next
    match ← peek with
    | .ADD => next; return Enftype.causup
    | _ => return Enftype.sup
  | .QST =>
    next
    match ← peek with
    | .ADD => next; return Enftype.caubot
    | _ => return Enftype.bot
  | _ => return Enftype.obs

def lift {α} (x : Except String α) : P α := StateT.lift x

partial def predSigs (s : Sig) (rank : Nat) : P Sig := do
  match ← peek with
  | .EOF => return s
  | .FUN | .SFUN =>
    let strict := (← peek) == .SFUN
    next
    let f ← str
    let args ← argTts
    let ret ← ty (← retTt)
    predSigs (← lift (s.addFunc f args ret .External strict)) rank
  | .TFUN =>
    next
    let f ← str
    let args ← argTts
    let rets ← (← retTts).mapM ty
    predSigs (← lift (s.addTfunc f args rets)) rank
  | .PRD | .EXT =>
    let kind := if (← peek) == .PRD then PredKind.Predicate else .External
    next
    let p ← str
    let args ← argTts
    predSigs (← lift (s.addPred p args Enftype.obs 0 kind)) rank
  | .STR p =>
    next
    let args ← argTts
    let e ← enftype
    let r := if e.isObservable then 0 else rank
    let nextRank := if r == 0 then rank + 1 else rank
    predSigs (← lift (s.addPred p args e r .Trace)) nextRank
  | _ => throw "unexpected character"

end SigParse

/-- Read a signature file into the initial table. -/
def parseSig (src : String) : Except String Sig := do
  let ts ← SigParse.tokens src.toUTF8 0 #[]
  (SigParse.predSigs Sig.initial 0).run' (ts, 0)

end Efc
