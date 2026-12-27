/-
  **The reader of `.ef` files** (`parse`): the text of a program, as `efc dump-ef` prints it, to what it says
  (`Source`). The Python bodies are cut out first, line by line (`cut`): a line that begins with `pyinit`, `fun `,
  `sfun ` or `tfun ` and ends with `{` opens a body, which ends at the next line that is `}` alone. The theorem does not use them.
  Labels, `sync;`, `incremental T` and `// comments` do not change the program.
-/
import trusted.Ef.Source

namespace Efc.EF.Src

namespace Read

/-- A token: a name or keyword, a number, a string, a symbol or a label; with its line. -/
inductive K where
  | id (s : String) | num (s : String) | str (s : String) | sym (s : String) | lab
  deriving BEq

def isId (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.'

def syms : List String :=
  [":=", "==", "!=", "<=", ">=", "(", ")", "{", "}", "[", "]", ";", ",", ":", "&", "|", "!", "+", "-", "*", "<", ">"]

/-- The text without the Python bodies (their lines empty, so that the others keep their numbers), and the bodies,
    each after the line that opens it. -/
def cut : List String → Option (String × List String) → List String × List (String × String)
  | [], _ => ([], [])
  | l :: ls, none =>
    let opens := (l.startsWith "pyinit" || l.startsWith "fun " || l.startsWith "sfun " || l.startsWith "tfun ") &&
      l.endsWith "{"
    let (t, b) := cut ls (if opens then some (l, []) else none)
    (l :: t, b)
  | l :: ls, some (h, body) =>
    if l == "}" then let (t, b) := cut ls none; (l :: t, (h, "\n".intercalate body.reverse) :: b)
    else let (t, b) := cut ls (some (h, l :: body)); ("" :: t, b)

/-- The tokens of `cs`, which begins on line `n`. -/
partial def lex (n : Nat) : List Char → Except String (List (K × Nat))
  | [] => pure []
  | '\n' :: cs => lex (n + 1) cs
  | '/' :: '/' :: cs => lex n (cs.dropWhile (· != '\n'))
  | '"' :: cs => do
    let s := cs.takeWhile (· != '"')
    if s.length == cs.length then throw s!"line {n}: a string that does not end"
    return (.str (String.ofList s), n) :: (← lex (n + (s.filter (· == '\n')).length) (cs.drop (s.length + 1)))
  | '@' :: '<' :: cs => do
    let s := cs.takeWhile (· != '>')
    if s.length == cs.length then throw s!"line {n}: a label that does not end"
    return (.lab, n) :: (← lex n (cs.drop (s.length + 1)))
  | '@' :: cs => return (.lab, n) :: (← lex n (cs.dropWhile isId))
  | c :: cs =>
    if c == ' ' || c == '\t' || c == '\r' then lex n cs
    else if c.isDigit || (c == '-' && (cs.head?.any Char.isDigit)) then
      let s := c :: cs.takeWhile (fun d => d.isDigit || "eE+-.".contains d)
      return (.num (String.ofList s), n) :: (← lex n (cs.drop (s.length - 1)))
    else if c.isAlpha || c == '_' then
      let s := c :: cs.takeWhile isId
      return (.id (String.ofList s), n) :: (← lex n (cs.drop (s.length - 1)))
    else match syms.find? (fun s => (c :: cs).take s.length == s.toList) with
      | some s => return (.sym s, n) :: (← lex n (cs.drop (s.length - 1)))
      | none => throw s!"line {n}: unexpected character `{c}'"

/-- A number: an integer, or a float `d[.d][e±d]`, exactly rounded. -/
def number (s : String) : Option Val := do
  let (neg, s) := if s.startsWith "-" then (true, String.ofList (s.toList.drop 1)) else (false, s)
  let (m, e) ← match (s.replace "E" "e").splitOn "e" with
    | [m] => some (m, "0")
    | [m, e] => some (m, e)
    | _ => none
  let (i, f) ← match m.splitOn "." with | [i] => some (i, "") | [i, f] => some (i, f) | _ => none
  let d ← (i ++ f).toNat?
  let x : Int ← (if e.startsWith "+" then String.ofList (e.toList.drop 1) else e).toInt?
  if f.isEmpty && x == 0 && !s.contains 'e' && !s.contains 'E' then return .int (if neg then -d else d)
  let k := x - f.length
  let v := if k ≥ 0 then Float.ofScientific (d * 10 ^ k.toNat) false 0 else Float.ofScientific d true (-k).toNat
  return .float (if neg then -v else v)

/-- The parser: the tokens left, and the number of `_` so far. -/
abbrev P := StateT (List (K × Nat) × Nat) (Except String)

def fail {α} (m : String) : P α := do
  throw s!"line {((← get).1.head?.map (·.2)).getD 0}: {m}"
def peek : P (Option K) := return (← get).1.head?.map (·.1)
def next : P K := do
  match (← get).1 with
  | [] => fail "the file ends too early"
  | (k, _) :: ts => modify (fun s => (ts, s.2)); return k
def eat (s : String) : P Bool := do
  if (← peek) == some (.sym s) then let _ ← next; return true else return false
def sym (s : String) : P Unit := do if !(← eat s) then fail s!"expected {s}"
def isKw (s : String) : P Bool := return (← peek) == some (.id s)
def kw (s : String) : P Unit := do if (← isKw s) then let _ ← next else fail s!"expected {s}"
def ident : P String := do match ← peek with | some (.id s) => let _ ← next; return s | _ => fail "expected a name"
def nat : P Nat := do
  match ← next with
  | .num s => (match s.toNat? with | some n => return n | none => fail s!"{s} is not a natural number")
  | _ => fail "expected a number"

partial def list {α} (p : P α) (close : String) : P (List α) := do
  if ← eat close then return []
  let x ← p
  if ← eat close then return [x]
  sym ","; return x :: (← list p close)

def lit? : K → Option Val
  | .num s => number s | .str s => some (.str s) | .id "true" => some (.bool true) | .id "false" => some (.bool false)
  | _ => none

def ty : P Ty := do
  let t ← ident
  match [("int", Ty.int), ("str", .str), ("float", .float)].lookup t with
  | some t => return t
  | none => fail s!"{t} is not a type (int, str, float)"

def cols : P (List (String × Ty)) := do sym "("; list (do let x ← ident; sym ":"; return (x, ← ty)) ")"

partial def term : P TE := do
  match ← peek with
  | some (.id s) =>
    if s == "true" || s == "false" then let _ ← next; return .lit (.bool (s == "true"))
    let _ ← next; if ← eat "(" then return .app s (← list term ")") else return .var s
  | some k => match lit? k with | some v => let _ ← next; return .lit v | none => fail "expected a term"
  | none => fail "expected a term"

def cmps : List (String × Cmp) := [("==", .eq), ("!=", .neq), ("<", .lt), ("<=", .le), (">", .gt), (">=", .ge)]

mutual
/-- `a | b | c` is `(a | b) | c`, and so for `&`, as in the grammar at tag before-cleanup. -/
partial def filt : P FE := do ors (← conj)
partial def ors (a : FE) : P FE := do if ← eat "|" then ors (.or a (← conj)) else return a
partial def conj : P FE := do ands (← neg)
partial def ands (a : FE) : P FE := do if ← eat "&" then ands (.and a (← neg)) else return a
partial def neg : P FE := do
  if ← eat "!" then return .not (← atom) else atom
partial def atom : P FE := do
  if ← eat "(" then let f ← filt; sym ")"; return f
  let t ← term
  match (← peek) with
  | some (.sym s) => if let some op := cmps.lookup s then let _ ← next; return .cmp t op (← term)
  | _ => pure ()
  match t with
  | .app p ts => return .lookup p ts
  | .lit (.bool b) => return .bool b
  | _ => fail "expected a condition"
end

/-- An argument of a guard; `_` gets a variable of its own, `~_n`, a name that no file can have. -/
def arg : P PA := do
  if (← peek) == some (.id "_") then
    let _ ← next; let n := (← get).2; modify (fun s => (s.1, n + 1)); return .var s!"~_{n}"
  match ← peek with
  | some (.id x) => let _ ← next; return .var x
  | some k => match lit? k with | some v => let _ ← next; return .lit v | none => fail "expected an argument"
  | none => fail "expected an argument"

def guard : P GP := do
  let p ← ident
  if ← eat "==" then match lit? (← next) with | some v => return .eqConst p v | none => fail "expected a value"
  sym "("; return .event p (← list arg ")")

partial def guards : P (List GP) := do let g ← guard; if ← eat "&" then return g :: (← guards) else return [g]
partial def disj : P (List (List GP)) := do
  let k ← guards; if ← isKw "or" then let _ ← next; return k :: (← disj) else return [k]

/-- `{ clause }`. -/
def clause : P EClause := do
  sym "{"
  let ps ← if ← isKw "if" then pure [] else disj
  let f ← if ← isKw "if" then do let _ ← next; filt else pure (.bool true)
  sym "}"; return ⟨ps, f⟩

def aggOps : List (String × AggOp) :=
  [("SUM", .sum), ("AVG", .avg), ("MED", .med), ("CNT", .cnt), ("MIN", .min), ("MAX", .max), ("STD", .std)]

/-- `group_by [g, …] [incremental f] [returns [r, …]] over`: the groups, and the names after `returns`. -/
def groupBy : P (List String × Option (List String)) := do
  kw "group_by"; sym "["; let gs ← list ident "]"
  if ← isKw "incremental" then let _ ← next; let _ ← ident
  let rs ← if ← isKw "returns" then do let _ ← next; sym "["; some <$> list ident "]" else pure none
  kw "over"; return (gs, rs)

/-- An item that may have a label. -/
def item (sec : Bool) : P SrcItem := do
  if (← peek) == some .lab then let _ ← next
  let k ← ident
  match k with
  | "let" | "filter" =>
    if k == "filter" then kw "let"
    let p ← ident; let cs ← cols; sym ":="; return .let_ (k == "filter") p cs (← clause)
  | "lagged" | "table" =>
    if k == "lagged" then kw "table"
    let p ← ident; let cs ← cols
    let w ← if ← eat "[" then do
        kw "window"
        let a ← nat
        let b ← if ← eat "*" then pure none else some <$> nat
        sym "]"
        pure (some (a, b))
      else pure none
    sym ":="; kw "add"; let a ← clause
    let r ← if ← isKw "remove" then do let _ ← next; some <$> clause else pure none
    sym ";"; return .table (k == "lagged") p cs w a r
  | "agg" | "tableop" =>
    kw "let"; let p ← ident; let cs ← cols; sym ":="
    let f ← ident
    let op ← if k == "agg" then match aggOps.lookup f with
        | some o => pure (Core.Operator.builtin o) | none => fail s!"{f} is not an aggregation (SUM, AVG, …)"
      else pure (.python f)
    sym "("; let ts ← list term ")"; let (gs, rs) ← groupBy; let c ← clause; sym ";"
    let rest := (cs.map (·.1)).filter (!gs.contains ·)
    let rs ← match k, rs with
      | "agg", none => if rest.length == 1 then pure rest else fail s!"{p}: one column must not be a group"
      | "agg", some _ => fail s!"{p}: returns is for tableop"
      | _, rs => pure (rs.getD rest)
    return .agg p cs op ts gs rs c
  | "rule" =>
    if !sec then fail "a rule before the first section (section fixpoint; or section once;)"
    let cause ← if ← eat "+" then pure true else if ← eat "-" then pure false else fail "expected + or -"
    let p ← ident; sym "("; let ts ← list term ")"
    let second := ((← get).1.drop 1).head?.map (·.1)
    let d ← if (← peek) == some (.sym "[") && second == some (.id "delay") then do
        sym "["; kw "delay"; let d ← nat; sym "]"; pure (some d) else pure none
    let n ← if ← eat "[" then do kw "next"; let n ← nat; sym "]"; pure (some n) else pure none
    sym ":="; kw "trigger"; let c ← clause
    let v ← if ← isKw "validate" then do let _ ← next; sym "{"; let f ← filt; sym "}"; pure f else pure (.bool true)
    sym ";"; return .rule cause p ts d n c v
  | _ => fail s!"expected an item (let, table, agg let, tableop let, rule), not {k}"

/-- After a Python body: the next token must begin a declaration or an item. -/
def afterBody : P Unit := do
  match ← peek with
  | none | some .lab => pure ()
  | some (.id k) =>
    if !["event", "fun", "sfun", "tfun", "pyinit", "section", "sync", "let", "filter", "lagged", "table", "agg", "tableop",
      "rule"].contains k then fail "a line `}` alone ends the Python body above, and what follows it is not EF"
  | _ => fail "a line `}` alone ends the Python body above, and what follows it is not EF"

/-- A function, after `fun` or `sfun`. -/
def func : P (String × List Ty × Ty) := do
  let f ← ident; let cs ← cols; sym ":"; let r ← ty; sym "{"; sym "}"; afterBody
  return (f, cs.map (·.2), r)

/-- The program: declarations and items, in the order of the file. -/
partial def top (s : Source) (sec : Bool) : P Source := do
  match ← peek with
  | none => return { s with events := s.events.reverse, funs := s.funs.reverse, items := s.items.reverse }
  | some (.id "event") =>
    let _ ← next; let p ← ident; sym "("; let ts ← list ty ")"; sym ";"
    top { s with events := (p, ts) :: s.events } sec
  | some (.id "fun") =>
    let _ ← next; let f ← func; top { s with funs := f :: s.funs } sec
  | some (.id "sfun") =>
    let _ ← next; let f ← func; top { s with funs := f :: s.funs, stable := f.1 :: s.stable } sec
  | some (.id "tfun") => let _ ← next; let _ ← ident; sym "{"; sym "}"; afterBody; top s sec
  | some (.id "pyinit") => let _ ← next; sym "{"; sym "}"; afterBody; top s sec
  | some (.id "sync") => let _ ← next; sym ";"; top s sec
  | some (.id "section") =>
    let _ ← next
    let fix ← if ← isKw "fixpoint" then pure true else if ← isKw "once" then pure false
      else fail "expected fixpoint or once"
    let _ ← next; sym ";"; top { s with items := .sec fix :: s.items } true
  | _ => let i ← item sec; top { s with items := i :: s.items } sec

end Read

/-- **The reader**: the program that the file `text` says, and its Python bodies. -/
def read (text : String) : Except String (Source × List (String × String)) := do
  let (ls, py) := Read.cut (text.splitOn "\n") none
  let ts ← match Read.lex 1 ("\n".intercalate ls).toList with
    | .ok ts => pure ts
    | .error e => throw (if py.isEmpty then e else e ++ " (in Python? a line `}` alone ends a Python body)")
  let (s, _) ← (Read.top ⟨[], [], [], []⟩ false).run (ts, 0)
  return (s, py)

def parse (text : String) : Except String Source := (·.1) <$> read text

end Efc.EF.Src
