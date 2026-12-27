import trusted.Program.Compiler.Syntax

/-! The lexer of formulas (`src/formula_lexer.mll`): at each position the longest match of
the rules, and of those the first, on bytes as ocamllex does. -/

namespace Efc.FloatFmt

/-- C's `strtod` on a decimal literal `digits[.digits]`. -/
def parseDecimal (s : String) : Float :=
  match s.splitOn "." with
  | [i] => Float.ofScientific i.toNat! false 0
  | [i, f] => Float.ofScientific (i ++ f).toNat! true f.length
  | _ => 0

end Efc.FloatFmt

namespace Efc

inductive Tok where
  | LPA | RPA | LBR | RBR | LCU | RCU
  | COMMA | SEMICOLON | DOT | COL | GETS | LET | IN | QST | EXC
  | EOF
  | INTERVAL (i : Interval)
  | STR (s : String) | QSTR (s : String) | INT (i : Int) | FLOAT (f : Float)
  | FALSE | TRUE
  | NOT | LT | GT | LEQ | GEQ | EQ | NEQ
  | AND | OR | IMP | IFF | EXISTS | FORALL
  | PREV | NEXT | ONCE | EVENTUALLY | HISTORICALLY | ALWAYS
  | SINCE | UNTIL | RELEASE | TRIGGER
  | ADD | SUB | MUL | DIV | POW | CONC
  | FADD | FSUB | FMUL | FDIV | FPOW
  | SUM | AVG | MED | CNT | MIN | MAX | STD
  deriving Inhabited

namespace Lexer

abbrev Bytes := ByteArray

def isLetter (c : UInt8) : Bool := (c ≥ 65 && c ≤ 90) || (c ≥ 97 && c ≤ 122)
def isDigit (c : UInt8) : Bool := c ≥ 48 && c ≤ 57
def isStrChar (c : UInt8) : Bool := isLetter c || isDigit c || c == 95 || c == 33
def isBlank (c : UInt8) : Bool := c == 32 || c == 9

def at? (b : Bytes) (i : Nat) : Option UInt8 := if h : i < b.size then some b[i] else none

def startsWith (b : Bytes) (i : Nat) (lit : String) : Bool :=
  let l := lit.toUTF8
  i + l.size ≤ b.size && (List.range l.size).all fun k => b[i + k]! == l[k]!

def span (b : Bytes) (i : Nat) (p : UInt8 → Bool) : Nat := Id.run do
  let mut j := i
  while j < b.size && p b[j]! do j := j + 1
  return j

def str (b : Bytes) (i j : Nat) : String := String.fromUTF8! (b.extract i j)

/-- The literal rules, in the order of the lexer, with their tokens. Skipped tokens are
`none`; `"(*"` and `'#'` are handled apart. -/
def literals : List (List String × Option Tok) :=
  [ (["\r\n", "\r", "\n"], none), ([","], some .COMMA), ([";"], some .SEMICOLON), (["."], some .DOT),
    ([":"], some .COL), (["+."], some .FADD), (["-."], some .FSUB), (["*."], some .FMUL),
    (["/."], some .FDIV), (["**."], some .FPOW), (["+"], some .ADD), (["-"], some .SUB),
    (["*"], some .MUL), (["**"], some .POW), (["/"], some .DIV), (["^"], some .CONC),
    (["?"], some .QST), (["!"], some .EXC), (["LET"], some .LET), (["IN"], some .IN),
    (["FALSE", "⊥"], some .FALSE), (["TRUE", "⊤"], some .TRUE), (["="], some .EQ),
    (["<-"], some .GETS), (["≤", "<="], some .LEQ), (["≠", "<>", "!="], some .NEQ),
    (["<"], some .LT), (["≥", ">="], some .GEQ), ([">"], some .GT), (["¬", "NOT"], some .NOT),
    (["∧", "AND"], some .AND), (["∨", "OR"], some .OR), (["→", "IMPLIES"], some .IMP),
    (["↔", "IFF"], some .IFF), (["∃", "EXISTS"], some .EXISTS), (["∀", "FORALL"], some .FORALL),
    (["SINCE", "S"], some .SINCE), (["UNTIL", "U"], some .UNTIL), (["RELEASE", "R"], some .RELEASE),
    (["TRIGGER", "T"], some .TRIGGER), (["NEXT", "X", "○"], some .NEXT),
    (["PREV", "PREVIOUS", "Y", "●"], some .PREV), (["GLOBALLY", "ALWAYS", "G", "□"], some .ALWAYS),
    (["EVENTUALLY", "F", "◊"], some .EVENTUALLY), (["GLOBALLY_PAST", "HISTORICALLY", "■"], some .HISTORICALLY),
    (["ONCE", "⧫"], some .ONCE), (["SUM"], some .SUM), (["AVG"], some .AVG), (["MED"], some .MED),
    (["CNT"], some .CNT), (["MIN"], some .MIN), (["MAX"], some .MAX), (["STD"], some .STD) ]

/-- The `string` regexp: `(letter | digit | '_' | '!')+ '\''*`; its end, if it matches. -/
def strEnd (b : Bytes) (i : Nat) : Option Nat :=
  let j := span b i isStrChar
  if j == i then none else some (span b j (· == 39))

/-- The interval rule; its end and the interval (or the error of `Interval.lex`). -/
def interval (b : Bytes) (i : Nat) : Option (Nat × Except String Interval) := do
  let l ← at? b i
  guard (l == 40 || l == 91)
  let p := span b (i + 1) isBlank
  let q := span b p isDigit
  guard (q > p)
  let iv := (str b p q).toInt!
  let p := span b q isBlank
  let u := (strEnd b p).getD p
  let us := str b p u
  let p := span b u isBlank
  guard (at? b p == some 44)
  let p := span b (p + 1) isBlank
  let (jEnd, js) ←
    if startsWith b p "INFINITY" then some (p + 8, "INFINITY")
    else if startsWith b p "∞" then some (p + 3, "∞")
    else if startsWith b p "*" then some (p + 1, "*")
    else
      let q := span b p isDigit
      if q > p then some (q, str b p q) else none
  -- digits may be followed by more digits in the unit: `digits` is greedy
  let p := span b jEnd isBlank
  let v := (strEnd b p).getD p
  let vs := str b p v
  let p := span b v isBlank
  let r ← at? b p
  guard (r == 41 || r == 93)
  return (p + 1, Interval.lex (Char.ofNat l.toNat) iv us js vs (Char.ofNat r.toNat))

/-- `(1, 2)`: two numbers without units, in round brackets. -/
def twoNumbers (b : Bytes) (i : Nat) : Bool :=
  let p := span b (i + 1) isBlank
  let q := span b p isDigit
  let c := span b q isBlank
  let r := span b (c + 1) isBlank
  let t := span b r isDigit
  at? b i == some 40 && q > p && at? b c == some 44 && t > r && at? b (span b t isBlank) == some 41

/-- The candidate matches at `i`: `(end, rule, token)`; rules are numbered in order.
    `prev` is the token before: after a name, `(1, 2)` is a list of arguments and no interval. -/
def candidates (b : Bytes) (i : Nat) (prev : Option Tok) : List (Nat × Nat × Except String (Option Tok)) := Id.run do
  let mut out := []
  -- blanks (rule 1)
  let j := span b i isBlank
  if j > i then out := (j, 1, .ok none) :: out
  let mut k := 2
  for (lits, tok) in literals do
    for lit in lits do
      if startsWith b i lit then out := (i + lit.toUTF8.size, k, .ok tok) :: out
    k := k + 1
  -- interval (after the operators), then brackets
  let args := prev matches some (.STR _) && twoNumbers b i
  if let some (e, iv) := if args then none else interval b i then out := (e, 100, iv.map (some ∘ .INTERVAL)) :: out
  for (lit, tok) in [("(", Tok.LPA), (")", .RPA), ("[", .LBR), ("]", .RBR), ("{", .LCU), ("}", .RCU)] do
    if startsWith b i lit then out := (i + 1, 101, .ok (some tok)) :: out
  -- digits, float, string
  let d := span b i isDigit
  if d > i then
    out := (d, 102, .ok (some (.INT (str b i d).toInt!))) :: out
    if at? b d == some 46 then
      let f := span b (d + 1) isDigit
      out := (f, 103, .ok (some (.FLOAT (FloatFmt.parseDecimal (str b i f))))) :: out
  if let some e := strEnd b i then out := (e, 104, .ok (some (.STR (str b i e)))) :: out
  -- quoted string
  if at? b i == some 34 then
    let mut p := i + 1
    let mut closed := false
    while p < b.size && !closed do
      if b[p]! == 34 then closed := true
      else if b[p]! == 92 then p := p + 2
      else p := p + 1
    if closed && p < b.size then out := (p + 1, 105, .ok (some (.QSTR (str b (i + 1) p)))) :: out
  return out

/-- Skip a nested comment `(* … *)` that starts at `i`. -/
partial def comment (b : Bytes) (i : Nat) : Except String Nat :=
  if i ≥ b.size then .error "Unterminated comment"
  else if startsWith b i "*)" then .ok (i + 2)
  else if startsWith b i "(*" then do comment b (← comment b (i + 2))
  else .ok (i + 1) >>= comment b

partial def tokens (b : Bytes) (i : Nat) (acc : Array Tok) : Except String (Array Tok) := do
  if i ≥ b.size then return acc.push .EOF
  if startsWith b i "(*" then return ← tokens b (← comment b (i + 2)) acc
  if b[i]! == 35 then
    let j := span b i (fun c => c != 10 && c != 13)
    if j ≥ b.size then return acc.push .EOF
    return ← tokens b j acc
  let cs := candidates b i acc.back?
  match cs with
  | [] => throw s!"unexpected character: `{str b i (i + 1)}'"
  | c :: cs =>
    let (e, _, t) := cs.foldl (fun best x =>
      if x.1 > best.1 || (x.1 == best.1 && x.2.1 < best.2.1) then x else best) c
    match ← t with
    | none => tokens b e acc
    | some t => tokens b e (acc.push t)

end Lexer

def lex (s : String) : Except String (Array Tok) := Lexer.tokens s.toUTF8 0 #[]

end Efc
