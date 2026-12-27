import trusted.Program.Compiler.Lexer

/-! The parser of formulas (`src/formula_parser.mly`). Menhir resolves the conflicts of
the grammar by the precedences of its tokens; precedence climbing does the same here. A
rule whose body is a formula (`EXISTS x. e`, `uop e`, `LET … IN e`) reduces when the
next token's precedence is at most its own (all are left associative), so its body is
parsed at its precedence plus one. -/

namespace Efc

/-- The precedences of the grammar, from `%left IN` (1) up to `%left NOT` (14). -/
def precIN := 1
def precSEMI := 2
def precEXISTS := 3
def precIFF := 4
def precIMP := 5
def precOR := 6
def precAND := 7
def precSINCE := 8
def precPREV := 9
def precCMP := 10
def precADD := 11
def precMUL := 12
def precPOW := 13
def precNOT := 14

abbrev P := StateT Nat (Except String)

namespace Parser

variable (ts : Array Tok)

def peek (k : Nat := 0) : P Tok := do return ts.getD ((← get) + k) .EOF
def adv : P Unit := modify (· + 1)

def err {α} (what : String) : P α := do throw s!"syntax error at token {← get}: {what}"

def expectStr : P String := do
  match ← peek ts with
  | .STR s => adv; return s
  | _ => err "expected a name"

def expect (ok : Tok → Bool) (what : String) : P Unit := do
  if ok (← peek ts) then adv else err what

/-- `separated_list (COMMA, STR)`. -/
partial def strsOrEmpty : P (List String) := do
  match ← peek ts with
  | .STR s =>
    adv
    match ← peek ts with
    | .COMMA => adv; return s :: (← strsNonempty)
    | _ => return [s]
  | _ => return []
where strsNonempty : P (List String) := do
  let s ← expectStr ts
  match ← peek ts with
  | .COMMA => adv; return s :: (← strsNonempty)
  | _ => return [s]

def strs : P (List String) := strsOrEmpty.strsNonempty ts

def side : P Side := do
  adv  -- COL
  match ← peek ts with
  | .STR s => adv; match Side.ofString s with | .ok x => return x | .error e => throw e
  | .RELEASE => adv; return .R
  | _ => err "expected a side"

/-- The infix operators: their precedence and associativity (`true`: right). -/
def infixPrec : Tok → Option (Nat × Bool)
  | .IFF => some (precIFF, false) | .IMP => some (precIMP, true)
  | .OR => some (precOR, false) | .AND => some (precAND, false)
  | .SINCE | .UNTIL | .RELEASE | .TRIGGER => some (precSINCE, false)
  | .LT | .GT | .LEQ | .GEQ | .EQ | .NEQ => some (precCMP, false)
  | .ADD | .SUB | .FADD | .FSUB | .CONC => some (precADD, false)
  | .MUL | .DIV | .FMUL | .FDIV => some (precMUL, false)
  | .POW | .FPOW => some (precPOW, false)
  | _ => none

def nonassoc (p : Nat) : Bool := p == precSINCE || p == precCMP

def bopOf : Tok → Option Bop
  | .AND => some .and | .OR => some .or | .IMP => some .imp
  | .ADD => some .add | .SUB => some .sub | .MUL => some .mul | .DIV => some .div | .POW => some .pow
  | .FADD => some .fadd | .FSUB => some .fsub | .FMUL => some .fmul | .FDIV => some .fdiv
  | .FPOW => some .fpow | .EQ => some .eq | .NEQ => some .neq | .LT => some .lt | .LEQ => some .leq
  | .GT => some .gt | .GEQ => some .geq | .CONC => some .conc
  | _ => none

def btopOf : Tok → Option Btop
  | .SINCE => some .since | .UNTIL => some .until | .RELEASE => some .release
  | .TRIGGER => some .trigger | _ => none

def utopOf : Tok → Option Utop
  | .PREV => some .prev | .NEXT => some .next | .ALWAYS => some .always
  | .HISTORICALLY => some .historically | .EVENTUALLY => some .eventually | .ONCE => some .once
  | _ => none

def aopOf : Tok → Option Aop
  | .SUM => some .sum | .AVG => some .avg | .MED => some .med | .CNT => some .cnt
  | .MIN => some .min | .MAX => some .max | .STD => some .std | _ => none

mutual

/-- A formula whose operators all have precedence at least `min`. -/
partial def expr (min : Nat) : P SFormula := do
  let lhs ← prefixE
  infixLoop min lhs

partial def infixLoop (min : Nat) (lhs : SFormula) : P SFormula := do
  let t ← peek ts
  -- `e ; x <- e`
  if let .SEMICOLON := t then
    if let (.STR x, .GETS) := (← peek ts 1, ← peek ts 2) then
      if precSEMI ≥ min then
        adv; adv; adv
        let rhs ← expr (precSEMI + 1)
        return ← infixLoop min (.assign lhs x rhs)
    return lhs
  match infixPrec t with
  | none => return lhs
  | some (p, right) =>
    if p < min then return lhs
    adv
    let next := if right then p else p + 1
    let node ← match t with
      | .AND | .OR | .IMP =>
        let s ← if let .COL := ← peek ts then some <$> side ts else pure none
        let rhs ← expr next
        pure (.bop s lhs (bopOf t).get! rhs)
      | .IFF =>
        let s ← if let .COL := ← peek ts then do
            adv
            let a ← expectStr ts
            expect ts (fun | .COMMA => true | _ => false) "expected ,"
            let b ← expectStr ts
            match Side.ofString a, Side.ofString b with
            | .ok a, .ok b => pure (some (a, b))
            | .error e, _ | _, .error e => throw e
          else pure none
        let rhs ← expr next
        pure (.bop2 s lhs rhs)
      | .SINCE | .UNTIL | .RELEASE | .TRIGGER =>
        let i ← if let .INTERVAL i := ← peek ts then adv; pure i else pure Interval.full
        let s ← if let .COL := ← peek ts then some <$> side ts else pure none
        let rhs ← expr next
        pure (.btop s i lhs (btopOf t).get! rhs)
      | _ =>
        let rhs ← expr next
        pure (.bop none lhs (bopOf t).get! rhs)
    if nonassoc p then
      if let some (p', _) := infixPrec (← peek ts) then
        if p' == p then err "non-associative operator"
    infixLoop min node

partial def terms : P (List SFormula) := do
  if let .RPA := ← peek ts then return []
  let e ← expr 0
  match ← peek ts with
  | .COMMA => adv; return e :: (← terms1)
  | _ => return [e]

partial def terms1 : P (List SFormula) := do
  let e ← expr 0
  match ← peek ts with
  | .COMMA => adv; return e :: (← terms1)
  | _ => return [e]

partial def prefixE : P SFormula := do
  let t ← peek ts
  match t with
  | .LPA =>
    adv
    let e ← expr 0
    expect ts (fun | .RPA => true | _ => false) "expected )"
    return e
  | .TRUE => adv; return .const (.bool true)
  | .FALSE => adv; return .const (.bool false)
  | .INT i => adv; return .const (.int i)
  | .FLOAT f => adv; return .const (.float f)
  | .QSTR s => adv; return .const (.str s)
  | .STR s =>
    match ← peek ts 1 with
    | .LPA =>
      adv; adv
      let args ← terms
      expect ts (fun | .RPA => true | _ => false) "expected )"
      return .app s args
    | .GETS =>
      match aopOf (← peek ts 2) with
      | some a =>
        adv; adv; adv
        expect ts (fun | .LPA => true | _ => false) "expected ("
        let e ← expr 0
        expect ts (fun | .SEMICOLON => true | _ => false) "expected ;"
        let gs ← strsOrEmpty ts
        expect ts (fun | .SEMICOLON => true | _ => false) "expected ;"
        let f ← expr 0
        expect ts (fun | .RPA => true | _ => false) "expected )"
        return .agg s a e gs f
      | none => adv; return .var s
    | _ => adv; return .var s
  | .LET =>
    adv
    let r ← expectStr ts
    expect ts (fun | .LPA => true | _ => false) "expected ("
    let ps ← typedVars
    expect ts (fun | .RPA => true | _ => false) "expected )"
    let ty ← match ← peek ts with
      | .QST => adv; pure (some Enftype.bot)
      | .EXC => adv; pure (some Enftype.obs)
      | .SUB => adv; pure (some Enftype.sup)
      | .ADD =>
        adv
        if let .SUB := ← peek ts then adv; pure (some Enftype.causup) else pure (some Enftype.cau)
      | _ => pure none
    expect ts (fun | .EQ => true | _ => false) "expected ="
    let e ← expr 0
    expect ts (fun | .IN => true | _ => false) "expected IN"
    let body ← expr (precIN + 1)
    return .slet r ty ps e body
  | .LBR =>
    adv
    let xs ← strs ts
    expect ts (fun | .RBR => true | _ => false) "expected ]"
    expect ts (fun | .GETS => true | _ => false) "expected <-"
    let op ← expectStr ts
    expect ts (fun | .LPA => true | _ => false) "expected ("
    expect ts (fun | .LBR => true | _ => false) "expected ["
    let args ← terms
    expect ts (fun | .RBR => true | _ => false) "expected ]"
    expect ts (fun | .SEMICOLON => true | _ => false) "expected ;"
    let gs ← strsOrEmpty ts
    expect ts (fun | .SEMICOLON => true | _ => false) "expected ;"
    let f ← expr 0
    expect ts (fun | .RPA => true | _ => false) "expected )"
    return .top xs op args gs f
  | .SUB => adv; return .uop .usub (← expr (precADD + 1))
  | .FSUB => adv; return .uop .ufsub (← expr (precADD + 1))
  | .NOT => adv; return .uop .unot (← expr (precNOT + 1))
  | .EXISTS | .FORALL =>
    adv
    let xs ← strs ts
    expect ts (fun | .DOT => true | _ => false) "expected ."
    let body ← expr (precEXISTS + 1)
    return if let .EXISTS := t then .sexists xs body else .sforall xs body
  | .LCU =>
    adv
    let l ← match ← peek ts with
      | .QSTR l => adv; pure l
      | _ => err "expected a label"
    expect ts (fun | .RCU => true | _ => false) "expected }"
    expect ts (fun | .LCU => true | _ => false) "expected {"
    let e ← expr 0
    expect ts (fun | .RCU => true | _ => false) "expected }"
    return .label l e
  | _ =>
    match utopOf t with
    | some u =>
      adv
      let i ← if let .INTERVAL i := ← peek ts then adv; pure i else pure Interval.full
      return .utop i u (← expr (precPREV + 1))
    | none => err "unexpected token"

partial def typedVars : P (List (String × Option Ty)) := do
  match ← peek ts with
  | .STR _ => typedVars1
  | _ => return []

partial def typedVars1 : P (List (String × Option Ty)) := do
  let x ← expectStr ts
  let ty ← if let .COL := ← peek ts then do
      adv
      match Ty.ofString (← expectStr ts) with
      | .ok t => pure (some t)
      | .error e => throw e
    else pure none
  match ← peek ts with
  | .COMMA => adv; return (x, ty) :: (← typedVars1)
  | _ => return [(x, ty)]

end

end Parser

def parseFormula (s : String) : Except String SFormula := do
  let ts ← lex s
  let (f, i) ← (Parser.expr ts 0).run 0
  match ts.getD i .EOF with
  | .EOF => return f
  | _ => throw s!"syntax error at token {i}: expected the end"

end Efc
