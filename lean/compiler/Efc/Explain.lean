/-
  **Why a policy is refused, in words**: for `compileBytes` only. When the verified compiler
  refuses a policy, `explain` runs the front stages again to say which part is wrong: the
  signature, the formula's text, the formula against the signature, or whether EnfFlash finds a
  way to enforce it (its check is sound, not complete: it may refuse a policy that another
  enforcer, or the same policy written otherwise, could enforce). Only a
  policy that passes all of them is "not in the verified fragment". It changes no answer: which
  policies are refused is decided by `compileExportWith` before, and no theorem uses this file.
-/
import trusted.Program.Compiler.Parser
import Efc.Export

namespace Efc.Explain

/-- A token as it is written. -/
def tokStr : Tok → String
  | .LPA => "(" | .RPA => ")" | .LBR => "[" | .RBR => "]" | .LCU => "{" | .RCU => "}"
  | .COMMA => "," | .SEMICOLON => ";" | .DOT => "." | .COL => ":" | .GETS => "<-"
  | .LET => "LET" | .IN => "IN" | .QST => "?" | .EXC => "!" | .EOF => "the end of the formula"
  | .INTERVAL _ => "an interval" | .STR s => s | .QSTR s => s!"\"{s}\"" | .INT i => toString i
  | .FLOAT f => toString f | .FALSE => "FALSE" | .TRUE => "TRUE"
  | .NOT => "NOT" | .LT => "<" | .GT => ">" | .LEQ => "<=" | .GEQ => ">=" | .EQ => "=" | .NEQ => "<>"
  | .AND => "AND" | .OR => "OR" | .IMP => "IMPLIES" | .IFF => "IFF" | .EXISTS => "EXISTS" | .FORALL => "FORALL"
  | .PREV => "PREV" | .NEXT => "NEXT" | .ONCE => "ONCE" | .EVENTUALLY => "EVENTUALLY"
  | .HISTORICALLY => "HISTORICALLY" | .ALWAYS => "ALWAYS"
  | .SINCE => "SINCE" | .UNTIL => "UNTIL" | .RELEASE => "RELEASE" | .TRIGGER => "TRIGGER"
  | .ADD => "+" | .SUB => "-" | .MUL => "*" | .DIV => "/" | .POW => "**" | .CONC => "^"
  | .FADD => "+." | .FSUB => "-." | .FMUL => "*." | .FDIV => "/." | .FPOW => "**."
  | .SUM => "SUM" | .AVG => "AVG" | .MED => "MED" | .CNT => "CNT" | .MIN => "MIN" | .MAX => "MAX" | .STD => "STD"

/-- `syntax error at token i: what`, with the token named: `at «)»` (its number is of no use). -/
def syntaxError (formula e : String) : String :=
  match e.splitOn "syntax error at token " with
  | [_, rest] => match rest.splitOn ": " with
    | i :: what =>
      match i.toNat?, lex formula with
      | some k, .ok ts =>
        let place := match ts[k]? with | some .EOF => "at the end of the formula" | some t => s!"at «{tokStr t}»" | none => s!"at token {k}"
        s!"syntax error {place}: {": ".intercalate what}"
      | _, _ => e
    | [] => e
  | _ => e

/-- The typing's errors, in words. -/
def typing (e : String) : String :=
  match e.splitOn "Not_found: " with
  | [_, x] => s!"{x} is not declared in the signature"
  | _ => match e.splitOn "arity of " with
    | [_, rest] => match rest.splitOn " is " with
      | [p, n] => s!"{p} is applied to another number of arguments than the {n} that the signature declares"
      | _ => e
    | _ => e

/-- The enforcement stage's errors, in words; `free`, the formula's free variables. -/
def enforcing (free : List String) (e : String) : String :=
  if e == "this formula is not enforceable" then
    "EnfFlash cannot enforce the policy: it finds no way to make it hold by causing and suppressing \
     only the events that the signature marks with + and -"
  else if e == "this formula is not closed" then
    match free.eraseDups with
    | [] => "the formula is not closed"
    | [x] => s!"the formula is not closed: the variable {x} is not bound by a quantifier"
    | xs => s!"the formula is not closed: the variables {", ".intercalate xs} are not bound by a quantifier"
  else s!"EnfFlash cannot enforce the policy: {e}"

/-- The first front stage that fails on the policy, if one does: its own message, and in words. -/
def stage (formula sig : String) (fixSince unverified : Bool) : Option (String × String) :=
  match parseSig sig with
  | .error x => some (x, s!"the signature cannot be read: {x}")
  | .ok sg =>
    match parseFormula formula with
    | .error x => some (x, s!"the formula cannot be read: {syntaxError formula x}")
    | .ok sf =>
      match Formula.init sf with
      | .error x => some (x, s!"the formula cannot be read: {x}")
      | .ok f =>
        match typedCopy sg (if unverified then acSimplify f else firstPass false f) with
        | .error x => some (x, s!"the formula does not fit the signature: {typing x}")
        | .ok tf =>
          match lformula fixSince true tf >>= Enf.enforce sg Span.zero true with
          | .error x => some (x, enforcing (fv f) x)
          | .ok _ => none

/-- What `Pol.whyNot` said of the future, or `Pol.whyAll` of a variable. -/
def future (e : String) : String :=
  match ["; the policy reads ", "; an aggregation reads ", "; the policy asks "].findSome? fun k =>
      match e.splitOn k with | _ :: r :: _ => some (k ++ (r.splitOn "); refused").headD "") | _ => none with
  | some s => s
  | none => ""

/-- Why `compileExportWith` refused the policy, `e` its message, said by the first front stage that
    fails, if one does; `e` itself otherwise (for a policy that EnfFlash can enforce but that is
    outside the verified fragment, the
    reason the fragment's checks give; or another refusal, such as a missing function). With
    `unverified`, `e` is replaced only if it is that stage's own message. -/
def explain (formula sig : String) (fixSince unverified : Bool) (e : String) : String :=
  match stage formula sig fixSince unverified with
  | some (x, words) =>
    if e.startsWith "the policy is not in the verified fragment (" || (unverified && x == e) then words ++ future e else e
  | none => e

end Efc.Explain
