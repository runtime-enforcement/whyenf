/-
  **The functions of a program**: which functions and events a signature declares, and the Python text of the functions
  (`funDecls`, `tfunDecls`): the bodies of the user's functions, taken from the Python file by `parsePythonFunctions`, and those
  of the built-in ones (`builtinToPython`). The compiler puts this text into its result; no theorem says anything of it.
-/
import trusted.Ef.Program

namespace Efc

/-- Finite maps, as association lists (only lookups and updates are needed). -/
abbrev AMap (α : Type) := List (String × α)

def AMap.find {α} (m : AMap α) (k : String) : Option α := (List.find? (·.1 == k) m).map (·.2)
def AMap.set {α} (m : AMap α) (k : String) (a : α) : AMap α := (k, a) :: m.filter (·.1 != k)

namespace EF

structure EventDecl where
  name : String
  types : List Ty

structure FunDecl where
  name : String
  paramNames : List String
  paramTypes : List Ty
  ret : Ty
  body : String
  /-- A function of the user that the signature declares strict (`sfun`): the printer writes `sfun`. The built-ins
      stay `fun`. -/
  stable : Bool := false

structure TFunDecl where
  name : String
  body : String

/-! ### String helpers (Base's) -/

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r' || c.toNat == 11 || c.toNat == 12
def lstrip (s : String) : String := String.ofList (s.toList.dropWhile isWs)
def rstrip (s : String) : String := String.ofList (s.toList.reverse.dropWhile isWs).reverse
def strip (s : String) : String := lstrip (rstrip s)

/-- `String.split_lines`. -/
def splitLines (s : String) : List String :=
  if s.isEmpty then [] else
  let ls := s.splitOn "\n"
  let ls := if ls.getLast? == some "" then ls.dropLast else ls
  ls.map fun l => if l.toList.getLast? == some '\r' then String.ofList l.toList.dropLast else l

/-- `String.lsplit2 ~on`. -/
def lsplit2 (s : String) (c : Char) : Option (String × String) :=
  let cs := s.toList
  match cs.findIdx? (· == c) with
  | some i => some (String.ofList (cs.take i), String.ofList (cs.drop (i + 1)))
  | none => none

def sortStrs (xs : List String) : List String := xs.mergeSort fun a b => decide (a ≤ b)

def isPrefix (s p : String) : Bool := p.toList.isPrefixOf s.toList
def dropPrefix (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)

/-! ### Declarations -/

def tttToEf : TTT → Ty
  | .const t => t
  | _ => .int

/-- The entries of the signature, one per name. -/
def sigEntries (sg : Sig) : List (String × SigEntry) :=
  (sg.map (·.1)).eraseDups.filterMap fun k => (sg.find? k).map (k, ·)

def eventDecls (sg : Sig) : List EventDecl :=
  let es := (sigEntries sg).filterMap fun (k, e) => match e with
    | .pred p => if p.kind == .Trace && k != "~tp" && k != "tick" then
        some ({ name := k, types := p.argTtts.map fun (_, t) => tttToEf t } : EventDecl) else none
    | _ => none
  es.mergeSort fun a b => decide (a.name ≤ b.name)

/-- `parse_python_functions`: name ↦ (parameters, body). -/
def parsePythonFunctions (src : String) : AMap (List String × String) := Id.run do
  let dedent (body : List String) : List String :=
    let nonEmpty := body.filter fun l => !(lstrip l).isEmpty
    let minIndent := nonEmpty.foldl (fun acc l => min acc (l.length - (lstrip l).length)) 1000000000
    let minIndent := if minIndent == 1000000000 then 0 else minIndent
    body.map fun l =>
      if (lstrip l).isEmpty then "" else if l.length ≥ minIndent then dropPrefix l minIndent else lstrip l
  let mut lines := splitLines src
  let mut acc : AMap (List String × String) := []
  let mut fuel := lines.length + 1
  while fuel > 0 do
    fuel := fuel - 1
    match lines with
    | [] => fuel := 0
    | line :: rest =>
      let st := lstrip line
      if isPrefix st "def " then
        match lsplit2 (dropPrefix st 4) '(' with
        | some (fname, afterParen) =>
          let fname := strip fname
          let params := match lsplit2 afterParen ')' with
            | some (args, _) =>
              ((args.splitOn ",").map fun p =>
                let p := match lsplit2 p ':' with | some (n, _) => n | none => p
                let p := match lsplit2 p '=' with | some (n, _) => n | none => p
                strip p).filter (!·.isEmpty)
            | none => []
          let mut body : List String := []
          let mut r := rest
          let mut go := true
          while go do
            match r with
            | [] => go := false
            | next :: more =>
              if (lstrip next).isEmpty || (next.length > 0 && isWs next.front) then
                body := next :: body; r := more
              else go := false
          let b := rstrip ("\n".intercalate (dedent body.reverse))
          acc := AMap.set acc fname (params, b)
          lines := r
        | none => lines := rest
      else lines := rest
  return acc

def builtinToPython (name : String) (ps : List String) : Option String :=
  match name, ps with
  | "add", [a, b] | "fadd", [a, b] | "conc", [a, b] => some s!"return {a} + {b}"
  | "sub", [a, b] | "fsub", [a, b] => some s!"return {a} - {b}"
  | "usub", [a] | "ufsub", [a] => some s!"return -{a}"
  | "mul", [a, b] | "fmul", [a, b] => some s!"return {a} * {b}"
  | "div", [a, b] => some s!"return {a} // {b}"
  | "pow", [a, b] | "fpow", [a, b] => some s!"return {a} ** {b}"
  | "fdiv", [a, b] => some s!"return {a} / {b}"
  | "eq", [a, b] => some s!"return 1 if {a} == {b} else 0"
  | "neq", [a, b] => some s!"return 1 if {a} != {b} else 0"
  | "lt", [a, b] => some s!"return 1 if {a} < {b} else 0"
  | "leq", [a, b] => some s!"return 1 if {a} <= {b} else 0"
  | "gt", [a, b] => some s!"return 1 if {a} > {b} else 0"
  | "geq", [a, b] => some s!"return 1 if {a} >= {b} else 0"
  | "not", [a] => some s!"return 0 if {a} else 1"
  | "substr", [s, a, b] => some s!"return {s}[{a}:{b}]"
  | "match", [x, r] => some s!"import re\nreturn 1 if re.match({r}, {x}) else 0"
  | "string_of_int", [x] | "string_of_float", [x] | "string_of_string", [x] => some s!"return str({x})"
  | "int_of_float", [x] => some s!"return int({x})"
  | "float_of_int", [x] => some s!"return float({x})"
  | _, _ => none

def funDecls (sg : Sig) (py : Option String) : List FunDecl :=
  let bodies := match py with | some s => parsePythonFunctions s | none => []
  let fs := (sigEntries sg).filterMap fun (k, e) => match e with
    | .func f =>
      let names := f.argTtts.map (·.1)
      let types := f.argTtts.map fun (_, t) => tttToEf t
      let ret := match f.retTtts with | [t] => tttToEf t | _ => .int
      match f.kind with
      | .External =>
        let (pyParams, body) := match bodies.find k with
          | some (ps, b) => (some ps, b)
          | none => (none, "return " ++ " + ".intercalate (match names with
              | [] => ["0"] | [p] => [p] | p :: _ => [p]))
        let paramNames := match pyParams with
          | some ps => if ps.length == types.length then ps else names
          | none => names
        some { name := k, paramNames, paramTypes := types, ret, body, stable := f.strict }
      | .Builtin => (builtinToPython k names).map fun body =>
          { name := k, paramNames := names, paramTypes := types, ret, body }
      | _ => none
    | _ => none
  fs.mergeSort fun a b => decide (a.name ≤ b.name)

def tfunDecls (py : Option String) (names : List String) : List TFunDecl :=
  let bodies := match py with | some s => parsePythonFunctions s | none => []
  (sortStrs names).eraseDups.map fun name =>
    let body := match bodies.find name with
      | some ([p], b) => if p != "rows" then p ++ " = rows\n" ++ b else b
      | some (_, b) => b
      | none => "return rows"
    { name, body }

def indentBody (b : String) : String := "\n".intercalate ((splitLines b).map ("    " ++ ·))

end EF
end Efc
