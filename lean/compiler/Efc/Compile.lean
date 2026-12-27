import Efc.Extract
import Efc.Loaded
import Std.Data.HashMap
import Efc.Nodup

/-! Compilation to EF programs (`src/compiler.ml`), and their text form, with the
alias-let compression and the complexity estimate printed in the header
(`src/enfflash.ml`, `src/complexity.ml`). -/

namespace Efc
namespace EF

open Enf (TF TT Trigger Clause Effect Held Switch TLet TNFormula)

/-! ### Programs (`Enfflash.program`) -/

inductive TE where
  | var (x : String)
  | lit (v : Val)
  | app (f : String) (args : List TE)
  deriving Inhabited

inductive PA where
  | var (x : String) | lit (v : Val) | wild

structure EP where
  name : String
  args : List PA

inductive GP where
  | event (ep : EP)
  | eqConst (x : String) (v : Val)

inductive FE where
  | bool (b : Bool)
  | lookup (name : String) (args : List TE)
  | cmp (l : TE) (op : Cmp) (r : TE)
  | and (a b : FE)
  | or (a b : FE)
  | not (a : FE)
  deriving Inhabited

structure EClause where
  patterns : List (List GP)
  filter : FE
  deriving Inhabited

inductive RAction | cause | suppress deriving BEq, Inhabited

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

structure LetDef where
  label : Option String
  isFilter : Bool
  name : String
  params : List (String × Ty)
  clause : EClause

structure TableDef where
  label : Option String
  lagged : Bool
  name : String
  columns : List (String × Ty)
  add : EClause
  remove : Option EClause
  window : Option (Int × Option Int)

structure RuleDef where
  label : Option String
  event : String
  params : List TE
  action : RAction
  delay : Option Int
  tpOffset : Option Nat
  trigger : EClause
  validate : Option FE
  deriving Inhabited

structure AggLet where
  label : Option String
  name : String
  columns : List (String × Ty)
  op : AggOp
  term : TE
  groups : List String
  result : String × Ty
  clause : EClause
  incremental : Option String
  /-- The variables of its trigger, which each conjunction of guards binds (not printed). -/
  bodyVars : List String := []

structure TopLet where
  label : Option String
  name : String
  columns : List (String × Ty)
  fn : String
  args : List TE
  groups : List String
  results : List (String × Ty)
  clause : EClause
  /-- The variables of its trigger, which each conjunction of guards binds (not printed). -/
  bodyVars : List String := []

structure TFunDecl where
  name : String
  body : String

inductive Item where
  | let_ (d : LetDef) | table (d : TableDef) | agg (d : AggLet) | top (d : TopLet)

structure Program where
  eventDecls : List EventDecl
  /-- The whole Python file: the tool runs it as it is, and takes the declared functions from it by name. -/
  pyPreamble : String
  funDecls : List FunDecl
  tfunDecls : List TFunDecl
  letDefs : List LetDef
  aggLets : List AggLet
  topLets : List TopLet
  tables : List TableDef
  rules : List RuleDef
  items : List Item
  sections : List (List (Bool × List Nat)) := []
  /-- The sections without the monotone dependencies (`pg_sections_drop`). -/
  sectionsDrop : List (List (Bool × List Nat)) := []
  /-- The dependencies between sections, numbered in order (`pg_section_edges`). -/
  sectionEdges : List (Nat × Nat) := []
  sectionEdgesDrop : List (Nat × Nat) := []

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

/-! ### Terms and filters -/

def tyEf (t : Ty) : Ty := t

mutual
def termToEf : TT → TE
  | .var x => .var (san x.1)
  | .const d => .lit (domToEf d)
  | .app f args => .app f (termsToEf args)

def termsToEf : List TT → List TE
  | [] => []
  | t :: ts => termToEf t :: termsToEf ts
end

theorem termsToEf_eq : ∀ ts : List TT, termsToEf ts = ts.map termToEf
  | [] => rfl
  | t :: ts => by simp [termsToEf, termsToEf_eq ts]

def termToPA : TT → PA
  | .var x => .var (san x.1)
  | .const d => .lit (domToEf d)
  | _ => .wild

def tryRelop (t : TT) (c : Dom) : Option (TE × Cmp × TE) :=
  match t, c with
  | .app f [a, b], .int 1 =>
    let op? := match f with
      | "eq" => some Cmp.eq | "neq" => some .neq | "lt" => some .lt | "leq" => some .le
      | "gt" => some .gt | "geq" => some .ge | _ => none
    op?.map fun op => (termToEf a, op, termToEf b)
  | _, _ => none

def foldConj (fs : List FE) (empty : Bool) (mk : FE → FE → FE) : FE :=
  match fs with
  | [] => .bool empty
  | f :: rest => rest.foldl mk f

mutual
/-- The filter of a trigger. It is exact on the formulas without temporal operators or
    quantifiers; otherwise weaker where `filterWeaker` says. -/
def filterOf : TF → FE
  | .mk f _ => filterOfForm f

def filterOfForm : Form TVar Unit → FE
  | .TT => .bool true
  | .FF => .bool false
  | .eqConst t c =>
    match tryRelop t c with
    | some (l, op, r) => .cmp l op r
    | none => .cmp (termToEf t) .eq (.lit (domToEf c))
  | .pred name args | .pred' name args _ => .lookup (san name) (args.map termToEf)
  | .neg g => .not (filterOf g)
  | .and _ gs => foldConj (filterOfList gs) true FE.and
  | .or _ gs => foldConj (filterOfList gs) false FE.or
  | .imp _ g h => .or (.not (filterOf g)) (filterOf h)
  | .exists _ g | .forall _ g => filterOf g
  | .flet name _ vars _ _ | .flet' name _ vars _ _ => .lookup (san name) (vars.map fun (v, _) => .var (san v.1))
  | .eventually i g => if i.hasZero then filterOf g else .bool false
  | .next .. => .bool false
  | .label _ g => filterOf g
  | _ => .bool true

def filterOfList : List TF → List FE
  | [] => []
  | g :: gs => filterOf g :: filterOfList gs
end

mutual
/-- `filterOf f` is implied by `f` (`pos`), or implies it (`¬pos`): its inexact cases
    (temporal operators, quantifiers) are only where they make it weaker, respectively
    stronger. -/
def filterWeaker (pos : Bool) : TF → Bool
  | .mk f _ => filterWeakerForm pos f

def filterWeakerForm (pos : Bool) : Form TVar Unit → Bool
  | .TT | .FF | .eqConst .. | .pred .. | .pred' .. => true
  | .flet .. | .flet' .. => false
  | .neg g => filterWeaker (!pos) g
  | .label _ g => filterWeaker pos g
  | .and _ gs | .or _ gs => filterWeakerList pos gs
  | .imp _ g h => filterWeaker (!pos) g && filterWeaker pos h
  | .exists .. | .forall .. => false
  | .eventually _ g => !pos && filterWeaker pos g
  | .next .. => !pos
  | _ => pos

def filterWeakerList (pos : Bool) : List TF → Bool
  | [] => true
  | g :: gs => filterWeaker pos g && filterWeakerList pos gs
end

def mergeFilters : List FE → FE
  | [] => .bool true
  | f :: rest => rest.foldl FE.and f

/-! ### Guards and clauses -/

def kindOf (sg : Sig) (name : String) : Option PredKind :=
  match sg.find? name with
  | some (.pred p) => some p.kind
  | _ => none

def isTraceEvent (sg : Sig) (name : String) : Bool :=
  isPrefix name "Cau_" || isPrefix name "Sup_" || kindOf sg name == some .Trace

def isPatternEvent (sg : Sig) (name : String) : Bool :=
  isTraceEvent sg name || kindOf sg name == some .Let

def parseLabelName (name : String) : Option String × String :=
  match lsplit2 name ':' with
  | some (pre, label) => (some label, pre ++ "_" ++ label)
  | none => (none, name)

def guardToPattern (g : TF) : Except String GP :=
  match g.form with
  | .pred name args => pure (.event ⟨san name, args.map termToPA⟩)
  | .eqConst (.var x) v => pure (.eqConst (san x.1) (domToEf v))
  | _ => throw "guard_to_pattern: unexpected guard form"

def decompose (guards : List (List TF)) : Except String (List (List GP)) :=
  guards.mapM (·.mapM guardToPattern)

def triggerToClause (t : Trigger) : Except String EClause := do
  if !filterWeaker true t.filter then throw "a trigger has a filter that cannot be translated soundly"
  return { patterns := ← decompose t.guards, filter := filterOf t.filter }

mutual
/-- The conjuncts of a formula. -/
def flattenConj : TF → List TF
  | .mk (.and _ fs) _ => flattenConjList fs
  | f => [f]

def flattenConjList : List TF → List TF
  | [] => []
  | g :: gs => flattenConj g ++ flattenConjList gs
end

def rebuildConj : List TF → TF
  | [] => Enf.mkF .TT
  | [f] => f
  | fs => Enf.mkF (.and .N fs)

/-- The counter of `fresh_var`. -/
abbrev CM := StateT Nat (Except String)

def freshVar : CM String := do
  let n ← get; set (n + 1); return s!"_ep{n}"

/-- The arguments of an event pattern: a variable or a constant stays, another term becomes a
    fresh variable equal to it (the equality goes to the filter). -/
def eventArgs : List TT → CM (List PA × List FE)
  | [] => pure ([], [])
  | t :: ts => do
    let (a, ex) ← match t with
      | .var x => pure (PA.var (san x.1), ([] : List FE))
      | .const d => pure (PA.lit (domToEf d), [])
      | _ => do
        let v ← freshVar
        pure (PA.var v, [FE.cmp (.var v) .eq (termToEf t)])
    let (as, exs) ← eventArgs ts
    pure (a :: as, ex ++ exs)

def predicateToEventPattern (name : String) (args : List TT) : CM (GP × List FE) := do
  let (pargs, extra) ← eventArgs args
  return (.event ⟨san name, pargs⟩, extra)

/-- The patterns of the events among the conjuncts, and the equalities of their fresh variables
    (each event's in reverse, as the OCaml compiler gives them). -/
def eventPatterns : List TF → CM (List GP × List FE)
  | [] => pure ([], [])
  | f :: fs => do
    match f.form with
    | .pred name args =>
      let (gp, ef) ← predicateToEventPattern name args
      let (gps, efs) ← eventPatterns fs
      pure (gp :: gps, ef.reverse ++ efs)
    | _ => eventPatterns fs

/-- No variable of the trigger has the name of a fresh variable (`_ep…`). -/
def freshApart (t : Trigger) : Bool :=
  ((t.filter :: t.guards.flatten).flatMap F.allVars).all fun x => !isPrefix (san x.1) "_ep"

def snowTriggerToClause (sg : Sig) (letMap : AMap TLet) (t : Trigger) : CM EClause := do
  if !freshApart t then throw "a variable has the name of a fresh variable (_ep…)"
  let base ← decompose t.guards
  let conjuncts := flattenConj t.filter
  let filt (d : TLet) := d.forceFilter || d.probeFilter
  let isForceFilter (name : String) : Bool :=
    match letMap.find name with
    | some d => filt d
    | none =>
      let base := if name.endsWith "_pos" then String.ofList (name.toList.take (name.length - 4)) else name
      match letMap.find base with
      | some d => filt d
      | none => false
  let isEv (f : TF) : Bool := match f.form with
    | .pred name _ => isPatternEvent sg name && !isForceFilter name
    | _ => false
  let events := conjuncts.filter isEv
  let rest := conjuncts.filter (!isEv ·)
  let (evps, extraFs) ← eventPatterns events
  let patterns := match base, evps with
    | _, [] => base
    | [], es => [es]
    | disjs, es => disjs.map (· ++ es)
  if !filterWeaker true (rebuildConj rest) then throw "a trigger has a filter that cannot be translated soundly"
  return { patterns, filter := mergeFilters (filterOf (rebuildConj rest) :: extraFs) }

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

/-! ### Lets -/

def Interval.right : Interval → Option Span | .B _ b => some b | .U _ => none

def intervalToWindow (i : Interval) : Option (Int × Option Int) :=
  let a := (Enf.Interval.left i).minSeconds
  let b := (Interval.right i).map Span.minSeconds
  if a == 0 && b.isNone then none else some (a, b)

mutual
def teVars : TE → List String
  | .var v => [v] | .lit _ => [] | .app _ ts => tesVars ts
def tesVars : List TE → List String
  | [] => []
  | t :: ts => teVars t ++ tesVars ts
end

def feVars : FE → List String
  | .bool _ => []
  | .lookup _ ts => tesVars ts
  | .cmp a _ b => teVars a ++ teVars b
  | .and a b | .or a b => feVars a ++ feVars b
  | .not a => feVars a

def paVars : PA → List String | .var x => [x] | _ => []
def gpVars : GP → List String
  | .eqConst x _ => [x]
  | .event ep => ep.args.flatMap paVars

mutual
/-- The negation of a formula, pushed through `∧` and `∨`. -/
def simplifyNeg : TF → TF
  | .mk (.neg g) _ => g
  | .mk .TT _ => Enf.mkF .FF
  | .mk .FF _ => Enf.mkF .TT
  | .mk (.and s fs) _ => Enf.mkF (.or s (simplifyNegList fs))
  | .mk (.or s fs) _ => Enf.mkF (.and s (simplifyNegList fs))
  | f => Enf.mkF (.neg f)

def simplifyNegList : List TF → List TF
  | [] => []
  | f :: fs => simplifyNeg f :: simplifyNegList fs
end

/-- A guard of a trigger is exact as a pattern: its arguments are variables and constants. -/
def exactGuard (g : TF) : Bool := match g.form with
  | .pred _ args => args.all fun | .var _ | .const _ => true | _ => false
  | _ => true

/-- The formula of a trigger, as it is: its guards (a disjunction of conjunctions) and its
    filter. A filter let is translated from it (`toFormula` also simplifies). -/
def triggerFormula (t : Trigger) : TF :=
  match t.guards with
  | [] => t.filter
  | guards => Enf.mkF (.and .N [Enf.mkF (.or .N (guards.map fun fs => Enf.mkF (.and .N fs))), t.filter])

/-- The patterns of guards, with fresh variables for the arguments that are neither variables
    nor constants, and the equalities that give their values. -/
def exactPatterns : List TF → CM (List GP × List FE)
  | [] => pure ([], [])
  | g :: gs => do
    let (p, ex) ← match g.form with
      | .pred name args => predicateToEventPattern name args
      | _ => do pure ((← StateT.lift (guardToPattern g)), ([] : List FE))
    let (ps, exs) ← exactPatterns gs
    pure (p :: ps, ex ++ exs)

/-- The clause of a trigger that holds exactly where the trigger does (given an exact filter):
    as `triggerToClause`, but an argument of a guard that is neither a variable nor a constant
    becomes a fresh variable equal to it, not a wildcard. With several conjunctions of guards,
    the equalities of one would constrain the others: these must then be exact already. -/
def exactTriggerToClause (t : Trigger) : CM EClause := do
  if !freshApart t then throw "a variable has the name of a fresh variable (_ep…)"
  match t.guards with
  | [gs] =>
    if !filterWeaker true t.filter then throw "a trigger has a filter that cannot be translated soundly"
    let (pats, extras) ← exactPatterns gs
    return { patterns := [pats], filter := mergeFilters (filterOf t.filter :: extras) }
  | _ =>
    if !t.guards.all (·.all exactGuard) then
      throw "a trigger with several conjunctions of guards cannot be translated exactly"
    StateT.lift (triggerToClause t)

/-- The variables a guard binds (a predicate with variables and constants, or `x = c`). -/
def guardVarNames (g : TF) : Option (List String) :=
  match g.form with
  | .pred _ args => if args.all (fun | .var _ | .const _ => true | _ => false)
      then some (args.filterMap fun | .var x => some (san x.1) | _ => none) else none
  | .eqConst (.var x) _ => some [san x.1]
  | _ => none

/-- The variables of the conjunction `c` of guards. -/
def conjVarNames (c : List TF) : Option (List String) := do
  pure (Enf.sortedStrings (← c.mapM guardVarNames).flatten)

/-- The variables of an aggregation's trigger: every conjunction of guards binds the same ones
    and the filter has no other. -/
def aggBodyVars (t : Trigger) : Option (List String) := do
  match t.guards with
  | [] => none
  | c :: cs =>
    let vs ← conjVarNames c
    if !(cs.all fun c' => conjVarNames c' == some vs) then none
    if !((F.allVars t.filter).all fun x => vs.contains (san x.1)) then none
    pure vs

/-- The clause of a let trigger with one conjunction of guards, which holds exactly where the
    trigger does (given an exact filter): as `snowTriggerToClause`, but an argument of a guard
    that is neither a variable nor a constant becomes a fresh variable equal to it, not a
    wildcard (`exactPatterns`). -/
def snowExactTriggerToClause (sg : Sig) (letMap : AMap TLet) (t : Trigger) : CM EClause :=
  match t.guards with
  | [gs] => do
    if !freshApart t then throw "a variable has the name of a fresh variable (_ep…)"
    let (gps, gex) ← exactPatterns gs
    let c ← snowTriggerToClause sg letMap { t with guards := [] }
    pure { patterns := [gps ++ c.patterns.flatten], filter := mergeFilters (c.filter :: gex) }
  | _ => throw "a let with several conjunctions of guards cannot be translated exactly"

def compileLet (sg : Sig) (letMap : AMap TLet) (name : String) (label : Option String)
    (args : List (TVar × Option Ty)) (forceFilter probeFilter : Bool) (sw : Switch)
    (held : Bool := false) (exact : Bool := false) : CM Item := do
  let columns := args.map fun (v, t) => (san v.1, t.getD v.2)
  let sname := san name
  match sw with
  | .now t =>
    if forceFilter && !filterWeaker true (triggerFormula t) then
      throw "a trigger has a filter that cannot be translated soundly"
    if !forceFilter && !(args.all fun (v, _) => !isPrefix (san v.1) "_ep") then
      throw "a parameter has the name of a fresh variable (_ep…)"
    let clause ← if forceFilter then pure { patterns := [], filter := filterOf (triggerFormula t) }
      else if exact then snowExactTriggerToClause sg letMap t
      else snowTriggerToClause sg letMap t
    let hasPatterns := !clause.patterns.isEmpty || !clause.patterns.all (·.isEmpty)
    let isFilter := forceFilter || probeFilter || !hasPatterns
    let guardBound := match clause.patterns with
      | [] => []
      | conj :: rest =>
        let vars (c : List GP) := c.flatMap gpVars
        (vars conj).filter fun v => rest.all fun c => (vars c).contains v
    if isFilter then
      match (feVars clause.filter).find? fun v => !columns.any (·.1 == v) && !guardBound.contains v with
      | some v => throw s!"filter let {sname}: variable {v} is not a parameter (it would be unbound)"
      | none => pure ()
    return .let_ { label, isFilter, name := sname, params := columns, clause }
  | .once i t =>
    -- a held table excuses a deadline: its rows must imply its formula, so its clause is exact
    if held && !filterWeaker false t.filter then
      throw s!"the held table {sname} cannot be translated exactly"
    let add ← if held then exactTriggerToClause t else triggerToClause t
    return .table { label, lagged := false, name := sname, columns, add, remove := none, window := intervalToWindow i }
  | .prev i t =>
    return .table { label, lagged := true, name := sname, columns, add := ← triggerToClause t, remove := none, window := intervalToWindow i }
  | .since i l r =>
    -- the remove clause must be exact: it is used where the table must not lose rows
    if !(filterWeaker false (simplifyNeg l.filter) && l.guards.all (·.all exactGuard)) then
      throw s!"the remove clause of {sname} cannot be translated exactly"
    -- the rows the remove clause applies to are those of the columns
    if !((F.allVars l.filter).all fun x => args.any (·.1.1 == x.1)) then
      throw s!"the left side of the since table {sname} has a variable that is not a column"
    -- and so are those of its guards: the left side is `g → f`, and the table removes a row
    -- where some values of `g` hold and `f` does not
    if !((l.guards.flatten.flatMap F.allVars).all fun x => args.any (·.1.1 == x.1)) then
      throw s!"the left side of the since table {sname} has a guard variable that is not a column"
    let rm ← triggerToClause { l with filter := simplifyNeg l.filter }
    return .table { label, lagged := false, name := sname, columns, add := ← triggerToClause r, remove := some rm, window := intervalToWindow i }
  | .agg ai t =>
    -- an aggregation counts the rows of its clause: these must be exactly those of the trigger
    if !(filterWeaker false t.filter && t.guards.all (·.all exactGuard)) then
      throw s!"the clause of the aggregation {sname} cannot be translated exactly"
    let op : AggOp := aggOpOf ai.op
    let clause ← triggerToClause t
    let bodyVars ← match aggBodyVars t with
      | some vs => pure vs
      | none => throw s!"the guards of the aggregation {sname} do not bind the same variables"
    let a : AggLet := { label, name := sname, columns, op, term := termToEf ai.term, groups := ai.groups.map (san ·.1), result := (san ai.result.1.1, ai.result.2), clause, incremental := ai.incremental.map san, bodyVars }
    return .agg a
  | .top ti t =>
    if !(filterWeaker false t.filter && t.guards.all (·.all exactGuard)) then
      throw s!"the clause of the aggregation {sname} cannot be translated exactly"
    let clause ← triggerToClause t
    let bodyVars ← match aggBodyVars t with
      | some vs => pure vs
      | none => throw s!"the guards of the aggregation {sname} do not bind the same variables"
    let d : TopLet := { label, name := sname, columns, fn := ti.fn, args := ti.args.map termToEf, groups := ti.groups.map (san ·.1), results := ti.results.map fun (v, tt) => (san v.1, tt), clause, bodyVars }
    return .top d

/-! ### Rules -/

def outTp (v : String) : GP := .event ⟨"_tp", [.var v]⟩

def addGuard (g : GP) (cl : EClause) : EClause :=
  { cl with patterns := match cl.patterns with
      | [] => [[g]]
      | cs => cs.map (· ++ [g]) }

def validateOfHeld (h : Held) : FE :=
  let args := h.args.map termToEf
  let name := san h.name
  .not (if h.marker then .and (.lookup name (args ++ [.var "_held"])) (.cmp (.var "_held") .ge (.var "_start"))
        else .lookup name args)

def markHeld (td : TableDef) : TableDef :=
  { td with columns := td.columns ++ [("_held", .int)], add := addGuard (outTp "_held") td.add }

def Effect.held : Effect → Option Held
  | .evCau _ _ _ h | .evSup _ _ _ h => h
  | _ => none

def labelFromEffectName (name : String) : Option String :=
  let suffix := if isPrefix name "Cau_" then some (dropPrefix name 4)
    else if isPrefix name "Sup_" then some (dropPrefix name 4) else none
  suffix.bind fun s => (parseLabelName s).1

/-- The event an effect acts on, and whether it causes it. -/
def effTarget : Effect → Option (String × Bool)
  | .cau n _ => some (n, true)
  | .sup n _ => some (n, false)
  | .evCau _ n _ _ => some (n, true)
  | .evSup _ n _ _ => some (n, false)
  | .nextCau _ n _ => some (n, true)
  | .nextSup _ n _ => some (n, false)
  | .nextTT _ => none

/-- The rule for the effect `e` of a clause with the trigger `trig`; none for `nextTT`. -/
def effectRule (labelOf : String → Option String) (trig : EClause) (e : Effect) : Option RuleDef := do
  let (n, ts, action, delay, tpOffset) ← match e with
    | .cau n ts => some (n, ts, RAction.cause, (none : Option Int), (none : Option Nat))
    | .sup n ts => some (n, ts, .suppress, none, none)
    | .evCau i n ts _ => some (n, ts, .cause, (Interval.right i).map Span.minSeconds, none)
    | .evSup i n ts _ => some (n, ts, .suppress, (Interval.right i).map Span.minSeconds, none)
    | .nextCau is n ts => some (n, ts, .cause, none, some is.length)
    | .nextSup is n ts => some (n, ts, .suppress, none, some is.length)
    | .nextTT _ => none
  let held := Effect.held e
  let marked := held.any (·.marker)
  pure { label := labelOf n, event := san n, params := ts.map termToEf, action, delay, tpOffset,
         trigger := if marked then addGuard (outTp "_start") trig else trig,
         validate := held.map validateOfHeld }

def clauseRules (c : Clause) : Except String (List RuleDef) := do
  let trig ← triggerToClause c.trigger
  let clauseLabel := match c.labels with | [] => none | ls => some (", ".intercalate ls)
  let labelOf (n : String) := if clauseLabel.isSome then clauseLabel else labelFromEffectName n
  return c.effects.filterMap (effectRule labelOf trig)

def termTy : TT → Ty
  | .var (_, t) => t
  | .const (.int _) => .int
  | .const (.str _) => .str
  | .const (.float _) => .float
  | _ => .int

partial def scanSynth (register : List (String × List Ty) → String → List TT → List (String × List Ty))
    (seen : List (String × List Ty)) (f : TF) : List (String × List Ty) :=
  match f.form with
  | .pred n args =>
    let s := san n
    if isPrefix s "Cau_" || isPrefix s "Sup_" then register seen n args else seen
  | .neg g | .exists _ g | .forall _ g | .eventually _ g | .always _ g | .next _ g => scanSynth register seen g
  | .and _ gs | .or _ gs => gs.foldl (scanSynth register) seen
  | .imp _ g h => scanSynth register (scanSynth register seen g) h
  | _ => seen

def syntheticDecls (existing : List EventDecl) (clauses : List Clause) : List EventDecl := Id.run do
  let mut seen : List (String × List Ty) := []
  let isEx (n : String) := existing.any (·.name == n)
  let register (seen : List (String × List Ty)) (name : String) (args : List TT) :=
    let s := san name
    if !isEx s && !seen.any (·.1 == s) then seen ++ [(s, args.map termTy)] else seen
  for c in clauses do
    for e in c.effects do
      match e with
      | .cau n ts | .sup n ts | .evCau _ n ts _ | .evSup _ n ts _ | .nextCau _ n ts | .nextSup _ n ts =>
        seen := register seen n ts
      | _ => pure ()
    for f in c.trigger.guards.flatten ++ [c.trigger.filter] do
      seen := scanSynth register seen f
  let ds := seen.map fun (n, ts) => ({ name := n, types := ts } : EventDecl)
  return ds.mergeSort fun a b => decide (a.name ≤ b.name)

/-! ### Alias-let compression (`compress_alias_lets`) -/

def renameVar (m : List (String × String)) (v : String) : String := ((m.find? (·.1 == v)).map (·.2)).getD v
mutual
def renameTerm (m : List (String × String)) : TE → TE
  | .var v => .var (renameVar m v)
  | .lit l => .lit l
  | .app f args => .app f (renameTerms m args)
def renameTerms (m : List (String × String)) : List TE → List TE
  | [] => []
  | t :: ts => renameTerm m t :: renameTerms m ts
end
def renameGuard (m : List (String × String)) : GP → GP
  | .event ep => .event { ep with args := ep.args.map fun | .var v => .var (renameVar m v) | o => o }
  | .eqConst v c => .eqConst (renameVar m v) c
def renameFilter (m : List (String × String)) : FE → FE
  | .bool b => .bool b
  | .lookup n args => .lookup n (renameTerms m args)
  | .cmp a op b => .cmp (renameTerm m a) op (renameTerm m b)
  | .and a b => .and (renameFilter m a) (renameFilter m b)
  | .or a b => .or (renameFilter m a) (renameFilter m b)
  | .not a => .not (renameFilter m a)

def feNames : FE → List String
  | .lookup n _ => [n]
  | .bool _ | .cmp .. => []
  | .and a b | .or a b => feNames a ++ feNames b
  | .not a => feNames a

def clauseNames (cl : EClause) : List String :=
  cl.patterns.flatMap (·.filterMap fun | .event ep => some ep.name | _ => none) ++ feNames cl.filter

def Program.clauses (p : Program) : List EClause :=
  p.letDefs.map (·.clause) ++ p.aggLets.map (·.clause) ++ p.topLets.map (·.clause) ++
  p.tables.flatMap (fun t => t.add :: t.remove.toList) ++ p.rules.map (·.trigger)

def countRefs (p : Program) (n : String) : Nat :=
  ((p.clauses.flatMap clauseNames) ++ p.rules.flatMap (fun r => r.validate.toList.flatMap feNames)).count n

/-- `countRefs p` for all names at once (one pass over the program). -/
def refCounts (p : Program) : Std.HashMap String Nat :=
  ((p.clauses.flatMap clauseNames) ++ p.rules.flatMap (fun r => r.validate.toList.flatMap feNames)).foldl
    (fun m n => m.insert n (m.getD n 0 + 1)) {}

def conjStep (acc f : FE) : FE :=
  match acc, f with
  | .bool true, _ => f
  | _, .bool true => acc
  | _, _ => .and acc f

def conjFilters (fs : List FE) : FE := fs.foldl conjStep (.bool true)

/-- The guards of a let that has at most one conjunction of them. -/
def letGuards (a : LetDef) : List GP :=
  match a.clause.patterns with | [] => [] | g :: _ => g

def guardBoundVars (cl : EClause) : List String := cl.patterns.flatten.flatMap gpVars

/-- A guard, with the alias `a` replaced by its guards (renamed by `m` from its arguments),
    and the filters that come with it. -/
def inlineGuard (a : LetDef) (aGuards : List GP) : GP → Except String (List GP × List FE)
  | .event ep =>
    if ep.name == a.name then do
      if !ep.args.all (fun | .var _ => true | _ => false) then throw "inlining: an argument is not a variable"
      let argvars := ep.args.map fun | .var v => v | _ => "_"
      let ps : List String := a.params.map (·.1)
      if ps.length != argvars.length then throw "List.zip_exn"
      if !decide ps.Nodup then throw "Map.of_alist_exn"
      let m := ps.zip argvars
      pure (aGuards.map (renameGuard m), [renameFilter m a.clause.filter])
    else pure ([.event ep], [])
  | g => pure ([g], [])

def inlineConj (a : LetDef) (aGuards : List GP) : List GP → Except String (List GP × List FE)
  | [] => pure ([], [])
  | g :: gs => do
    let (o, e) ← inlineGuard a aGuards g
    let (os, es) ← inlineConj a aGuards gs
    pure (o ++ os, e ++ es)

def inlinePats (a : LetDef) (aGuards : List GP) : List (List GP) → Except String (List (List GP) × List FE)
  | [] => pure ([], [])
  | d :: ds => do
    let (o, e) ← inlineConj a aGuards d
    let (os, es) ← inlinePats a aGuards ds
    pure (o :: os, e ++ es)

/-- The variables of `a` other than its parameters, which are existential in `a`. -/
def innerVars (a : LetDef) : List String :=
  let aGuards := letGuards a
  let ps := a.params.map (·.1)
  (aGuards.flatMap gpVars ++ feVars a.clause.filter).filter (!ps.contains ·)

/-- Inlining `a` into `cl` captures no variable, and does not join the variables of two
    copies of `a`. -/
def inlineSafe (a : LetDef) (cl : EClause) : Bool :=
  let inner := innerVars a
  let host := cl.patterns.flatten.flatMap gpVars ++ feVars cl.filter
  let isA : GP → Bool := fun | .event ep => ep.name == a.name | _ => false
  !(cl.patterns.flatten.any isA) ||
    (!inner.any host.contains && (inner.isEmpty || cl.patterns.all fun d => (d.filter isA).length ≤ 1))

def inlineInClause (a : LetDef) (cl : EClause) : Except String EClause := do
  let isA : GP → Bool := fun | .event ep => ep.name == a.name | _ => false
  if !(cl.patterns.flatten.any isA) then return cl
  let aGuards := letGuards a
  if !inlineSafe a cl then throw s!"inlining {a.name} would capture a variable"
  if cl.patterns.length > 1 || a.clause.patterns.length > 1 then throw "inlining: a disjunction"
  if !(a.params.all fun (p, _) => (aGuards.flatMap gpVars).contains p) then
    throw "inlining: a parameter is not bound by a guard"
  let (pats, extras) ← inlinePats a aGuards cl.patterns
  return { patterns := pats, filter := conjFilters (cl.filter :: extras) }

/-- The lets among the items. -/
def Program.itemLets (p : Program) : List LetDef := p.items.filterMap fun | .let_ d => some d | _ => none

def clauseVars (cl : EClause) : List String :=
  cl.patterns.flatten.flatMap gpVars ++ feVars cl.filter

def mentionsIn (n : String) (cl : EClause) : Bool :=
  cl.patterns.flatten.any fun | .event ep => ep.name == n | _ => false

/-- The names of the variables of the items and rules of `p` that mention `n`, other than `n`. -/
def Program.namesAt (p : Program) (n : String) : List String :=
  p.items.flatMap (fun
    | .let_ d => if d.name == n || !mentionsIn n d.clause then [] else d.params.map (·.1) ++ clauseVars d.clause
    | .table d => if !mentionsIn n d.add && !(d.remove.any (mentionsIn n)) then [] else
        d.columns.map (·.1) ++ clauseVars d.add ++ (d.remove.map clauseVars).getD []
    | .agg d => if !mentionsIn n d.clause then [] else
        d.columns.map (·.1) ++ teVars d.term ++ d.groups ++ [d.result.1] ++ clauseVars d.clause
    | .top d => if !mentionsIn n d.clause then [] else
        d.columns.map (·.1) ++ tesVars d.args ++ d.groups ++ d.results.map (·.1) ++ clauseVars d.clause) ++
  p.rules.flatMap (fun r => if !mentionsIn n r.trigger then [] else
    tesVars r.params ++ clauseVars r.trigger ++ (r.validate.map feVars).getD [])

def mapTable (f : EClause → Except String EClause) (td : TableDef) : Except String TableDef := do
  pure { td with add := ← f td.add, remove := ← td.remove.mapM f }

/-- One item with its clauses mapped by `f`; `none` for the let named `drop`. -/
def mapItem (f : EClause → Except String EClause) (drop : String) : Item → Except String (Option Item)
  | .let_ ld => if ld.name == drop then pure none else do pure (some (.let_ { ld with clause := ← f ld.clause }))
  | .table td => do pure (some (.table (← mapTable f td)))
  | .agg ad => do pure (some (.agg { ad with clause := ← f ad.clause }))
  | .top td => do pure (some (.top { td with clause := ← f td.clause }))

def mapItems (f : EClause → Except String EClause) (drop : String) : List Item → Except String (List Item)
  | [] => pure []
  | it :: its => do
    let o ← mapItem f drop it
    let rest ← mapItems f drop its
    pure (match o with | some it' => it' :: rest | none => rest)

def mapRules (f : EClause → Except String EClause) : List RuleDef → Except String (List RuleDef)
  | [] => pure []
  | rd :: rds => do
    let t ← f rd.trigger
    let rest ← mapRules f rds
    pure ({ rd with trigger := t } :: rest)

def mapClauses (p : Program) (f : EClause → Except String EClause) (drop : String) : Except String Program := do
  let letDefs ← (p.letDefs.filter (·.name != drop)).mapM fun ld => do pure { ld with clause := ← f ld.clause }
  let aggLets ← p.aggLets.mapM fun ad => do pure { ad with clause := ← f ad.clause }
  let topLets ← p.topLets.mapM fun td => do pure { td with clause := ← f td.clause }
  let tables ← p.tables.mapM (mapTable f)
  let rules ← mapRules f p.rules
  let items ← mapItems f drop p.items
  return { p with letDefs, aggLets, topLets, tables, rules, items }

/-- Inlining `a` adds no variable to an aggregation's clause. -/
def aggSafe (a : LetDef) : Item → Bool
  | .agg d => !mentionsIn a.name d.clause || (innerVars a).isEmpty
  | .top d => !mentionsIn a.name d.clause || (innerVars a).isEmpty
  | _ => true

/-- What the proof of inlining `a` in `p` needs beyond `inlineInClause`'s checks. -/
def aliasSafe (p : Program) (a : LetDef) : Bool :=
  p.items.all (aggSafe a) && (innerVars a).all (!(p.namesAt a.name).contains ·)

/-- Inline alias lets, one at a time; each step drops a let, so `fuel` = the number of lets
    plus one suffices. -/
def compressAliasLetsN : Nat → Program → Except String Program
  | 0, p => pure p
  | fuel + 1, p => do
  -- the names the filters read, once per step
  let filterRefs : Std.HashSet String :=
    ((p.clauses.flatMap fun cl => feNames cl.filter) ++
      p.rules.flatMap fun r => r.validate.toList.flatMap feNames).foldl (·.insert ·) {}
  let noFilterRefs (a : LetDef) : Bool := !filterRefs.contains a.name
  let clauseOk (a : LetDef) (cl : EClause) : Bool :=
    let isA : GP → Bool := fun | .event ep => ep.name == a.name | _ => false
    !(cl.patterns.any (·.any isA)) ||
    (cl.patterns.length ≤ 1 && cl.patterns.all (·.all fun
      | .event ep => if ep.name == a.name then ep.args.length == a.params.length && ep.args.all (fun | .var _ => true | _ => false) else true
      | _ => true) && inlineSafe a cl)
  let guardSitesSafe (a : LetDef) : Bool :=
    p.itemLets.all (fun ld => ld.name == a.name || clauseOk a ld.clause) &&
    -- an aggregation counts the valuations of all the variables of its clause: inlining
    -- must not add any
    p.aggLets.all (fun d => clauseOk a d.clause && (innerVars a).isEmpty || !mentionsIn a.name d.clause) &&
    p.topLets.all (fun d => clauseOk a d.clause && (innerVars a).isEmpty || !mentionsIn a.name d.clause) &&
    p.tables.all (fun td => clauseOk a td.add && td.remove.all (clauseOk a)) &&
    p.rules.all (clauseOk a ·.trigger)
  let selfRecursive (a : LetDef) : Bool := (clauseNames a.clause).contains a.name
  let paramsGuardBound (a : LetDef) : Bool :=
    let b := guardBoundVars a.clause
    a.params.all fun (q, _) => b.contains q
  let fresh (a : LetDef) : Bool :=
    let names := p.namesAt a.name
    (innerVars a).all (!names.contains ·)
  let counts := refCounts p
  let cand := p.itemLets.find? fun a =>
    let u := counts.getD a.name 0
    u ≥ 1 && u ≤ 4 && a.clause.patterns.length ≤ 1 && !selfRecursive a && paramsGuardBound a &&
    noFilterRefs a && guardSitesSafe a && fresh a && aliasSafe p a
  match cand with
  | none => return p
  | some a => compressAliasLetsN fuel (← mapClauses p (inlineInClause a) a.name)

def compressAliasLets (p : Program) : Except String Program :=
  compressAliasLetsN (p.letDefs.length + 1) p

def reorderConj (conj : List GP) : List GP :=
  let isOS : GP → Bool := fun | .event ep => isPrefix ep.name "Once" || isPrefix ep.name "Since" | _ => false
  conj.filter (!isOS ·) ++ conj.filter isOS

def reorderProgram (p : Program) : Program :=
  match mapClauses p (fun cl => pure { cl with patterns := cl.patterns.map reorderConj }) "" with
  | .ok q => q
  | .error _ => p

/-! ### Sections (`compute_sections`, `Graph_util.sccs_in_waves`) -/

def sccsInWaves (g : Enf.Graph) (edges : List (Nat × Nat)) : List (List (Bool × List Nat)) := Id.run do
  let n := g.n
  if n == 0 then return []
  let (cnt, sccOf) := Enf.tarjan g
  let selfLoop := (List.range n).map fun i => edges.contains (i, i)
  let members := (List.range cnt).toArray.map fun s => (List.range n).filter (sccOf[·]! == s)
  let recursive := (List.range cnt).toArray.map fun s =>
    (members[s]!).length > 1 || (members[s]!).any (selfLoop[·]!)
  let cond := Enf.Graph.ofEdges cnt (edges.filterMap fun (u, v) =>
    if sccOf[u]! == sccOf[v]! then none else some (sccOf[u]!, sccOf[v]!))
  -- levels: 1 + the maximum level of the predecessors (Kahn)
  let mut indeg : Array Nat := Array.replicate cnt 0
  for s in List.range cnt do
    for t in cond.succ[s]! do indeg := indeg.modify t (· + 1)
  let mut level : Array Nat := Array.replicate cnt 0
  let mut queue : List Nat := (List.range cnt).filter (indeg[·]! == 0)
  let mut fuel := cnt * cnt + cnt + 1
  while !queue.isEmpty && fuel > 0 do
    fuel := fuel - 1
    match queue with
    | [] => pure ()
    | s :: rest =>
      queue := rest
      for t in cond.succ[s]! do
        level := level.set! t (max level[t]! (level[s]! + 1))
        indeg := indeg.modify t (· - 1)
        if indeg[t]! == 0 then queue := queue ++ [t]
  let numWaves := level.foldl max 0 + 1
  let mut waves : Array (List Nat) := Array.replicate numWaves []
  for s in List.range cnt do waves := waves.modify level[s]! (s :: ·)
  return waves.toList.filterMap fun sccs =>
    let es := sccs.filterMap fun s => if (members[s]!).isEmpty then none else some (recursive[s]!, members[s]!)
    if es.isEmpty then none else some es

/-- The union of sorted lists of strings. -/
def sUnion (a b : List String) : List String := Enf.sortedStrings (a ++ b)

/-- `Tyformula.non_monotone_predicates`: the predicates that occur non-monotonically and
    non-anti-monotonically in `f`. -/
partial def nonMonotone (ctxMon ctxAnti : Enf.SMap) (initMon initAnti : List String)
    (f : TF) : List String × List String :=
  match f.form with
  | .TT | .FF | .eqConst .. => (initMon, initAnti)
  | .pred r _ =>
    let mon := match ctxMon.get? r with | some m => sUnion initMon m | none => initMon
    let anti := match ctxAnti.get? r with | some m => sUnion initAnti m | none => sUnion initAnti [r]
    (mon, anti)
  | .neg g =>
    let (anti, mon) := nonMonotone ctxMon ctxAnti initAnti initMon g
    (mon, anti)
  | .flet e _ _ g h =>
    let (gm, ga) := nonMonotone ctxMon ctxAnti initMon initAnti g
    nonMonotone (ctxMon.insert e gm) (ctxAnti.insert e ga) gm ga h
  | .agg _ _ _ _ g | .top _ _ _ _ g =>
    let ps := Enf.predicates {} g
    (sUnion initMon ps, sUnion initAnti ps)
  | .and _ gs | .or _ gs =>
    let rs := gs.map (nonMonotone ctxMon ctxAnti initMon initAnti)
    (Enf.sortedStrings (rs.flatMap (·.1)), Enf.sortedStrings (rs.flatMap (·.2)))
  | .imp _ g h =>
    let (gm, ga) := nonMonotone ctxMon ctxAnti initMon initAnti g
    let (hm, ha) := nonMonotone ctxMon ctxAnti initMon initAnti h
    (sUnion ga hm, sUnion gm ha)
  | .since _ _ g h | .until _ _ g h =>
    let (gm, ga) := nonMonotone ctxMon ctxAnti initMon initAnti g
    let (hm, ha) := nonMonotone ctxMon ctxAnti initMon initAnti h
    (sUnion gm hm, sUnion ga ha)
  | .pred' _ _ g | .flet' _ _ _ _ g | .exists _ g | .forall _ g | .prev _ g | .next _ g
  | .once _ g | .eventually _ g | .historically _ g | .always _ g | .type g _ | .label _ g =>
    nonMonotone ctxMon ctxAnti initMon initAnti g

/-- `Trigger.non_monotone_predicates`. -/
def triggerNonMonotone (ctxMon ctxAnti : Enf.SMap) (t : Enf.Trigger) : List String × List String :=
  let rs := (t.filter :: t.guards.flatten).map (nonMonotone ctxMon ctxAnti [] [])
  (Enf.sortedStrings (rs.flatMap (·.1)), Enf.sortedStrings (rs.flatMap (·.2)))

/-- The monotonicity maps of `Splitting.maps_of_lets`. -/
partial def monMaps (m : AMap Enf.TLet) : Enf.SMap × Enf.SMap :=
  let sorted := (m.mergeSort fun a b => decide (a.1 ≤ b.1)).map (·.2)
  let step (init : Enf.SMap × Enf.SMap) :=
    sorted.foldl (fun (cm, ca) le =>
      let (mon, anti) := nonMonotone cm ca [] [] le.bodyPos
      let cm := (cm.insert le.name mon).insert (le.name ++ "_pos") mon
      let ca := (ca.insert le.name anti).insert (le.name ++ "_pos") anti
      match le.bodyNeg with
      | some bn =>
        let (mon, anti) := nonMonotone cm ca [] [] bn
        (cm.insert (le.name ++ "_neg") mon, ca.insert (le.name ++ "_neg") anti)
      | none => (cm, ca)) init
  let rec fix (x : Enf.SMap × Enf.SMap) :=
    let y := step x
    if Enf.smapEq x.1 y.1 && Enf.smapEq x.2 y.2 then x else fix y
  fix ({}, {})

/-- `Splitting.EventSplit.build_cdg`: the edges `i → j` where an effect of clause `i` is read
    by the trigger of clause `j`; if `filtered`, without the monotone ones. -/
def cdgEdges (filtered : Bool) (tnf : TNFormula) : List (Nat × Nat) :=
  let lets := Enf.predMap tnf.letMap
  let cls := tnf.clauses.toArray
  let n := cls.size
  let trig := cls.map (·.trigger.predicates lets)
  let effs := cls.map (·.effects.filterMap Enf.effectAction)
  let (cm, ca) := if filtered then monMaps tnf.letMap else ({}, {})
  let nm := cls.map fun c => if filtered then triggerNonMonotone cm ca c.trigger else ([], [])
  (List.range n).flatMap fun i => (List.range n).flatMap fun j =>
    let keep (p : String) (a : Enf.Action) : Bool :=
      !filtered || isPrefix p "Cau_" || isPrefix p "Sup_" ||
        (match a with
         | .cau => !(nm[j]!).1.contains p
         | .sup => !(nm[j]!).2.contains p)
    if (effs[i]!).any (fun (p, a) => (trig[j]!).contains p && keep p a) then [(i, j)] else []

/-- `compute_sections`: the waves of sections, and the dependencies between sections. -/
def computeSections (filtered : Bool) (tnf : TNFormula) (ruleIdx : Array (List Nat)) :
    List (List (Bool × List Nat)) × List (Nat × Nat) := Id.run do
  let edges := cdgEdges filtered tnf
  let g := Enf.Graph.ofEdges tnf.clauses.length edges
  let mut secOf : Array Int := Array.replicate tnf.clauses.length (-1)
  let mut gi : Nat := 0
  let mut out : List (List (Bool × List Nat)) := []
  for wave in sccsInWaves g edges do
    let entries := wave.filterMap fun (r, cis) =>
      let ris := cis.flatMap (ruleIdx[·]!)
      if ris.isEmpty then none else some (r, cis, ris)
    if entries.isEmpty then continue
    let onceCls := entries.flatMap fun (r, cis, _) => if r then [] else cis
    let onceRules := entries.flatMap fun (r, _, ris) => if r then [] else ris
    let mut secs : List (Bool × List Nat) := []
    if !onceRules.isEmpty then
      for ci in onceCls do secOf := secOf.set! ci gi
      gi := gi + 1
      secs := [(false, onceRules)]
    for (r, cis, ris) in entries do
      if r then
        for ci in cis do secOf := secOf.set! ci gi
        gi := gi + 1
        secs := secs ++ [(true, ris)]
    out := out ++ [secs]
  let secEdges := edges.filterMap fun (u, v) =>
    let a := secOf[u]!
    let b := secOf[v]!
    if a ≥ 0 && b ≥ 0 && a != b then some (a.toNat, b.toNat) else none
  return (out, (secEdges.mergeSort fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))).eraseDups)

/-! ### Compilation (`Compiler.compile`) -/

/-- The item of one variant of a let. -/
def compileVariant (sg : Sig) (letMap : AMap TLet) (markedHeld excuseNames : List String)
    (cl : TLet) (label : Option String) (vname : String) (sw : Option Switch) (counter : Nat) :
    Except String (Item × Nat) :=
  match sw with
  | some sw => do
    if excuseNames.contains vname then
      match sw with
      | .once .. => pure ()
      | _ => throw s!"the held table {vname} is not a once table"
    let (it, c) ← (compileLet sg letMap vname label cl.args cl.forceFilter cl.probeFilter sw
      (excuseNames.contains vname) cl.exactClause).run counter
    let it := match it with
      | .table td => if markedHeld.contains vname then .table (markHeld td) else .table td
      | it => it
    pure (it, c)
  | none => do
    let columns := cl.args.map fun (v, t) => (san v.1, t.getD v.2)
    let ft ← match cl.filterTrigger with | some t => pure t | none => throw "Option.value_exn"
    pure (.let_ { label, isFilter := true, name := san vname, params := columns, clause := ← triggerToClause ft }, counter)

/-- The variants of a let: itself, and its positive and negative versions if it has both. -/
def letVariants (cl : TLet) : List (String × Option Switch) :=
  match cl.bodyNeg with
  | some _ => [(cl.name, cl.switchPos), (cl.name ++ "_pos", cl.switchPos), (cl.name ++ "_neg", cl.switchNeg)]
  | none => [(cl.name, cl.switchPos)]

def compileVariants (sg : Sig) (letMap : AMap TLet) (markedHeld excuseNames : List String)
    (cl : TLet) (label : Option String) : List (String × Option Switch) → Nat →
    Except String (List Item × Nat)
  | [], counter => pure ([], counter)
  | (vname, sw) :: rest, counter => do
    let (it, c) ← compileVariant sg letMap markedHeld excuseNames cl label vname sw counter
    let (its, c) ← compileVariants sg letMap markedHeld excuseNames cl label rest c
    pure (it :: its, c)

/-- The items of the lets, in order. -/
def compileLets (sg : Sig) (letMap : AMap TLet) (markedHeld excuseNames : List String) :
    List TLet → Nat → Except String (List Item)
  | [], _ => pure []
  | cl :: rest, counter => do
    let (its, c) ← compileVariants sg letMap markedHeld excuseNames cl (parseLabelName cl.name).1
      (letVariants cl) counter
    pure (its ++ (← compileLets sg letMap markedHeld excuseNames rest c))

/-- The name an item defines. -/
def Item.defName : Item → String
  | .let_ d => d.name
  | .table d => d.name
  | .agg d => d.name
  | .top d => d.name

/-- The clauses of an item. -/
def Item.clauses : Item → List EClause
  | .let_ d => [d.clause]
  | .table d => d.add :: d.remove.toList
  | .agg d => [d.clause]
  | .top d => [d.clause]

/-- Each item mentions, among the names of `all`, only those of items before it (`seen`). -/
def itemsOrderedAux (all : List String) : List String → List Item → Bool
  | _, [] => true
  | seen, it :: its =>
    (it.clauses.all fun cl => (clauseNames cl).all fun n => !all.contains n || seen.contains n) &&
      itemsOrderedAux all (it.defName :: seen) its

def itemsOrdered (its : List Item) : Bool := itemsOrderedAux (its.map Item.defName) [] its

/-- The clauses of `p` mention, among the names `orig`, only names of its own items. -/
def refsKept (orig : List String) (p : Program) : Bool :=
  let kept := p.items.map Item.defName
  let ok (ns : List String) : Bool := ns.all fun n => !orig.contains n || kept.contains n
  (p.items.all fun it => it.clauses.all (ok ∘ clauseNames)) &&
    p.rules.all fun r => ok (clauseNames r.trigger) && r.validate.all (ok ∘ feNames)

/-- A name of letters, digits and `_` (never that of a comparison, such as `==`). -/
def isIdent (s : String) : Bool := s.toList.all fun c => c.isAlphanum || c == '_'

/-- The names of the items, and those their clauses mention, are identifiers. -/
def namesIdent (its : List Item) : Bool :=
  its.all fun it => isIdent it.defName && it.clauses.all fun cl => (clauseNames cl).all isIdent

/-- The rule that causes the obligation of a let known to the program fires only if the let does
    not hold already. -/
def guardObligation (known : List String) (r : RuleDef) : RuleDef :=
  if r.action == .cause && isPrefix r.event "Cau_" then
    let target := dropPrefix r.event 4
    let guard := FE.not (.lookup target r.params)
    -- A deferred obligation is not excused by its let holding at the deadline: a `once` table
    -- read between time-points may hold without its let holding in the interval.
    if r.delay.isSome || r.tpOffset.isSome then r
    else if known.contains target then
      { r with trigger := { r.trigger with filter := match r.trigger.filter with
          | .bool true => guard | f => .and f guard } }
    else r
  else r

/-- Every rule number below `n` is in a section. -/
def sectionsCover (n : Nat) (secs : List (List (Bool × List Nat))) : Bool :=
  (List.range n).all fun i => secs.flatten.any (·.2.contains i)

/-- No event or let of the formula has (sanitized) a name of an obligation: `Cau_…` and
    `Sup_…` are the compiler's. -/
def reservedOk (sg : Sig) (tnf : TNFormula) : Bool :=
  ((sigEntries sg).map (·.1) ++ tnf.letNames).all fun n =>
    !(isPrefix (san n) "Cau_" || isPrefix (san n) "Sup_")

/-- No trigger of a clause of the formula reads an obligation (those of the lets read their
    own, as a guard). -/
def triggersReservedOk (tnf : TNFormula) : Bool :=
  (tnf.clauses.take tnf.mainCount).all fun c =>
    (fNames (triggerFormula c.trigger)).all fun n => !(isPrefix (san n) "Cau_" || isPrefix (san n) "Sup_")

/-- No trigger of a clause of a let reads an obligation, but for the let's own request, which
    `typeLetAuxSols` puts first in each conjunction of guards. -/
def letTriggersReservedOk (tnf : TNFormula) : Bool :=
  (tnf.clauses.drop tnf.mainCount).all fun c =>
    c.trigger.guards.all (fun fs => (fNamesL fs.tail).all (!reservedName ·)) &&
      (fNames c.trigger.filter).all (!reservedName ·)

/-- No argument of a held let is named as the variables the validation filter adds. -/
def heldArgsOk (tnf : TNFormula) : Bool :=
  tnf.clauses.all fun c => c.effects.all fun e => match Effect.held e with
    | some h => (tesVars (h.args.map termToEf)).all fun x => x != "_held" && x != "_start"
    | none => true

/-- An immediate cause of an obligation event is that of a let: `Cau_x` for a let `x`. -/
def oblEffectsOk (tnf : TNFormula) : Bool :=
  tnf.clauses.all fun c => c.effects.all fun
    | .cau n _ => !isPrefix (san n) "Cau_" || (isPrefix n "Cau_" && tnf.letNames.contains (dropPrefix n 4))
    | _ => true

/-- The terms of an effect. -/
def effectTerms : Effect → List TT
  | .cau _ ts | .sup _ ts | .evCau _ _ ts _ | .evSup _ _ ts _ | .nextCau _ _ ts | .nextSup _ _ ts => ts
  | .nextTT _ => []

/-- No variable of a clause's trigger or effects is named `_start`, which a rule with a marked
    held excuse binds to the time-point. -/
def startFree (tnf : TNFormula) : Bool :=
  tnf.clauses.all fun c =>
    (fv (triggerFormula c.trigger)).all (fun x => san x.1 != "_start") &&
      c.effects.all fun e => (tesVars ((effectTerms e).map termToEf)).all (· != "_start")

/-- No effect suppresses an obligation event: obligations are only caused. -/
def supEffectsOk (tnf : TNFormula) : Bool :=
  tnf.clauses.all fun c => c.effects.all fun
    | .sup n _ | .evSup _ n _ _ | .nextSup _ n _ => !reservedName n
    | _ => true

def reservedCheck (sg : Sig) (tnf : TNFormula) : Except String Unit :=
  if !reservedOk sg tnf then throw "an event or let has the name of an obligation (Cau_…, Sup_…)"
  else if !triggersReservedOk tnf then throw "a trigger reads an obligation (Cau_…, Sup_…)"
  else if !heldArgsOk tnf then throw "a held let has an argument named _held or _start"
  else if !oblEffectsOk tnf then throw "an obligation is not that of a let"
  else if !startFree tnf then throw "a variable is named _start"
  else if !supEffectsOk tnf then throw "an obligation (Cau_…, Sup_…) is suppressed"
  else if !letTriggersReservedOk tnf then throw "a trigger of a let reads an obligation (Cau_…, Sup_…)"
  else pure ()

/-- The let of a name (`compile`, `compileStages`). -/
def findLet (letMap : AMap TLet) (n : String) : Except String TLet :=
  match letMap.find n with
  | some l => pure l
  | none => throw "Map.find_exn"

def Item.letDef? : Item → Option LetDef
  | .let_ d => some d
  | _ => none

def Item.table? : Item → Option TableDef
  | .table d => some d
  | _ => none

/-- What `compile` makes before compression: the items, the rules of each clause and the names
    of the tables and lets (`known`). For the proofs, which state what they ask of these. -/
def compileStages (sg : Sig) (tnf : TNFormula) : Except String (List Item × List (List RuleDef) × List String) := do
  let letMap := tnf.letMap
  let lets ← tnf.letNames.mapM (findLet letMap)
  let markedHeld := tnf.clauses.flatMap fun c =>
    (c.effects.filterMap Effect.held).filterMap fun h => if h.marker then some h.name else none
  let excuseNames := tnf.clauses.flatMap fun c => (c.effects.filterMap Effect.held).map (·.name)
  let items ← compileLets sg letMap markedHeld excuseNames lets 0
  let perClause ← tnf.clauses.mapM clauseRules
  let letDefs := items.filterMap Item.letDef?
  let tables := items.filterMap Item.table?
  pure (items, perClause, tables.map (·.name) ++ letDefs.map (·.name))

def compile (sg : Sig) (py : Option String) (tnf : TNFormula) : Except String Program := do
  reservedCheck sg tnf
  let letMap := tnf.letMap
  let lets ← tnf.letNames.mapM (findLet letMap)
  let markedHeld := tnf.clauses.flatMap fun c =>
    (c.effects.filterMap Effect.held).filterMap fun h => if h.marker then some h.name else none
  let excuseNames := tnf.clauses.flatMap fun c => (c.effects.filterMap Effect.held).map (·.name)
  let items ← compileLets sg letMap markedHeld excuseNames lets 0
  -- the proof of the compiler goes by induction over the items in this order
  if !itemsOrdered items then throw "the lets are not in the order of their dependencies"
  if !(items.map Item.defName).Nodup || (items.map Item.defName).contains "" then
    throw "two lets have the same name, or one has none"
  if !namesIdent items then throw "a name is not an identifier"
  let letDefs := items.filterMap Item.letDef?
  let tables := items.filterMap Item.table?
  let aggLets := items.filterMap fun | .agg d => some d | _ => none
  let topLets := items.filterMap fun | .top d => some d | _ => none
  let perClause ← tnf.clauses.mapM clauseRules
  let rules := perClause.flatten
  let ruleIdx := (perClause.foldl (fun (acc : List (List Nat) × Nat) rs =>
    (acc.1 ++ [(List.range rs.length).map (· + acc.2)], acc.2 + rs.length)) ([], 0)).1.toArray
  let evs := eventDecls sg
  let allEvs := evs ++ syntheticDecls evs tnf.clauses
  let tableNames := tables.map (·.name)
  let known := tableNames ++ letDefs.map (·.name)
  let rules := rules.map (guardObligation known)
  let prog : Program := {
    eventDecls := allEvs,
    pyPreamble := py.getD "",
    funDecls := funDecls sg py,
    tfunDecls := tfunDecls py (topLets.map (·.fn)),
    letDefs, aggLets, topLets, tables, rules, items }
  let prog ← compressAliasLets prog
  let prog := reorderProgram prog
  -- the lets that compression drops are no longer used
  if !refsKept (items.map Item.defName) prog then throw "a clause uses a let that was inlined"
  if !namesIdent prog.items then throw "a name is not an identifier"
  let (secs, edges) := computeSections false tnf ruleIdx
  let (secsDrop, edgesDrop) := computeSections true tnf ruleIdx
  -- the proof of the compiler needs every rule in a section
  if !sectionsCover prog.rules.length secs then
    throw "a rule is in no section"
  else return { prog with sections := secs, sectionsDrop := secsDrop, sectionEdges := edges,
                          sectionEdgesDrop := edgesDrop }

/-! ### Complexity (`src/complexity.ml`) -/

inductive Cx where
  | one | card (s : String) | power (c : Cx) (k : Nat) | prod (cs : List Cx) | sum (cs : List Cx)
  deriving BEq, Inhabited

namespace Cx

partial def cmp : Cx → Cx → Ordering
  | .one, .one => .eq
  | .one, _ => .lt | _, .one => .gt
  | .card a, .card b => compare a b
  | .card _, _ => .lt | _, .card _ => .gt
  | .power a j, .power b k => (cmp a b).then (compare j k)
  | .power .., _ => .lt | _, .power .. => .gt
  | .prod as, .prod bs => cmpList as bs
  | .prod _, _ => .lt | _, .prod _ => .gt
  | .sum as, .sum bs => cmpList as bs
where
  cmpList : List Cx → List Cx → Ordering
    | [], [] => .eq | [], _ => .lt | _, [] => .gt
    | a :: as, b :: bs => (cmp a b).then (cmpList as bs)

partial def toStr (prio : Nat) : Cx → String
  | .one => "1"
  | .card s => s!"|{s}|"
  | .power c k => par prio 3 s!"{toStr 3 c}^{k}"
  | .prod cs => par prio 2 (" · ".intercalate (cs.map (toStr 2)))
  | .sum cs => par prio 1 (" + ".intercalate (cs.map (toStr 1)))
where par (prio inner : Nat) (s : String) : String := if inner < prio then s!"({s})" else s

partial def atoms : Cx → List Cx
  | .one => []
  | .prod cs => cs.flatMap atoms
  | .power c k => (List.replicate k (atoms c)).flatten
  | x => [x]

def removeOne (y : Cx) : List Cx → Option (List Cx)
  | [] => none
  | z :: zs => if y == z then some zs else (removeOne y zs).map (z :: ·)

def submultiset : List Cx → List Cx → Bool
  | [], _ => true
  | x :: xs, b => match removeOne x b with | some b' => submultiset xs b' | none => false

def sort (xs : List Cx) : List Cx := xs.mergeSort fun a b => cmp a b != .gt

def groupPowers (fs : List Cx) : List Cx :=
  let rec go : List Cx → List (List Cx)
    | [] => []
    | x :: xs =>
      match go xs with
      | (y :: ys) :: gs => if x == y then (x :: y :: ys) :: gs else [x] :: (y :: ys) :: gs
      | gs => [x] :: gs
  (go (sort fs)).map fun | [] => .one | [x] => x | x :: rest => .power x (rest.length + 1)

def simplifyProd (cs : List Cx) : Cx :=
  match groupPowers (cs.flatMap fun | .prod xs => xs | .one => [] | x => [x]) with
  | [] => .one | [x] => x | fs => .prod fs

partial def simplifyPower (c : Cx) (k : Nat) : Cx :=
  if k == 0 then .one else if k == 1 then c else
  match c with
  | .one => .one
  | .power c' j => simplifyPower c' (j * k)
  | .prod cs => simplifyProd (cs.map (simplifyPower · k))
  | _ => .power c k

def dedupSorted (xs : List Cx) : List Cx :=
  (sort xs).foldr (fun x acc => match acc with | y :: _ => if x == y then acc else x :: acc | [] => [x]) []

def simplifySum (cs : List Cx) : Cx :=
  let terms := dedupSorted (cs.flatMap fun | .sum xs => xs | x => [x])
  let nonOne := terms.filter (· != .one)
  let terms := if nonOne.isEmpty then terms else nonOne
  let terms := terms.filter fun t =>
    let a := atoms t
    !terms.any fun u => let au := atoms u; a.length < au.length && submultiset a au
  match terms with | [] => .one | [x] => x | ts => .sum ts

partial def simplify : Cx → Cx
  | .one => .one
  | .card s => .card s
  | .power c k => simplifyPower (simplify c) k
  | .prod cs => simplifyProd (cs.map simplify)
  | .sum cs => simplifySum (cs.map simplify)

def mkProd (cs : List Cx) : Cx := simplify (.prod cs)
def mkSum (cs : List Cx) : Cx := simplify (.sum cs)
def pow (c : Cx) (k : Nat) : Cx := simplifyPower (simplify c) k

end Cx

def lastBy {α} (xs : List α) (p : α → Bool) : Option α := xs.reverse.find? p

mutual
partial def relationCard (pg : Program) (seen : List String) (name : String) : Cx :=
  match lastBy pg.tables (·.name == name) with
  | some td => if td.lagged then .one else match td.window with | some (_, some _) => .one | _ => .card td.name
  | none =>
  match lastBy pg.letDefs (·.name == name) with
  | some ld => if ld.isFilter then .one else letCard pg seen name ld.clause
  | none =>
  match lastBy pg.aggLets (·.name == name) with
  | some ad => letCard pg seen name ad.clause
  | none =>
  match lastBy pg.topLets (·.name == name) with
  | some td => letCard pg seen name td.clause
  | none => .one

partial def letCard (pg : Program) (seen : List String) (name : String) (cl : EClause) : Cx :=
  if seen.contains name then .card name
  else clauseMeasure pg (name :: seen) (fun fresh => !fresh.isEmpty) cl

partial def clauseMeasure (pg : Program) (seen : List String) (count : List String → Bool) (cl : EClause) : Cx :=
  match cl.patterns with
  | [] => filterMeasure pg seen count [] cl.filter
  | ds => Cx.mkSum (ds.map fun conj =>
      let (factors, bound) := conj.foldl (fun (acc : List Cx × List String) g =>
        let gv := gpVars g
        let fresh := gv.filter (!acc.2.contains ·)
        let card := if !count fresh then .one else match g with
          | .eqConst .. => .one
          | .event ep => relationCard pg seen ep.name
        (card :: acc.1, acc.2 ++ gv)) ([], [])
      Cx.mkProd [Cx.mkProd factors, filterMeasure pg seen count bound cl.filter])

partial def filterMeasure (pg : Program) (seen : List String) (count : List String → Bool) (bound : List String) : FE → Cx
  | .bool _ | .cmp .. => .one
  | .lookup name args =>
    if count ((args.flatMap teVars).filter (!bound.contains ·)) then relationCard pg seen name else .one
  | .and a b => Cx.mkProd [filterMeasure pg seen count bound a, filterMeasure pg seen count bound b]
  | .or a b => Cx.mkSum [filterMeasure pg seen count bound a, filterMeasure pg seen count bound b]
  | .not a => filterMeasure pg seen count bound a
end

def join (pg : Program) (cl : EClause) : Cx := Cx.simplify (clauseMeasure pg [] (fun f => !f.isEmpty) cl)

def recursiveRuleCost (pg : Program) (r : RuleDef) : Cx :=
  let output := sortStrs (r.params.flatMap teVars) |>.eraseDups
  let isRelation (n : String) := pg.tables.any (·.name == n) || pg.letDefs.any (·.name == n) ||
    pg.aggLets.any (·.name == n) || pg.topLets.any (·.name == n)
  let isSynthetic (n : String) := isPrefix n "Sup_" || isPrefix n "Cau_"
  let conjCost (guards : List GP) : Cx := Id.run do
    let mut pinned : List String := []
    let mut tcard : List (String × Cx) := []
    let mut aux : List Cx := []
    for g in guards do
      let gv := gpVars g
      let outv := gv.filter output.contains
      match g with
      | .eqConst v _ => if output.contains v then pinned := v :: pinned
      | .event ep =>
        if isRelation ep.name then
          let c := relationCard pg [] ep.name
          for v in outv do
            if !tcard.any (·.1 == v) then tcard := tcard ++ [(v, c)]
          if outv.isEmpty && !gv.isEmpty then aux := c :: aux
        else if isSynthetic ep.name then pure ()
        else pinned := outv ++ pinned
    let dom (v : String) : Cx :=
      if pinned.contains v then .one else ((tcard.find? (·.1 == v)).map (·.2)).getD .one
    return Cx.mkProd (output.map dom ++ aux)
  let cost := match r.trigger.patterns with
    | [] => .one
    | ds => Cx.mkSum (ds.map conjCost)
  Cx.simplify cost

def termGenerative : TE → Bool
  | .app _ args => !(args.flatMap teVars).isEmpty
  | _ => false

def programComplexity (pg : Program) : Cx :=
  let tableCost := pg.tables.map fun td => Cx.mkSum (join pg td.add :: td.remove.toList.map (join pg))
  let rules := pg.rules.toArray
  let badCycle (idxs : List Nat) := idxs.any fun i => (rules[i]!).params.any termGenerative
  let fixpointCost (idxs : List Nat) : Cx :=
    if badCycle idxs then Cx.pow (Cx.mkSum (idxs.map fun i => join pg (rules[i]!).trigger)) 2
    else Cx.mkSum (idxs.map fun i => recursiveRuleCost pg rules[i]!)
  let sectionCost : Bool × List Nat → Cx := fun (rec, idxs) =>
    if rec then fixpointCost idxs else Cx.mkSum (idxs.map fun i => join pg (rules[i]!).trigger)
  let sections := pg.sections.flatten
  let ruleCost := if sections.isEmpty && rules.size > 0 then [fixpointCost (List.range rules.size)]
    else sections.map sectionCost
  Cx.mkSum (tableCost ++ ruleCost)

/-! ### Text form (`program_to_string`) -/

def tyStr : Ty → String | .int => "int" | .str => "str" | .float => "float"

/-- What the `.ef` format cannot write, marked in the text with the reason between two NUL characters;
    `Program.toString` refuses a text with a mark. The reader (`trusted/Ef/ReadEF.lean`) has no escapes. -/
def unprintable (why : String) : String := s!"\u0000{why}\u0000"

/-- Whether a line of `s` would open a Python body for the reader (`Src.Read.cut`), or `s` has a NUL. -/
def cutsBadly (s : String) : Bool :=
  s.contains '\u0000' || ((s.splitOn "\n").drop 1).any fun l =>
    (l.startsWith "pyinit" || l.startsWith "fun " || l.startsWith "sfun " || l.startsWith "tfun ") && l.endsWith "{"

/-- The float that the reader makes of `s`, as `Src.Read.number` does (`d[.d][e±d]`, exactly rounded). -/
def readBack (s : String) : Option Float := do
  let (neg, s) := if s.startsWith "-" then (true, String.ofList (s.toList.drop 1)) else (false, s)
  let (m, e) ← match s.splitOn "e" with | [m] => some (m, "0") | [m, e] => some (m, e) | _ => none
  let (i, f) ← match m.splitOn "." with | [i] => some (i, "") | [i, f] => some (i, f) | _ => none
  let d ← (i ++ f).toNat?
  let x : Int ← (if e.startsWith "+" then String.ofList (e.toList.drop 1) else e).toInt?
  let k := x - f.length
  let v := if k ≥ 0 then Float.ofScientific (d * 10 ^ k.toNat) false 0 else Float.ofScientific d true (-k).toNat
  return if neg then -v else v

/-- `f` with the fewest significant digits from 12 to 17 that the reader reads back as `f` (17 always do). -/
def floatStr (f : Float) : String :=
  if f.isNaN || f.isInf then unprintable s!"the float {f} cannot be written in a .ef file" else
  let show_ (p : Nat) :=
    let s := (FloatFmt.formatG p f).replace "E" "e"
    if s.contains '.' || s.contains 'e' then s else s ++ ".0"
  match [12, 13, 14, 15, 16].find? (fun p => (readBack (show_ p)).map (·.toBits) == some f.toBits) with
  | some p => show_ p
  | none => show_ 17

def valStr : Val → String
  | .int i => toString i
  | .str s =>
    if s.contains '"' || cutsBadly s then
      unprintable s!"the string {repr s} cannot be written in a .ef file (it has a quote, a NUL, or a line that \
        would begin a Python body)"
    else "\"" ++ s ++ "\""
  | .float f => floatStr f
  | .bool b => if b then "true" else "false"

partial def teStr : TE → String
  | .var x => x
  | .lit v => valStr v
  | .app f args => s!"{f}({", ".intercalate (args.map teStr)})"

def paStr : PA → String | .var x => x | .lit v => valStr v | .wild => "_"

def gpStr : GP → String
  | .event ep => s!"{ep.name}({", ".intercalate (ep.args.map paStr)})"
  | .eqConst x v => s!"{x} == {valStr v}"

def cmpStr : Cmp → String
  | .eq => "==" | .neq => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

mutual
partial def feStr : FE → String
  | .bool true => "true"
  | .bool false => "false"
  | .lookup n args => s!"{n}({", ".intercalate (args.map teStr)})"
  | .cmp l op r => s!"{teStr l} {cmpStr op} {teStr r}"
  | .and l r => s!"{feParens l} & {feParens r}"
  | .or l r => s!"({feStr l} | {feStr r})"
  | .not f => "!" ++ feAtom f
partial def feParens : FE → String
  | f@(.or ..) => s!"({feStr f})"
  | f => feStr f
partial def feAtom : FE → String
  | f@(.bool _) | f@(.lookup ..) => feStr f
  | f => s!"({feStr f})"
end

def clauseStr (indent : String) (cl : EClause) : String :=
  let pats := s!"\n{indent} or ".intercalate (cl.patterns.map fun c => " & ".intercalate (c.map gpStr))
  match cl.filter with
  | .bool true => if !cl.patterns.isEmpty then indent ++ pats else s!"{indent}if {feStr cl.filter}"
  | f => if cl.patterns.isEmpty then s!"{indent}if {feStr f}" else s!"{indent}{pats}\n{indent}  if {feStr f}"

def labelPrefix : Option String → String
  | none => ""
  | some l =>
    if l.contains '>' || cutsBadly l then
      unprintable s!"the label {repr l} cannot be written in a .ef file (it has a `>`, a NUL, or a line that would \
        begin a Python body)"
    else if l.any (fun c => !((c.toNat < 128 && isAlnum c) || c == '_' || c == '.')) then s!"@<{l}> "
    else s!"@{l} "

def paramsStr (ps : List (String × Ty)) : String := ", ".intercalate (ps.map fun (n, t) => s!"{n}:{tyStr t}")

def indentBody (b : String) : String := "\n".intercalate ((splitLines b).map ("    " ++ ·))

def letStr (d : LetDef) : String :=
  s!"{labelPrefix d.label}{if d.isFilter then "filter let" else "let"} {d.name}({paramsStr d.params}) := \{\n{clauseStr "  " d.clause}\n}"

def tableStr (d : TableDef) : String :=
  let w := match d.window with
    | none | some (0, none) => ""
    | some (a, b) => s!" [window {a} {match b with | some b => toString b | none => "*"}]"
  let add := s!"  add \{\n{clauseStr "    " d.add}\n  }"
  let rm := match d.remove with | none => "" | some cl => s!"\n  remove \{\n{clauseStr "    " cl}\n  }"
  s!"{labelPrefix d.label}{if d.lagged then "lagged " else ""}table {d.name}({paramsStr d.columns}){w} :=\n{add}{rm};"

def AggOp.str : AggOp → String
  | .sum => "SUM" | .avg => "AVG" | .med => "MED" | .cnt => "CNT" | .min => "MIN" | .max => "MAX" | .std => "STD"

def aggStr (d : AggLet) : String :=
  let incr := match d.incremental with | none => "" | some t => s!" incremental {t}"
  s!"{labelPrefix d.label}agg let {d.name}({paramsStr d.columns}) := {d.op.str}({teStr d.term}) group_by [{", ".intercalate d.groups}]{incr} over \{\n{clauseStr "  " d.clause}\n};"

def topStr (d : TopLet) : String :=
  s!"{labelPrefix d.label}tableop let {d.name}({paramsStr d.columns}) := {d.fn}({", ".intercalate (d.args.map teStr)}) group_by [{", ".intercalate d.groups}] returns [{", ".intercalate (d.results.map (·.1))}] over \{\n{clauseStr "  " d.clause}\n};"

def ruleStr (r : RuleDef) : String :=
  let act := if r.action == .cause then "+" else "-"
  let delay := match r.delay with | none => "" | some d => s!" [delay {d}]"
  let next := match r.tpOffset with | none => "" | some n => s!" [next {n}]"
  let val := match r.validate with | none => "" | some f => s!"\n  validate \{\n    {feStr f}\n  }"
  s!"{labelPrefix r.label}rule {act}{r.event}({", ".intercalate (r.params.map teStr)}){delay}{next} :=\n  trigger \{\n{clauseStr "    " r.trigger}\n  }{val};"

def Program.toString (pg : Program) : Except String String := do
  let mut out := s!"// complexity (per time-point, O(1) events/stamp): {(programComplexity pg).toStr 0}\n\n"
  for e in pg.eventDecls do out := out ++ s!"event {e.name}({", ".intercalate (e.types.map tyStr)});\n"
  if !pg.eventDecls.isEmpty then out := out ++ "\n"
  -- indented, as the other bodies: a line `}` alone in it would end it for the reader
  if !pg.pyPreamble.isEmpty then out := out ++ s!"pyinit \{\n{indentBody pg.pyPreamble}\n}\n\n"
  for f in pg.funDecls do
    if f.paramNames.length != f.paramTypes.length then throw "List.map2_exn"
    let ps := (f.paramNames.zip f.paramTypes).map fun (n, t) => s!"{n}:{tyStr t}"
    out := out ++ s!"{if f.stable then "sfun" else "fun"} {f.name}({", ".intercalate ps}) : {tyStr f.ret} \{\n{indentBody f.body}\n}\n"
  if !pg.funDecls.isEmpty then out := out ++ "\n"
  for t in pg.tfunDecls do out := out ++ s!"tfun {t.name} \{\n{indentBody t.body}\n}\n\n"
  for it in pg.items do
    let s := match it with
      | .let_ d => letStr d | .table d => tableStr d | .agg d => aggStr d | .top d => topStr d
    out := out ++ s ++ "\n\n"
  let rules := pg.rules.toArray
  for (wave, wi) in pg.sections.zip (List.range pg.sections.length) do
    if wi > 0 then out := out ++ "sync;\n\n"
    for (rec, idxs) in wave do
      out := out ++ s!"section {if rec then "fixpoint" else "once"};\n\n"
      for i in idxs do out := out ++ ruleStr rules[i]! ++ "\n\n"
  match out.splitOn "\u0000" with
  | _ :: why :: _ => throw why
  | _ => return out

/-- The name of the event an effect causes. -/
def Effect.caused : Effect → Option String
  | .cau n _ | .evCau _ n _ _ | .nextCau _ n _ => some n
  | _ => none

/-- Some effect causes the obligation of the let `x`. -/
def letCaused (tnf : TNFormula) (x : String) : Bool :=
  tnf.clauses.any fun c => c.effects.any fun e => Effect.caused e == some ("Cau_" ++ x)

/-- Some effect causes the suppression obligation of the let `x`. -/
def letSuppressed (tnf : TNFormula) (x : String) : Bool :=
  tnf.clauses.any fun c => c.effects.any fun e => Effect.caused e == some ("Sup_" ++ x)

/-- The variables an atom binds where it holds: the variable arguments of a predicate, and the
    variable of an equality with a constant. -/
def atomVars (f : TF) : List TVar :=
  match f.form with
  | .pred _ args => args.filterMap fun | .var x => some x | _ => none
  | .eqConst (.var x) _ => [x]
  | _ => []

/-- Every variable that `compileLets` closes in the switch formula of a `.now` let is bound where
    its trigger holds: by an atom of each list of guards or a conjunct of the filter. -/
def switchBinds (args : List (TVar × Option Ty)) (t : Trigger) : Bool :=
  let argVars := args.map (·.1)
  let zs := (fv (t.toFormula true)).filter (!argVars.contains ·)
  let conjV := (flattenConj t.filter).flatMap atomVars
  match t.guards with
  | [] => zs.all conjV.contains
  | gs => gs.all fun g => zs.all fun z => (g.flatMap atomVars).contains z || conjV.contains z

/-- The trigger that adds the rows of a table holds exactly where its clause does. -/
def tableExact : Switch → Bool
  | .once _ t | .prev _ t | .since _ _ t => filterWeaker false t.filter && t.guards.all (·.all exactGuard)
  | _ => true

/-- The switches whose obligations are proved: `.now`, `once` and `since`. -/
def oblSwitch : Switch → Bool
  | .now _ | .once .. | .prev .. | .since .. => true
  | _ => false

/-- An aggregation's switch. -/
def switchIsAgg : Switch → Bool
  | .agg .. | .top .. => true
  | _ => false

/-- The add trigger of a table binds the variables its switch formula closes (`switchBinds`). -/
def tableBinds (args : List (TVar × Option Ty)) : Switch → Bool
  | .once _ t | .prev _ t | .since _ _ t => switchBinds args t
  | _ => true

/-! ### Polarities of the lets (C4: a let needs exactness only where it occurs positively) -/

mutual
/-- The predicates of a formula, with the polarities they occur with (`true`: positive). -/
def Form.occs (p : Bool) : Form TVar Unit → List (String × Bool)
  | .TT | .FF | .eqConst .. => []
  | .pred r _ | .pred' r _ _ => [(r, p)]
  | .flet .. | .flet' .. => []
  -- an aggregation is neither monotone nor antitone in its formula
  | .agg _ _ _ _ g | .top _ _ _ _ g => F.occs true g ++ F.occs false g
  | .neg g => F.occs (!p) g
  | .and _ gs | .or _ gs => F.occsList p gs
  | .imp _ g h => F.occs (!p) g ++ F.occs p h
  | .exists _ g | .forall _ g | .prev _ g | .next _ g | .once _ g | .eventually _ g
  | .historically _ g | .always _ g | .type g _ | .label _ g => F.occs p g
  | .since _ _ g h | .until _ _ g h => F.occs p g ++ F.occs p h

def F.occs (p : Bool) : TF → List (String × Bool)
  | .mk f _ => Form.occs p f

def F.occsList (p : Bool) : List TF → List (String × Bool)
  | [] => []
  | f :: fs => F.occs p f ++ F.occsList p fs
end

/-- The name of the event of an effect's rule (`effectRule`). -/
def effRuleName? : Effect → Option String
  | .cau n _ | .sup n _ | .evCau _ n _ _ | .evSup _ n _ _ | .nextCau _ n _ | .nextSup _ n _ => some n
  | .nextTT _ => none

/-- The polarities of the lets whose obligations an effect raises: causing `x` (`Cau_x`) needs
    the direction of a negative occurrence, from the body to the rows, suppressing it (`Sup_x`)
    that of a positive one. -/
def oblPols (tnf : TNFormula) : List (String × Bool) :=
  -- the sanitized names once (`san` builds strings)
  let ns := (tnf.clauses.flatMap fun c => c.effects.filterMap effRuleName?).map san
  tnf.letNames.flatMap fun x =>
    [true, false].filterMap fun b =>
      if ns.contains (san ((if b then "Cau_" else "Sup_") ++ x)) then some (x, !b) else none

/-- The polarities each let occurs with, in the main formula and, through the polarities of the
    lets after it, in their bodies (a body uses only earlier lets), and those its obligations
    need (`oblPols`). -/
def letPols (tnf : TNFormula) : List (String × Bool) :=
  match tnf.mainReplay with
  | some (_, m, f, _) =>
    tnf.letNames.reverse.foldl (fun acc x =>
      match AMap.find m x with
      | some ld =>
        let ps := [true, false].filter fun q => acc.contains (x, q)
        acc ++ ps.flatMap fun q => F.occs q ld.body
      | none => acc) (F.occs true f ++ oblPols tnf)
  | none => []

/-- The switch of a `.now` let, made again from its body (`typeLet`); a let that is caused
    must not read the future, which its switch would under-approximate. A let that is only
    suppressed may (`future`), if its switch over-approximates its body. -/
def rebuildNow (sg : Sig) (reps : List Enf.NowReplay) (caused suppressed : String → Bool) (tl : TLet)
    (strict : Bool := true) (need needMinus : String → Bool := fun _ => false)
    (needPlus : String → Bool := fun _ => false) : Except String TLet :=
  match tl.switchPos with
  | some (.now _) =>
    match AMap.find reps tl.name with
    | some ((b, allowTable, held), m, vars, body) =>
      match Enf.normalizeTrigger { sg, b, allowTable, held } m vars (Enf.Trigger.make (Enf.stripExists body)) true with
      | .possible [tr] =>
        if strict && suppressed tl.name && !caused tl.name && !Enf.isPast tr.filter then
          -- a suppressed let that reads the future: its rows (its switch, `makePastOnly true`) must
          -- over-approximate its body (`pastUnder false`), which is its meaning
          match tl.switchNeg with
          | none =>
            match Enf.makePastOnly true tr.filter, Enf.pastUnder false tr.filter with
            | .ok f', .ok b =>
              if F.beq f' b && f'.plain then
                pure { tl with switchPos := some (.now { tr with filter := f' }), exactClause := false, future := true }
              else throw s!"the let {tl.name} reads the future and its switch is not an over-approximation"
            | _, _ => throw s!"the let {tl.name} reads the future and its switch is not an over-approximation"
          | some _ =>
            -- with a negative switch (`makePastOnly false`), the triggers read it (`_neg`) where
            -- they read the let positively: it must over-approximate the body. The let itself
            -- and its `_pos` version, which no trigger reads (`negOk`), get the same switch (the
            -- OCaml compiler gives them `makePastOnly true`, an under-approximation: as they are
            -- read nowhere, the programs behave alike)
            match Enf.makePastOnly false tr.filter, Enf.pastUnder false tr.filter with
            | .ok fn, .ok b =>
              if F.beq fn b && fn.plain then
                let sw : Switch := .now { tr with filter := fn }
                pure { tl with switchPos := some sw, switchNeg := some sw, exactClause := false, future := true }
              else throw s!"the let {tl.name} reads the future and its negative switch is not an over-approximation"
            | _, _ => throw s!"the let {tl.name} reads the future and its negative switch is not an over-approximation"
        else if (caused tl.name || (strict && (suppressed tl.name || need tl.name))) && !Enf.isPast tr.filter then
          throw s!"the let {tl.name} has an obligation but reads the future"
        else do
          let f' ← Enf.makePastOnly true tr.filter
          let t' : Trigger := { tr with filter := f' }
          -- the rows of a suppressed let, or of one that occurs positively, must imply its
          -- switch: with inexact guards, it gets an exact clause (the guards' terms become fresh
          -- variables equal to them), which also gives all the rows of its switch
          let exG := t'.guards.all (·.all exactGuard)
          let exact := (suppressed tl.name || needMinus tl.name) && !tl.forceFilter && !caused tl.name &&
            tl.bodyNeg.isNone && !exG && t'.guards.length == 1
          -- (`needMinus`: the let occurs positively, so its rows must imply its switch too)
          let minus := suppressed tl.name || needMinus tl.name
          if minus && !tl.forceFilter && !(filterWeaker false t'.filter && (exG || exact)) then
            throw s!"the let {tl.name} is suppressed but its switch is not exact"
          else if minus && tl.forceFilter && !filterWeaker false (triggerFormula t') then
            throw s!"the let {tl.name} is suppressed but its switch is not exact"
          else if minus && !switchBinds tl.args t' then
            throw s!"the let {tl.name} is suppressed but its switch does not bind its variables"
          else pure { tl with switchPos := some (.now t'), exactClause := exact, future := false }
      | _ => throw s!"the switch of the let {tl.name} does not replay"
    | none => if caused tl.name || (strict && (suppressed tl.name || need tl.name)) then throw s!"the switch of the let {tl.name} has no replay"
      else pure { tl with exactClause := false, future := false }
  | some sw =>
    -- an obligation of a `prev` table or an aggregation has no proof (no benchmark has one); an
    -- aggregation that occurs means its body (`rebuildAgg`)
    if (caused tl.name || suppressed tl.name || need tl.name && !switchIsAgg sw) && !oblSwitch sw then
      throw s!"the let {tl.name} has an obligation but is a prev table or an aggregation"
    -- the rows of a suppressed table must imply its switch: its add clause must be exact
    else if (suppressed tl.name || needMinus tl.name) && !tableExact sw then
      throw s!"the table {tl.name} is suppressed but its add clause is not exact"
    else if (suppressed tl.name || needMinus tl.name) && !tableBinds tl.args sw then
      throw s!"the table {tl.name} is suppressed but its add trigger does not bind its variables"
    else pure { tl with exactClause := false, future := false }
  | none =>
    -- a let with only a best-effort trigger (a filter let): made again from its body, it means
    -- the body where its clause does; if it occurs positively, its clause must be exact
    if need tl.name then
      if caused tl.name || suppressed tl.name then throw s!"the let {tl.name} has an obligation but no switch"
      else match AMap.find reps tl.name with
      | some ((b, allowTable, held), m, vars, body) =>
        match Enf.normalizeTriggerBestChecked { sg, b, allowTable, held } m vars (Enf.Trigger.make (Enf.stripExists body)) with
        | some ft =>
          if needMinus tl.name && !(filterWeaker false ft.filter && ft.guards.all (·.all exactGuard) &&
              switchBinds tl.args ft) then
            throw s!"the let {tl.name} occurs positively but its trigger is not exact"
          else pure { tl with filterTrigger := some ft, exactClause := false, future := false }
        | none => throw s!"the trigger of the let {tl.name} is quantified"
      | none => throw s!"the let {tl.name} occurs but has no switch"
    else pure { tl with exactClause := false, future := false }

/-- The formula's clauses rebuilt by `replay` from the derivation of the solution, which is
    how they were checked when they were made (`replaySols`), and the lets' clauses rebuilt
    from their recipes (`rebuildLet`): what the proof of the compiler reads them as. -/
def revalidateClauses (sg : Sig) (tnf : TNFormula) : Except String TNFormula :=
  match tnf.mainReplay with
  | some ((b, allowTable, held), m, f, d) =>
    match Enf.replay { sg, b, allowTable, held } m .cau f d,
        tnf.letChecks.mapM fun (r, d) => Enf.rebuildLet sg held r d with
    | some cs, some lcs =>
      pure { tnf with clauses := cs ++ lcs.flatten.reverse, mainCount := cs.length }
    | none, _ => throw "the formula's clauses do not replay"
    | _, none => throw "the lets' clauses do not replay"
  | none => throw "the formula's clauses have no derivation"

/-- The parts of the recipe of a let with a `.now` replay have its body (`typeLet` records both
    from the let's body). -/
def nowRecipesOk (tnf : TNFormula) : Bool :=
  tnf.letChecks.all fun (r, _) => r.parts.all fun p =>
    match AMap.find tnf.nowReplays r.name with
    | some (_, _, _, body) => F.beq p.body body
    | none => true

/-- Some held table (the excuse of a deferred effect) has an obligation. -/
def heldObl (tnf : TNFormula) : Bool :=
  (tnf.clauses.flatMap fun c => (c.effects.filterMap Effect.held).map (·.name)).any fun n =>
    letCaused tnf n || letSuppressed tnf n

/-- A held table's let, with the switch and the parameters of the held let that the replay
    reads (`heldOk` checks the excuses against these). -/
def heldFix (held : List Enf.LetD) (k : String) (tl : TLet) : TLet :=
  match held.find? (·.name == k) with
  | some ld => { tl with name := k, switchPos := ld.switchPos, args := ld.args }
  | none => tl

/-- The held lets of the replay have distinct names, the held tables of the effects are among
    them and among the lets, and each is marked in every effect or in none. -/
def heldNamesOk (tnf : TNFormula) : Bool :=
  match tnf.mainReplay with
  | some ((_, _, held), _) =>
    let hs := tnf.clauses.flatMap fun c => c.effects.filterMap Effect.held
    decide (held.map (·.name)).Nodup &&
    hs.all fun h => held.any (·.name == h.name) && tnf.letNames.contains h.name &&
      hs.all fun h' => h'.name != h.name || h'.marker == h.marker
  | none => false

/-- The switch of a `once` or `since` table made again from its body (`typeLet`), so that it is
    known to be the normalized body. A table with an obligation (`obl`) needs a replay and a
    past-only switch. -/
def rebuildTable (sg : Sig) (reps : List Enf.NowReplay) (obl : Bool) (tl : TLet) : Except String TLet :=
  match tl.switchPos with
  | some (.once _ _) =>
    match AMap.find reps tl.name with
    | some ((b, allowTable, held), m, _, body) =>
      match (Enf.stripExists body).form with
      | .once i f =>
        match Enf.normalizeTrigger { sg, b, allowTable, held } m none (Enf.Trigger.make f) true with
        | .possible [tr] =>
          if obl && !Enf.isPast tr.filter then
            throw s!"the table {tl.name} has an obligation but reads the future"
          else do
            let f' ← Enf.makePastOnly true tr.filter
            pure { tl with switchPos := some (.once i { tr with filter := f' }) }
        | _ => throw s!"the switch of the table {tl.name} does not replay"
      | _ => throw s!"the switch of the table {tl.name} does not replay"
    | none => if obl then throw s!"the switch of the table {tl.name} has no replay" else pure tl
  | some (.prev _ _) =>
    match AMap.find reps tl.name with
    | some ((b, allowTable, held), m, _, body) =>
      match (Enf.stripExists body).form with
      | .prev i f =>
        match Enf.normalizeTrigger { sg, b, allowTable, held } m none (Enf.Trigger.make f) true with
        | .possible [tr] =>
          if obl && !Enf.isPast tr.filter then
            throw s!"the table {tl.name} has an obligation but reads the future"
          else do
            let f' ← Enf.makePastOnly true tr.filter
            pure { tl with switchPos := some (.prev i { tr with filter := f' }) }
        | _ => throw s!"the switch of the table {tl.name} does not replay"
      | _ => throw s!"the switch of the table {tl.name} does not replay"
    | none => if obl then throw s!"the switch of the table {tl.name} has no replay" else pure tl
  | some (.since _ _ _) =>
    match AMap.find reps tl.name with
    | some ((b, allowTable, held), m, _, body) =>
      match (Enf.stripExists body).form with
      | .since _ i f g =>
        let ctx : Enf.Ctx := { sg, b, allowTable, held }
        match Enf.normalizeTrigger ctx m none (Enf.Trigger.make f) false,
            Enf.normalizeTrigger ctx m none (Enf.Trigger.make g) true with
        | .possible [tf], .possible [tg] =>
          if obl && !(Enf.isPast tf.filter && Enf.isPast tg.filter) then
            throw s!"the table {tl.name} has an obligation but reads the future"
          else do
            let a ← Enf.makePastOnly true tf.filter
            let c ← Enf.makePastOnly true tg.filter
            pure { tl with switchPos := some (.since i { tf with filter := a } { tg with filter := c }) }
        | _, _ => throw s!"the switch of the table {tl.name} does not replay"
      | _ => throw s!"the switch of the table {tl.name} does not replay"
    | none => if obl then throw s!"the switch of the table {tl.name} has no replay" else pure tl
  | _ => pure tl

/-- The switch of an aggregation, made again from its replayed body: the aggregation of the
    normalized trigger of its body, which must not read the future. -/
def rebuildAgg (sg : Sig) (reps : List Enf.NowReplay) (need : Bool) (tl : TLet) : Except String TLet :=
  match tl.switchPos with
  | some (.agg ai0 _) =>
    match AMap.find reps tl.name with
    | some ((b, allowTable, held), m, _, body) =>
      match (Enf.stripExists body).form with
      | .agg rv op term groups f =>
        match Enf.normalizeTrigger { sg, b, allowTable, held } m none (Enf.Trigger.make f) true with
        | .possible [tr] =>
          if !Enf.isPast tr.filter then throw s!"the aggregation {tl.name} reads the future"
          else do
            let f' ← Enf.makePastOnly true tr.filter
            let ai : Enf.AggInfo := { op, term, groups, result := (rv, rv.2), incremental := ai0.incremental }
            pure { tl with switchPos := some (.agg ai { tr with filter := f' }) }
        | _ => throw s!"the switch of the aggregation {tl.name} does not replay"
      | _ => throw s!"the switch of the aggregation {tl.name} does not replay"
    | none => if need then throw s!"the switch of the aggregation {tl.name} has no replay" else pure tl
  | some (.top _ _) =>
    match AMap.find reps tl.name with
    | some ((b, allowTable, held), m, _, body) =>
      match (Enf.stripExists body).form with
      | .top results fn targs groups f =>
        match Enf.normalizeTrigger { sg, b, allowTable, held } m none (Enf.Trigger.make f) true with
        | .possible [tr] =>
          if !Enf.isPast tr.filter then throw s!"the aggregation {tl.name} reads the future"
          else do
            let f' ← Enf.makePastOnly true tr.filter
            let ti : Enf.TopInfo := { fn, args := targs, groups, results := results.map fun v => (v, v.2) }
            pure { tl with switchPos := some (.top ti { tr with filter := f' }) }
        | _ => throw s!"the switch of the aggregation {tl.name} does not replay"
      | _ => throw s!"the switch of the aggregation {tl.name} does not replay"
    | none => if need then throw s!"the switch of the aggregation {tl.name} has no replay" else pure tl
  | _ => pure tl

/-- `revalidateClauses`, after the switches of the `.now` lets are made again (`rebuildNow`). -/
def revalidate (sg : Sig) (tnf : TNFormula) (strict : Bool := true) : Except String TNFormula := do
  -- strict: every let that occurs needs a proved meaning, an exact one if it occurs positively
  let pols := letPols tnf
  let need (x : String) : Bool := strict && pols.any (·.1 == x)
  let needMinus (x : String) : Bool := strict && pols.contains (x, true)
  let needPlus (x : String) : Bool := strict && pols.contains (x, false)
  let letMap ← tnf.letMap.mapM fun (k, tl) => do
    let tl ← rebuildAgg sg tnf.aggReplays (need tl.name) tl
    let tl ← rebuildTable sg tnf.tableReplays (letCaused tnf tl.name || strict && (letSuppressed tnf tl.name || need tl.name)) tl
    pure (k, ← rebuildNow sg tnf.nowReplays (letCaused tnf) (letSuppressed tnf) tl strict need needMinus needPlus)
  let letMap := match tnf.mainReplay with
    | some ((_, _, held), _) => letMap.map fun (k, tl) => (k, heldFix held k tl)
    | none => letMap
  revalidateClauses sg { tnf with letMap }

/-- The enforcement result `tnf` was made from `lf`: its replayed formula is `lf`'s, and each of
    `lf`'s lets has its body and parameters in the let map. -/
def linkOk (lf : LFormula TVar) (tnf : TNFormula) : Bool :=
  match tnf.mainReplay with
  | some (c, m, f, _) => F.beq lf.formula f && f.plain && oneTypeEach f &&
    (F.allVars f).all (F.allVars lf.formula).contains && lf.lets.all fun d =>
      match AMap.find m d.name with
      | some ld => F.beq d.body ld.body && (d.body.plain || d.body.aggPlain) && ld.args == d.args && tnf.letNames.contains d.name &&
        !c.2.2.any (·.name == d.name) &&
        (match AMap.find tnf.letMap d.name with
          | some tl => tl.name == d.name && tl.args == d.args
          | none => false)
      | none => false
  | none => false

/-- No let of the replays has a negative switch: the renaming of predicates (`fixPredicateNames`)
    is the identity (none of the benchmarks in the fragment has one). -/
def noNegSwitch (tnf : TNFormula) : Bool :=
  let ok (m : Enf.LetMap) : Bool := m.all fun (_, ld) => ld.switchNeg.isNone
  (match tnf.mainReplay with | some (_, m, _) => ok m | none => true) &&
    tnf.letChecks.all fun (r, _) => r.parts.all fun p => ok p.m

/-- The lets with a negative switch, which `fixPredicateNames` renames in the triggers (`_neg`
    where they occur positively, `_pos` where negatively). -/
def negLets (tnf : TNFormula) : List String :=
  tnf.letNames.filter fun x => match AMap.find tnf.letMap x with
    | some tl => tl.switchNeg.isSome
    | none => false

/-- The `_pos` names of the lets with a negative switch are read by no trigger of the formula's
    clauses (nor their variants without the let clause's request) and are no effect's target. -/
def posUnread (tnf : TNFormula) : Bool :=
  let ps := (negLets tnf).map (· ++ "_pos")
  let unread (t : Trigger) : Bool := (F.occs true (triggerFormula t)).all fun rq => ps.all (san rq.1 != san ·)
  tnf.clauses.all fun cl =>
    unread cl.trigger && unread { cl.trigger with guards := cl.trigger.guards.map List.tail } &&
    unread { cl.trigger with guards := [] } &&
    cl.effects.all fun e => match effTarget e with
      | some (n, _) => ps.all (san n != san ·)
      | none => true

/-- The lets with a negative switch are lets of the formula, and their `_pos` and `_neg` names
    are distinct from each other and from the lets' once sanitized, and name no obligation. -/
def negNamesOk (lf : LFormula TVar) (tnf : TNFormula) : Bool :=
  let G := negLets tnf
  G.all (fun x => lf.lets.any (·.name == x) &&
    !isPrefix (san (x ++ "_pos")) "Cau_" && !isPrefix (san (x ++ "_pos")) "Sup_" &&
    !isPrefix (san (x ++ "_neg")) "Cau_" && !isPrefix (san (x ++ "_neg")) "Sup_") &&
  decide ((tnf.letNames ++ G.map (· ++ "_pos") ++ G.map (· ++ "_neg")).map san).Nodup &&
  posUnread tnf

/-- What the proof needs of the lets with a negative switch (`negLets`): they read the future
    (their `_neg` rows over-approximate their bodies), every negative switch of the replays' maps
    is one of theirs, the renaming leaves the obligations and the renamed names as they are, their
    `_pos` and `_neg` versions are items of the program, and neither the program's clauses,
    rules and effects nor the bodies, held lets and formula read such a let or its `_pos`
    version. -/
def negOk (lf : LFormula TVar) (tnf : TNFormula) (pg : Program) : Bool :=
  let G := negLets tnf
  let ok (m : Enf.LetMap) : Bool := m.all fun (k, ld) => ld.switchNeg.isNone || G.contains k
  let banned := G.flatMap fun x => [san x, san (x ++ "_pos")]
  let posFree (n : String) : Bool := G.all fun x => san n != san (x ++ "_pos")
  let defs := pg.items.map Item.defName
  let names := (pg.items.flatMap Item.clauses ++ pg.rules.map (·.trigger)).flatMap clauseNames ++
    pg.rules.flatMap (fun r => r.validate.toList.flatMap feNames) ++ pg.rules.map (·.event)
  (match tnf.mainReplay with | some (_, m, _) => ok m | none => true) &&
  tnf.letChecks.all (fun (r, _) => r.parts.all fun p => ok p.m) &&
  G.all (fun x => (match AMap.find tnf.letMap x with | some tl => tl.future && tl.bodyNeg.isSome | none => false) && !isPrefix x "Cau_" && !isPrefix x "Sup_" &&
    !G.contains (x ++ "_pos") && !G.contains (x ++ "_neg") &&
    defs.contains (san (x ++ "_pos")) && defs.contains (san (x ++ "_neg"))) &&
  names.all (fun n => !banned.contains n) &&
  lf.lets.all (fun d => (fNames d.body).all posFree) &&
  (fNames lf.formula).all posFree &&
  (match tnf.mainReplay with
   | some ((_, _, hl), _) => hl.all fun ld => (fNames ld.body).all posFree
   | none => true) &&
  negNamesOk lf tnf

/-- `negOk` on the result of `revalidate`. -/
def negAll (sg : Sig) (lf : LFormula TVar) (tnf : TNFormula) (pg : Program) : Bool :=
  match revalidate sg tnf true with
  | .ok t' => negOk lf t' pg
  | .error _ => true

/-- The lets in order: those of the map of a part of a let's recipe come before the let in
    `letNames`, and those of the main replay's map are in `letNames` (so that the proof can list
    the obligations so that each let's clauses use only those of earlier lets). -/
def letsOrdered (tnf : TNFormula) : Bool :=
  let before (k x : String) : Bool := match tnf.letNames.idxOf? k, tnf.letNames.idxOf? x with
    | some i, some j => decide (i < j)
    | _, _ => false
  (match tnf.mainReplay with
   | some (_, m, _) => m.all fun (k, _) => tnf.letNames.contains k
   | none => true) &&
  tnf.letChecks.all fun (r, _) => tnf.letNames.contains r.name && r.parts.all fun p => p.m.all fun (k, _) => before k r.name

/-- The lets and their obligations have distinct names in the program. -/
def oblNamesOk (tnf : TNFormula) : Bool :=
  decide (tnf.letNames.flatMap fun x => [san x, san ("Cau_" ++ x), san ("Sup_" ++ x)]).Nodup

/-- The replays of the switches have the bodies of their lets in the formula's let map. -/
def replayBodiesOk (tnf : TNFormula) : Bool :=
  match tnf.mainReplay with
  | some (_, m, _) => (tnf.nowReplays ++ tnf.tableReplays).all (fun (n, _, _, _, body) =>
      match AMap.find m n with
      | some ld => F.beq ld.body body && ld.body.plain && body.plain && (Enf.stripExists body).plain
      | none => false) &&
    tnf.aggReplays.all fun (n, _, _, _, body) =>
      match AMap.find m n with
      | some ld => F.beq ld.body body && ld.body.aggPlain && body.aggPlain
      | none => false
  | none => false

/-- The trigger, read with polarity `pos`, names no obligation. -/
def trigNamesOk (pos : Bool) (t : Trigger) : Bool :=
  (fNames (t.toFormula pos)).all fun n => !(isPrefix (san n) "Cau_" || isPrefix (san n) "Sup_")

/-- No switch of a let reads an obligation. -/
def switchReservedOk (tnf : TNFormula) : Bool :=
  tnf.letMap.all fun (_, tl) => (match tl.switchNeg with | some (.now t) => trigNamesOk true t | _ => true) &&
    match tl.switchPos with
    | some (.since _ l r) => trigNamesOk false l && trigNamesOk true r
    | some (.now t) | some (.once _ t) | some (.prev _ t) | some (.agg _ t) | some (.top _ t) => trigNamesOk true t
    | none => match tl.filterTrigger with
      | some t => trigNamesOk true t
      | none => true

/-- The lets that compression drops are plain (not filter) lets. -/
def droppedPlain (sg : Sig) (tnf : TNFormula) (pg : Program) : Bool :=
  match compileStages sg tnf with
  | .ok (items, _, _) => items.all fun
    | .let_ d => !d.isFilter || (pg.items.map Item.defName).contains d.name
    | _ => true
  | .error _ => true

/-- The body of a one-part recipe is its let's body in the main replay's map, or the let's body is
    `once I` of it with `I` starting at `0` for a causing recipe (`once_lift`); the recipe has the let's parameters, and
    its body is plain. -/
def recipeBodiesOk (tnf : TNFormula) : Bool :=
  match tnf.mainReplay with
  | some (_, m, _, _) => tnf.letChecks.all fun (r, _) =>
    match r.parts, AMap.find m r.name with
    | [p], some ld => r.extra.isSome || r.args == ld.args && p.body.plain && (F.beq p.body ld.body ||
        match ld.body.form with
        | .once i g => F.beq p.body g && Enftype.isCausable p.t &&
            (match Enf.Interval.left i with | Span.second 0 => true | _ => false)
        | _ => false)
    | [_], none => false
    | _, _ => true
  | none => false

/-- The held lets of the formula. -/
def mainHeld (tnf : TNFormula) : List Enf.LetD :=
  match tnf.mainReplay with
  | some ((_, _, held), _) => held
  | none => []

/-- The clauses of the lets (after the formula's) have no held excuse. -/
def letsHeldFree (tnf : TNFormula) : Bool :=
  (tnf.clauses.drop tnf.mainCount).all fun c => c.effects.all fun e => (Effect.held e).isNone

def isCauT : Enftype → Bool
  | (.Obs, .Cau) => true
  | _ => false

def isSupT : Enftype → Bool
  | (.Sup, .NonCau) => true
  | _ => false

/-- The recipe `r` of a `since` let `f S_I g` of the let map `m`, for causing (`b`) or
    suppressing: causing (`0 ∈ I`) causes `g` where the let does not hold yet; suppressing
    suppresses `f` and, if `0 ∈ I`, `g`, where it holds. -/
def sinceRecipeOk (m : Enf.LetMap) (r : Enf.LetRecipe) (b : Bool) : Bool :=
  let self := Enf.mkF (.pred r.name (r.args.map fun a => Enf.dummyVar a.1))
  match AMap.find m r.name with
  | some ld => r.args == ld.args && match ld.body.form with
    | .since _ i f g =>
      let zero := decide (Enf.Interval.left i = .second 0)
      let pos := match Enf.Interval.left i with | .second n => decide (0 < n) | _ => false
      if b then
        zero && (match r.parts, r.extra with
          | [p], some x => isCauT p.t && p.body.plain && F.beq p.body g &&
              F.beq x (Enf.negF self) && x.plain
          | _, _ => false)
      else (match r.extra with | some x => F.beq x self && x.plain | none => false) &&
        (match r.parts with
          | [p] => pos && isSupT p.t && p.body.plain && F.beq p.body f
          | [p1, p2] => zero && isSupT p1.t && isSupT p2.t &&
              p1.body.plain && p2.body.plain && F.beq p1.body f && F.beq p2.body g
          | _ => false)
    | _ => false
  | none => false

/-- Every obligation that an effect raises (an effect whose rule's event is sanitized like
    `Cau_x` or `Sup_x`) has a recipe for its let of the same sign, with one part and no filter
    conjunct, and the let occurs with the polarity that the proof gives a meaning for
    (`letPols`). The other obligations are never raised. -/
def oblRecipesOk (tnf : TNFormula) : Bool :=
  let pols := letPols tnf
  tnf.clauses.all fun c => c.effects.all fun e => match effRuleName? e with
    | none => true
    | some n => tnf.letNames.all fun x =>
      [true, false].all fun b =>
        san n != san ((if b then "Cau_" else "Sup_") ++ x) ||
          (pols.contains (x, !b) && tnf.letChecks.any fun (r, _) => r.name == x &&
            ((match r.parts, r.extra with
              | [p], none => Enftype.isCausable p.t == b
              | _, _ => false) ||
             match tnf.mainReplay with
              | some (_, m, _, _) => sinceRecipeOk m r b
              | none => false))

/-- The obligations that the revalidated `t'` raises have the polarities that `revalidate`
    asked meanings for (`letPols tnf`) and are those of lets of `lf`; the lets of `lf` have
    distinct parameter names; the body of each part of a recipe has one type for each variable
    name and only variables of a let of `lf` of the recipe's name (its body's or parameters). -/
def recipesFrontOk (lf : LFormula TVar) (tnf t' : TNFormula) : Bool :=
  (oblPols t').all (fun xb => (letPols tnf).contains xb && lf.lets.any (·.name == xb.1)) &&
  lf.lets.all (fun d => decide (d.args.map (·.1.1)).Nodup) &&
  t'.letChecks.all fun (r, _) => r.parts.all fun p => oneTypeEach p.body && lf.lets.any fun d =>
    d.name == r.name && (F.allVars p.body).all fun v => (F.allVars d.body).contains v || d.args.any (·.1 == v)

@[noinline] def recipesFrontOkWith (pols : List (String × Bool)) (lf : LFormula TVar) (t' : TNFormula) : Bool :=
  (oblPols t').all (fun xb => pols.contains xb && lf.lets.any (·.name == xb.1)) &&
  lf.lets.all (fun d => decide (d.args.map (·.1.1)).Nodup) &&
  t'.letChecks.all fun (r, _) => r.parts.all fun p => oneTypeEach p.body && lf.lets.any fun d =>
    d.name == r.name && (F.allVars p.body).all fun v => (F.allVars d.body).contains v || d.args.any (·.1 == v)

def recipesFrontOkFast (lf : LFormula TVar) (tnf t' : TNFormula) : Bool :=
  recipesFrontOkWith (letPols tnf) lf t'

/-- `recipesFrontOk` with `letPols` computed once. -/
@[csimp] theorem recipesFrontOk_fast : @recipesFrontOk = @recipesFrontOkFast := rfl

/-- The lets whose switch over-approximates a body that reads the future (`rebuildNow`). -/
def letFuture (tnf : TNFormula) (x : String) : Bool :=
  match AMap.find tnf.letMap x with
  | some tl => tl.future
  | none => false

/-- `n` is none of the lets `fs` and none of their obligations. -/
def futFree (fs : List String) (n : String) : Bool :=
  fs.all fun x => san n != san x && san n != san ("Cau_" ++ x) && san n != san ("Sup_" ++ x)

/-- The trigger `t` is plain, and reads the lets `fs` and their causation only positively, and
    their suppression only negatively. -/
def futOcc (fs : List String) (t : Trigger) : Bool :=
  (triggerFormula t).plain && (F.occs true (triggerFormula t)).all fun rq => fs.all fun x =>
    (rq.2 || (san rq.1 != san x && san rq.1 != san ("Cau_" ++ x))) && (!rq.2 || san rq.1 != san ("Sup_" ++ x))

/-- The held lets of `t'` read neither the lets `fs` nor their obligations. -/
def heldFree (fs : List String) (t' : TNFormula) : Bool :=
  match t'.mainReplay with
  | some ((_, _, hl), _) => hl.all fun ld => (fNames ld.body).all (futFree fs)
  | none => true

/-- What the proof needs of the lets that read the future (`letFuture`): the triggers read
    them positively (without a let clause's request), the effects act on neither them nor their
    causation, and on their suppression only to cause it, the bodies of the lets and of the held
    lets (excuses) read neither them nor their obligations, no other let has the name of one of
    them once sanitized, and the lets have distinct names. -/
def futureOk (lf : LFormula TVar) (t' : TNFormula) : Bool :=
  let fs := t'.letNames.filter (letFuture t')
  fs.isEmpty ||
  ((t'.clauses.take t'.mainCount).all (fun cl => futOcc fs cl.trigger) &&
   (t'.clauses.drop t'.mainCount).all (fun cl =>
      futOcc fs { cl.trigger with guards := cl.trigger.guards.map List.tail } &&
      futOcc fs { cl.trigger with guards := [] }) &&
   t'.clauses.all (fun cl => cl.effects.all fun e => match effTarget e with
      | some (n, c) => fs.all fun x => san n != san x && san n != san ("Cau_" ++ x) && (c || san n != san ("Sup_" ++ x))
      | none => true) &&
   lf.lets.all (fun d => (fNames d.body).all (futFree fs)) &&
   lf.lets.all (fun d => fs.all fun x => d.name == x || san d.name != san x) &&
   decide (lf.lets.map (·.name)).Nodup &&
   heldFree fs t')

/-- `futureOk` on the result of `revalidate`. -/
def futureAll (sg : Sig) (lf : LFormula TVar) (tnf : TNFormula) : Bool :=
  match revalidate sg tnf true with
  | .ok t' => futureOk lf t'
  | .error _ => true

/-- Which condition of `futureOk` fails, for the message. -/
def futureWhy (sg : Sig) (lf : LFormula TVar) (tnf : TNFormula) : String :=
  match revalidate sg tnf true with
  | .error _ => ""
  | .ok t' =>
    let fs := t'.letNames.filter (letFuture t')
    let c1 := (t'.clauses.take t'.mainCount).all (fun cl => futOcc fs cl.trigger)
    let c2 := (t'.clauses.drop t'.mainCount).all (fun cl =>
      futOcc fs { cl.trigger with guards := cl.trigger.guards.map List.tail } &&
      futOcc fs { cl.trigger with guards := [] })
    let c3 := heldFree fs t'
    let c4 := t'.clauses.all (fun cl => cl.effects.all fun e => match effTarget e with
      | some (n, c) => fs.all fun x => san n != san x && san n != san ("Cau_" ++ x) && (c || san n != san ("Sup_" ++ x))
      | none => true)
    let c5 := lf.lets.all (fun d => (fNames d.body).all (futFree fs))
    let c6 := lf.lets.all (fun d => fs.all fun x => d.name == x || san d.name != san x) &&
      decide (lf.lets.map (·.name)).Nodup
    s!"lets {fs}: " ++ ", ".intercalate ([(c1, "main triggers"), (c2, "let triggers"), (c3, "held excuses"),
      (c4, "effect targets"), (c5, "let bodies"), (c6, "let names")].filterMap fun (b, m) => if b then none else some m)

/-- `recipesFrontOk` on the result of `revalidate`. -/
def recipesFrontAll (sg : Sig) (lf : LFormula TVar) (tnf : TNFormula) : Bool :=
  match revalidate sg tnf true with
  | .ok t' => recipesFrontOk lf tnf t'
  | .error _ => true

/-- `compile`, on the clauses that `revalidate` rebuilds. -/
def compileChecked (sg : Sig) (py : Option String) (tnf : TNFormula) (strict : Bool := false) :
    Except String Program := do
  let tnf ← revalidate sg tnf strict
  -- a held table has no obligation (its meaning is only proved for excuses)
  if heldObl tnf then throw "a held table has an obligation"
  if strict && !heldNamesOk tnf then throw "a held table is not a held let of the replay"
  if strict && !nowRecipesOk tnf then throw "a let's recipe is not made from its body"
  if strict && !letsOrdered tnf then throw "the lets of a recipe are not before its let"
  if strict && !oblNamesOk tnf then throw "two lets or obligations have the same name"
  if strict && !replayBodiesOk tnf then throw "a replay does not have the body of its let"
  if strict && !switchReservedOk tnf then throw "a switch reads an obligation"
  if strict && !oblRecipesOk tnf then throw "an obligation has no recipe"
  if strict && !recipeBodiesOk tnf then throw "a recipe's body is not its let's"
  let pg ← compile sg py tnf
  if strict && !droppedPlain sg tnf pg then throw "compression drops a filter let"
  pure pg

/-- No body has an occurrence of its own let or of a later one. -/
def occsScoped : List (Efc.LetDef TVar) → Bool
  | [] => true
  | d :: ds => ([true, false].all fun q => (F.occs q d.body).all fun rq => (d :: ds).all (·.name != rq.1)) &&
      occsScoped ds

/-- `letPols` is closed on `lf`'s formula and lets, whose bodies occur only in later lets. -/
def polsFrontOk (lf : LFormula TVar) (tnf : TNFormula) : Bool :=
  let pols := letPols tnf
  (F.occs true lf.formula).all pols.contains && occsScoped lf.lets && decide (lf.lets.map (·.name)).Nodup &&
  lf.lets.all fun d =>
    [true, false].all fun q => !pols.contains (d.name, q) || (F.occs q d.body).all pols.contains

/-- `polsFrontOk` with `letPols` computed once (the compiler would otherwise recompute it in the
    loops); `@[csimp]` makes the compiled code use it. -/
@[noinline] def polsFrontOkWith (pols : List (String × Bool)) (lf : LFormula TVar) : Bool :=
  (F.occs true lf.formula).all pols.contains && occsScoped lf.lets && nodupStr (lf.lets.map (·.name)) &&
  lf.lets.all fun d =>
    [true, false].all fun q => !pols.contains (d.name, q) || (F.occs q d.body).all pols.contains

def polsFrontOkFast (lf : LFormula TVar) (tnf : TNFormula) : Bool := polsFrontOkWith (letPols tnf) lf

@[csimp] theorem polsFrontOk_fast : @polsFrontOk = @polsFrontOkFast := by
  funext lf tnf; simp only [polsFrontOk, polsFrontOkFast, polsFrontOkWith, nodupStr_eq]

/-- The variables of a let `d` as the proof of its meaning reads them (with `tl` its let after
    `revalidate`): the body's free variables are parameters; its leading existentials and the
    closed variables of its switch have no parameter's name; the left side of a `since` reads
    only parameters. -/
def letVarsOne (args : List (TVar × Option Ty)) (body : TF) (tl : TLet) : Bool :=
  let isArg (z : TVar) : Bool := args.any (·.1 == z)
  let an := args.map (san ·.1.1)
  let okZ (f : TF) : Bool := (fv f).all fun z => isArg z || !an.contains (san z.1)
  (match tl.switchNeg with | some (.now t) => okZ (t.toFormula true) | _ => true) &&
  (fv body).all isArg && (allExists body).1.all (fun z => !an.contains (san z.1)) &&
  match tl.switchPos with
  | some (.now t) | some (.once _ t) | some (.prev _ t) => okZ (t.toFormula true)
  | some (.since _ l r) => okZ (r.toFormula true) && (fv (l.toFormula false)).all isArg
  | none => match tl.filterTrigger with
    | some t => okZ (t.toFormula true)
    | none => true
  | _ => true

/-- `letVarsOne` for each let of `lf` and each replayed body of its name, on the revalidated
    formula. -/
def letVarsOk (sg : Sig) (lf : LFormula TVar) (tnf : TNFormula) : Bool :=
  match revalidate sg tnf true with
  | .ok t' => lf.lets.all fun d => match AMap.find t'.letMap d.name with
    | some tl => (tnf.nowReplays ++ tnf.tableReplays).all fun r =>
        r.1 != d.name || letVarsOne d.args r.2.2.2.2 tl
    | none => true
  | .error _ => true

/-- The formula reads no `_pos` version of a let with a negative switch. -/
def posApart (f0 : TyFormula) (tnf : TNFormula) : Bool :=
  (fNames f0).all fun n => (negLets tnf).all fun x => san n != san (x ++ "_pos")

@[noinline] def posApartWith (ps : List String) (f0 : TyFormula) : Bool :=
  (fNames f0).all fun n => ps.all fun x => san n != san (x ++ "_pos")

def posApartFast (f0 : TyFormula) (tnf : TNFormula) : Bool := posApartWith (negLets tnf) f0

/-- `posApart` with `negLets` computed once. -/
@[csimp] theorem posApart_fast : @posApart = @posApartFast := rfl

/-- No name of the formula `f0` is sanitized like an obligation of a let of `tnf` (a let's own
    name is apart from them by `oblNamesOk`). -/
def evsApart (f0 : TyFormula) (tnf : TNFormula) : Bool :=
  (fNames f0).all fun n => tnf.letNames.contains n ||
    tnf.letNames.all fun x => san n != san ("Cau_" ++ x) && san n != san ("Sup_" ++ x)

@[noinline] def evsApartWith (ls obls : List String) (f0 : TyFormula) : Bool :=
  (fNames f0).all fun n => ls.contains n || !obls.contains (san n)

def evsApartFast (f0 : TyFormula) (tnf : TNFormula) : Bool :=
  evsApartWith tnf.letNames (tnf.letNames.flatMap fun x => [san ("Cau_" ++ x), san ("Sup_" ++ x)]) f0

theorem evsApart_inner (m : String) (l : List String) :
    (l.all fun x => m != san ("Cau_" ++ x) && m != san ("Sup_" ++ x)) =
      !(l.flatMap fun x => [san ("Cau_" ++ x), san ("Sup_" ++ x)]).contains m := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
    List.elem_eq_mem, decide_eq_false_iff_not, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false, not_exists, not_and]
  constructor
  · intro h x hx hm; rcases hm with hm | hm
    · exact (h x hx).1 hm
    · exact (h x hx).2 hm
  · intro h x hx; exact ⟨fun e => h x hx (.inl e), fun e => h x hx (.inr e)⟩

/-- `evsApart` with the sanitized obligation names computed once. -/
@[csimp] theorem evsApart_fast : @evsApart = @evsApartFast := by
  funext f0 tnf
  simp only [evsApart, evsApartFast, evsApartWith, evsApart_inner]

/-- An aggregation let of `lf` has the switch of its body on the revalidated formula: the same
    operator, term, groups and result (apart from the groups), a trigger whose guards bind the free
    variables of its formula, a body that reads no obligation, has no `pred'` and one type for
    each variable, and one parameter more than groups. Only the lets of `lf` that are
    aggregations have such a switch. -/
def aggLetOk (d : Efc.LetDef TVar) (tl : TLet) : Bool :=
  let reserved (n : String) : Bool := isPrefix (san n) "Cau_" || isPrefix (san n) "Sup_"
  match d.body.form, tl.switchPos with
  | .agg y op t gs f, some (.agg ai tr) =>
    !F.hasPrime f && (fNames d.body).all (fun n => !reserved n) && oneTypeEach d.body &&
      ai.op == op && Term.beq ai.term t && ai.groups == gs && ai.result.1 == y &&
      !gs.any (fun g => san g.1 == san y.1) && d.args.length == gs.length + 1 &&
      (match aggBodyVars tr with
        | some bv => bv.all ((fv f).map (san ·.1)).contains && ((fv f).map (san ·.1)).all bv.contains
        | none => false)
  | .top ys fn ts gs f, some (.top ti tr) =>
    !F.hasPrime f && (fNames d.body).all (fun n => !reserved n) && oneTypeEach d.body &&
      ti.fn == fn && Term.beqList ti.args ts && ti.groups == gs && ti.results.map (·.1) == ys &&
      !gs.any (fun g => ys.any fun y => san g.1 == san y.1) && decide ((ys.map (san ·.1)).Nodup) &&
      d.args.length == gs.length + ys.length &&
      (match aggBodyVars tr with
        | some bv => bv.all ((fv f).map (san ·.1)).contains && ((fv f).map (san ·.1)).all bv.contains
        | none => false)
  | .agg .., _ | .top .., _ => false
  | _, some (.agg ..) | _, some (.top ..) => false
  | _, _ => true

/-- `aggLetOk` for each let of `lf`, on the revalidated formula. -/
def aggLetsOk (sg : Sig) (lf : LFormula TVar) (tnf : TNFormula) : Bool :=
  match revalidate sg tnf true with
  | .ok t' => lf.lets.all fun d => match AMap.find t'.letMap d.name with
    | some tl => aggLetOk d tl
    | none => true
  | .error _ => true

/-- `compileChecked`, strict, on the enforcement result of the front end's output `lf`. -/
def compileFront (sg : Sig) (py : Option String) (lf : LFormula TVar) (tnf : TNFormula) :
    Except String Program := do
  if !linkOk lf tnf then throw "the enforcement result is not that of the formula"
  if !polsFrontOk lf tnf then throw "the polarities of the lets are not closed"
  if !letVarsOk sg lf tnf then throw "the variables of a let are not those of its parameters"
  if !aggLetsOk sg lf tnf then throw "an aggregation let does not have the switch of its body"
  if !recipesFrontAll sg lf tnf then throw "an obligation or recipe is not of a let of the formula"
  if !futureAll sg lf tnf then throw s!"a let that reads the future is read as it is not proved for ({futureWhy sg lf tnf})"
  let pg ← compileChecked sg py tnf (strict := true)
  if !negAll sg lf tnf pg then throw "a let with a negative switch is read as it is not proved for"
  pure pg

end EF
end Efc
