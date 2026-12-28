import Efc.Compile

/-! # From the EF program to the program of the engine

What the driver of the engine (`lean/trusted/Program/Rust/core_engine.rs`, `Loader` and
`CoreEngine::new`) did with the parsed `.ef` text, done here on the compiler's
`EF.Program`, so that the engine gets the program as objects:

* relations, variables, functions and tests get numbers: first the events, then `tp`,
  `ts` and `_tp` if they are not events, then the tables (lagged tables can be read
  before their definition), then the lets, filter lets and aggregations in order, and the
  comparisons when they are first used;
* the atoms of a filter that give a value to a variable become guards
  (`guardFilterVariables`), wildcards become fresh variables, and the columns of an
  aggregation are in the order of its groups then its results;
* the validation filter of a deferred rule becomes its excuses, the clauses that make it
  false;
* `readers` says which definitions read a relation, directly or through filter lets. -/

namespace Efc
namespace Load
open EF

instance : Inhabited PA := ⟨.wild⟩

structure St where
  numbers : AMap Nat := []
  names : Array String := #[]
  orders : AMap (List Nat) := []
  rels : Array Core.Rel := #[]
  /-- What each filter let reads. -/
  testReads : List (Nat × List Nat) := []
  used : List Nat := []
  calls : Array String := #[]
  tests : Array Cmp := #[]
  testRels : List (Cmp × Nat) := []
  vars : AMap Nat := []
  nvars : Nat := 0
  fresh : Nat := 4294967295

abbrev LM := StateT St (Except String)

/-- A new relation; a name has one number only. -/
def relation (name : String) (r : Core.Rel) : LM Nat := do
  if ((← get).numbers.find name).isSome then throw s!"{name} is defined twice"
  modifyGet fun s =>
    (s.names.size, { s with names := s.names.push name, numbers := s.numbers.set name s.names.size,
                            rels := s.rels.push r })

def number (name : String) : LM Nat := do
  match (← get).numbers.find name with
  | some p => pure p
  | none => throw s!"unknown relation {name}"

/-- The number of the variable `x`. Variables are numbered up from 0 and wildcards (`fresh`)
    down from `2³²-1`: they must not meet. -/
def var (x : String) : LM Nat := do
  let s ← get
  match s.vars.find x with
  | some n => pure n
  | none =>
    if s.nvars + 1 < s.fresh then
      set { s with vars := s.vars.set x s.nvars, nvars := s.nvars + 1 }
      pure s.nvars
    else throw "too many variables"

def fresh : LM Nat := do
  let s ← get
  if s.nvars + 1 < s.fresh then
    set { s with fresh := s.fresh - 1 }
    pure (s.fresh - 1)
  else throw "too many variables"

def call (f : String) : LM Nat := do
  let s ← get
  match s.calls.findIdx? (· == f) with
  | some i => pure i
  | none => do set { s with calls := s.calls.push f }; pure s.calls.size

mutual
def term : TE → LM Core.Term
  | .var x => .var <$> var x
  | .lit v => pure (.const v)
  | .app f args => do
    let i ← call f
    pure (.app i (← terms args))

def terms : List TE → LM (List Core.Term)
  | [] => pure []
  | t :: ts => do
    let t ← term t
    pure (t :: (← terms ts))
end

/-- The arguments of `name` in the order of its relation. -/
def ordered {α} [Inhabited α] (name : String) (args : List α) : LM (List α) := do
  match (← get).orders.find name with
  | none => pure args
  | some order =>
    -- `order` must be a permutation of the positions of `args`: column `j` is the argument
    -- at the position of `j` in `order`.
    if order.length == args.length && (List.range args.length).all (order.contains ·) then
      pure ((List.range args.length).map fun j => args[order.idxOf j]!)
    else throw s!"the columns of {name} do not match its arguments"

def cmpName : Cmp → String
  | .eq => "==" | .neq => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

def test (op : Cmp) : LM Nat := do
  match (← get).testRels.find? (·.1 == op) with
  | some (_, p) => pure p
  | none =>
    let f := (← get).tests.size
    modify fun s => { s with tests := s.tests.push op }
    let p ← relation (cmpName op) (.check f)
    modify fun s => { s with testRels := s.testRels ++ [(op, p)] }
    pure p

def read (p : Nat) (reads : List Nat) : LM (List Nat) := do
  modify fun s => { s with used := if s.used.contains p then s.used else p :: s.used }
  pure (if reads.contains p then reads else reads ++ [p])

def filter (reads : List Nat) : FE → LM (Core.Filter × List Nat)
  | .bool true => pure (.tt, reads)
  | .bool false => pure (.ff, reads)
  | .lookup name args => do
    let p ← number name
    let reads ← read p reads
    pure (.pred p (← terms (← ordered name args)), reads)
  | .cmp l op r => do
    let p ← test op
    -- the comparison never changes, but the proof wants its readers too
    let reads := if reads.contains p then reads else reads ++ [p]
    let l ← term l
    let r ← term r
    pure (.pred p [l, r], reads)
  | .and f g => do
    let (f, reads) ← filter reads f
    let (g, reads) ← filter reads g
    pure (.and f g, reads)
  | .or f g => do
    let (f, reads) ← filter reads f
    let (g, reads) ← filter reads g
    pure (.or f g, reads)
  | .not f => do
    let (f, reads) ← filter reads f
    pure (.not f, reads)

def patArg : PA → LM Core.Arg
  | .var x => Core.Arg.var <$> var x
  | .lit v => pure (Core.Arg.val v)
  | .wild => Core.Arg.var <$> fresh

def patArgs : List PA → LM (List Core.Arg)
  | [] => pure []
  | a :: as => do
    let a ← patArg a
    pure (a :: (← patArgs as))

def atom (reads : List Nat) : GP → LM (Core.Atom × List Nat)
  | .eqConst x v => do pure (.eq (← var x) v, reads)
  | .event ep => do
    let p ← number ep.name
    match (← get).rels[p]! with
    | .rows .. => pure ()
    | _ => throw s!"{ep.name} is enumerated"
    let reads ← read p reads
    pure (.pred p (← patArgs (← ordered ep.name ep.args)), reads)

def conjunction (reads : List Nat) : List GP → LM (List Core.Atom × List Nat)
  | [] => pure ([], reads)
  | g :: gs => do
    let (a, reads) ← atom reads g
    let (as, reads) ← conjunction reads gs
    pure (a :: as, reads)

/-! ### Variables -/

mutual
def teVars : TE → List String
  | .var x => [x]
  | .lit _ => []
  | .app _ args => tesVars args

def tesVars : List TE → List String
  | [] => []
  | t :: ts => teVars t ++ tesVars ts
end

def feVars : FE → List String
  | .bool _ => []
  | .lookup _ args => tesVars args
  | .cmp l _ r => teVars l ++ teVars r
  | .and f g | .or f g => feVars f ++ feVars g
  | .not f => feVars f

def guardVars (g : List GP) : List String :=
  g.flatMap fun
    | .eqConst x _ => [x]
    | .event ep => ep.args.filterMap fun | .var x => some x | _ => none

def split : FE → List FE
  | .and f g => split f ++ split g
  | f => [f]

/-- The pattern that a conjunct of the filter becomes, if it gives a value to a variable. -/
def movedOf (patterns : List (List GP)) (params : List String) : FE → Option GP
  | part@(.lookup name args) =>
    let vars := feVars part
    let binds := patterns.any fun g => vars.any fun x => !(params ++ guardVars g).contains x
    if binds && args.all (fun | .app .. => false | _ => true) then
      let pas : List PA := args.map fun | .var x => .var x | .lit v => .lit v | .app .. => .wild
      some (GP.event ⟨name, pas⟩)
    else none
  | _ => none

/-- One conjunct of the filter: a guard, or kept in the filter. -/
def moveStep (params : List String) (acc : List (List GP) × FE) (part : FE) : List (List GP) × FE :=
  match movedOf acc.1 params part with
  | some gp => (acc.1.map (· ++ [gp]), acc.2)
  | none => (acc.1, match acc.2 with
    | .bool true => part
    | f => .and f part)

/-- Turn the atoms of the filter that give a value to a variable into guards. -/
def guardFilterVariables (c : EClause) (params : List String) : EClause :=
  let (patterns, filter) := (split c.filter).foldl (moveStep params)
    (if c.patterns.isEmpty then [[]] else c.patterns, .bool true)
  { patterns := if patterns.all (·.isEmpty) then [] else patterns, filter }

def conjunctions (reads : List Nat) : List (List GP) → LM (List (List Core.Atom) × List Nat)
  | [] => pure ([], reads)
  | g :: gs => do
    let (k, reads) ← conjunction reads g
    let (ks, reads) ← conjunctions reads gs
    pure (k :: ks, reads)

/-- `params`: the variables that have a value already. -/
def clause (c : EClause) (params : List String) (reads : List Nat) : LM (Core.Clause × List Nat) := do
  let c := guardFilterVariables c params
  let conjunctions' := c.patterns.filter (!·.isEmpty)
  if !conjunctions'.isEmpty && conjunctions'.length < c.patterns.length then
    throw "a conjunction of guards is empty"
  let used := feVars c.filter
  let bound := if conjunctions'.isEmpty then [params] else conjunctions'.map (params ++ guardVars ·)
  if let some x := bound.findSome? (fun b => used.find? (!b.contains ·)) then
    throw s!"variable {x} is only bound by a filter"
  let (guards, rs) ← conjunctions reads conjunctions'
  let (f, rs') ← filter rs c.filter
  pure ({ guards, filter := f }, rs')

def isApp : TE → Bool
  | .app .. => true
  | _ => false

/-- The variables that an atom without functions gives a value to. -/
def plainVars : FE → List String
  | .lookup _ args => if args.any isApp then [] else tesVars args
  | _ => []

/-- A name that is not in `used` (it is longer); another for each `j`. -/
def newName (used : List String) (j : Nat) : String :=
  String.ofList (used.flatMap (·.toList) ++ List.replicate (j + 1) '_')

/-- The arguments as a guard has them: a new variable for each function, by its position. -/
def guardArgs (used : List String) : Nat → List TE → List PA
  | _, [] => []
  | j, .var x :: ts => .var x :: guardArgs used (j + 1) ts
  | j, .lit v :: ts => .lit v :: guardArgs used (j + 1) ts
  | j, .app .. :: ts => .var (newName used j) :: guardArgs used (j + 1) ts

/-- The guard of an atom with functions that has a variable as an argument that is not in `bound`. -/
def atomGuard (used bound : List String) : FE → Option GP
  | .lookup name args =>
    if args.any isApp && args.any (fun | .var x => !bound.contains x | _ => false) then
      some (.event ⟨name, guardArgs used 0 args⟩)
    else none
  | _ => none

/-- The guard that an excuse with the filter `f` needs if only an atom with functions gives a value to one of its
    variables, as to `_held` in `ob(f(x), _held)`. The filter keeps the atom. `env`: the variables that have a value;
    `used`: other names not to use. -/
def excuseGuards (env used : List String) (f : FE) : List (List GP) :=
  match (split f).findSome? (atomGuard (env ++ used ++ feVars f) (env ++ (split f).flatMap plainVars)) with
  | some g => [[g]]
  | none => []

/-- The clauses that make the validation filter `f` false. -/
def excuses (env used : List String) : FE → LM (List Core.Clause)
  | .and f g => do pure ((← excuses env used f) ++ (← excuses env used g))
  | .not f => do pure [(← clause { patterns := excuseGuards env used f, filter := f } env []).1]
  | _ => throw "unsupported validation filter"

/-- A remove clause without guards applies to all rows of the table. -/
def removeClause (c : EClause) (t : TableDef) (reads : List Nat) : LM (Core.Clause × List Nat) := do
  if c.patterns.all (·.isEmpty) && !t.columns.isEmpty then
    throw s!"the remove clause of {t.name} has no guards"
  clause c [] reads

/-- The order of the columns of an aggregation: each column is a group or a result. -/
def aggOrder (name : String) (columns : List (String × Ty)) (groups : List String)
    (results : List (String × Ty)) : Except String (List Nat) := do
  let order ← columns.mapM fun (c, _) =>
    match groups.findIdx? (· == c) with
    | some i => pure i
    | none => match results.findIdx? (·.1 == c) with
      | some i => pure (groups.length + i)
      | none => throw s!"column {c} of {name} is not defined"
  if order.eraseDups.length != groups.length + results.length then
    throw s!"the columns of {name} are not its groups and results"
  pure order

/-- The orders of the columns of all aggregations, set before any clause is loaded, so that
    every clause reads them alike. -/
def aggOrders : List Item → Except String (List (String × List Nat))
  | [] => pure []
  | .agg d :: its => do pure ((d.name, ← aggOrder d.name d.columns d.groups [d.result]) :: (← aggOrders its))
  | .top d :: its => do pure ((d.name, ← aggOrder d.name d.columns d.groups d.results) :: (← aggOrders its))
  | _ :: its => aggOrders its

/-- The variables that every conjunction of guards of an aggregation binds (the same). -/
def bodyVarsOf (name : String) : List (List GP) → Except String (List String)
  | [] => throw s!"the body of {name} has no guards"
  | g :: gs => do
    let vs := Enf.sortedStrings (guardVars g)
    if gs.any (fun g' => Enf.sortedStrings (guardVars g') != vs) then
      throw s!"the guards of {name} bind different variables"
    pure vs

def aggregation (name : String) (columns : List (String × Ty)) (f : Nat) (args : List TE)
    (groups : List String) (results : List (String × Ty)) (body : EClause) (reads : List Nat)
    (expected : List String) :
    LM (Core.Def × List Nat) := do
  let order ← StateT.lift (aggOrder name columns groups results)
  if (← get).orders.find name != some order then
    throw s!"the order of the columns of {name} was not set"
  let bodyVars ← StateT.lift (bodyVarsOf name body.patterns)
  -- the variables are those of the aggregation's trigger
  if !(bodyVars.all expected.contains && expected.all bodyVars.contains) then
    throw s!"the variables of {name} are not those of its trigger"
  let args ← args.mapM term
  let groups ← groups.mapM var
  let vars ← bodyVars.mapM var
  let (body, reads) ← clause body [] reads
  let p ← relation name (.rows columns.length false)
  pure (.agg p f args groups vars body, reads)

/-- What the definitions of a program give, so far. -/
structure ItemsAcc where
  defs : Array Core.Def := #[]
  defReads : Array (List Nat) := #[]
  windows : Array (Nat × Nat × Option Nat) := #[]
  operators : Array Core.Operator := #[]

/-- The definition of an item. -/
def item (acc : ItemsAcc) : Item → LM ItemsAcc
  | .table t => do
    -- only aggregations have an order of their columns
    if ((← get).orders.find t.name).isSome then throw s!"the table {t.name} is an aggregation" else
    let p ← number t.name
    let cols ← t.columns.mapM (var ·.1)
    let (add, reads) ← clause t.add [] []
    if t.lagged then
      if t.remove.isSome then throw "a lagged table has a remove clause"
      let (a, b) := t.window.getD (0, none)
      pure { acc with defs := acc.defs.push (.lagged p cols a.toNat (b.map Int.toNat) add),
                      defReads := acc.defReads.push reads }
    else
      let windows := match t.window with
        | some (a, b) => acc.windows.push (p, a.toNat, b.map Int.toNat)
        | none => acc.windows
      let (remove, reads) ← match t.remove with
        | none => pure (none, reads)
        | some c => do let (c, r) ← removeClause c t reads; pure (some c, r)
      pure { acc with defs := acc.defs.push (.table p cols add remove),
                      defReads := acc.defReads.push reads, windows }
  | .let_ d => do
    if d.isFilter then
      let params := d.params.map (·.1)
      let args ← d.params.mapM fun (x, _) => Core.Arg.var <$> var x
      let (body, reads) ← clause d.clause params []
      let p ← relation d.name (.test args body)
      modify fun s => { s with testReads := s.testReads ++ [(p, reads)] }
      pure acc
    else
      let cols ← d.params.mapM (var ·.1)
      let (body, reads) ← clause d.clause [] []
      let p ← relation d.name (.rows cols.length false)
      pure { acc with defs := acc.defs.push (.let_ p cols body), defReads := acc.defReads.push reads }
  | .agg d => do
    let operators := acc.operators.push (.builtin d.op)
    let (def_, reads) ← aggregation d.name d.columns (operators.size - 1) [d.term] d.groups [d.result] d.clause [] d.bodyVars
    pure { acc with defs := acc.defs.push def_, defReads := acc.defReads.push reads, operators }
  | .top d => do
    let operators := acc.operators.push (.python d.fn)
    let (def_, reads) ← aggregation d.name d.columns (operators.size - 1) d.args d.groups d.results d.clause [] d.bodyVars
    pure { acc with defs := acc.defs.push def_, defReads := acc.defReads.push reads, operators }

/-- The definitions of the items, in order. -/
def items : List Item → ItemsAcc → LM ItemsAcc
  | [], acc => pure acc
  | it :: its, acc => do items its (← item acc it)

/-- The excuse of a rule (`0` if none), and the excuses so far. -/
def argNums : List Core.Arg → List Nat
  | [] => []
  | .var x :: as => x :: argNums as
  | .val _ :: as => argNums as

def atomNums : Core.Atom → List Nat
  | .pred _ args => argNums args
  | .eq x _ => [x]

/-- The variables of the first conjunction of guards of a loaded clause. -/
def firstNums (c : Core.Clause) : List Nat :=
  match c.guards with
  | [] => []
  | k :: _ => k.flatMap atomNums

def ruleExcuse (r : RuleDef) (trig : Core.Clause) (excuseList : Array (List Core.Clause)) :
    LM (Nat × Array (List Core.Clause)) :=
  match r.validate with
  | some f => do
    -- the excuse speaks of the trigger's variables (and of `_held`, the time of a held row)
    if !(feVars f).all (fun x => x == "_held" || (r.trigger.patterns.flatMap guardVars).contains x) then
      throw "an excuse has a variable that its trigger does not bind"
    let cs ← excuses (r.trigger.patterns.flatMap guardVars) (feVars r.trigger.filter) f
    -- the variables of the excuse have numbers (they have already: this does not renumber)
    let ks ← (feVars f).mapM var
    -- ... which the first conjunction of the loaded trigger binds
    if !((feVars f).zip ks).all (fun (x, k) => x == "_held" || (firstNums trig).contains k) then
      throw "an excuse has a variable that its trigger does not bind"
    let excuseList := excuseList.push cs
    pure (excuseList.size - 1, excuseList)
  | none => pure (0, excuseList)

/-- When a rule acts. -/
def whenOf (r : RuleDef) (excuse : Nat) : LM Core.When :=
  match r.delay, r.tpOffset with
  | none, none => pure Core.When.now
  | some n, none => pure (.delay n.toNat excuse)
  | none, some n => pure (.next n excuse)
  | some _, some _ => throw "a rule has a delay and an offset"

def checkWhen (excuse : Nat) (when : Core.When) : LM Unit :=
  if excuse > 0 && (match when with | .now => true | _ => false) then
    throw "an immediate rule has a validation filter"
  else pure ()

def ruleWhen (r : RuleDef) (excuse : Nat) : LM Core.When := do
  let when ← whenOf r excuse
  checkWhen excuse when
  pure when

/-- A rule's event is not an aggregation: those have their columns reordered. -/
def ruleEventCheck (n : String) : LM Unit := do
  if ((← get).orders.find n).isSome then throw s!"the rule's event {n} is an aggregation"

/-- A rule of the engine, and the excuses so far. -/
def rule (rules : Array RuleDef) (excuseList : Array (List Core.Clause)) (i : Nat) :
    LM (Core.Rule × Array (List Core.Clause)) := do
  let some r := rules[i]? | throw s!"a section names the rule {i}, which does not exist"
  let (trigger, _) ← clause r.trigger [] []
  let (excuse, excuseList) ← ruleExcuse r trigger excuseList
  let when ← ruleWhen r excuse
  let event ← number r.event
  ruleEventCheck r.event
  let args ← r.params.mapM term
  pure ({ cause := r.action == .cause, event, args, when, trigger }, excuseList)

/-- The rules of a section, in order. -/
def ruleList (rules : Array RuleDef) : List Nat → Array (List Core.Clause) → Array Core.Rule →
    LM (Array (List Core.Clause) × Array Core.Rule)
  | [], ex, out => pure (ex, out)
  | i :: is, ex, out => do
    let (r, ex) ← rule rules ex i
    ruleList rules is ex (out.push r)

/-- The sections, in order. -/
def sectionList (rules : Array RuleDef) : List (Bool × List Nat) → Array (List Core.Clause) →
    Array Core.Section → LM (Array (List Core.Clause) × Array Core.Section)
  | [], ex, secs => pure (ex, secs)
  | (fixpoint, indices) :: rest, ex, secs => do
    let (ex, out) ← ruleList rules indices ex #[]
    sectionList rules rest ex (secs.push { fixpoint, rules := out.toList })

/-- The column orders of the aggregations, each set once. -/
def setOrders : List (String × List Nat) → LM Unit
  | [] => pure ()
  | (n, o) :: rest => do
    if ((← get).orders.find n).isSome then throw s!"{n} is defined twice"
    modify fun s => { s with orders := s.orders.set n o }
    setOrders rest

/-- Relations, declared in order. -/
def declare : List (String × Core.Rel) → LM Unit
  | [] => pure ()
  | (n, r) :: rest => do
    discard <| relation n r
    declare rest

-- The relations of the comparisons `ops`, whether the program uses them or not (so that the
-- structure of a run has the events of every comparison).
def declareTests : List Cmp → LM Unit
  | [] => pure ()
  | op :: ops => do discard (test op); declareTests ops

/-- The builtin relations that are not declared yet, then the comparisons. -/
def declareBuiltins : List String → LM Unit
  | [] => declareTests [.eq, .neq, .lt, .le, .gt, .ge]
  | n :: rest => do
    if ((← get).numbers.find n).isNone then discard <| relation n (.rows 1 false)
    declareBuiltins rest

/-- The loader's run: its result and its final state from the empty state (`load`). -/
def loadGo (pg : Program) : LM Core.Loaded := do
  setOrders (← StateT.lift (aggOrders pg.items))
  declare (pg.eventDecls.map fun e => (e.name, .rows e.types.length true))
  declareBuiltins ["tp", "ts", "_tp"]
  declare (pg.tables.map fun t => (t.name, .rows t.columns.length false))
  let acc ← items pg.items {}
  let defs := acc.defs; let defReads := acc.defReads
  let windows := acc.windows; let operators := acc.operators
  let (excuseList, sections) ← sectionList pg.rules.toArray pg.sections.flatten #[[]] #[]
  let s ← get
  -- who reads a relation, through filter lets too
  let closure (reads : List Nat) : List Nat := Id.run do
    let mut all : List Nat := []
    let mut todo := reads
    let mut fuel := s.rels.size * s.rels.size + reads.length + 1
    while fuel > 0 do
      fuel := fuel - 1
      match todo with
      | [] => break
      | p :: rest =>
        todo := rest
        if !all.contains p then
          all := p :: all
          todo := todo ++ ((s.testReads.find? (·.1 == p)).map (·.2)).getD []
    return all
  let readers : Array (List Nat) := Id.run do
    let mut readers : Array (List Nat) := Array.replicate s.rels.size []
    for (reads, i) in defReads.toList.zip (List.range defReads.size) do
      for p in closure reads do readers := readers.modify p (· ++ [i])
    return readers
  let used (n : String) : Bool := match s.numbers.find n with
    | some p => s.used.contains p
    | none => false
  pure { prog := { defs := defs.toList, sections := sections.toList, readers := readers.toList,
                   excuses := excuseList.toList },
         rels := s.rels.toList, windows := windows.toList, names := s.names.toList,
         calls := s.calls.toList, tests := s.tests.toList, operators := operators.toList,
         builtins := (used "tp", used "ts", used "_tp") }

/-- The program of the engine. -/
def load (pg : Program) : Except String Core.Loaded := do
  -- every rule is in a section (else it would not be run)
  if !(List.range pg.rules.length).all (fun i => (pg.sections.flatten.flatMap (·.2)).contains i) then
    throw "a rule is in no section"
  ((loadGo pg).run {}).map (·.1)

end Load
end Efc

namespace Efc
namespace Core
open EF

/-! ### Text form, to compare with the Rust loader (`ENFFLASH_DUMP_CORE`) -/

def quote (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n" else c.toString) ++ "\""

def val : Val → String
  | .int i => toString i
  | .str s => quote s
  | .bool b => toString b
  | .float _ => "<float>"

def lst {α} (xs : List α) (f : α → String) : String := "(" ++ " ".intercalate (xs.map f) ++ ")"

partial def term : Term → String
  | .var x => s!"(v {x})"
  | .const v => s!"(c {val v})"
  | .app f ts => s!"(app {f} {lst ts term})"

def arg : Arg → String
  | .var x => s!"(v {x})"
  | .val v => s!"(c {val v})"

def atom : Atom → String
  | .pred p args => s!"(pred {p} {lst args arg})"
  | .eq x v => s!"(eq {x} {val v})"

partial def filter : Filter → String
  | .tt => "tt"
  | .ff => "ff"
  | .pred p ts => s!"(pred {p} {lst ts term})"
  | .and a b => s!"(and {filter a} {filter b})"
  | .or a b => s!"(or {filter a} {filter b})"
  | .not a => s!"(not {filter a})"

def clause (c : Clause) : String := s!"(clause {lst c.guards (lst · atom)} {filter c.filter})"

def opt {α} (x : Option α) (f : α → String) : String :=
  match x with | none => "none" | some x => s!"(some {f x})"

def nums (xs : List Nat) : String := lst xs toString

def Loaded.dump (l : Loaded) : String := Id.run do
  let mut out := s!"names {lst l.names quote}\n"
  out := out ++ s!"calls {lst l.calls quote}\n"
  out := out ++ s!"tests {lst l.tests (quote ∘ Load.cmpName)}\n"
  for r in l.rels do
    out := out ++ match r with
      | .rows w _ => s!"rel (rows {w})\n"
      | .test args c => s!"rel (test {lst args arg} {clause c})\n"
      | .check f => s!"rel (check {f})\n"
  for (p, a, b) in l.windows do out := out ++ s!"window {p} {a} {opt b toString}\n"
  for d in l.prog.defs do
    out := out ++ match d with
      | .table p cols add rm => s!"def (table {p} {nums cols} {clause add} {opt rm clause})\n"
      | .lagged p cols a b add => s!"def (lagged {p} {nums cols} {a} {opt b toString} {clause add})\n"
      | .let_ p cols body => s!"def (let {p} {nums cols} {clause body})\n"
      | .agg p f args groups vars body =>
        s!"def (agg {p} {f} {lst args term} {nums groups} {nums vars} {clause body})\n"
  for s in l.prog.sections do
    out := out ++ s!"section {s.fixpoint}\n"
    for r in s.rules do
      let when := match r.when with
        | .now => "now" | .delay n e => s!"(delay {n} {e})" | .next n e => s!"(next {n} {e})"
      out := out ++ s!"rule {r.cause} {r.event} {lst r.args term} {when} {clause r.trigger}\n"
  for (rs, p) in l.prog.readers.zip (List.range l.prog.readers.length) do
    out := out ++ s!"readers {p} {nums rs}\n"
  for e in l.prog.excuses do out := out ++ s!"excuse {lst e clause}\n"
  return out

end Core
end Efc
