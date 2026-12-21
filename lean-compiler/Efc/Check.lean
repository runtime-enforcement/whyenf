import Efc.Load

/-! # The assumptions of the engine's proof, checked on the program

`Check.ok` decides, on the program that the engine gets (`Core.Loaded`), what the proof of
the engine assumes about it (`Good`, `WindowsAre` and `RuleOk` in `../lean-rust`), and that
its numbers fit the types of the engine. `../lean-verified/Proof` shows that a program that
passes the check has these properties; `efc_compile` gives the engine no other program.

The conditions, numbered as the fields of `Good`:
* `small`: fewer than `2^32` relations, and every number fits in 32 bits;
* `tests`/`ordered`: a filter let reads only the relations before it;
* `names`: a definition defines a relation with rows, `nodup`: only one;
* `readersLen`, `readers`: every definition that reads a relation, directly or through
  filter lets, is among its readers; `later`: definitions other than lagged tables read
  only earlier ones;
* `defOk`: the columns of a definition are those of its relation, a clause without guards
  has no variables, and an aggregation's guards are not empty and each binds exactly its
  variables, which are distinct;
* the windows are those of distinct tables without lag, with `a ≤ b`;
* a rule causes or suppresses an event (a relation with rows that no definition defines)
  with as many arguments as columns. -/

namespace Efc
namespace Check
open Core

partial def termVars : Core.Term → List Nat
  | .var x => [x]
  | .const _ => []
  | .app _ ts => ts.flatMap termVars

partial def filterVars : Core.Filter → List Nat
  | .tt | .ff => []
  | .pred _ ts => ts.flatMap termVars
  | .and a b | .or a b => filterVars a ++ filterVars b
  | .not a => filterVars a

partial def filterReads : Core.Filter → List Nat
  | .pred p _ => [p]
  | .and a b | .or a b => filterReads a ++ filterReads b
  | .not a => filterReads a
  | _ => []

def atomVars : Core.Atom → List Nat
  | .pred _ args => args.filterMap fun | .var x => some x | .val _ => none
  | .eq x _ => [x]

def clauseReads (c : Clause) : List Nat :=
  c.guards.flatMap (·.filterMap fun | .pred p _ => some p | .eq .. => none) ++ filterReads c.filter

def defName : Def → Nat
  | .table p .. | .lagged p .. | .let_ p .. | .agg p .. => p

def defReads : Def → List Nat
  | .table _ _ a r => clauseReads a ++ (r.map clauseReads).getD []
  | .lagged _ _ _ _ c | .let_ _ _ c | .agg _ _ _ _ _ c => clauseReads c

def isLagged : Def → Bool
  | .lagged .. => true
  | _ => false

/-- The filter lets: their relation, parameters and clause. -/
def tests (rels : List Rel) : List (Nat × List Arg × Clause) :=
  (rels.zip (List.range rels.length)).filterMap fun
    | (.test a c, q) => some (q, a, c)
    | _ => none

def width (rels : List Rel) (p : Nat) : Option Nat :=
  match rels[p]? with
  | some (.rows w _) => some w
  | _ => none

/-- The relations that the relations `ps` depend on through filter lets. -/
def depClosure (ts : List (Nat × List Arg × Clause)) (ps : List Nat) : List Nat := Id.run do
  let mut all : List Nat := []
  let mut todo := ps
  let mut fuel := (ts.length + 1) * (ps.length + ts.length + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => break
    | p :: rest =>
      todo := rest
      if !all.contains p then
        all := p :: all
        if let some (_, _, c) := ts.find? (·.1 == p) then todo := todo ++ clauseReads c
  return all

def clauseOk (c : Clause) : Bool :=
  !c.guards.isEmpty || (filterVars c.filter).isEmpty

def sameSet (a b : List Nat) : Bool := a.all b.contains && b.all a.contains

def defOk (rels : List Rel) : Def → Bool
  | .table p cols a r => width rels p == some cols.length && clauseOk a && (r.all clauseOk)
  | .lagged p cols _ _ c | .let_ p cols c => width rels p == some cols.length && clauseOk c
  | .agg p _ _ groups vars c =>
    (match width rels p with | some w => groups.length ≤ w | none => false) && clauseOk c &&
      !c.guards.isEmpty && c.guards.all (fun k => !k.isEmpty && sameSet (k.flatMap atomVars) vars) &&
      vars.eraseDups.length == vars.length

/-- Every number of the program. -/
partial def termNums : Core.Term → List Nat
  | .var x => [x]
  | .const _ => []
  | .app f ts => f :: ts.flatMap termNums

partial def filterNums : Core.Filter → List Nat
  | .tt | .ff => []
  | .pred p ts => p :: ts.flatMap termNums
  | .and a b | .or a b => filterNums a ++ filterNums b
  | .not a => filterNums a

def clauseNums (c : Clause) : List Nat :=
  c.guards.flatMap (·.flatMap fun
    | .pred p args => p :: args.filterMap (fun | .var x => some x | .val _ => none)
    | .eq x _ => [x]) ++ filterNums c.filter

def defNums : Def → List Nat
  | .table p cols a r => p :: cols ++ clauseNums a ++ (r.map clauseNums).getD []
  | .lagged p cols _ _ c | .let_ p cols c => p :: cols ++ clauseNums c
  | .agg p f args groups vars c => p :: f :: args.flatMap termNums ++ groups ++ vars ++ clauseNums c

def relNums : Rel → List Nat
  | .rows .. => []
  | .test args c => args.filterMap (fun | .var x => some x | .val _ => none) ++ clauseNums c
  | .check f => [f]

def ruleNums (r : Rule) : List Nat :=
  r.event :: r.args.flatMap termNums ++ clauseNums r.trigger

/-- The checks, with the first that fails. -/
def run (l : Loaded) : Except String Unit := do
  let pg := l.prog
  let rels := l.rels
  let defs := pg.defs.toArray
  let ts := tests rels
  let big : Nat := 4294967296
  let lagged (j : Nat) : Bool := match defs[j]? with | some d => isLagged d | none => false
  -- small
  unless rels.length < big do throw "too many relations"
  let nums := pg.defs.flatMap defNums ++ rels.flatMap relNums ++
    pg.sections.flatMap (·.rules.flatMap ruleNums) ++ pg.excuses.flatten.flatMap clauseNums
  unless nums.all (· < big) do throw "a number does not fit in 32 bits"
  unless l.windows.all (fun (_, a, b) => a < big * big && b.all (· < big * big)) do
    throw "a window does not fit in 64 bits"
  unless pg.sections.all (·.rules.all fun r => match r.when with
      | .now => true | .delay n _ | .next n _ => n < big * big) do
    throw "a delay does not fit in 64 bits"
  -- ordered: a filter let reads only relations before it
  for (q, _, c) in ts do
    unless (clauseReads c).all (· < q) do throw s!"filter let {q} reads a later relation"
  -- names, nodup
  for d in pg.defs do
    unless (width rels (defName d)).isSome do throw s!"definition {defName d} has no rows"
  unless (pg.defs.map defName).eraseDups.length == pg.defs.length do throw "a relation is defined twice"
  -- readersLen, readers
  unless pg.readers.length == rels.length do throw "readers"
  for (d, i) in pg.defs.zip (List.range pg.defs.length) do
    for p in depClosure ts (defReads d) do
      unless (pg.readers[p]?.getD []).contains i do throw s!"definition {i} is not a reader of {p}"
  -- later
  for (d, i) in pg.defs.zip (List.range pg.defs.length) do
    if !isLagged d then
      for j in pg.readers[defName d]?.getD [] do
        if j < defs.size && !lagged j then
          unless i < j do throw s!"definition {j} reads the later definition {i}"
  -- defOk
  for d in pg.defs do
    unless defOk rels d do throw s!"definition {defName d} is malformed"
  -- windows
  unless (l.windows.map (·.1)).eraseDups.length == l.windows.length do throw "two windows for a table"
  for (p, a, b) in l.windows do
    unless pg.defs.any (fun | .table q .. => q == p | _ => false) do throw s!"window of {p}, which is no table"
    unless b.all (a ≤ ·) do throw s!"window of {p}: a > b"
  -- rules
  for s in pg.sections do
    for r in s.rules do
      unless clauseOk r.trigger do throw s!"the trigger of a rule for {r.event} is malformed"
      unless width rels r.event == some r.args.length do throw s!"a rule for {r.event} has the wrong arity"
      unless pg.defs.all (defName · != r.event) do throw s!"a rule for {r.event} causes a defined relation"
      match r.when with
      | .delay _ e | .next _ e => unless e < pg.excuses.length do throw "no such excuse"
      | .now => pure ()

def ok (l : Loaded) : Bool := (run l).toBool

end Check
end Efc
