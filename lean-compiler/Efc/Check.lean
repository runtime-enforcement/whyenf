import Efc.Load

/-! # The assumptions of the engine's proof, checked on the program

`Check.conds` decides, on the program that the engine gets (`Core.Loaded`), what the proof
of the engine assumes about it (`Good`, `WindowsAre` and `RuleOk` in `../lean-rust`), and
that its numbers fit the types of the engine. `../lean-verified/Proof/Good.lean` shows that
a program that passes (`Check.ok`) has these properties; `efc_compile` gives the engine no
other program.

The functions are total and the conditions local (no closure is computed), so that the
proof is short: the readers, for instance, are complete if each definition is a reader of
what it reads, and the readers of a filter let are readers of what the filter let reads. -/

namespace Efc
namespace Check
open Core

mutual
def termVars : Core.Term → List Nat
  | .var x => [x]
  | .const _ => []
  | .app _ ts => termsVars ts
def termsVars : List Core.Term → List Nat
  | [] => []
  | t :: ts => termVars t ++ termsVars ts
end

mutual
def termNums : Core.Term → List Nat
  | .var x => [x]
  | .const _ => []
  | .app f ts => f :: termsNums ts
def termsNums : List Core.Term → List Nat
  | [] => []
  | t :: ts => termNums t ++ termsNums ts
end

def filterVars : Core.Filter → List Nat
  | .tt | .ff => []
  | .pred _ ts => termsVars ts
  | .and a b | .or a b => filterVars a ++ filterVars b
  | .not a => filterVars a

def filterReads : Core.Filter → List Nat
  | .tt | .ff => []
  | .pred p _ => [p]
  | .and a b | .or a b => filterReads a ++ filterReads b
  | .not a => filterReads a

def filterNums : Core.Filter → List Nat
  | .tt | .ff => []
  | .pred p ts => p :: termsNums ts
  | .and a b | .or a b => filterNums a ++ filterNums b
  | .not a => filterNums a

def argVars : List Arg → List Nat
  | [] => []
  | .var x :: as => x :: argVars as
  | .val _ :: as => argVars as

def atomVars : Core.Atom → List Nat
  | .pred _ args => argVars args
  | .eq x _ => [x]

def atomReads : Core.Atom → List Nat
  | .pred p _ => [p]
  | .eq .. => []

def clauseReads (c : Clause) : List Nat :=
  c.guards.flatMap (·.flatMap atomReads) ++ filterReads c.filter

def clauseNums (c : Clause) : List Nat :=
  c.guards.flatMap (·.flatMap fun a => atomReads a ++ atomVars a) ++ filterNums c.filter

def defName : Def → Nat
  | .table p .. | .lagged p .. | .let_ p .. | .agg p .. => p

def defReads : Def → List Nat
  | .table _ _ a none => clauseReads a
  | .table _ _ a (some r) => clauseReads a ++ clauseReads r
  | .lagged _ _ _ _ c | .let_ _ _ c | .agg _ _ _ _ _ c => clauseReads c

def isLagged : Def → Bool
  | .lagged .. => true
  | _ => false

def width (rels : List Rel) (p : Nat) : Option Nat :=
  match rels[p]? with
  | some (.rows w _) => some w
  | _ => none

/-- No guards, no variables. -/
def clauseOk (c : Clause) : Bool := !c.guards.isEmpty || (filterVars c.filter).isEmpty

/-- Each conjunction of guards binds exactly `vars`. -/
def bindsExactly (vars : List Nat) (c : Clause) : Bool :=
  !c.guards.isEmpty && c.guards.all fun k =>
    (k.flatMap atomVars).all vars.contains && vars.all (k.flatMap atomVars).contains

def defOk (rels : List Rel) : Def → Bool
  | .table p cols a none => width rels p == some cols.length && clauseOk a
  | .table p cols a (some r) => width rels p == some cols.length && clauseOk a && clauseOk r
  | .lagged p cols _ _ c | .let_ p cols c => width rels p == some cols.length && clauseOk c
  | .agg p _ _ groups vars c =>
    (match width rels p with | some w => groups.length ≤ w | none => false) && clauseOk c &&
      bindsExactly vars c && decide vars.Nodup

def defNums : Def → List Nat
  | .table p cols a none => p :: cols ++ clauseNums a
  | .table p cols a (some r) => p :: cols ++ clauseNums a ++ clauseNums r
  | .lagged p cols _ _ c | .let_ p cols c => p :: cols ++ clauseNums c
  | .agg p f args groups vars c => p :: f :: termsNums args ++ groups ++ vars ++ clauseNums c

def relNums : Rel → List Nat
  | .rows .. => []
  | .test args c => argVars args ++ clauseNums c
  | .check f => [f]

def ruleNums (r : Rule) : List Nat := r.event :: termsNums r.args ++ clauseNums r.trigger

def readersOf (pg : Program) (p : Nat) : List Nat := pg.readers[p]?.getD []

def rules (pg : Program) : List Rule := pg.sections.flatMap (·.rules)

def big : Nat := 4294967296

/-- The conditions, each with its name. -/
def conds (l : Loaded) : List (String × Bool) :=
  let pg := l.prog
  let rels := l.rels
  let n := pg.defs.length
  [ ("small", decide (rels.length < big)),
    ("numbers fit in 32 bits",
      (pg.defs.flatMap defNums ++ rels.flatMap relNums ++ (rules pg).flatMap ruleNums ++
        pg.excuses.flatten.flatMap clauseNums ++ pg.readers.flatten).all (· < big) &&
      pg.defs.length < big && pg.readers.all (·.length < big) && (rules pg).all (·.args.length < big)),
    ("numbers fit in 64 bits",
      l.windows.all (fun (_, a, b) => a < big * big && b.all (· < big * big)) &&
      (rules pg).all fun r => match r.when with
        | .now => true | .delay m e | .next m e => m < big * big && e < big),
    ("filter lets read earlier relations", (List.range rels.length).all fun q =>
      match rels[q]? with
      | some (.test _ c) => (clauseReads c).all (· < q)
      | _ => true),
    ("definitions define relations with rows", pg.defs.all fun d => (width rels (defName d)).isSome),
    ("one definition per relation", decide (pg.defs.map defName).Nodup),
    ("readers for each relation", pg.readers.length == rels.length),
    ("definitions read by readers", (List.range n).all fun i =>
      match pg.defs[i]? with
      | some d => (defReads d).all fun p => (readersOf pg p).contains i
      | none => true),
    ("filter lets read by readers", (List.range rels.length).all fun q =>
      match rels[q]? with
      | some (.test _ c) => (clauseReads c).all fun p =>
          (readersOf pg q).all (readersOf pg p).contains
      | _ => true),
    ("definitions read earlier ones", (List.range n).all fun i =>
      match pg.defs[i]? with
      | some d => isLagged d || (readersOf pg (defName d)).all fun j =>
          match pg.defs[j]? with
          | some d' => isLagged d' || decide (i < j)
          | none => true
      | none => true),
    ("definitions well formed", pg.defs.all (defOk rels)),
    ("one window per table", decide (l.windows.map (·.1)).Nodup),
    ("windows of tables", l.windows.all fun (p, a, b) =>
      pg.defs.any (fun | .table q .. => q == p | _ => false) && b.all (a ≤ ·)),
    ("rules on events", (rules pg).all fun r =>
      clauseOk r.trigger && width rels r.event == some r.args.length &&
        pg.defs.all (defName · != r.event)) ]

/-- No conjunction of guards is empty. -/
def conjOk (c : Clause) : Bool := c.guards.all (!·.isEmpty)

def defClauses : Def → List Clause
  | .table _ _ a none => [a]
  | .table _ _ a (some r) => [a, r]
  | .lagged _ _ _ _ c | .let_ _ _ c | .agg _ _ _ _ _ c => [c]

/-- The definitions and filter lets: name, and what they read before they are evaluated
    (nothing, for a lagged table: it reads the previous time-point). -/
def items (l : Loaded) : List (Nat × List Nat) :=
  l.prog.defs.map (fun d => (defName d, if isLagged d then [] else defReads d)) ++
    ((List.range l.rels.length).filterMap fun q => match l.rels[q]? with
      | some (Rel.test _ c) => some (q, clauseReads c)
      | _ => none)

/-- An order of evaluation of the items: each after the items it reads (depth first). The
    check verifies it; the proofs use only what is verified. -/
def evalOrder (l : Loaded) : List Nat := Id.run do
  let its := items l
  let reads (p : Nat) : List Nat := ((its.find? (·.1 == p)).map (·.2)).getD []
  let isItem (p : Nat) : Bool := its.any (·.1 == p)
  let rec visit (fuel : Nat) (p : Nat) (done : List Nat) : List Nat :=
    match fuel with
    | 0 => done
    | fuel + 1 =>
      if done.contains p || !isItem p then done
      else
        let done := (reads p).foldl (fun acc r => visit fuel r acc) done
        if done.contains p then done else done ++ [p]
  its.foldl (fun acc it => visit (its.length + 1) it.1 acc) []

/-- `order` has each item once, and each item reads no item at or after it. -/
def orderOk (l : Loaded) (order : List Nat) : Bool :=
  let its := items l
  decide order.Nodup && its.all (fun it => order.contains it.1) &&
    order.all (fun p => its.any (·.1 == p)) &&
    (List.range order.length).all fun i => match order[i]? with
      | some p => its.all fun it => it.1 != p || it.2.all fun r => !(order.drop i).contains r
      | none => true

def isTable : Def → Bool
  | .table .. => true
  | _ => false

def isCheck (rels : List Rel) (p : Nat) : Bool :=
  match rels[p]? with
  | some (.check _) => true
  | _ => false

/-- The conditions under which the program of the engine reads back as an EF program
    (`../lean-verified/Spec/Readback.lean`). -/
def readbackConds (l : Loaded) : List (String × Bool) :=
  let pg := l.prog
  let rels := l.rels
  [ ("an order of evaluation", orderOk l (evalOrder l)),
    ("no empty conjunction", pg.defs.all (fun d => (defClauses d).all conjOk) &&
      rels.all (fun | .test _ c => conjOk c | _ => true) && (rules pg).all (conjOk ·.trigger)),
    ("filter lets have variables as parameters", rels.all fun
      | .test args _ => args.all (fun | .var _ => true | .val _ => false)
      | _ => true),
    ("excuses read tables and comparisons", pg.excuses.all (·.all fun c => (clauseReads c).all fun p =>
      isCheck rels p || pg.defs.any fun d => isTable d && defName d == p)) ]

def ok (l : Loaded) : Bool := (conds l ++ readbackConds l).all (·.2)

/-- Passes, or fails with the first condition that fails. -/
def run (l : Loaded) : Except String Unit :=
  if ok l then pure ()
  else match (conds l ++ readbackConds l).find? (!·.2) with
    | some (c, _) => throw s!"the program does not pass the check: {c}"
    | none => throw "the program does not pass the check"

end Check
end Efc
