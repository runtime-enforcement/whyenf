import Efc.Load

/-! # The assumptions of the engine's proof, checked on the program

`Check.conds` decides, on the program that the engine gets (`Core.Loaded`), what the proof
of the engine assumes about it (`Good`, `WindowsAre` and `RuleOk` in `../engine`), and
that its numbers fit the types of the engine. `../proofs/Proof/Good.lean` shows that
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
    -- a variable for each column (`Spec/Readback.lean`): variables are 32-bit numbers
    (match width rels p with | some w => groups.length ≤ w && w ≤ 4294967296 | none => false) && clauseOk c &&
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
    (`../proofs/Spec/Readback.lean`). -/
def readbackConds (l : Loaded) : List (String × Bool) :=
  let pg := l.prog
  let rels := l.rels
  [ ("an order of evaluation", orderOk l (evalOrder l)),
    ("no empty conjunction", pg.defs.all (fun d => (defClauses d).all conjOk) &&
      rels.all (fun | .test _ c => conjOk c | _ => true) && (rules pg).all (conjOk ·.trigger) &&
      pg.excuses.all (·.all conjOk)),
    ("filter lets have variables as parameters", rels.all fun
      | .test args _ => args.all (fun | .var _ => true | .val _ => false)
      | _ => true),
    ("excuses read tables and comparisons", pg.excuses.all (·.all fun c => (clauseReads c).all fun p =>
      isCheck rels p || pg.defs.any fun d => isTable d && defName d == p)) ]

/-! ### Termination of `fixpoint` sections

A `fixpoint` section ends if the values it can produce lie in a finite set. Values flow from
the positions (relation, column) of the guards that bind a variable to the positions where
the variable is used: the arguments of the effects of the rules of the section, and the
columns of the lets, aggregations and tables (the rows a table adds at this time-point). A flow through a function application or an
aggregation may make new values (`fresh`). It suffices that the positions have levels that do
not decrease along a flow and increase along a fresh one: no cycle makes new values. Guards
read relations of rows only (not comparisons, which have infinitely many), and a clause
without guards gives its effects and columns no variable. -/

/-- A flow of values from `src` to `dst`. -/
structure Flow where
  src : Nat × Nat
  dst : Nat × Nat
  fresh : Bool

def isVarTerm : Core.Term → Bool | .var _ => true | _ => false

/-- The positions of the guards of `c` where `x` is an argument. -/
def guardPos (c : Clause) (x : Nat) : List (Nat × Nat) :=
  c.guards.flatten.flatMap fun
    | .pred q args => args.zipIdx.filterMap fun (a, i) => match a with
        | .var y => if y == x then some (q, i) else none
        | .val _ => none
    | .eq _ _ => []

/-- All the positions of the guards of `c`. -/
def allGuardPos (c : Clause) : List (Nat × Nat) :=
  c.guards.flatten.flatMap fun
    | .pred q args => (List.range args.length).map (q, ·)
    | .eq _ _ => []

mutual
/-- `t` makes no new values: variables, constants, and stable functions of such terms. -/
def stableTerm (stable : Nat → Bool) : Core.Term → Bool
  | .var _ | .const _ => true
  | .app f ts => stable f && stableTerms stable ts
def stableTerms (stable : Nat → Bool) : List Core.Term → Bool
  | [] => true
  | t :: ts => stableTerm stable t && stableTerms stable ts
end

/-- The functions of `l` declared strict in `sg`. -/
def stableOf (sg : Sig) (l : Loaded) (f : Nat) : Bool :=
  match l.calls[f]? with
  | some name => match sg.find? name with | some (.func fn) => fn.strict | _ => false
  | none => false

def termFlows (stable : Nat → Bool) (c : Clause) (dst : Nat × Nat) (t : Core.Term) : List Flow :=
  (termVars t).flatMap fun x => (guardPos c x).map fun s => ⟨s, dst, !stableTerm stable t⟩

def defFlows (rels : List Rel) : Def → List Flow
  | .let_ p cols body => cols.zipIdx.flatMap fun (x, j) => termFlows (fun _ => false) body (p, j) (.var x)
  | .agg p _ _ _ _ body => (List.range ((width rels p).getD 0)).flatMap fun j =>
      (allGuardPos body).map fun s => ⟨s, (p, j), true⟩
  -- the rows added at this time-point (a lagged table has only past rows)
  | .table p cols add _ => cols.zipIdx.flatMap fun (x, j) => termFlows (fun _ => false) add (p, j) (.var x)
  | .lagged .. => []

def ruleFlows (stable : Nat → Bool) (r : Rule) : List Flow :=
  r.args.zipIdx.flatMap fun (t, j) => termFlows stable r.trigger (r.event, j) t

def sectionFlows (stable : Nat → Bool) (l : Loaded) (s : Section) : List Flow :=
  s.rules.flatMap (ruleFlows stable) ++ l.prog.defs.flatMap (defFlows l.rels)

def levelOf (lv : List ((Nat × Nat) × Nat)) (q : Nat × Nat) : Nat :=
  ((lv.find? (·.1 == q)).map (·.2)).getD 0

/-- Levels by relaxation: as many rounds as flows, plus one. -/
def levels (fs : List Flow) : List ((Nat × Nat) × Nat) :=
  (List.range (fs.length + 1)).foldl (fun lv _ => fs.foldl (fun lv f =>
    let n := levelOf lv f.src + (if f.fresh then 1 else 0)
    if levelOf lv f.dst < n then (f.dst, n) :: lv else lv) lv) []

/-- The levels `lv` do not decrease along a flow, and increase along a fresh one. -/
def levelsOk (fs : List Flow) (lv : List ((Nat × Nat) × Nat)) : Bool :=
  fs.all fun f => levelOf lv f.src + (if f.fresh then 1 else 0) ≤ levelOf lv f.dst

def guardsRows (rels : List Rel) (c : Clause) : Bool :=
  c.guards.flatten.all fun
    | .pred q _ => (width rels q).isSome
    | .eq _ _ => true

/-- The clause that gives rows at this time-point. -/
def defClause : Def → Option Clause
  | .let_ _ _ c | .agg _ _ _ _ _ c | .table _ _ c _ => some c
  | .lagged .. => none

/-- What the engine needs so that it never fails because of the program itself, only on an error of a function or on a
    number or size beyond 64 bits. The compiler already ensures all of this but the bound on delays. -/
def returnConds (l : Loaded) : List (String × Bool) :=
  let pg := l.prog
  let rels := l.rels
  [ ("no effect is delayed by 2^63 seconds or more", (rules pg).all fun r =>
      match r.when with | .delay m _ => decide (m < 2 ^ 63) | _ => true),
    ("all guards read relations of rows", pg.defs.all (fun d => (defClauses d).all (guardsRows rels)) &&
      rels.all (fun | .test _ c => guardsRows rels c | _ => true) && pg.excuses.all (·.all (guardsRows rels)) &&
      (rules pg).all (guardsRows rels ·.trigger)),
    ("clauses read relations of the program", pg.defs.all (fun d => (defReads d).all (· < rels.length)) &&
      (rules pg).all fun r => (clauseReads r.trigger).all (· < rels.length)),
    ("rules have an excuse", (rules pg).all fun r =>
      match r.when with | .now => true | .delay _ e | .next _ e => decide (e < pg.excuses.length)),
    ("readers are definitions", pg.readers.all (·.all (· < pg.defs.length))),
    ("aggregations bind their groups and arguments", pg.defs.all fun
      | .agg _ _ args groups vars _ => groups.all vars.contains && (termsVars args).all vars.contains
      | _ => true) ]

/-- `stable f`: the function `f` is declared strict, i.e. stable: its value is below one of its
    arguments in an order where every value has finitely many below it. -/
def flowConds (l : Loaded) (stable : Nat → Bool) : List (String × Bool) :=
  [ ("no section makes new values along a cycle",
      l.prog.sections.all fun s => levelsOk (sectionFlows stable l s) (levels (sectionFlows stable l s))),
    ("definitions make no new values along a cycle",
      levelsOk (sectionFlows stable l ⟨false, []⟩) (levels (sectionFlows stable l ⟨false, []⟩))),
    ("guards read relations of rows",
      l.prog.sections.all (·.rules.all fun r => guardsRows l.rels r.trigger) &&
      l.prog.defs.all fun d => (defClause d).all (guardsRows l.rels)),
    ("clauses without guards bind no variable",
      l.prog.sections.all (·.rules.all fun r => !r.trigger.guards.isEmpty ||
        ((termsVars r.args).isEmpty && (filterVars r.trigger.filter).isEmpty)) &&
      l.prog.defs.all fun
        | .let_ _ cols c | .table _ cols c _ | .lagged _ cols _ _ c => !c.guards.isEmpty || cols.isEmpty
        | _ => true),
    ("lagged tables read relations of rows", l.prog.defs.all fun
        | .lagged _ _ _ _ c => guardsRows l.rels c
        | _ => true),
    ("aggregations have guards", l.prog.defs.all fun
        | .agg _ _ _ _ _ c => !c.guards.isEmpty
        | _ => true) ]

def ok (l : Loaded) : Bool := (conds l ++ readbackConds l ++ returnConds l).all (·.2)

/-! ### What the definitions mean

A let, table or lagged table means a formula over its columns (`../proofs/Proof/Meaning.lean`)
if each conjunction of guards binds the columns and the variables of the filter (an
aggregation, if each binds the variables of the filter); a filter
let, if each conjunction of guards binds, with the parameters, the variables of the filter. -/

def bindsCols (cols : List Nat) (c : Clause) : Bool :=
  if c.guards.isEmpty then cols.isEmpty && (filterVars c.filter).isEmpty
  else c.guards.all fun k =>
    cols.all (k.flatMap atomVars).contains && (filterVars c.filter).all (k.flatMap atomVars).contains

def bindsFilter (params : List Nat) (c : Clause) : Bool :=
  if c.guards.isEmpty then (filterVars c.filter).all params.contains
  else c.guards.all fun k => (filterVars c.filter).all fun x =>
    params.contains x || (k.flatMap atomVars).contains x

def defBinds : Def → Bool
  | .table _ cols a none => bindsCols cols a
  | .table _ cols a (some r) => bindsCols cols a && bindsCols cols r
  | .lagged _ cols _ _ c | .let_ _ cols c => bindsCols cols c
  | .agg _ _ _ _ _ c => bindsCols [] c

def relBinds : Rel → Bool
  | .test args c => bindsFilter (argVars args) c
  | _ => true

def meaningConds (l : Loaded) : List (String × Bool) :=
  [ ("definitions bind their columns", l.prog.defs.all defBinds),
    ("filter lets bind their filters", l.rels.all relBinds) ]

def meaningOk (l : Loaded) : Bool := (meaningConds l).all (·.2)

/-! ### The rules hold

The effects of a rule grow with the relations its trigger reads positively (in a guard, or
under an even number of negations of its filter) and shrink with those it reads negatively,
and so on through the definitions and filter lets these read: a table grows with what it
adds and shrinks with what it removes; an aggregation may change either way with what it
reads; a lagged table reads nothing at the time-point (`readsPN`, which the check verifies
closed). After the sections have run, every rule that takes effect at once has done its
effects if no rule of a later section, nor in a `once` section the rule itself or a rule
after it, takes effect at once by causing a relation that the rule reads positively or by
suppressing one that it reads negatively (`../proofs/Proof/Keep.lean`). -/

def filterPN : Core.Filter → List Nat × List Nat
  | .tt | .ff => ([], [])
  | .pred p _ => ([p], [])
  | .and a b | .or a b => ((filterPN a).1 ++ (filterPN b).1, (filterPN a).2 ++ (filterPN b).2)
  | .not a => ((filterPN a).2, (filterPN a).1)

def clausePN (c : Clause) : List Nat × List Nat :=
  (c.guards.flatMap (·.flatMap atomReads) ++ (filterPN c.filter).1, (filterPN c.filter).2)

def defPN : Def → List Nat × List Nat
  | .table _ _ a none => clausePN a
  | .table _ _ a (some r) => ((clausePN a).1 ++ (clausePN r).2, (clausePN a).2 ++ (clausePN r).1)
  | .lagged .. => ([], [])
  | .let_ _ _ c => clausePN c
  | .agg _ _ _ _ _ c => ((clausePN c).1 ++ (clausePN c).2, (clausePN c).1 ++ (clausePN c).2)

/-- The definitions and filter lets, with what they read positively and negatively. -/
def itemsPN (l : Loaded) : List (Nat × List Nat × List Nat) :=
  l.prog.defs.map (fun d => (defName d, defPN d)) ++
    ((List.range l.rels.length).filterMap fun q => match l.rels[q]? with
      | some (Rel.test _ c) => some (q, clausePN c)
      | _ => none)

/-- What the items read positively and negatively, given what is read so far. -/
def stepPN (its : List (Nat × List Nat × List Nat)) (E : List Nat × List Nat) : List Nat × List Nat :=
  (its.flatMap fun it => (if E.1.contains it.1 then it.2.1 else []) ++ (if E.2.contains it.1 then it.2.2 else []),
   its.flatMap fun it => (if E.1.contains it.1 then it.2.2 else []) ++ (if E.2.contains it.1 then it.2.1 else []))

def closedPN (its : List (Nat × List Nat × List Nat)) (E : List Nat × List Nat) : Bool :=
  (stepPN its E).1.all E.1.contains && (stepPN its E).2.all E.2.contains

def closePN (its : List (Nat × List Nat × List Nat)) : Nat → List Nat × List Nat → List Nat × List Nat
  | 0, E => E
  | fuel + 1, E =>
    if closedPN its E then E
    else closePN its fuel ((E.1 ++ (stepPN its E).1).eraseDups, (E.2 ++ (stepPN its E).2).eraseDups)

def readsPN (l : Loaded) (c : Clause) : List Nat × List Nat :=
  closePN (itemsPN l) (2 * (itemsPN l).length + 2) (clausePN c)

/-- The rule may take effect at once (in `μ`, or in `ν` with `delay 0`). -/
def immediate (r : Rule) : Bool :=
  match r.when with
  | .now => true
  | .delay n _ => n == 0
  | .next .. => false

/-- `r'`, run after `r`, does not take effect at once against what `r` reads. -/
def ruleAllowedPN (pn : List Nat × List Nat) (r' : Rule) : Bool :=
  !immediate r' || !(if r'.cause then pn.1 else pn.2).contains r'.event

def ruleAllowed (l : Loaded) (r r' : Rule) : Bool := ruleAllowedPN (readsPN l r.trigger) r'

/-- What `r` reads is closed and has what its trigger reads. -/
def ruleReadsOk (l : Loaded) (r : Rule) : Bool :=
  closedPN (itemsPN l) (readsPN l r.trigger) &&
    (clausePN r.trigger).1.all (readsPN l r.trigger).1.contains &&
    (clausePN r.trigger).2.all (readsPN l r.trigger).2.contains

/-- In a `once` section, each rule allows itself and the rules after it. -/
def onceRules (l : Loaded) : List Rule → Bool
  | [] => true
  | r :: rs => (r :: rs).all (ruleAllowedPN (readsPN l r.trigger)) && onceRules l rs

/-- Each rule allows the rules of the later sections, and those of its `once` section from it on. -/
def sectionsOrdered (l : Loaded) : List Section → Bool
  | [] => true
  | s :: ss => (s.fixpoint || onceRules l s.rules) &&
      s.rules.all (fun r => ruleReadsOk l r && (ss.flatMap (·.rules)).all (ruleAllowedPN (readsPN l r.trigger))) &&
      sectionsOrdered l ss

/-! `sectionsOrdered` with the items computed once (`itemsPN` lists the whole program, and
    `readsPN` would make it again for each rule); `@[csimp]` makes the compiled code use it. -/

def readsPNWith (its : List (Nat × List Nat × List Nat)) (c : Clause) : List Nat × List Nat :=
  closePN its (2 * its.length + 2) (clausePN c)

def ruleReadsOkWith (its : List (Nat × List Nat × List Nat)) (r : Rule) : Bool :=
  let pn := readsPNWith its r.trigger
  closedPN its pn && (clausePN r.trigger).1.all pn.1.contains && (clausePN r.trigger).2.all pn.2.contains

def onceRulesWith (its : List (Nat × List Nat × List Nat)) : List Rule → Bool
  | [] => true
  | r :: rs => (r :: rs).all (ruleAllowedPN (readsPNWith its r.trigger)) && onceRulesWith its rs

def sectionsOrderedWith (its : List (Nat × List Nat × List Nat)) : List Section → Bool
  | [] => true
  | s :: ss => (s.fixpoint || onceRulesWith its s.rules) &&
      s.rules.all (fun r => ruleReadsOkWith its r && (ss.flatMap (·.rules)).all (ruleAllowedPN (readsPNWith its r.trigger))) &&
      sectionsOrderedWith its ss

@[noinline] def sectionsOrderedIts (its : List (Nat × List Nat × List Nat)) (ss : List Section) : Bool :=
  sectionsOrderedWith its ss

def sectionsOrderedFast (l : Loaded) (ss : List Section) : Bool := sectionsOrderedIts (itemsPN l) ss

theorem onceRules_with (l : Loaded) : ∀ rs, onceRules l rs = onceRulesWith (itemsPN l) rs
  | [] => rfl
  | r :: rs => by simp only [onceRules, onceRulesWith, onceRules_with l rs]; rfl

theorem sectionsOrdered_with (l : Loaded) : ∀ ss, sectionsOrdered l ss = sectionsOrderedWith (itemsPN l) ss
  | [] => rfl
  | s :: ss => by
    simp only [sectionsOrdered, sectionsOrderedWith, sectionsOrdered_with l ss, onceRules_with]; rfl

@[csimp] theorem sectionsOrdered_fast : @sectionsOrdered = @sectionsOrderedFast := by
  funext l ss; exact sectionsOrdered_with l ss

/-- The trigger of a rule binds the variables of its arguments: each conjunction of guards
    binds the same variables, which have those of the filter and of the arguments; without
    guards, neither the filter nor the arguments have variables. -/
def ruleBinds (r : Rule) : Bool :=
  match r.trigger.guards with
  | [] => (filterVars r.trigger.filter).isEmpty && (termsVars r.args).isEmpty
  | k :: _ =>
    let vs := k.flatMap atomVars
    bindsExactly vs r.trigger && bindsCols [] r.trigger && (termsVars r.args).all vs.contains

/-! ### Events that are both caused and suppressed

The rules `r` and `r'` never cause and suppress the same event (`apart`), if an argument is a different constant in both
(`constsApart`), or if both take effect at once and the triggers contradict each other (`excluded`): one needs a row that the
other excludes, and no rule changes what is read there from the section of the event on (`settled`). -/

/-- Constants of one type with different values in the engine (integers and strings that fit). -/
def valsApart : EF.Val → EF.Val → Bool
  | .int i, .int j => i != j && decide (-2 ^ 63 ≤ i ∧ i < 2 ^ 63) && decide (-2 ^ 63 ≤ j ∧ j < 2 ^ 63)
  | .str s, .str t => s != t && decide (s.toUTF8.size < 2 ^ 32) && decide (t.toUTF8.size < 2 ^ 32)
  | .bool a, .bool b => a != b
  | _, _ => false

def valSame : EF.Val → EF.Val → Bool
  | .int i, .int j => i == j
  | .str s, .str t => s == t
  | .bool a, .bool b => a == b
  | _, _ => false

/-- The same variable, or the same constant. -/
def termSame : Core.Term → Core.Term → Bool
  | .var x, .var y => x == y
  | .const a, .const b => valSame a b
  | _, _ => false

def constSame : Core.Term → Core.Term → Bool
  | .const a, .const b => valSame a b
  | _, _ => false

def constsApart (ts ts' : List Core.Term) : Bool :=
  (ts.zip ts').any fun | (.const a, .const b) => valsApart a b | _ => false

/-- The rows that a filter needs (`true`) or excludes (`false`), as far as they are plain to see. -/
def filterLits : Bool → Core.Filter → List (Nat × List Core.Term × Bool)
  | b, .pred p ts => [(p, ts, b)]
  | b, .not a => filterLits (!b) a
  | true, .and a c => filterLits true a ++ filterLits true c
  | false, .or a c => filterLits false a ++ filterLits false c
  | _, _ => []

def argTerm : Core.Arg → Core.Term
  | .var x => .var x
  | .val v => .const v

def atomLits : Core.Atom → List (Nat × List Core.Term × Bool)
  | .pred p as => [(p, as.map argTerm, true)]
  | .eq .. => []

/-- For each way to make the trigger true, what it needs and excludes. -/
def clauseLits (c : Clause) : List (List (Nat × List Core.Term × Bool)) :=
  match c.guards with
  | [] => [filterLits true c.filter]
  | gs => gs.map fun κ => κ.flatMap atomLits ++ filterLits true c.filter

/-- `a` and `b` have the same value if the arguments `ts` and `ts'` have. -/
def sameIf (ts ts' : List Core.Term) (a b : Core.Term) : Bool :=
  constSame a b || (ts.zip ts').any fun (t, t') => termSame t a && termSame t' b

/-- The sections from the first on that has a rule for the event `e`. -/
def fromEvent (e : Nat) : List Section → List Section
  | [] => []
  | s :: ss => if s.rules.any (·.event == e) then s :: ss else fromEvent e ss

/-- What the relation `p` reads, in both polarities. -/
def readsBoth (l : Loaded) (p : Nat) : List Nat × List Nat :=
  closePN (itemsPN l) (2 * (itemsPN l).length + 2) ([p], [p])

/-- From the section of the event `e` on, no rule that takes effect at once changes `p`. -/
def settled (l : Loaded) (e p : Nat) : Bool :=
  let E := readsBoth l p
  closedPN (itemsPN l) E && E.1.contains p && E.2.contains p &&
    (fromEvent e l.prog.sections).all fun s => s.rules.all (ruleAllowedPN E)

def excluded (l : Loaded) (r r' : Rule) : Bool :=
  (clauseLits r.trigger).all fun κ => (clauseLits r'.trigger).all fun κ' => κ.any fun a => κ'.any fun b =>
    a.1 == b.1 && a.2.2 != b.2.2 && a.2.1.length == b.2.1.length && (a.2.1.zip b.2.1).all (fun x => sameIf r.args r'.args x.1 x.2) &&
      settled l r.event a.1

def isNow (r : Rule) : Bool := match r.when with | .now => true | _ => false

def apart (l : Loaded) (r r' : Rule) : Bool :=
  constsApart r.args r'.args || (isNow r && isNow r' && excluded l r r')

def ruleConds (l : Loaded) : List (String × Bool) :=
  let pg := l.prog
  let rs := rules pg
  [ ("rules bind the variables of their arguments", rs.all ruleBinds),
    ("rules do not write _tp", rs.all fun r => l.names[r.event]? != some "_tp"),
    ("rules write events, not definitions, tests or checks", rs.all fun r =>
      pg.defs.all (defName · != r.event) && match l.rels[r.event]? with | some (.rows ..) => true | _ => false), ("no event is both caused and suppressed", rs.all fun r => rs.all fun r' =>
      !r.cause || r'.cause || r.event != r'.event || apart l r r'),
    ("no rule takes effect at once against what an earlier rule reads", sectionsOrdered l pg.sections),
    ("rules deferred to a later time-point defer by at least one", rs.all fun r =>
      match r.when with | .next n _ => decide (1 ≤ n) | _ => true) ]

def ruleOk (l : Loaded) : Bool := (ruleConds l).all (·.2)

/-- The `fixpoint` sections end (with the stable functions `stable`). -/
def flowOk (l : Loaded) (stable : Nat → Bool) : Bool := (flowConds l stable).all (·.2)

/-- Passes, or fails with the first condition that fails. -/
def run (l : Loaded) (stable : Nat → Bool) : Except String Unit :=
  if ok l && flowOk l stable && meaningOk l && ruleOk l then pure ()
  else match (conds l ++ readbackConds l ++ returnConds l ++ flowConds l stable ++ meaningConds l ++ ruleConds l).find?
      (!·.2) with
    | some (c, _) => throw s!"the program does not pass the check: {c}"
    | none => throw "the program does not pass the check"

end Check
end Efc
