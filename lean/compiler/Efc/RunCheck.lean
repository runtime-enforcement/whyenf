import Efc.Check
import Efc.Load
import Efc.Compile
import Efc.Arity

/-! Checks of the loaded program for the facts of its runs (a leaf module, run by
    `efc in-fragment`). -/

namespace Efc.RunCheck

/-- Every relation has a name. -/
def namesOk (l : Core.Loaded) : Bool := l.names.length == l.rels.length

/-- The relation `k` is no rule's head and no definition, and has rows. -/
def tpFree (l : Core.Loaded) (k : Nat) : Bool :=
  l.prog.sections.all (fun s => s.rules.all (·.event != k)) &&
  l.prog.defs.all (Check.defName · != k) && Check.width l.rels k == some 1

/-- Some effect's held table is marked (then the clauses read `_tp`). -/
def tpUsedB (tnf : Enf.TNFormula) : Bool :=
  tnf.clauses.any fun c => c.effects.any fun e => (EF.Effect.held e).any (·.marker)

/-- `_tp` is numbered, named, only the engine writes it, and it is output if the clauses read it. -/
def tpOk (sf : Load.St) (l : Core.Loaded) (tnf : Enf.TNFormula) : Bool :=
  match sf.numbers.find "_tp" with
  | some k => tpFree l k && l.names[k]? == some "_tp" && (!tpUsedB tnf || l.builtins.2.2)
  | none => false

/-- The comparison `op` has its relation: a check of the test `op`, named after it. -/
def cmpOk (sf : Load.St) (l : Core.Loaded) (op : EF.Cmp) : Bool :=
  match sf.numbers.find (Load.cmpName op) with
  | some p =>
    (match l.rels[p]? with
     | some (.check f) => l.tests[f]? == some op
     | _ => false) && l.names[p]? == some (Load.cmpName op)
  | none => false

def cmpsOk (sf : Load.St) (l : Core.Loaded) : Bool :=
  [EF.Cmp.eq, .neq, .lt, .le, .gt, .ge].all (cmpOk sf l)

/-- Every check relation has its test. -/
def checksOk (l : Core.Loaded) : Bool :=
  l.rels.all fun | .check f => decide (f < l.tests.length) | _ => true

/-- The terms of a filter. -/
def filterTerms : Core.Filter → List Core.Term
  | .tt | .ff => []
  | .pred _ ts => ts
  | .and a b | .or a b => filterTerms a ++ filterTerms b
  | .not a => filterTerms a

def defTerms : Core.Def → List Core.Term
  | .table _ _ a r => filterTerms a.filter ++ r.toList.flatMap (filterTerms ·.filter)
  | .lagged _ _ _ _ c | .let_ _ _ c => filterTerms c.filter
  | .agg _ _ args _ _ c => args ++ filterTerms c.filter

def relTerms : Core.Rel → List Core.Term
  | .test _ c => filterTerms c.filter
  | _ => []

/-- All terms of the program. -/
def allTerms (l : Core.Loaded) : List Core.Term :=
  l.prog.defs.flatMap defTerms ++ l.rels.flatMap relTerms ++
    (Check.rules l.prog).flatMap (fun r => r.args ++ filterTerms r.trigger.filter) ++
    l.prog.excuses.flatMap (·.flatMap (filterTerms ·.filter))

/-- Every number of a function in the program is in the table of functions. -/
def callNumsOk (l : Core.Loaded) : Bool :=
  (allTerms l).all fun t => (Arity.termApps t).all fun q => decide (q.1 < l.calls.length)

/-- `_tp` has rows of width 1. -/
def tpArOk (l : Core.Loaded) : Bool :=
  (List.range l.names.length).all fun p => l.names[p]? != some "_tp" || Check.width l.rels p == some 1

end Efc.RunCheck
