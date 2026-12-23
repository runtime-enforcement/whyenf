import Efc.Check
import Efc.Load
import Efc.Compile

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

/-- `_tp` has rows of width 1. -/
def tpArOk (l : Core.Loaded) : Bool :=
  (List.range l.names.length).all fun p => l.names[p]? != some "_tp" || Check.width l.rels p == some 1

end Efc.RunCheck
