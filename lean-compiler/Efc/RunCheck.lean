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

end Efc.RunCheck
