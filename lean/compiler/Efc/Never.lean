import Efc.Compile
import Efc.Load

/-! The obligations no effect raises are never asked: a check of the loaded program (a leaf
    module, run by `efc in-fragment`). -/

namespace Efc.Never

/-- The obligation `Cau_x` (`b`) or `Sup_x` of the let `x`. -/
def oblName (x : String) (b : Bool) : String := EF.san ((if b then "Cau_" else "Sup_") ++ x)

/-- Some effect of `tnf` raises the obligation. -/
def raisedB (tnf : Enf.TNFormula) (x : String) (b : Bool) : Bool :=
  tnf.clauses.any fun c => c.effects.any fun e =>
    match EF.effRuleName? e with
    | some n => EF.san n == oblName x b
    | none => false

def coreDefName : Core.Def → Nat
  | .table p .. | .lagged p .. | .let_ p .. | .agg p .. => p

/-- The relation number `k` is not that of a rule's head, a definition, a filter let, a checked
    relation or `_tp`. -/
def freeNum (l : Core.Loaded) (k : Nat) : Bool :=
  l.prog.sections.all (fun s => s.rules.all (·.event != k)) &&
  l.prog.defs.all (coreDefName · != k) &&
  (match l.rels[k]? with | some (.test ..) | some (.check ..) => false | _ => true) &&
  l.names[k]? != some "_tp"

/-- The name `n` of an obligation never raised: no order, not an item of the stages, and its
    number (if any) is free. -/
def neverNameAt (sf : Load.St) (l : Core.Loaded) (st : Except String (List EF.Item × List (List EF.RuleDef) × List String))
    (n : String) : Bool :=
  (sf.orders.find n).isNone &&
  (match st with
   | .ok (items, _, _) => items.all (·.defName != n)
   | .error _ => true) &&
  match sf.numbers.find n with
  | none => true
  | some k => freeNum l k

def neverName (sf : Load.St) (l : Core.Loaded) (sg : Sig) (tnf : Enf.TNFormula) (n : String) : Bool :=
  neverNameAt sf l (EF.compileStages sg tnf) n

def neverOk (sf : Load.St) (l : Core.Loaded) (sg : Sig) (tnf : Enf.TNFormula) : Bool :=
  -- the stages once (a compilation)
  let st := EF.compileStages sg tnf
  tnf.letNames.all fun x => [true, false].all fun b => raisedB tnf x b || neverNameAt sf l st (oblName x b)

end Efc.Never
