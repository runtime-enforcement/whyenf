import Efc.Load
import Efc.Compile

/-! # Static checks on the loader's final state

Decidable checks on the program `pg`, its compilation (`EF.compileStages sg tnf'`), the
loader's final state `sf` (`Load.loadGo pg`) and the loaded program `l`, whose truth gives the
"static" hypotheses of the end theorem (`Proof/Static/Facts.lean`). They also fix the numbers
of the names that the loader does not number: relations get `staticOff` (above the loader's),
variables are listed in `staticYs` (numbered above the loader's). -/

namespace Efc
namespace StaticCheck

/-! ### Copies of the names the proofs read (`Proof/Compiler/*`) -/

/-- The variables of a clause (`hostVars`). -/
def hostVars (cl : EF.EClause) : List String :=
  cl.patterns.flatten.flatMap EF.gpVars ++ EF.feVars cl.filter

/-- The variables of an item (`itemNames`). -/
def itemNames : EF.Item → List String
  | .let_ d => d.params.map (·.1) ++ hostVars d.clause
  | .table d => d.columns.map (·.1) ++ hostVars d.add ++ (d.remove.map hostVars).getD []
  | .agg d => hostVars d.clause
  | .top d => hostVars d.clause

/-- The variables a rule reads outside its trigger (`ruleOut`). -/
def ruleOut (r : EF.RuleDef) : List String := EF.tesVars r.params ++ (r.validate.map EF.feVars).getD []

/-- The relation names of items (`itemRelNames`). -/
def itemRelNames (its : List EF.Item) : List String :=
  its.map EF.Item.defName ++ its.flatMap fun it => it.clauses.flatMap EF.clauseNames

/-- The name of the `k`-th fresh variable (`fname`). -/
def fname (k : Nat) : String := s!"_ep{k}"

def letsMax (sg : Sig) (letMap : AMap Enf.TLet) (mh en : List String) :
    List Enf.TLet → Nat → Nat
  | [], c => c
  | cl :: rest, c =>
    match EF.compileVariants sg letMap mh en cl (EF.parseLabelName cl.name).1 (EF.letVariants cl) c with
    | .ok (_, c') =>
      max (match EF.compileVariant sg letMap mh en cl (EF.parseLabelName cl.name).1 cl.name cl.switchPos c with
        | .ok (_, c1) => c1 | .error _ => 0) (max c' (letsMax sg letMap mh en rest c'))
    | .error _ => c

def stagesMarked (tnf : Enf.TNFormula) : List String :=
  tnf.clauses.flatMap fun c =>
    (c.effects.filterMap EF.Effect.held).filterMap fun h => if h.marker then some h.name else none

def stagesExcuses (tnf : Enf.TNFormula) : List String :=
  tnf.clauses.flatMap fun c => (c.effects.filterMap EF.Effect.held).map (·.name)

/-- The bound of the fresh variables of the lets (`stagesMax`). -/
def stagesMax (sg : Sig) (tnf : Enf.TNFormula) : Nat :=
  match tnf.letNames.mapM (EF.findLet tnf.letMap) with
  | .ok lets => letsMax sg tnf.letMap (stagesMarked tnf) (stagesExcuses tnf) lets 0
  | .error _ => 0

/-! ### The numbering of the names the loader does not number -/

/-- The obligations `Cau_x`, `Sup_x` of the lets. -/
def csNames (tnf' : Enf.TNFormula) : List String :=
  tnf'.letNames.flatMap fun x => [EF.san ("Cau_" ++ x), EF.san ("Sup_" ++ x)]

/-- The relation names of the compiled and of the kept items, and the lets' obligations, that
    the loader does not number, then the event names of the front end of `f0` it does not number
    (such as those of the lets `pullLets` inlines). -/
def relD (sf : Load.St) (sg : Sig) (tnf' : Enf.TNFormula) (pg : EF.Program) (f0 : TyFormula) : List String :=
  ((match EF.compileStages sg tnf' with
    | .ok (items, _, _) => itemRelNames items ++ itemRelNames pg.items
    | .error _ => []) ++ csNames tnf' ++ (frontNames false f0 (sg.usedNames f0)).2.map EF.san).filter
      fun n => (sf.numbers.find n).isNone

/-- Their numbers: from `sf.names.size` up, in order; all others share the next one. -/
def staticOff (sf : Load.St) (sg : Sig) (tnf' : Enf.TNFormula) (pg : EF.Program) (f0 : TyFormula) (s : String) : Nat :=
  sf.names.size + (relD sf sg tnf' pg f0).idxOf s

/-- The variable names that the proofs ask to be numbered apart. -/
def ysCand (sg : Sig) (tnf' : Enf.TNFormula) (lf : LFormula TVar) (f0 : TyFormula) : List String :=
  ["_start"] ++ (List.range (stagesMax sg tnf')).map fname ++
    lf.lets.flatMap (fun d => d.args.map fun a => EF.san a.1.1) ++
    (frontNames false f0 (sg.usedNames f0)).1.map EF.san ++
    match EF.compileStages sg tnf' with
    | .ok (items, perClause, known) =>
      items.flatMap itemNames ++
        (perClause.flatten.map (EF.guardObligation known)).flatMap fun r => ruleOut r ++ hostVars r.trigger
    | .error _ => []

/-- Those the loader does not number, once each. -/
def staticYs (sf : Load.St) (sg : Sig) (tnf' : Enf.TNFormula) (lf : LFormula TVar) (f0 : TyFormula) : List String :=
  (ysCand sg tnf' lf f0).eraseDups.filter fun x => (sf.vars.find x).isNone

/-! ### The checks -/

/-- An aggregation's name (the only names with a column order) is numbered and an identifier. -/
def ordersOk (sf : Load.St) : Bool :=
  sf.orders.all fun p => (sf.numbers.find p.1).isSome && EF.isIdent p.1

/-- Fewer than `2³²` functions. -/
def callsOk (sf : Load.St) : Bool := decide (sf.calls.size < 2 ^ 32)

/-- `_tp` is numbered and has no column order. -/
def tpOk (sf : Load.St) : Bool := (sf.numbers.find "_tp").isSome && (sf.orders.find "_tp").isNone

/-- The relations `Cau_x` and `Sup_x` of the lets are numbered. -/
def cauSupOk (sf : Load.St) (tnf' : Enf.TNFormula) : Bool :=
  tnf'.letNames.all fun x =>
    (sf.numbers.find (EF.san ("Cau_" ++ x))).isSome && (sf.numbers.find (EF.san ("Sup_" ++ x))).isSome

/-- Each event name of the formula is a let's, or is numbered and has no column order. -/
def eventsOk (sf : Load.St) (sg : Sig) (lf : LFormula TVar) (f0 : TyFormula) (fs : Bool) : Bool :=
  let fl := frontLetsAt fs false f0 (sg.usedNames f0)
  (fNames f0).all fun n => lf.lets.any (·.name == n) || fl.any (·.1 == n) ||
    ((sf.numbers.find (EF.san n)).isSome && (sf.orders.find (EF.san n)).isNone)

/-- The windows fit in `u32`/`u64`. -/
def windowsOk (l : Core.Loaded) : Bool :=
  l.windows.all fun w => decide (w.1 < 2 ^ 32) && decide (w.2.1 < 2 ^ 64) &&
    (match w.2.2 with | some b => decide (b < 2 ^ 64) | none => true)

/-- The dropped lets (compiled lets not kept in `pg`) are not numbered by the loader. -/
def droppedOk (sf : Load.St) (pg : EF.Program) (items : List EF.Item) : Bool :=
  items.all fun
    | .let_ a => (pg.items.map EF.Item.defName).contains a.name || (sf.numbers.find a.name).isNone
    | _ => true

/-- The checks on the compilation: dropped lets unnumbered, `staticOff` below `2³²`. -/
def stagesOk (sf : Load.St) (sg : Sig) (tnf' : Enf.TNFormula) (pg : EF.Program) (f0 : TyFormula) : Bool :=
  (match EF.compileStages sg tnf' with
    | .ok (items, _, _) => droppedOk sf pg items
    | .error _ => true) &&
  decide (sf.names.size + (relD sf sg tnf' pg f0).length < 2 ^ 32)

/-- The listed variables fit between the loader's variables and its wildcards. -/
def varsOk (sf : Load.St) (sg : Sig) (tnf' : Enf.TNFormula) (lf : LFormula TVar) (f0 : TyFormula) : Bool :=
  decide (sf.nvars + (staticYs sf sg tnf' lf f0).length < sf.fresh)

/-- **All the static checks.** -/
def staticOk (sf : Load.St) (l : Core.Loaded) (pg : EF.Program) (sg : Sig) (tnf' : Enf.TNFormula)
    (lf : LFormula TVar) (f0 : TyFormula) (fs : Bool) : Bool :=
  ordersOk sf && callsOk sf && tpOk sf && eventsOk sf sg lf f0 fs && windowsOk l &&
    stagesOk sf sg tnf' pg f0 && varsOk sf sg tnf' lf f0

end StaticCheck
end Efc
