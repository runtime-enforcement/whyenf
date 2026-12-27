import Efc.Names
import Efc.Never
import Efc.Check
import Efc.StaticCheck

/-! Checks on the names of the formula (a leaf module, run by `efc in-fragment`): sanitizing
    keeps its names apart; its events not lets' are plain (not defined, checked or `_tp`). -/

namespace Efc.NameCheck

/-- `EF.san` keeps the names of `xs` apart. -/
def sanInj (xs : List String) : Bool :=
  -- once each, with `EF.san` computed once (the lists of the front end repeat their names)
  let ps := xs.eraseDups.map fun x => (x, EF.san x)
  ps.all fun p => ps.all fun q => p.2 != q.2 || p.1 == q.1

/-- The events of the formula that are not lets' are plain. -/
def plainOk (sg : Sig) (sf : Load.St) (l : Core.Loaded) (lf : LFormula TVar) (f0 : TyFormula) (fs : Bool) : Bool :=
  let fl := frontLetsAt fs false f0 (sg.usedNames f0)
  (fNames f0).all fun n => lf.lets.any (·.name == n) || fl.any (·.1 == n) ||
    match sf.numbers.find (EF.san n) with
    | some p =>
      l.prog.defs.all (Never.coreDefName · != p) &&
      (match l.rels[p]? with | some (.check _) | some (.test ..) => false | _ => true) &&
      l.names[p]? != some "_tp"
    | none => false

/-- The events `es` are numbered by the loader or listed (`relD`). -/
def evsNum (sf : Load.St) (sg : Sig) (tnf' : Enf.TNFormula) (pg : EF.Program) (f0 : TyFormula) (es : List String) : Bool :=
  let r := StaticCheck.relD sf sg tnf' pg f0
  es.all fun e => (sf.numbers.find (EF.san e)).isSome || r.contains (EF.san e)

/-- The lets the front end pulls from `f0` and inlines are not lets of `tnf` with a polarity. -/
def inlPolsOk (sg : Sig) (lf : LFormula TVar) (tnf : Enf.TNFormula) (f0 : TyFormula) : Bool :=
  let ps := (EF.letPols tnf).map (·.1)
  (frontLets false f0 (sg.usedNames f0)).all fun p => lf.lets.any (·.name == p.1) || !ps.contains p.1

/-- **All the name checks**, for the names `fn` of the front formula. -/
def nameOk (sf : Load.St) (l : Core.Loaded) (sg : Sig) (pg : EF.Program) (lf : LFormula TVar) (f0 : TyFormula)
    (tnf tnf' : Enf.TNFormula) (fn : List String × List String) (fs : Bool) : Bool :=
  sanInj fn.1 && sanInj (fn.2 ++ (EF.letPols tnf).map (·.1)) &&
    evsNum sf sg tnf' pg f0 (fn.2 ++ (EF.letPols tnf).map (·.1)) && plainOk sg sf l lf f0 fs &&
    inlPolsOk sg lf tnf f0

end Efc.NameCheck
