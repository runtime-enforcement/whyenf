import Efc.Check
import Efc.Arity

/-! # Three checks that make the fragment stricter

* `noOblNames`: no name of the formula is written like an obligation's (`Cau_…`, `Sup_…`);
  the driver hides those events, so the policy must not read them.
* `builtinsOk`: `tp` and `ts` are unary events of the signature, which the program reads if the formula names them.
* `sizesOk`: the program's lists are shorter than `2³²`, its widths below it, and the bounds
  of its lagged tables below `2⁶⁴`, so that it can be copied into the engine's integer types.
-/

namespace Efc.Sizes
open Efc.Core Efc.Check

def noOblNames (f0 : TyFormula) : Bool := (fNames f0).all fun n => !Arity.isInternal (EF.san n)

/-- The builtin event `n`, if the program reads it, is a unary event of the signature. -/
def builtinOk (sg : Sig) (l : Loaded) (used : Bool) (n : String) : Bool :=
  !used || !decide (n ∈ l.names) || (Arity.isEvent sg n && width l.rels (l.names.idxOf n) == some 1)

/-- `tp` and `ts` are unary events of the signature, neither causable nor suppressable, and `tick` is one without
    arguments. (True of every signature that `parseSig` gives.) -/
def builtinEvents (sg : Sig) : Bool :=
  (["tp", "ts"].all fun n => match sg.find? n with
    | some (.pred p) => p.arity == 1 && !p.enftype.isCausable && !p.enftype.isSuppressable
    | _ => false) &&
  match sg.find? "tick" with
    | some (.pred p) => p.arity == 0
    | _ => false

/-- If the formula names `tp` or `ts`, the program reads it: the tool adds these events only then. -/
def builtinsRead (f0 : TyFormula) (l : Loaded) : Bool :=
  (fNames f0).all fun n => (n != "tp" || l.builtins.1) && (n != "ts" || l.builtins.2.1)

def builtinsOk (sg : Sig) (f0 : TyFormula) (l : Loaded) : Bool :=
  builtinOk sg l l.builtins.1 "tp" && builtinOk sg l l.builtins.2.1 "ts" && builtinEvents sg && builtinsRead f0 l

def atomSizes : Atom → Bool
  | .pred _ args => decide (args.length < big)
  | .eq .. => true

def clauseSizes (c : Clause) : Bool :=
  decide (c.guards.length < big) && c.guards.all fun k => decide (k.length < big) && k.all atomSizes

def defSizes : Def → Bool
  | .table _ cols a r => decide (cols.length < big) && clauseSizes a && r.all clauseSizes
  | .lagged _ cols a b c =>
    decide (cols.length < big) && decide (a < big * big) && b.all (fun b => decide (b < big * big)) && clauseSizes c
  | .let_ _ cols c => decide (cols.length < big) && clauseSizes c
  | .agg _ _ _ groups vars c => decide (groups.length < big) && decide (vars.length < big) && clauseSizes c

def relSizes : Rel → Bool
  | .rows w _ => decide (w < big)
  | .test args c => decide (args.length < big) && clauseSizes c
  | .check _ => true

def sizesOk (l : Loaded) : Bool :=
  l.prog.defs.all defSizes && l.rels.all relSizes &&
    decide (l.prog.sections.length < big) &&
    l.prog.sections.all (fun s => decide (s.rules.length < big) && s.rules.all fun r => clauseSizes r.trigger) &&
    decide (l.prog.excuses.length < big) &&
    l.prog.excuses.all (fun cs => decide (cs.length < big) && cs.all clauseSizes)

/-- Each event of the signature in the table of names has, as a relation, the signature's arity, which is the
    number of its declared arguments. -/
def sigArity (sg : Sig) (l : Loaded) : Bool :=
  l.names.zipIdx.all fun (n, p) => match sg.find? n with
    | some (.pred q) => width l.rels p == some q.arity && q.argTtts.length == q.arity
    | _ => true

/-- Each let of the formula has, as a relation, its number of parameters. -/
def letArity (sg : Sig) (f0 : TyFormula) (sf : Load.St) (l : Loaded) (pg : EF.Program) (tnf' : Enf.TNFormula)
    (lf : LFormula TVar) : Bool :=
  let D := StaticCheck.relD sf sg tnf' pg f0
  let cs := Arity.claimsD sg f0 sf l pg tnf' lf D
  (F.letArs f0).all fun (n, k) => cs.lookup (Arity.evNumD sf D n) == some k

/-- The events the driver gives the engine (those of the signature, and `_tp` if the program
    reads it) are tables of the program that no definition writes. -/
def inputsOk (sg : Sig) (l : Loaded) : Bool :=
  l.names.zipIdx.all fun (n, p) =>
    !(Arity.isEvent sg n || (n == "_tp" && l.builtins.2.2)) ||
      ((match l.rels[p]? with | some (.rows _ _) => true | _ => false) && l.prog.defs.all fun d => defName d != p)

/-- Every function the program calls is declared in the signature. -/
def callsOk (sg : Sig) (l : Loaded) : Bool := l.calls.all fun g => (Arity.sigArity sg g).isSome

/-- Every event of the signature that the formula names is in the table of names. -/
def sigNamed (sg : Sig) (f0 : TyFormula) (l : Loaded) : Bool :=
  (fNames f0).all fun e => !Arity.isEvent sg e || decide (e ∈ l.names)

/-- No name of the formula that is not an event of the signature is sanitized into one. -/
def sanApart (sg : Sig) (f0 : TyFormula) : Bool :=
  (fNames f0).all fun e => !Arity.isEvent sg (EF.san e) || Arity.isEvent sg e

end Efc.Sizes
