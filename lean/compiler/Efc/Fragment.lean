import Efc.Extra
import Efc.StaticCheck
import Efc.Never
import Efc.RunCheck
import Efc.NameCheck
import Efc.Check
import Efc.Arity
import Efc.Sizes

/-! # The verified fragment

`inFragment sg f0 py tnf`: the typed formula `f0`, with the signature `sg`, the functions `py`
and the enforcement result `tnf`, compiles and loads (`build`), and passes every check the
proof needs (`checks`). The end theorem (`../proofs/Spec/Final.lean`) has it as its only
hypothesis on the compiler's side. -/

namespace Efc.Fragment

/-- What the compiler makes of the formula. -/
structure Out where
  lf : LFormula TVar
  pg : EF.Program
  tnf' : Enf.TNFormula
  l : Core.Loaded
  sf : Load.St

/-- Compile and load. -/
def build (fixSince : Bool) (sg : Sig) (f0 : TyFormula) (py : Option String) (tnf : Enf.TNFormula) : Except String Out := do
  let lf ← lformulaChecked fixSince false f0 (sg.usedNames f0)
  let pg ← EF.compileFront sg py lf tnf
  let tnf' ← EF.revalidate sg tnf true
  let (l, sf) ← (Load.loadGo pg).run {}
  let _ ← Load.load pg
  pure ⟨lf, pg, tnf', l, sf⟩

/-- The checks, by name. -/
def checks (fixSince : Bool) (sg : Sig) (f0 : TyFormula) (tnf : Enf.TNFormula) (o : Out) : List (String × Bool) :=
  [ ("the formula is closed and its intervals are in seconds", (fv f0).isEmpty && F.secsOk f0),
    ("the formula's names are not those of obligations nor _pos versions", EF.evsApart f0 tnf && EF.posApart f0 o.tnf'),
    ("the enforcement has a main replay", tnf.mainReplay.isSome),
    ("the raised lets have no type and no free variable", EF.extraOk o.lf o.tnf'),
    -- fails only on sizes: `Checks.front_check5`
    ("the program has too many functions, names or variables, or too large intervals, for the engine", StaticCheck.staticOk o.sf o.l o.pg sg o.tnf' o.lf f0 fixSince),
    ("the names of the formula are numbered apart and plain",
      NameCheck.nameOk o.sf o.l sg o.pg o.lf f0 tnf o.tnf' (frontNames false f0 (sg.usedNames f0)) fixSince),
    ("an obligation never raised has no rule and no number in use", Never.neverOk o.sf o.l sg o.tnf'),
    ("every relation has a name", RunCheck.namesOk o.l),
    ("_tp is unary", RunCheck.tpArOk o.l),
    ("every check has its test", RunCheck.checksOk o.l),
    ("the comparisons have their relations", RunCheck.cmpsOk o.sf o.l),
    ("_tp is the engine's", RunCheck.tpOk o.sf o.l o.tnf'),
    (Arity.orSize (Arity.ok sg f0 o.sf o.l o.pg o.tnf' o.lf) (Arity.fewNames sg f0 o.sf o.pg o.tnf')
        "each name of the program has one arity", Arity.ok sg f0 o.sf o.l o.pg o.tnf' o.lf),
    (Arity.orSize (Arity.ownOk sg f0 o.sf o.l o.pg o.tnf' o.lf) (Arity.fewNames sg f0 o.sf o.pg o.tnf')
        "no name of the program is an event of the signature", Arity.ownOk sg f0 o.sf o.l o.pg o.tnf' o.lf),
    ("no strict function of the signature is without arguments",
      sg.all fun (_, e) => match e with | .func fn => !(fn.strict && fn.arity == 0) | _ => true),
    ("the program's names are distinct", Arity.namesApart o.sf),
    ("the policy's events of the signature keep their names", Arity.namesKept sg f0),
    ("rules cause causable events or obligations and suppress suppressable events",
      Arity.effectsOk sg o.l),
    ("no let and no event of the signature has an obligation's name",
      Arity.internalOk sg f0 o.sf o.l o.pg o.tnf' o.lf),
    ("no name of the formula is an obligation's", Sizes.noOblNames f0),
    ("tp and ts are unary events of the signature, which the program reads if the formula names them",
      Sizes.builtinsOk sg f0 o.l),
    ("the program's lists and numbers fit the engine's types", Sizes.sizesOk o.l),
    ("the signature's events have their arities", Sizes.sigArity sg o.l),
    ("the formula's lets have their arities", Sizes.letArity sg f0 o.sf o.l o.pg o.tnf' o.lf),
    ("the input's events are tables no definition writes", Sizes.inputsOk sg o.l),
    ("the program calls only functions of the signature", Sizes.callsOk sg o.l),
    ("every number of a function is in the table of functions", RunCheck.callNumsOk o.l),
    ((RunCheck.badCall sg o.l).getD "", RunCheck.callArOk sg o.l),
    ("the formula's events of the signature are in the table of names", Sizes.sigNamed sg f0 o.l),
    ("no other name of the formula is sanitized into an event of the signature", Sizes.sanApart sg f0),
    ("each function and operator has one arity", Arity.fnOk sg f0 o.sf o.l),
    ("the formula's functions and operators are known", Arity.usesOk sg f0 o.sf o.l),
    ("the engine's checks", Check.ok o.l && Check.flowOk o.l (Check.stableOf sg o.l) &&
      Check.meaningOk o.l && Check.ruleOk o.l) ]

/-- **The formula is in the verified fragment.** -/
def inFragment (fixSince : Bool) (sg : Sig) (f0 : TyFormula) (py : Option String) (tnf : Enf.TNFormula) : Bool :=
  match build fixSince sg f0 py tnf with
  | .ok o => (checks fixSince sg f0 tnf o).all (·.2)
  | .error _ => false

/-- Why not, if not. -/
def why (fixSince : Bool) (sg : Sig) (f0 : TyFormula) (py : Option String) (tnf : Enf.TNFormula) : Option String :=
  match build fixSince sg f0 py tnf with
  | .ok o => ((checks fixSince sg f0 tnf o).find? (!·.2)).map (·.1)
  | .error e => some e

end Efc.Fragment
