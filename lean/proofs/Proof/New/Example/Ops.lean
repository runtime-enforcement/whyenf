import Proof.New.Example.Eq
import Proof.New.Example.Copy
/-! The compiler's run with its `partial` functions as a parameter (`C.….run_0 ops`). -/
namespace EnfflashVerified.New.Example
open Efc

/-- `while` in pure code. -/
@[reducible] def loop : ForIn Id Lean.Loop Unit := inferInstance

/-- The `partial` functions (and those of Lean's kernel without a definition) that the run reaches. -/
structure Ops where
  tokens : type_of% (@Efc.SigParse.tokens)
  predSigs : type_of% (@Efc.SigParse.predSigs)
  unwords : type_of% (@Efc.Pol.unwords.go)
  convS : type_of% (@Efc.Convert.aux String _)
  ofFormula : type_of% (@Efc.Typing.ofFormula)
  conv : type_of% (@Efc.Convert.aux TVar _)
  convertLets : type_of% (@Efc.convertLets TVar)
  dropParams : type_of% (@Efc.dropDeadParams TVar _)
  dropRen : type_of% (@Efc.dropDeadRen TVar _)
  unrollLet : type_of% (@Efc.unrollLet TVar _)
  simplify : type_of% (@Efc.simplify TVar)
  height : type_of% (@Efc.height TVar)
  aux : type_of% (@Efc.Enf.aux)
  render : type_of% (@Efc.Sexp.render)
  fSexp : type_of% (@Efc.F.toSexp TVar Unit _ _)
  tSexp : type_of% (@Efc.Term.toSexp TVar _)
  acConstr : type_of% (@Efc.Enf.Constr.acSimplify)
  acErr : type_of% (@Efc.Enf.Err.acSimplify)
  notMon : type_of% (@Efc.Enf.notMonitorable.check)
  synthetic : type_of% (@Efc.EF.syntheticDecls)
  loop : ForIn Id Lean.Loop Unit
  fix : type_of% @WellFounded.fix.{1, 1}
  toInt : type_of% @String.toInt?
  nodup : type_of% @Efc.nodupStr
  compress : type_of% @Efc.EF.compressAliasLetsN
  cdgEdges : type_of% @Efc.EF.cdgEdges

def real : Ops where
  loop := loop
  fix := @WellFounded.fix.{1, 1}
  toInt := @String.toInt?
  nodup := @Efc.nodupStr
  compress := @Efc.EF.compressAliasLetsN
  cdgEdges := @Efc.EF.cdgEdges
  tokens := @Efc.SigParse.tokens
  predSigs := @Efc.SigParse.predSigs
  unwords := @Efc.Pol.unwords.go
  convS := @Efc.Convert.aux String _
  ofFormula := @Efc.Typing.ofFormula
  conv := @Efc.Convert.aux TVar _
  convertLets := @Efc.convertLets TVar
  dropParams := @Efc.dropDeadParams TVar _
  dropRen := @Efc.dropDeadRen TVar _
  unrollLet := @Efc.unrollLet TVar _
  simplify := @Efc.simplify TVar
  height := @Efc.height TVar
  aux := @Efc.Enf.aux
  render := @Efc.Sexp.render
  fSexp := @Efc.F.toSexp TVar Unit _ _
  tSexp := @Efc.Term.toSexp TVar _
  acConstr := @Efc.Enf.Constr.acSimplify
  acErr := @Efc.Enf.Err.acSimplify
  notMon := @Efc.Enf.notMonitorable.check
  synthetic := @Efc.EF.syntheticDecls

open Lean Meta Copy
/-- The field for a function. -/
def opNames : List (Name × Name) :=
  [(`Efc.SigParse.tokens, `tokens), (`Efc.SigParse.predSigs, `predSigs), (`Efc.Pol.unwords.go, `unwords),
   (`Efc.Convert.aux, `convS), (`Efc.Typing.ofFormula, `ofFormula), (`Efc.Convert.aux, `conv),
   (`Efc.convertLets, `convertLets), (`Efc.dropDeadParams, `dropParams), (`Efc.dropDeadRen, `dropRen),
   (`Efc.unrollLet, `unrollLet), (`Efc.simplify, `simplify), (`Efc.height, `height), (`Efc.Enf.aux, `aux),
   (`Efc.Sexp.render, `render), (`Efc.F.toSexp, `fSexp), (`Efc.Term.toSexp, `tSexp),
   (`Efc.Enf.Constr.acSimplify, `acConstr), (`Efc.Enf.Err.acSimplify, `acErr),
   (`Efc.Enf.notMonitorable.check, `notMon), (`Efc.EF.syntheticDecls, `synthetic), (`String.toInt?, `toInt),
   (`Efc.nodupStr, `nodup), (`Efc.EF.compressAliasLetsN, `compress), (`Efc.EF.cdgEdges, `cdgEdges)]

def fieldOf (k : Key) : Option (Name × List Nat) :=
  if k.c == ``WellFounded.fix then
    if k.us.all fun u => u.normalize == .succ .zero then some (``Ops.fix, List.range k.args.length) else none
  else if k.c == `Lean.instForInLoopUnitOfMonad then
    if k.args.length == 2 && k.args[0]!.isConstOf ``Id then some (``Ops.loop, []) else none
  else (·, []) <$> if k.c == `Efc.Convert.aux then some (if k.args.head!.isConstOf ``String then ``Ops.convS else ``Ops.conv)
  else (opNames.lookup k.c).map (``Ops ++ ·)

run_meta do
  let (_, s) ← ((copy ⟨``run, [], []⟩).run
    { opaques := .ofList (``WellFounded.fix :: `Lean.instForInLoopUnitOfMonad :: opNames.map (·.1)), field := fieldOf,
      opsType := .const ``Ops [], pre := `EnfflashVerified.New.Example.C, dry := false }).run {}
  unless s.ops.isEmpty do throwError "not in Ops: {s.ops.map (·.2)}"
end EnfflashVerified.New.Example
