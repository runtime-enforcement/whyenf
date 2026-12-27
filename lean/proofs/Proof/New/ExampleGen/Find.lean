import Proof.New.Example.Tables
import Proof.New.ExampleGen.Quote
import Proof.New.ExampleGen.Eval
/-! Finds the calls of the `partial` functions in the run: evaluate, see where the kernel stops, run that call, go on. -/
open Lean Meta
namespace EnfflashVerified.New.Example

instance {α : Type} [ToExpr α] : ToExpr (Id α) := inferInstanceAs (ToExpr α)

/-- The arguments of each function of `Ops`, without types and instances: how many of those come first, and how many. -/
def arity : List (Name × Nat × Nat) := [(`tokens, 0, 3), (`predSigs, 0, 3), (`unwords, 0, 2), (`convS, 2, 2), (`ofFormula, 0, 4),
  (`conv, 2, 2), (`convertLets, 1, 3), (`dropParams, 2, 2), (`dropRen, 2, 2), (`unrollLet, 2, 4), (`simplify, 1, 1), (`height, 1, 1),
  (`aux, 0, 5), (`render, 0, 1), (`fSexp, 4, 1), (`tSexp, 2, 1), (`acConstr, 0, 1), (`acErr, 0, 1), (`notMon, 0, 1),
  (`synthetic, 0, 2), (`toInt, 0, 1), (`nodup, 0, 1), (`compress, 0, 2), (`cdgEdges, 0, 2)]

structure Call where
  op : Name
  fn : Expr
  args : Array Expr
  res : Expr

/-! The total functions of `Ops`, closed, so that the evaluation stops at them (only for the search). -/
opaque D.toInt : type_of% real.toInt := real.toInt
opaque D.synthetic : type_of% real.synthetic := real.synthetic
opaque D.cdgEdges : type_of% real.cdgEdges := real.cdgEdges
opaque D.unwords : type_of% @real.unwords := @real.unwords
opaque D.convS : type_of% @real.convS := @real.convS
opaque D.ofFormula : type_of% @real.ofFormula := @real.ofFormula
opaque D.conv : type_of% @real.conv := @real.conv
opaque D.convertLets : type_of% @real.convertLets := @real.convertLets
opaque D.dropParams : type_of% @real.dropParams := @real.dropParams
opaque D.dropRen : type_of% @real.dropRen := @real.dropRen
opaque D.unrollLet : type_of% @real.unrollLet := @real.unrollLet
opaque D.simplify : type_of% @real.simplify := @real.simplify
opaque D.height : type_of% @real.height := @real.height
opaque D.aux : type_of% @real.aux := @real.aux
opaque D.render : type_of% @real.render := @real.render
opaque D.fSexp : type_of% @real.fSexp := @real.fSexp
opaque D.tSexp : type_of% @real.tSexp := @real.tSexp
opaque D.acConstr : type_of% @real.acConstr := @real.acConstr
opaque D.acErr : type_of% @real.acErr := @real.acErr
opaque D.notMon : type_of% @real.notMon := @real.notMon

def tabNames : Array Name := #[``tab1, ``tab2, ``tab3, ``tab4, ``tab5]

/-- The functions of `real`, with the results of `calls`. -/
def table (calls : Array Call) : MetaM Expr := do
  let some (.defnInfo d) := (← getEnv).find? ``real | throwError "real"
  let fields := getStructureFields (← getEnv) ``Ops
  let mut as := d.value.getAppArgs
  for i in [0:fields.size] do
    let f := fields[i]!
    let o := `EnfflashVerified.New.Example.D ++ f
    if (← getEnv).contains o then as := as.set! i (.const o [])
    if f == `nodup then
      as := as.set! i (← withLocalDeclD `l (mkApp (.const ``List [0]) (.const ``String [])) fun l => do
        mkLambdaFVars #[l] (← mkDecide (← mkAppM ``List.Nodup #[l])))
    else if f == `fix then as := as.set! i (.const ``fixS [])
    else if f == `loop then as := as.set! i (.const ``loopS [])
    else if f == `compress then as := as.set! i (.const ``compressL [])
    else for c in calls do
      if c.op == f then
        as := as.set! i (← mkAppM tabNames[c.args.size - 1]! (c.args ++ #[c.res, as[i]!]))
  return mkAppN d.value.getAppFn as

unsafe def runExprU (e : Expr) : MetaM Expr := do
  evalExpr Expr (.const ``Expr []) (← mkAppM ``toExpr #[e])
@[implemented_by runExprU] opaque runExpr (e : Expr) : MetaM Expr

def discover (runE : Expr) (max : Nat) : MetaM (Array Call × Expr) := do
  let mut calls : Array Call := #[]
  for _ in [0:max] do
    let t0 ← IO.monoMsNow
    let tbl ← table calls
    let e := mkApp runE tbl
    let fail {α : Type} : MetaM α := do
      let tr ← Copy.trail e
      for x in tr.toList.drop (tr.size - 12) do
        IO.println s!"-- {((← ppExpr (x.replace fun y => if y == tbl then some (mkConst `ops) else none)).pretty.take 700).copy}"
      throwError "stuck"
    let mut s := e
    match ← (Copy.norm e).run with
    | .ok r => return (calls, r)
    | .error s' => s := s'
    let mut new : Option Call := none
    repeat
      let .const c us := s.getAppFn | fail
      let a := s.getAppArgs
      let some f := if (`EnfflashVerified.New.Example.D).isPrefixOf c then some c.getString!.toName else
        ((fieldOf ⟨c, us, a.toList⟩).map fun n => n.1.getString!.toName) | fail
      let some (_, k, n) := arity.find? (·.1 == f) | throwError "?"
      let k := if (`EnfflashVerified.New.Example.D).isPrefixOf c then 0 else k   -- these are closed
      let fn := mkAppN (.const c us) (a.extract 0 k)
      match ← ((a.extract k (k + n)).mapM Copy.norm).run with
      | .error s' => s := s'
      | .ok args =>
        if calls.any fun c => c.op == f && c.args == args then throwError "again {f}"
        new := some ⟨f, fn, args, ← runExpr (mkAppN fn args)⟩
        break
    let some c := new | fail
    IO.println s!"{calls.size + 1} {c.op}, {(← IO.monoMsNow) - t0} ms"
    (← IO.getStdout).flush
    calls := calls.push c
  throwError "more than {max} calls"
end EnfflashVerified.New.Example
