/-
  **Does the compiler compute what the example assumes?** (`lean/check-example.sh` runs this file.) The theorem `setting` in
  `Proof/New/Example/Main.lean` assumes 33 equations about the compiler's `partial` functions (`Computed`). This file runs the
  functions, compares the results with the equations, and fails if one is wrong. It also runs the whole compiler, and
  checks that `setting` and `Computed` depend on no other axioms than the three of Lean. A test, not a proof.
-/
import Lean
import Proof.New.Example.Main

namespace EnfflashVerified.New.Example
open Efc Lean Meta Elab Command

deriving instance DecidableEq for Except
instance {α : Type} [DecidableEq α] : DecidableEq (Id α) := inferInstanceAs (DecidableEq α)

run_cmd liftTermElabM do
  let fields := getStructureFields (← getEnv) ``Computed
  let mut wrong := #[]
  for f in fields do
    let .forallE _ _ eq _ := (← getConstInfo (``Computed ++ f)).type | throwError "{f}: no equation"
    unless ← unsafe evalExpr Bool (.const ``Bool []) (← mkDecide eq) do wrong := wrong.push f
  unless wrong.isEmpty do throwError "the compiler's functions give something else than assumed: {wrong}"
  if fields.isEmpty then throwError "no equations"
  unless ← unsafe evalExpr Bool (.const ``Bool []) (← mkDecide (← mkEq (mkConst ``run) (← mkAppOptM ``Except.ok
    #[mkConst ``String, none, mkConst ``program]))) do throwError "the compiler gives another program than assumed"
  let axioms ← collectAxioms ``setting
  for a in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "setting depends on {a}"
  logInfo m!"{fields.size} equations of the example hold in a run; the compiler gives the program of the example"

end EnfflashVerified.New.Example
