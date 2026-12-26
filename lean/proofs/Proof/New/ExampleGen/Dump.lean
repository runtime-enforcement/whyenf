import Proof.New.ExampleGen.Find
/-! Writes the calls that `Find.lean` finds, and the compiler's result, to the file named by `EXAMPLE_CALLS`. -/
open Lean Meta EnfflashVerified.New.Example
open Efc Efc.Enf
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option pp.unicode.fun true
set_option pp.deepTerms true
set_option pp.maxSteps 10000000
set_option pp.fieldNotation false
set_option pp.structureInstances false
run_meta do
  let (c, r) ← discover (.const `EnfflashVerified.New.Example.C.EnfflashVerified.New.Example.run_0 []) 100
  let mut out := ""
  for c in c do
    out := out ++ s!"### {c.op}\n"
    for a in c.args do out := out ++ (← ppExpr a).pretty 200 ++ "\n--\n"
    out := out ++ "=\n" ++ (← ppExpr c.res).pretty 200 ++ "\n"
  out := out ++ "### result\n" ++ (← ppExpr r).pretty 200
  let some file ← IO.getEnv "EXAMPLE_CALLS" | throwError "EXAMPLE_CALLS is not set"
  IO.FS.writeFile file out
