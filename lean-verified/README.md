# End-to-end verification of EnfFlash

Two libraries, which use the definitions of the engine's proofs (`../lean-rust`, with the
semantics of EF and MFOTL of `../lean`) and the compiler in Lean (`../lean-compiler`):

* `Spec/`: what a human must read: the statements, and the few definitions they need that
  are not already those of the engine or of the paper. Nothing in `Spec/` is a proof.
* `Proof/`: the proofs.

`lake build` builds both, reusing the packages of `../lean-rust` (Mathlib, Aeneas): build
`../lean-rust` first.

## Plan

The goal: for every formula that the compiler accepts, the enforcer that the Rust engine
implements on the program the compiler gives it is sound for the formula.

1. **The program reaches the engine as objects** (done): `Efc.Load` builds the program of
   the engine (`Efc.Core`, the shapes of the engine's types) from the compiled program, and
   `enfflash --core --formula` gets it from the compiler linked into it, with no text in
   between (`../lean-compiler/README.md`).
2. **The engine's assumptions hold for these programs** (in progress): from `Efc.Core.Loaded`, the
   `Setup` of the engine (`lift`), and proofs of `Good`, `WindowsAre` and `ProgramIs` for
   the semantic program that the compiled program denotes. The loader rewrites clauses
   (filter atoms that bind variables become guards, wildcards become fresh variables,
   comparisons become tests, the columns of aggregations are reordered): each rewrite must
   be shown to keep the semantics.
3. **The statement** (`Spec/`): the meaning of the compiler's input (a translation of the
   typed formula into the MFOTL of `../lean/Paper/MFOTL.lean`), the enforcer that the engine
   implements (from `engine.Engine.new`, `react` and `act`), and soundness
   (`Paper.Enforcer.Sound`).
4. **The compiler**: its functions are `partial` and must be made total; then each stage
   is related to the paper's (`../lean/Paper`: let-normal form, `TypeLets`, `Rw`,
   `Generate`, `ConflictCheck`, `DFGCheck`, `Compile`), so that Theorem 4.3
   (`theorem_4_3`) applies, extended to what the compiler does beyond the paper
   (alias-let compression, waves of sections, probe filter lets, validated deferred
   effects, aggregations, table operators, `EVENTUALLY` transparency).

## Done

* `Spec/Lift.lean`: the lift of the compiler's program into the engine's types (what
  `enfflash/src/lean_ffi.rs` does), the setup of the engine's proof for it (`setupOf`), and
  the one assumption on the functions given to the engine (`AggArity`).
* `Efc.Check` (in `../lean-compiler`) decides the conditions; every program the compiler
  gives the engine passes it, or the compiler fails.
* `Proof/Good.lean`: `good`: a program that passes is `Good` once lifted.
* `Proof/Rules.lean`: `windowsAre` and `ruleOk`.

All use only `propext`, `Classical.choice` and `Quot.sound`.

Next: the EF program that the engine runs (`Spec/Readback.lean`): from a program that
passes the check, the EF program of the paper's syntax whose semantics the engine
implements (`ProgramIs` by construction), so that `engine_correct` applies with nothing
assumed but the check. The check already decides what this needs: an order of evaluation
of the definitions and filter lets (computed, then verified), no empty conjunction of
guards, filter lets with variables as parameters, and excuses that read tables and
comparisons only.
