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
2. **The engine's assumptions hold for these programs** (done, see below): from `Efc.Core.Loaded`, the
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

**The engine runs the EF program that it is given** (`engine_runs_its_program`, statement
`EngineRunsItsProgram` in `Spec/Engine.lean`). For every program that passes the check of the
compiler, the engine, started on it, produces exactly the output of the semantics of the EF
program that it reads back as. Nothing about the program is assumed beyond the check. What
remains assumed: the functions behave as the semantics says, with the arities that the
program uses (`Lawful`, `AggArity`); rows are lists of values (`Rowlike`); the steps given
to the engine are well formed (`StepsOk`); and the Rust driver does what `Spec/Lift.lean`
says (copying the objects) and makes new tables.

What a human must read (`Spec/`, about 300 lines):

* `Lift.lean`: the program of the compiler in the engine's types, and the setup of the
  engine's proof for it;
* `Readback.lean`: the EF program, in the paper's syntax, that the engine's program reads
  back as (definitions and filter lets in a verified order of evaluation, then the sections
  of rules, each rule labelled by its number to find its excuse);
* `Engine.lean`: the statement.

The proofs (`Proof/`, about 1,650 lines):

* `Basics`: what the lift keeps; `Passes`: the check, as propositions;
* `Good`, `Rules`: the engine's well-formedness (`Good`, `WindowsAre`, `RuleOk`);
* `Clauses`, `ReadDefs`, `ReadProgram`, `ReadRules`: the readback is the engine's program
  (`ProgramIs`): same definitions, filter lets, excuses and rules, in an order in which each
  reads only earlier ones;
* `Engine`: the theorem, from `engine_correct`.

`Efc.Check` (in `../lean-compiler`) decides the conditions, including what reading back
needs: an order of evaluation (computed, then verified), no empty conjunction of guards,
filter lets with variables as parameters, excuses that read tables and comparisons. All 188
programs pass. All theorems use only `propext`, `Classical.choice` and `Quot.sound`.

Found on the way: the engine's semantics gave excuses no comparisons (25 programs,
`gdpr.mfotl` among them, were not covered by `engine_correct`; fixed in `../lean-rust`), and
the loaders left comparisons out of the readers that `Good` requires (fixed in both).

## Next

The compiler: that the EF program that the engine runs (`readback`) enforces the formula.
Its definitions in the paper's syntax are now the object of the proof, with the semantics of
`Ext`; the steps are to make the compiler's functions total, and relate each stage to the
paper's (Theorem 4.3), extended to what the compiler does beyond the paper.
