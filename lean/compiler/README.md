# The compiler of EnfFlash, in Lean

This directory rewrites the OCaml compiler (`src`, `MFOTL`, `bin/enfflash.ml` at the tag
`before-cleanup` and on the branch `enfflash`; removed from this branch since),
which translates MFOTL policies to EF programs, in Lean. It is now the only compiler. The aim is a compiler whose output
the verified engine (`../engine`) runs, and whose correctness can be proved against the
paper's compilation (`../paper`, Theorem 4.3).

Its code that no theorem covers, such as the parsers, is not here but in `../trusted/Program/Compiler`
(see `../trusted/README.md`).

The port follows the OCaml code stage by stage. Each stage prints its result as the
OCaml one does with `sexp_of` (`Efc/Sexp.lean`), and `ENFFLASH_DUMP=<stage>` makes the
OCaml compiler print the same stage and stop, so that both can be compared on all the
formulas of the repository and of the benchmarks. The comparisons below were made at the
tag `before-cleanup`, where the scripts that ran them (`test/compare.sh`, `test/graphs.sh`,
`test/pairs.py`, `test/core.sh`, `tests/core_objects.py`) still are; the OCaml files named in
the table are there too. The old tools' outputs that the tests still use are stored in
`../../tests/reference/` (`tests/reference.py check`).

## Status

| Stage | OCaml | Lean | Compared |
|---|---|---|---|
| Lexing and parsing formulas | `formula_lexer.mll`, `formula_parser.mly`, `sformula.ml` | `../trusted/Program/Compiler/Lexer.lean`, `Parser.lean` and `Syntax.lean`, `../trusted/Program/Compiler/EfSignature.lean` | identical on the 310 formulas that parse; the 22 others fail in both |
| Desugaring (`Formula.init`, `ac_simplify`) | `formula.ml`, `MFOTL/MFOTL.ml`, `src/term.ml` | `../trusted/Program/Compiler/Formula.lean`, `Efc/Formula.lean` | identical on the 310 |
| Alpha-conversion (`convert_vars`) | `MFOTL/MFOTL.ml` | `Efc/Convert.lean` | identical on the 310 |
| Signatures | `other_lexer.mll`, `other_parser.ml`, `sig.ml`, `funcs.ml` | `../trusted/Program/Compiler/Signature.lean`, `Efc/Sig.lean` | through typing |
| Typing (`Tyformula.of_formula'`) | `tyformula.ml`, `tterm.ml`, `MFOTL/ctxt.ml` | `Efc/Typing.lean` | identical on the 238 formulas that type; the 94 others fail in both |
| Normalisation (`Lformula.make`: `push_negs` … `pull_lets`) | `lformula.ml`, `MFOTL/MFOTL.ml` | `Efc/Normalize.lean` | identical on the 231 formulas that normalise (238 with `-fix-since`; the others fail in both) |
| Enforceability (`Enforceability.enforce`) | `enforceability.ml`, `nformula.ml`, `verdict.ml` | `Efc/Enforce.lean` | identical on the 195 enforceable formulas (200 with `-fix-since`); the others fail in both. Error messages, and the table-guard warnings, are not ported yet: the dump shows only the structure of errors |
| Extraction (`Extraction.extract`), with the event dependency graph, the SMT incompatibility check and the data-flow check | `extraction.ml`, `tnformula.ml`, `edg.ml`, `splitting.ml`, `graph_util.ml`, `smt_check.ml`, `dataflow.ml` | `Efc/Extract.lean` | identical on the 188 formulas that extract (193 with `-fix-since`); the 7 others are rejected by both, 2 by the SMT check and 5 by the data-flow check |
| Graphs and complexity report (`-edg-dot`, `-edg-dir`, `-complexity`, `-drop-monotone-deps`): the event dependency graph, the rule dependency graph, the waves of sections, and the definitions the complexity estimate mentions | `edg.ml`, `graph_util.ml`, `enfflash.ml` (`build_rdg`, `rdg_export`, `waves_dot`, `relevant_definitions_to_string`), `compiler.ml` (`edg_dot`, `edg_dir`, `compute_sections`), `splitting.ml` (`build_cdg`), `MFOTL.ml` (`non_monotone_predicates`) | `Efc/Graphs.lean`, `Efc/Compile.lean` | identical on the 188 formulas, with and without `-drop-monotone-deps`, but for the order of the SCC clusters in `edg.dot` and `rdg.dot` (`test/graphs.sh`) |
| Loading: the program of the engine, with numbers for names (`Efc.Core`, same shapes as the Rust engine's types), from the compiled program | `enfflash/src/core_engine.rs` at `before-cleanup` (`Loader`, `CoreEngine::new`) | `Efc/Loaded.lean`, `Efc/Load.lean` | was the same as the Rust driver's on all 188 programs, floats aside (`test/core.sh`, removed with the `.ef` input after the tag `before-cleanup`; `efc dump-core` stays) |
| Compilation to EF (`Compiler.compile`), with the alias-let compression, the evaluation sections and the complexity estimate, and the `.ef` text | `compiler.ml`, `enfflash.ml`, `complexity.ml`, `splitting.ml`, `graph_util.ml` | `Efc/Compile.lean` | the `.ef` programs are byte-identical on all 188 formulas that extract (193 with `-fix-since`), including the 19 with a Python functions file |

The lexer works on bytes and takes the longest match, the first rule winning ties, as
ocamllex does; the parser resolves the conflicts of the grammar by the precedences of its
tokens, as Menhir does. Floats print as Sexplib prints them (`%.15G`, else `%.17G`),
computed exactly from their bits (`Efc/FloatFmt.lean`).

## Building and testing

`lake build` (Lean 4.31, no Mathlib) builds `.lake/build/bin/efc`.
`efc dump-STAGE FILE` prints a stage, as `ENFFLASH_DUMP=STAGE enfflash.exe -formula FILE`
did; `test/compare.sh STAGE` (at `before-cleanup`) compared both on all formulas, with their
signatures (`test/pairs.py`; stages: `sformula`, `formula`, `convert`, `typed`, `lformula`, `nformula`, `tnformula`, `ef` (the `.ef` program), and
`prepull`, the formula before `pull_lets`, after the first `PREPULL_N` passes). Extra OCaml
flags go in `OCAML_FLAGS`; for `-fix-since`, also set `EFC_FIX_SINCE=1` for the Lean side:
`OCAML_FLAGS=-fix-since EFC_FIX_SINCE=1 test/compare.sh lformula`.
`compare.sh` also compares, apart, the three miniTwitter GDPR policies (examples/paper_gdpr and
the two copies next to the repository, where they exist) with `-fix-since`.
`test/fragment.sh` counts the compiled programs in the verified fragment (`efc in-fragment`),
on the policies and signatures stored in `../../tests/reference/sweep.jsonl` (the list that
`test/pairs.py` gave, the GDPR policy with `-fix-since`); now: yes=145, no=2.
`test/imp/run.sh` and `test/until/run.sh` check two fixed soundness bugs with `efc dump-ef`.

`efc dump-ef FILE SIG [PY]` prints the `.ef` program that `enfflash.exe -sig SIG -formula FILE
-func PY` compiled (identical on all programs but the two known `nokia del-1-2` ones). For the
`ef` stage the OCaml compiler loads the Python file (pyml): run `compare.sh` without linuxbrew
on the `PATH`, and, if the system's numpy and scipy do not fit together, with stub `numpy`,
`scipy` and `sklearn` packages first on `PYTHONPATH` (only the text of the file matters for
compiling).

**The engine gets its program as bytes.** `../trusted/Program/Compiler/FFI.lean` exports `efc_compile_bytes`, which
gives one block of bytes: the program of the engine and its tables (`Encode.checked`, in the
layout of `Bytes.lean`, there and in `Efc/`), then the Python functions, then the types of the functions, the
events and the table functions' columns (`Blocks.lean`, there), which enfflash uses to convert values
to the declared types, and to stop with a message on a value of another type, outside the theorem. When the policy is refused,
`Efc/Explain.lean` says which part is wrong: it runs the front stages again (the signature, the
formula's text, the formula against the signature, whether EnfFlash finds a way to enforce it), and says "not in the verified
fragment" only of a policy that passes them all. It changes only the message; no theorem uses it. `lake build
TrustedProgram:static Efc:static TrustedSyntax:static` builds the libraries; `enfflash` built with `EFC_LEAN=<this directory>
cargo build --release` links them, and `enfflash --formula F --sig S [--func PY]
[--fix-since]` compiles `F`; `enfflash/core/src/load.rs`, which Aeneas translates, reads the
program and the tables back into the engine's types, and `../proofs` proves that it gives
what `Encode` wrote (`load_encode`), so the hand-over is not trusted (`lean/trusted/Program/Rust/lean_ffi.rs`
only passes the strings in and the bytes out). `Encode.checked` refuses what the engine cannot
hold: integer constants beyond 64 bits, functions, aggregations or events with `2³²` arguments
or more, and blocks of `2³²` bytes or more. No `.ef` text is written or parsed, and floats keep
all their bits.
`test/core.sh` (removed after the tag `before-cleanup`) checked that the three ways to build the program of the engine agree
(the Rust driver from the `.ef` text, `efc dump-core`, and the objects), and
`tests/core_objects.py` (also removed) that the engine on the objects enforces as the default engine on
the `.ef` of the OCaml compiler (62 tests agree).

**The engine's assumptions are checked.** Before the engine gets a program,
`Efc/Check.lean` checks what the proof of the engine assumes of it (`Good`, `WindowsAre`
and `RuleOk` in `../engine`): the numbers fit, filter lets read only earlier relations,
each relation is defined once, readers are complete, definitions read only earlier ones
(lagged tables aside), the columns and clauses are well formed, and rules cause events.
`efc_compile` and `efc dump-core` fail on a program that does not pass. All 188 programs
pass; `../proofs` proves that the engine then runs the EF program that its program
reads back as (`engine_runs_its_program`).

`efc complexity FILE SIG [PY]`, `efc edg-dot FILE SIG OUT.dot` and `efc edg-dir FILE SIG DIR
[PY]` give the outputs of `-complexity`, `-edg-dot` and `-edg-dir`; `EFC_DROP_MONOTONE=1`
stands for `-drop-monotone-deps`; `edg-dir` writes the graphs only (no longer the `.ef`
program). `test/graphs.sh` (at `before-cleanup`) compared the three with OCaml on all
formulas (`OCAML_FLAGS=-drop-monotone-deps EFC_DROP_MONOTONE=1` for that option); it
replaces Graphviz by commands that do nothing, as drawing every graph takes long.

The functions use `partial` for now; proofs about them will need total versions. Total so
far: `pastUnder`, `filterOf`, `termToEf`, and the clause translation of `Load` (`term`,
`filter`, `atom`, `conjunction(s)`, `guardFilterVariables`, `clause`, without loops), whose
output is unchanged on all test programs.

Where the OCaml code raises an exception (a missing match case, `List.zip_exn`, …), the
Lean code returns an error. The known differences in behaviour:

- the SMT check sends its queries, in SMT-LIB, to the `z3` executable (one process per
  solution) instead of using the Z3 OCaml bindings; it must be on the `PATH`. Real
  constants are the exact value of the decimal that Sexplib prints for the float. An
  aggregation over a table operator (`Top`) inside a trigger, which makes the OCaml
  encoder fail, becomes a fresh boolean;
- error messages are not ported: a rejected formula gives one line saying at which stage.
  The table-guard warnings are (`Efc/TableGuards.lean`, printed by `compileExportWith`, not
  by `efc`): the tables that a trigger of the enforceability result uses as a guard, if
  that result comes from the pass with tables allowed (its `mainReplay`), and that the
  program's complexity counts. The OCaml records instead each table that it pulls as a
  guard in that pass, also on branches it drops, and keeps those its complexity counts.
  The tables and their bodies are the same on all 140 sweep policies that both compile
  and the tool runs here, and minitwit_gdpr has as many (`tests/table_guards.py`);
- `Graph_util.Graph.to_dot` lists the SCC clusters of `edg.dot` and `rdg.dot` in the
  order of a Base hash table; `efc` lists them by number. The graphs are the same;
- the compiler's typed formula `Tnformula.formula`, which nothing reads, is not built.
- trigger filters (`filterOf`, now total) are checked by `filterWeaker`: an operator that
  `filterOf` does not translate exactly (a quantifier, a temporal operator) must be where the
  translation is weaker than the trigger, else the formula is rejected. No test program is
  rejected (`efc dump-filterstats` shows where these operators are);
- the tables of held events (`heldOf`), which excuse a deadline, take the past-only
  formula from `pastUnder`, which implies its argument, instead of `make_past_only true`,
  which does not always (the left side of `SINCE` flips its polarity; `EVENTUALLY` and
  `ALWAYS` with `0` in their interval become their argument). The two agree on every
  formula the compilers accept so far (the `.ef` of all 332 test programs is unchanged): a
  future operator under a held event makes the formula unenforceable. `make_past_only`
  stays as it is for the lets, where it stands for what is known at the time-point.

## Fixed: suppressing `until`

To make `g U_I h` false with `0 ∈ I`, both compilers made `g ∧ h` false at the current
time-point. That is not enough: `g U_I h` also holds if `g` holds now and `h` at a later
time-point within `I`. For `□ ∀x. A(x) → ¬(A(x) U[0,20] D(x))` (`test/until/`), the program
suppressed `D(x)` only at a time-point with `A(x)`, and the trace `@0 A(1); @1 D(1);` went
through unchanged although it violates the formula. Both compilers now make `g ∨ h` false
(`¬g ∧ ¬h` at `i` excludes every `j`), which refuses that formula and suppresses both `B(x)`
and `D(x)` for `¬(B(x) U[0,20] D(x))`. No program of the tests changes. Found while stating
the correctness of the compiler for MFOTL with `until` (`../proofs/Spec/MFOTL.lean`).

## Fixed: suppressing an implication

To make `f → g` false, both compilers enforced one side under a filter on the other: cause
`f` where `g` is false (side `L`), or suppress `g` where `f` holds (side `R`), or either
(no side). That is unsound: where `g` holds (or `f` fails) and cannot be changed, `f → g`
stays true. For `□ ¬((A() → B()) U[1,5] C())` with `B` and `C` observable (`test/imp/`), the
program was the single rule `+A() if !B()`, and the trace `@0 B(); @2 B() C();` went through
unchanged although it violates the formula. Normalization pushes negations through
implications, so the case arises only under a temporal operator whose negation stays, such as
`until`. Both compilers now make `f` true and `g` false, as they do for `¬f ∨ g`; that
formula is refused, and with `B` suppressable the program causes `A()` and suppresses `B()`.
No program of the tests changes. Found while designing the check of the compiler's
derivations (C3, `../proofs/README.md`).

## Fixed: chains of `NEXT`

A caused chain `○_{I₁} … ○_{Iₙ} φ` (n ≥ 2) became the effects of `φ` n time-points later
(`[next n]`) when every interval was unbounded, but holds then only if each gap is in its
interval: `NEXT[0,*) NEXT[5,*) B(1)` caused `B(1)` two time-points later even if the second
came less than 5 seconds after the first. Such a chain is now enforced only if every interval
is `[0,∞)` (the OCaml compiler, `src/enforceability.ml`, has the same check: not changed
there). A caused `NEXT` also needs a clause. The `.ef` of all 332 test programs is unchanged.

## Fixed: deadlines of unbounded `EVENTUALLY`

`◇_[a,∞) φ` is enforced at the deadline `τᵢ + b` (`-b`, by default 0), so `[a, ∞)` became
`[a, b]`, empty when `b < a`: `EVENTUALLY[10,*) B(1)` gave `+B(1) [delay 0]`, which causes
`B(1)` at once although the formula wants it 10 seconds later or more. `setB` now gives
`[a, a]` when `b < a`, so the deadline is in the interval (`[delay 10]`). The OCaml compiler
(`set_b` in `src/enforceability.ml`) has the same bug: not changed there. The `.ef` of all 332
test programs is unchanged.

## Fixed: the simplifier

Proving that `acSimplify` keeps the meaning of formulas (`acSimplify_sound`,
`../proofs/Proof/Compiler/AcSimp3.lean`) found five unsound rewrites, fixed in both
compilers where they exist there (`MFOTL/MFOTL.ml`); the `.ef` of all 332 test programs is
unchanged:

- `⊥ S_I g` and `⊥ U_I g` became `⊥`, but they hold where `g` does if `0 ∈ I`: they now
  become `g` then, and `⊥` otherwise;
- the subsumption step removed every conjunct of which another conjunct's disjuncts are a
  part, so that of two equal ones (up to order) both went; it now removes one only if the
  other comes before it in the order of (number of parts, position), which is well founded;
- the simplifier looked through `pred'` (a let used as an event) to the let's body. This
  was made `unpr'` = the formula itself for a while, but the minitwit GDPR policies (231 lets,
  many defined as `⊥` or `⊤`, compiled with `-fix-since`) then became unenforceable, so the
  look-through is back in both compilers. It is sound where the trace has no event of the
  let's name. The proof does not need it: `plain` formulas (the ones `acSimplify_sound` is
  about) now exclude `pred'`, and the verified fragment refuses `pred'` before `pullLets`
  anyway;
- equality of constants took `0.0` and `-0.0` as equal (and `NaN` as unequal to itself):
  floats now compare by their bits;
- `Span.isZero` of minutes and hours with an offset (`u*60 + o`) looked at `u` only; it now
  converts to seconds.

The simplifier is now total (mutual structural recursion), and the steps of its
`and`/`or` case have names (`andStep`, `disjunctsOf`, `finishAnd`, and their duals) so that
the proof can refer to them.

## Restricted: what `replay` accepts

`replay`, which rebuilds the clauses of a derivation for the proof (C3), now refuses two
derivations that no formula of the benchmarks uses (the `.ef` of all 332 test programs is
unchanged), so the compiler fails on them instead:

- causing `FORALL x. g` directly (normalization makes it `NOT EXISTS x. NOT g`, a let);
- pulling the guard of a variable out of a trigger that has a quantifier (`quantStep`,
  checked at each variable): pulling a guard out of `EXISTS y. f` makes `y` free in the
  trigger, which is sound only if no other variable of the clause is named `y`.

`Trigger.dedup` drops a list of guards for one that subsumes it if that one is shorter, or as
long and earlier (it was: shorter or earlier), so that a list that holds always keeps one
that holds; `Term.subst` is total.

`replay` also checks the held let of a deferred effect (`heldOk`): the excuse of an
`EVENTUALLY` (or of a suppressed `ALWAYS`) must name a held let among those made so far
(`Ctx.held`, passed to `replay` from the state of `types`), with the body, parameters, window
and trigger that `heldOf` makes for the formula (`heldSpec`, the pure part of `heldOf`). No
output changes.

## Removed: excusing a deferred obligation by a `once` table

A deferred rule causing the obligation `Cau_T(args)` of a let `T` realized by a `once` table
(no remove clause) was excused when `T(args)` held at the deadline. A table read at the
deadline, between time-points, may hold a row added before the interval of the deadline: with
`EVENTUALLY[5,10] T(x)` and no time-point in `[τ+5, τ+10]`, a row of `T` from before excused the
duty, and the formula failed. Both compilers now leave such rules as they are (no test program
has one; the 332 `.ef` are unchanged). The guard `¬T(args)` of a rule that causes `Cau_T(args)`
at once stays: if `T(args)` already holds, the obligation is not needed (the logic's `letC`).
(On the `enfflash` branch, the OCaml compiler adds `¬T(args)` to the trigger of deferred
obligations too, which is unsound when the interval does not contain 0.)

## Removed: retyping `0` in the arguments of rules

The OCaml compiler's `fix_rule_defaults` turns a literal `0` argument of a rule into `""` or
`0.0` when the event declares a string or float there. Dummies are typed already
(`dummyForVar`), so a `0` reaches such an argument only through an ill-typed constant (`false`
is `0`): there the engine would emit an event that the formula does not say. The Lean compiler
no longer does it (the 332 `.ef` are unchanged).

## Added checks: rules in sections

`compile` fails if a rule is in no section (`sectionsCover`), and the loader fails on a section
that names a rule that does not exist: the proof needs every rule run by the engine. No test
program fails either.

## Added checks: excuses and tables

The check requires that excuses have no empty conjunction of guards (as the other clauses),
and the loader fails on a table whose name has the column order of an aggregation: so the rows
of a held table read by an excuse are those the table holds, in the same order. The loader also
fails on an excuse with a variable (other than `_held`) that the rule's trigger does not bind:
such a variable would be bound by the held table's row, so the excuse would hold for some value
of it rather than for the duty's. The check also requires that rules write events: relations
that no definition or test defines and that are not checks (so that what a rule does is read
by the formula as such), and the loader fails on a rule that is in no section (it would never
run). After loading an excuse, the loader numbers its variables explicitly (they have numbers
already, so nothing is renumbered: this makes the fact easy to prove). No test program fails either.

## Added checks: names of obligations

`compile` fails if an event of the signature or a let has, sanitized, a name that starts with
`Cau_` or `Sup_` (`reservedOk`): the obligation events of the lets have such names, and a user
event `Cau_x` was silently merged with the obligation of the let `x` (`syntheticDecls` declares
a synthetic event only if no event has its name). It also fails if a trigger of a clause of the
formula reads such a name (`triggersReservedOk`, on the first `mainCount` clauses of the
extracted formula; the clauses of the lets read their own obligation, as a guard). The proof
needs both: the structure of the proof adds virtual obligation events, which triggers must not
see. It also fails if an argument of a held let is a variable named `_held` or `_start`
(`heldArgsOk`): the validation filter adds variables of these names, and the excuse must
depend only on the variables the trigger binds. The loader also checks, by number, that each
variable of an excuse (other than `_held`) is one of the first conjunction of guards of the
loaded trigger (`firstNums`), which the proof reads back as the variables the trigger binds.
`compile` fails, too, if a clause causes now an event named `Cau_…` that is not the obligation
`Cau_x` of a let `x` (`oblEffectsOk`): the guard `¬x(…)` that `guardObligation` adds to such
a rule is sound because the obligation holds where `x` does. Finally, no variable of a clause's
trigger or effects may be named `_start` (`startFree`): a rule with a marked held excuse binds
`_start` to the time-point (`_tp(_start)`). `replay`'s check of a held let (`heldOk`) also
requires the formula under the deferred effect to name no obligation (`EF.reservedName`, in
the new `Efc/Names.lean` with `san` and the prefix helpers): its excuse is read on the structure
with virtual obligation events.
No test program changes.

## The check: termination of `fixpoint` sections, finitely many values

`Check.flowOk l stable` (run by `Check.run` with the functions declared strict in the
signature, `Check.stableOf`) is the data-flow check of the compiler done again on the
program: values flow from the positions (relation, column) of guards to the arguments of
effects and the columns of lets, aggregations and tables (the rows a table adds now); a flow through a function that is not
stable, or through an aggregation, may make new values. The check computes levels of the
positions and verifies that they do not decrease along a flow and increase along one that
makes new values, so that no cycle makes new values. Guards must read relations of rows, and
The guards of all rules (not only those of `fixpoint` sections) read relations of rows. A
clause without guards gives its effects and its filter no variables, and aggregations have
guards. These conditions hold in every section, not only the `fixpoint` ones: a `once`
section then also makes finitely many values, which the proof that every time-point has
finitely many values uses. All programs pass. The termination proof under these conditions is
`lean/proofs/Proof/Ends.lean` (`section_ends`).

## The check: what the definitions mean

`Check.meaningConds` asks that each conjunction of guards of a let, table or lagged table bind
its columns and the variables of its filter (a clause without guards has neither), and that
each conjunction of guards of a filter let bind, with its parameters, the variables of its
filter, and that each conjunction of guards of an aggregation bind the variables of its
filter. Then each definition means a formula over its columns
(`../proofs/Proof/Meaning.lean`, `Proof/FormMean.lean`). All 188 programs that pass the
other conditions pass these.

## The check: the rules hold

`Check.ruleConds` asks that no relation be both caused and suppressed, and that no rule of a
later section (nor, in a `once` section, the rule itself or one after it) take effect at once
by causing a relation that a rule's trigger reads positively, or by suppressing one that it
reads negatively. Polarities follow the definitions (`readsPN`): a table grows with what it
adds and shrinks with what it removes, an aggregation may change either way. Without
polarities, `examples/tests/25_since_cau.mfotl` would fail: its `fixpoint` section causes
`B(1)`, which the `once` section's `¬Since0()` reads, but only negatively (causing `B` can only
make `Since0` true), so the earlier rule's effects can only shrink. All 188 programs pass.

The check also asks that rules deferred to a later time-point (`next n`) defer by at least one:
a duty due at the current time-point would come after its time-point has started. All 188
programs pass.

- `Load.var`/`Load.fresh` fail rather than let variable numbers (up from 0) meet wildcard
  numbers (down from 2³²-1); `Load.ordered` fails unless the column order is a permutation of
  the arguments. Neither changes the output of any test program; both are facts the proof of
  `Load.clause` (`lean/proofs/Proof/Compiler/Load.lean`) needs.

- A `since` table's remove clause must be exact (`filterWeaker false` of its negated filter,
  and guards with only variables and constants as arguments, `exactGuard`): it is used where
  the table must not lose rows. All 107 since tables of the test programs pass
  (`efc dump-filterstats` reports the others); `simplifyNeg` is total.
- A filter let is translated from its trigger's formula as it is (`triggerFormula`: guards and
  filter), not from `toFormula`, which also simplifies with `pushNegs` and `acSimplify` (partial
  functions, about which nothing can be proved). The output is the same on all 332 test programs
  (8 of which have such lets).
- The clause of an aggregation must translate its trigger exactly (`filterWeaker false` and exact
  guards), as for the remove clause of a `since` table: an aggregation counts its rows. All 37
  test programs with aggregations pass; the output is unchanged.
- **Bug fixed: held tables could excuse a deadline with the wrong event.** The add clause of a
  held table turned an argument of a guard that is neither a variable nor a constant into a
  wildcard: for `◇[0,30] delete(data, dataid, owner(data, dataid))`
  (`tests/benchmarks/fun/enfguard/formulae/deletion.mfotl`, `gdpr.mfotl`) the table
  held `delete(data, dataid, _)`, so `delete("d", "i", "bob")` excused the duty to delete with
  the owner `"None"`, which was then never caused. Held tables now use `exactTriggerToClause`:
  such an argument becomes a fresh variable, equal to the term in the filter
  (`delete(data, dataid, _ep0) if _ep0 == owner(data, dataid)`); the compiler also requires the
  filter of a held table to be exact. Only these two programs change; the GDPR benchmark log
  runs as fast.
- The loader sets the column orders of all aggregations before it loads any clause
  (`aggOrders`), so that a clause reads an aggregation in the same order wherever it comes; the
  orders then never change while clauses are loaded. Its loops over items, rules and sections are
  recursions, and `excuses` is total. The loaded programs are unchanged on all tests.
- Inlining an alias let (`compressAliasLets`, 96 test programs) keeps the names of its variables
  other than its parameters, which are existential in the let: they must not occur in the clause
  it is inlined into. The compiler renames bound variables apart (`z_1`), so this holds in all
  tests, but nothing checked it: `inlineInClause` now does. The loop over lets of `compile` is a
  recursion (`compileLets`). Outputs unchanged. An alias let is now inlined only where this
  is safe (`inlineSafe`): no capture, and, if it has such variables, at most one copy per
  conjunction (two copies would share them, a stronger clause). `compressAliasLets` is total
  (fuel: the number of lets), and inlining is by structural recursions. An alias is inlined
  only if its existential variables are not names of the items and rules that use it
  (`namesAt`). Same output.
- Bug fix (also in `src/enfflash.ml`): an alias with variables other than its parameters is
  no longer inlined into an aggregation or a table operator, whose clause would gain them
  (the engine counts the valuations of all of a clause's variables). Changes 3 programs;
  test `93_agg_exists_count`.
- `compile` checks that every item mentions only items before it (`itemsOrdered`), the order
  in which the proof of the compiler goes by induction. All 332 programs pass, same output.
  It also checks that the items have distinct names and that, after compression, no clause
  mentions an alias that was inlined (and so dropped) (`refsKept`). `feNames` is total.
- Bug fix (also in `src/compiler.ml`): a source variable named like a fresh variable
  (`_ep0`) was captured by the fresh variables of event arguments. In `deletion.mfotl` with
  `data` renamed `_ep0`, the held table became `delete(_ep0, dataid, _ep0)` with
  `_ep0 == owner(_ep0, dataid)`, so a deletion was excused only when the data equals its owner.
  `snowTriggerToClause` and `exactTriggerToClause` now reject such formulas (`freshApart`, with
  the total `F.allVars`). Same output on all test programs.

The loader rejects a rule whose event is an aggregation (`ruleEventCheck`): the engine stores
an aggregation's rows with their columns reordered, and a rule's arguments are not.

No effect may suppress an obligation event (`supEffectsOk`): obligations are only caused, and
the logic's structure with virtual obligation events keeps what a suppression does only for the
other events.

The triggers of the lets' clauses are checked too (`letTriggersReservedOk`): each conjunction of
guards but its first atom, the let's own request that `typeLetAuxSols` puts there, and the
filter name no obligation.

The CLI and the engine's entry point (`efc_compile`) call `compileChecked`: `revalidate` first
rebuilds the formula's clauses with `replay` from the derivation of the chosen solution, which
`extract` now keeps in the `TNFormula` (`mainReplay`, with the context and lets of `types`).
The lets' clauses are rebuilt the same way: the type checker records, for each let and type,
how its clauses were made (`LetRecipe`: the parts' bodies with their context, lets and type,
and the filter conjunct of `since`), `extract` keeps the chosen solution's derivation with it
(`TLet.checks`, `TNFormula.letChecks`), and `rebuildLet` replays each part, then applies
`fixSols`, the request guard (`guardLetClause`) and the conjunct.
These are the clauses `replaySols` already checked, so the output is unchanged (332/332); the
proof reads the clauses as `replay`'s output (`checked_main`) and needs no reasoning about
`extract`, which runs the SMT solver in `IO`.

Before that, `revalidate` makes the switch of each `.now` let again (`rebuildNow`): `typeLet`
records, for each, its context, lets, variables and body (`NowReplay`, kept through
`NFormula.nowReplays` and `TNFormula.nowReplays`), and `rebuildNow` normalizes the body again,
applies `makePastOnly true`, and overwrites `switchPos` with the result. A let that some effect
causes (`letCaused`: a `Cau_x` effect) must have a past-only normalized filter (`isPast`):
otherwise `makePastOnly true` under-approximates it, and the engine's rows of the let would
miss some models of its body. That is fine for a suppressed let (a row still implies the body),
but not for a caused one. Of the 332 benchmarks, 17 keep a let whose normalized filter reads the
future, and all 17 are suppressed or unused, never caused, so the output is unchanged (332/332).
A let that some effect suppresses (`letSuppressed`: a `Sup_x` effect), and that is not forced
or probed into a filter, must have an exact switch (`filterWeaker false` filter and exact
guards), so that its rows imply its switch; none of the 332 benchmarks has an inexact one.
The guards of the left side of a `since` table may only use its columns, like its filter (all 107
`since` tables of the benchmarks do): the left side is `g → f`, and the table removes a row where
some values of `g` hold and `f` does not. A let with an obligation (caused or suppressed) must be a `.now` let, a `once`, `prev` or
`since` table (`oblSwitch`); an aggregation that occurs means its body (`rebuildAgg`). A `prev`
table's switch is rebuilt from its replayed body like a `once` table's (`typeLet` records the
replay, `rebuildTable`), which brought the 7 programs with obligations on `prev` tables into
the fragment (137 of 191). A let with only a best-effort trigger (its body does not normalize)
that occurs has its trigger made again from its replayed body (`normalizeTriggerBestChecked`,
refusing quantified triggers); if it occurs positively, the trigger must be exact and bind the
let's parameters; it must not be caused or suppressed (145 of 191). **Verified fragment.** `compileChecked (strict := true)` is what the proof covers; the CLI compiles
with `strict := false`, whose output is the same where the strict compile succeeds (it only adds
refusals). `efc in-fragment FORMULA SIG [PY]` says whether a program is in the fragment. Strict mode
refuses a suppressed `.now` let that reads the future (its row at a time-point is that of the
past-only switch, which does not wait for the future its obligation makes false), or that has no
replay. Of the 188 benchmarks that compile, 140 passed this check; the 48 others all have such a
let (`Exists…`, e.g. the violation of `P IMPLIES EVENTUALLY Q`): covering them needs the logic to
read a suppression obligation of such a let as its body made false, not its row absent.
Such a let is now accepted when its past-only switch over-approximates its body
(`makePastOnly true` is `F.beq`-equal to `pastUnder false` and plain); it is marked
`TLet.future` (`exactClause := false`), its rows then contain the body's models, and the proof
reads it in a structure where it has exactly its body's models (`../proofs/README.md`,
"Lets that read the future"). `compileFront` then checks `futureOk` (`Compile.lean`): plain
triggers that read the future lets and their causation only positively and their suppression
only negatively, effects that act on none of them except to cause a suppression, let bodies and
held-let bodies that name none of them (`futFree`, `heldFree`), no other let with the sanitized
name of one, distinct let names. Its error message names the failing conditions (`futureWhy`).
`revalidateClauses` rebuilds the lets' clauses replaying each recipe part with the formula's held
lets (`rebuildLet sg held`) rather than the part's own, a prefix of them (the held lets only grow):
`replay` only checks that a held excuse's let is among them, so the clauses are unchanged, and
strict mode no longer refuses a let clause with a held excuse (`letsHeldFree`, 25 programs).

Strict mode also asks a proved meaning of every let that occurs, in the main formula or (through
the lets after it) in a let's body (`letPols`, from `F.occs`): a `.now`, `once` or `since` let, with a
past-only switch if it is a `.now` let, and an exact one if it occurs positively (`needMinus`: the
checks of suppressed lets, without the exact-clause option). This refuses lets that occur and are
`prev` tables or aggregations (42 programs) or have only a best-effort trigger (10), or have an exact clause (only some rows) but occur negatively (1): 87 of the 188
benchmarks that compile are in the fragment, 48 others being the suppressed lets that read the future.
The `in-fragment` command also checks that the result of `convertVars` and `typeFormula`, without
the types of its variables (`erase`), is α-equivalent to the formula given (`frontOk`, `F.alpha`,
`Efc/Rename.lean`): `convertVars` does not undo a renaming at the end of its
scope, so it can capture a variable — `∀x. ((∃x. A(x)) → B(x))` becomes
`∀x. ((∃x.1. A(x.1)) → B(x.1))`, where `x.1` is free (the OCaml `convert_vars` does the same). All 87
programs of the fragment pass. An aggregation is related by its result and group variables
under the enclosing binders, and its terms and body under the pairing, by position, of the two
scopes (`aggScope`: the group variables, then the variables of the terms and the body, without
repeats), in which the group variables must be related too (`convertVars` renames the local
variables of an aggregation freshly). Float constants are related when their bits are equal
(`Dom.same`); the proof (`dom_same`, `Proof/Front/AlphaTr.lean`) assumes that floats with the
same bits are the same float, the assumption `DomOk` already makes (Lean's `Float` is opaque).
This brought 10 programs with float aggregations into the fragment (130 of 191).
`in-fragment` then runs `lformulaChecked` (`Efc/Normalize.lean`): `lformula` with a check after
each pass but `pushNegs` and `pushQuants` (which are proved): its result keeps the meaning as
`passOk` checks it (α-equivalent without types, `pred'` and `flet'`, which the spec reads as
`pred` and `flet`), and each variable name has one type (`oneTypeEach`, before the passes and
after `unrollLet`). `pushQuants` is a total function (well-founded recursion; same output). On the fragment's
programs, only `pushNegs` (8 programs), `unrollLet` (7, only `pred'`/`flet'`), `pushQuants` (44) and
`dropDeadParams` (1, refused) change the formula (`efc front-stages`): 86 of the 188 programs are in
the fragment. `efc pull-stats` lists what `pullLets` meets in the formula before it: on the
fragment, `◆` (31 programs), `S` (25), `∃` (47) and `∀` (66) subformulas pulled into lets, user lets
(14), `pred'`/`flet'` (6), never a `●`. `pullChecks` then checks what the proof of `pullLets`
(`pull_sem`) needs: (`fixSince` is now the pass `fixS` before it, proved), no `pred'`/`flet'` and no aggregation before it, one type per
variable name, no free variable, distinct let names in the formula, that the run of `pullLets`
that substitutes the lets it inlines (`pullLets true`, the run `lformula` takes through
`pullLetsRun` when it succeeds) succeeds (it inlines only a let whose pulled body is an event of
variables and constants, used with variables and constants), distinct kept let names that are not
free event names (`F.freeEv`), and `passOk` for the `acSimplify`
of the pulled formula and of each let's body. `pullLets` has fuel (`pullLetsF`, `1000 + 16 ·
height`; same output). 79 of the 188 programs pass all the checks (7 fewer: `pred'`/`flet'` or an
inlined let). `lformulaChecked` finally checks `cleanOk`: in the returned formula and let bodies,
each bound variable is bound once and occurs only where it is bound, and no body binds a
parameter (`uniqF`, `bvF`, `apartV`; all 79 pass). The `□` strip of `lformula` is now the named
function `stripAlways` (same output, 332/332 `.ef` files unchanged). `frontOutOk` (also in
`lformulaChecked`): no aggregation or let left in the formula and bodies, each body names neither
its let nor a later one, and a body's free variables are parameters. `compileFront lf tnf` (used by
`efc in-fragment`) is the strict `compileChecked` after `linkOk` (the enforcement result `tnf`
replays `lf`'s formula and has `lf`'s lets with their bodies and parameters) and `polsFrontOk`
(`letPols` closed on `lf`, `occsScoped`, distinct let names). All 79 programs pass.
`linkOk` also checks that the replayed formula's variables are among `lf`'s formula's.
`frontNamesAt fixSince moderate f` (`frontStages`, `Efc/Normalize.lean`; `frontNames moderate f` is the union of both values of `fixSince`) reruns the front-end
passes and lists the variable names of every intermediate formula and let parameter, and the
event names free in the formula `pullLets` reads and of the lets: the proofs assume the
numbering of names injective on these lists only. Output unchanged (332/332), fragment 79.
Strict mode also checks that the recipe of a let with a `.now` replay is made from the replay's
body (`nowRecipesOk`; `typeLet` records both from the let's body).
`efc in-fragment` checks that no event of the formula is sanitized like an obligation of a let
(`evsApart`). Strict mode checks that every obligation an effect raises (its rule's event is
sanitized like `Cau_x` or `Sup_x`) has a recipe of its sign with one part and no filter conjunct
(`oblRecipesOk`), and `letPols` now also holds the polarities the obligations need (`oblPols`:
causing `x` needs the body-to-rows direction of a negative occurrence, suppressing it that of a
positive one), so strict mode asks those meanings too. Fragment 72 of 191 (the 6 programs lost
have a `since` let with an obligation, whose two-part or filter-conjunct recipes are proved in
`Top.lean` but not yet allowed); output unchanged (337/337 `.ef` and core).

A held table (the excuse of a deferred effect) has no obligation (`heldObl`). A suppressed
`once`/`prev`/`since` table must have an exact add trigger (`tableExact`, checked in
`rebuildNow`; all 5 benchmarks with one have). A suppressed filter let whose guards are inexact (a function argument) and that is not caused
gets an exact clause (`exactClause`, `snowExactTriggerToClause`): this changes the output of 5
benchmarks (`deletion`, `gdpr`, `examples/extensions/functions`), where the wildcard made the
let hold for events the formula does not match. Every suppressed `.now` let, filter lets included, must also bind the variables that `compileLets` closes in its switch formula
(`switchBinds`): each is a variable argument of an atom of every list of guards, or of a
conjunct of the filter, so that it has a value wherever the trigger holds. None of the 332
benchmarks is refused (332/332 unchanged).

`normalizeTrigger` refuses a trigger with a quantifier in its filter or guards, as
`quantStep` does for held lets: pulling a guard out of a quantifier would free its variable.
No benchmark has one (332/332 unchanged); with it, `normalize_iff` proves that the
normalized trigger means the original one.

`compileStages sg tnf` returns what `compile` makes before compression (items, rules of each
clause, names of tables and lets), for the proofs; `loadGo` is the loader's run, whose final
state the proofs name. Same `.ef` and loader output (332/332 each).

**Aggregation lets in strict mode.** `typeLet` records the replay of an aggregation let's body
(`aggReplays`, the context and let map it was typed in), and `revalidate` rebuilds the switch of
an aggregation let that occurs (`rebuildAgg`): the normalized trigger of the aggregated formula,
made past-only. `compileFront` checks on the revalidated formula that each aggregation let of
the front end's output has its body's switch (`aggLetsOk`/`aggLetOk`: same operator, term,
groups and result, guards that bind exactly the free variables of the aggregated formula, one
type per variable name, no reserved name, one parameter more than groups); top-k lets are
refused. `replayBodiesOk` checks the aggregation replays against the formula's lets
(`F.aggPlain`), `linkOk` and `frontOutOk` accept a let body that is an aggregation of a plain
formula, and `rebuildNow` asks no obligation of an aggregation switch that is only needed (it has
no recipe: its relation is computed). `aggOpOf` names the engine's operator of an aggregation.
`Form.occs` now lists the predicates of an aggregated formula with both polarities (an
aggregation is neither monotone nor antitone). Fragment 120 of 191.

Inlined lets: `lformula` and `frontStages` run `pullLetsRun`, the run of `pullLets` that
substitutes the lets it inlines (`pullLets true`, `subE`/`subAtom`) when it succeeds and the
normal one otherwise (outputs unchanged, 337/337). `pullChecks` asks that run to succeed (its
checks: the pulled body is an event of variables and constants with exactly the parameters, from
the body or its lets, the let's name is not in it nor bound again, its uses have variable or
constant arguments, no later let has the name of the event or of a body's let) and that the let
names of the formula be distinct (`nodupB`). `frontStages` lists the lets of the formula it reads
with their arities (`frontLetsAt`, `frontLets`) and their names among the event names;
`StaticCheck.relD` (and `staticOff`, `stagesOk`, `NameCheck.evsNum`, which now take `f0`)
numbers the front end's event names that the loader does not; `NameCheck.inlPolsOk` checks that
an inlined let has no polarity in `tnf`. `StaticCheck.eventsOk` and
`NameCheck.plainOk` accept a name of `f0` that is a let of the formula `pullLets` reads
(`frontLetsAt fixSince`; `staticOk`, `nameOk` and `Fragment.checks` take `fixSince`). Fragment
148 of 191.

Instances of `unrollLet`: `lformula` and `frontStages` run `pullLets` on `F.inl f8`, the formula
it reads (`pred' r ts b` as `b`, `flet'` as its continuation); `pullChecks` checks `F.primeOk`
(each `pred'` an instance of its let, `instOk`: arguments of variables and constants, a body
without aggregation or let whose free variables are parameters and which binds no argument's
variable, the instance's free variables the arguments', and `F.inl b` α-equivalent to the body
with the arguments substituted; no `pred` of a dropped let; no let body in scope reading a let's
name), distinct let names, and no let named as a free event. `frontStages` adds `F.inl f8` to
the stages, `F.primeVars` (the instances' variables, `instVars`) to the variables and
`F.freeEv (F.inl f8)`, `fNames f8` to the event names. Outputs unchanged (337/337). Fragment 158
of 191.

Table operator lets: `F.aggPlain` accepts a let body `.top ys fn ts gs φ` with `φ` plain, and
`aggLetOk` checks a `.top` switch against it (function, terms, groups, results; results
distinct and not groups after `san`; one parameter per group and result; the guards bind the
free variables of `φ`). Outputs unchanged (337/337). Fragment 164 of 191.

Future lets with a negative switch: in strict mode (`compileChecked … true`, the verified
fragment), a suppressed future let with a negative switch gets the over-approximating switch
(`makePastOnly false`, equal to `pastUnder false`) for `x`, `x_pos` and `x_neg` alike (the
OCaml compiler gives `x` and `x_pos` `makePastOnly true`; no trigger reads them). `negOk`,
`negNamesOk` and `posUnread` check that; `posApart` (fragment) keeps the formula's names apart
from `x_pos`. `efc dump-ef` stays non-strict (outputs unchanged, 337/337); `EFC_STRICT=1`
prints the strict program. Fragment 178 of 191.

Exact clauses: in strict mode a `.now` let with inexact guards that is suppressed or occurs
positively (`needMinus`) gets an exact clause (`snowExactTriggerToClause`) and stays a pattern
let (it used to need `probeFilter`, and to be refused if it also occurs negatively). The OCaml
compiler's wildcard for such a guard (e.g. `ds_deletion_request(d, i, _)` for
`ds_deletion_request(d, i, owner(d, i))`) over-approximates the let; the strict program keeps
the equality. Outputs of `dump-ef` unchanged (337/337). Fragment 183 of 191.

`HISTORICALLY`: `pushNegs` turns a positive `■_I g` into `¬⧫_I ¬g` in both compilers (the OCaml
compiler used to compile a positive `■` to `true`, which under-enforced nokia `del-1-2`). This
changes `dump-ef` on `del-1-2` only (2 of 337, OCaml and Lean agree). Fragment 185 of 191.

Dead parameters in the verified fragment (`efc in-fragment`, `Fragment.build`): the OCaml
`dropDeadParams` drops the parameters a let's body does not use and keeps the let's name, so
the input's let `E(d, ds, e, i)` and the program's let `E(d, ds)` would share a name with two
arities, which `Event.arity` rules out. The verified mode (`dropDead false`, `dropDeadRen`)
renames a let that loses parameters (`E` → `E_dd`, `ddName`) and keeps the input's let as it
is; the check is `dropOk` (`ddRel`: the formulas agree up to the renaming and the kept
arguments, the dropped arguments are variables; the free variables agree; distinct let names;
no event named `E_dd`). `frontLets` lists the lets before and after the drop. `efc dump-ef` and
the other modes keep the OCaml drop (`dropDead true`), so their outputs are unchanged. Fragment
186 of 191 (+1: 229).

minitwit GDPR (`examples/paper_gdpr/minitwit_gdpr`, with `-fix-since`) is in the verified
fragment (about 10 s). The verified mode (`drop = false`) simplifies before `unrollLet`
(`vsimp`: `cfold []`, which folds the lets whose bodies are `⊥` or a parameterless `⊤`, then
`acPlain`, `acSimplify` on the plain parts), pushes quantifiers into instances (`pushQ`:
`pushInst`), and does not simplify after `unrollLet` (`simpIf`, `acIf`). New checks:
`vsimpChecks` (closed formula; `F.vsimpOk`: a let body's free variables are parameters; distinct
let names) and `F.primeOk FA` with the functions' arities (`frontFuns`). `efc dump-ef` and the
other modes keep the OCaml passes. Faster checks (`@[csimp]`, proved equal to the definitions the
proofs read): `nodupStr` (hash set), `polsFrontOkFast`, `recipesFrontOkFast`, `posApartFast`,
`evsApartFast`, `sectionsOrderedFast`; `SMap` hash maps for let graphs; `refCounts`.
`in-fragment` runs `Fragment.why` (the detailed check) only on failure; `EFC_TIME=1` and the
`time-fragment` stage time the parts.

`enfflash --core --formula …` (the FFI, `compileExport`) now runs **the program the end theorem
covers** whenever the formula is in the verified fragment: the verified mode's enforcement
(`lformula … (drop := false)`), `Fragment.why` (no failing check) and `Fragment.build`; it falls
back to the OCaml-mode program otherwise. `EFC_REPORT=1` prints which (and why not),
`EFC_NO_STRICT=1` forces the OCaml-mode program. **Since then:** outside the fragment the policy
is refused with the reason (non-zero exit code); `--unverified` runs the OCaml-mode program
instead, with a warning, and `EFC_NO_STRICT` is gone. On `tests/core_objects.py` all 63 tests run the
proved program and agree with the default engine; minitwit GDPR runs its proved program (about
16 s of compilation).
