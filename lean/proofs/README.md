# End-to-end verification of EnfFlash

Two libraries, which use the definitions of the engine's proofs (`../engine`, with the
semantics of EF and MFOTL of `../paper`) and the compiler in Lean (`../compiler`):

* `Spec/`: statements that the proofs use on the way, among them `Gen.EnforcesTraces` (`Spec/Alg.lean`), about
  Algorithm 1 of the paper. What a human must read is not here but in `../trusted`
  (start with `../trusted/README.md`).
* `Proof/`: the proofs.

`lake build` builds both, reusing the packages of `../engine` (Mathlib, Aeneas): build
`../engine` first.

## Plan

The goal: for every formula that the compiler accepts, the enforcer that the Rust engine
implements on the program the compiler gives it is sound for the formula.

1. **The program reaches the engine as objects** (done): `Efc.Load` builds the program of
   the engine (`Efc.Core`, the shapes of the engine's types) from the compiled program, and
   `enfflash --core --formula` gets it from the compiler linked into it, with no text in
   between (`../compiler/README.md`).
2. **The engine's assumptions hold for these programs** (done, see below): from `Efc.Core.Loaded`, the
   `Setup` of the engine (`lift`), and proofs of `Good`, `WindowsAre` and `ProgramIs` for
   the semantic program that the compiled program denotes. The loader rewrites clauses
   (filter atoms that bind variables become guards, wildcards become fresh variables,
   comparisons become tests, the columns of aggregations are reordered): each rewrite must
   be shown to keep the semantics.
3. **The statement** (`Spec/`): the meaning of the compiler's input (a translation of the
   typed formula into the MFOTL of `../paper/Paper/MFOTL.lean`), the enforcer that the engine
   implements (from `engine.Engine.new`, `react` and `act`), and soundness
   (`Paper.Enforcer.Sound`).
4. **The compiler**: its functions are `partial` and must be made total; then each stage
   is related to the paper's (`../paper/Paper`: let-normal form, `TypeLets`, `Rw`,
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

The statement (`Spec/`, about 300 lines):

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

`Efc.Check` (in `../compiler`) decides the conditions, including what reading back
needs: an order of evaluation (computed, then verified), no empty conjunction of guards,
filter lets with variables as parameters, excuses that read tables and comparisons. All 188
programs pass. All theorems use only `propext`, `Classical.choice` and `Quot.sound`.

Found on the way: the engine's semantics gave excuses no comparisons (25 programs,

* **Aggregations counted the existential variables of an inlined alias.** `compressAliasLets`
  inlined `Exists0(x) := B(x, z)` into `CNT(x; ; ∃z. B(x, z))`, giving the clause `B(x, z)`:
  the engine counts the valuations of all the variables of an aggregation's clause, so `x = 1`
  with `B(1,1)` and `B(1,2)` counted twice, and `D(2)` was wrongly suppressed (test
  `93_agg_exists_count`). The proof of aggregations needs the clause to have the formula's
  free variables (`agg_row`, `hfv`). Fixed in both compilers on this branch: an alias with
  existential variables is no longer inlined into an aggregation (3 programs change, among
  them the IC benchmark `block_validation_latency`, which counted `(node, address)` pairs per
  subnet instead of nodes). Not fixed in the main branch.
`gdpr.mfotl` among them, were not covered by `engine_correct`; fixed in `../engine`), and
the loaders left comparisons out of the readers that `Good` requires (fixed in both).

## Next: the compiler

The aim: for every formula `□φ` that the compiler accepts, the engine's run of the program it
produces is a sound enforcer of `□φ`, with `φ` in MFOTL with `until` (`Spec/MFOTL.lean`, the
paper's MFOTL with `until` added; the paper's formulas keep their meaning in it:
`sat_ofPaper`).

The plan, and where it stands:

1. **The logic** (done): `Spec/MFOTL.lean`, with `t = c` for terms `t` (the compiler writes
   comparisons as `lt(x, y) = 1`; the paper has `x = c` only).
2. **Enforcement** (done): `Spec/Enforce.lean`, Algorithm 1 of the paper with the `μ` and `ν`
   of `Ext`, and what a sound enforcer of a formula is (as `Paper.Program.SoundEnforcer`).
3. **The formula the compiler was given** (done): `Spec/Formula.lean` translates the
   compiler's formulas (`Efc.F`, after parsing and `Formula.init`, which stay trusted) into
   MFOTL with `until`, given the numbers of the names. Intervals in days, months or years have
   no translation: they have no fixed length in seconds.
4. **The proof**, in two halves that meet at the rules of the program:
   * *the program keeps its rules*: on every admissible input, Algorithm 1 with the program
     read back never fails, and at every time-point of its output, every rule holds (its
     trigger implies its effect, now or when due unless excused); for programs that pass
     checkable conditions on the order of sections and conflicts;
   * *the rules entail the formula*: if every rule holds at every time-point, the output
     satisfies `□φ`. The compiler emits how it obtained the rules from `φ` (its typing and
     clauses), and a verified checker, run by the compiler, accepts only valid derivations.
     Soundness of each rule of the derivation is proved once, extending the paper's local
     soundness (`RwSound`, `../paper`) to `until` and to the compiler's other rules.

   Done so far of the first half: `Proof/Keep.lean`, `keep`: after the sections of a
   time-point have run, every rule that takes effect at once has done its effect for every
   valuation of its trigger, if no rule run after it (in a later section, or in a `once`
   section the rule itself or one after it) causes or suppresses an event that its trigger
   reads; what it reads is any set that has the relations of its trigger and is closed under
   what the lets in it read (`dependsOn_of`). Duties, caused and suppressed events always come
   from rules of the same sign (`sections_consistent`), so that if no relation is both caused
   and suppressed by rules (`NoConflict`, true of all compiled programs), a suppressed event is
   not caused (`not_caused`). For one step (`Saturate`, in `μ` and `ν`): the rules hold, no
   suppressed event is caused, the new duties still come from rules of the right sign
   (`saturate_keeps`), and the duties due and not excused are done (`saturate_duties`).
   The effects reach the output time-point `(D ∖ S) ∪ C` (`done_out`).

   Done: that a run never fails. `Saturate` would fail if a `fixpoint` section never reached its
   fixpoint, which happens when a rule of the section keeps creating values that its section
   reads again (as `+B(add(x, 1))` from `B(x)`). The engine's theorem is partial correctness
   (`Ret`: if it returns, the output is right), so this needs a checkable condition on the
   program and a proof that the iterates then stay in a finite set (`repeat_isSome` of the
   paper). The condition must follow values, not names: 7 compiled programs have a rule that
   applies functions in its effect and whose relation its own section reads again (e.g.
   `□ ∀x,y. A(x,y) → B(add(x,y))`: `+B(add(x,y))` from `Sup_Exists0() ∧ A(x,y)`, where
   `Sup_Exists0` reads `B`), yet terminate, since the new values only reach a nullary flag:
   the rule's variables are bound by relations that the section does not grow. The check
   (`Efc.Check.flowOk`, all programs pass) follows values through positions (relation,
   column) and verifies levels that increase along every flow that may make new values (a
   function not declared strict, an aggregation). It also requires that aggregations and
   triggers without guards (and their filters) bind no variable.
   Proved (`Proof/Values.lean`, `Proof/Ends.lean`): `section_ends`, a `fixpoint` section
   ends (`repeatUntilUnchanged … isSome`) under Paper-level forms of these conditions
   (`DefFlows`, `RuleFlows` with levels `lvl` on positions), if the functions in `stab` are
   stable, the base values `B₀` are finite and hold those of the events given, of the tables
   and of what was caused or suppressed before (`Inv`). The proof bounds the values of level
   `n` by the paper's `Wb` (`term_val`, `clause_vals`, `agg_vals`, `xinterp_bound`); each
   update then adds only events and duties of finite sets (`update_ok`, `Uev`, `Udut`), and
   `repeat_some` concludes.
   Proved (`Proof/Flows.lean`): `readback_sections_end`, the same for the program read back
   from a compiled program that passes `Check.flowOk`: the levels are those the check
   computes for the section (`secLevels`), the names of relations of rows are `N`, and the
   conditions are derived flow by flow (`flowOk_term`, `ruleFlows_back`, `colFlows_back`,
   `aggFlows_back`, `defFlows_back`). What remains assumed: the functions declared strict are
   stable, and the base values `B₀` are finite and hold the program's constants and the
   values given (events, tables, earlier effects). `readback_fixpoints_end` takes the terms,
   aggregations and constants from the program itself (`tmsOf`, `agsOf`, `domsOf`,
   `constsOf`, finite).
   Proved (`Proof/Commit.lean`, `Proof/Saturate.lean`): **`runSpec_some`, the semantics
   never fails** on a compiled program that passes the check, for every trace, if the
   functions declared strict are stable. Each section runs to its end from finitely many
   values and makes finitely many (`section_step`, `sections_step`; the check now verifies
   levels in every section, so that `once` sections are bounded too); the commit keeps the
   tables finite (`commit_vals`, with the levels of the definitions alone); hence `Saturate`,
   `μ` and `ν` succeed and keep finitely many values in the tables and finitely many duties
   (`FinSt`), from the empty initial state, whatever finitely many events are given (the
   comparisons, which the input lists in full, are not relations of rows).
   With `engine_runs_its_program` (partial correctness: if the engine returns, its output is
   `runSpec`'s), the output of the engine is always that of a defined run of Algorithm 1.
   Next: that the tables of the lets are the formulas they stand for, on the output trace.
   Design: the meaning of each definition is read off the program itself, as a formula of
   MFOTL with `until` over the names it reads (`letin` binds each defined name to it, in the
   order of evaluation): a let `p(x̄) := {c}` means `∃ ȳ. c` (`ȳ` the other variables of
   `c`), a table with window `[n, b]`, `add a` and `remove r` means `(¬r) S_[n,b] a` (a row
   stays from the time-point that added it until one removes it), a lagged table means
   `●_[n,b] c`, an aggregation the `agg` of its clause, a filter let `∃ ȳ. c`. Then on the
   output trace of a run, at every time-point, the final interpretation (that of the rules)
   has at each name exactly the rows of its meaning. With it, "every rule holds" is a
   statement of MFOTL with `until`, which the second half (rules entail `□φ`) works with,
   by a verified checker of the compiler's derivation as planned.
   Done (`Proof/Meaning.lean`), within one time-point: if an interpretation is a time-point
   of a structure, filters, atoms, conjunctions of guards and clauses hold exactly where
   their formulas do (`filter_sat`, `atom_sem`, `guard_sem`, `clause_rows`), and the rows of
   a let are the values of its columns where its meaning `letF` holds (`let_rows`), whose
   free variables are its columns (`fv_letF`), given that each conjunction of guards binds
   the columns and the filter's variables (`Binds`).
   Done, across time-points: with definitions in order (`Ord.Ordered`, which the readback
   has from the compiler's `orderOk`, through `defsAre`), the interpretation of a
   time-point is the unique solution of its equations (`interp_eqns`, `interp_unique`,
   `Proof/Order.lean`), so the commit, which updates the tables one by one, each time with
   the interpretation of the tables so far, gives each table exactly its update
   (`commit_eq`). Over the time-points a run commits, a table then holds the rows added and
   not removed since (`table_inv`, `Proof/TableMean.lean`), and on the structure `outStr`
   whose events at `i` are the rows of the interpretation at `i` (the output events, and
   the rows of the defined names), a let has the rows of `letF`, a table those of
   `(¬ r) S_[n,b] a`, a lagged table those of `●_[n,b] c` (`let_meaning`, `table_meaning`,
   `lagged_meaning`, `Proof/FormMean.lean`), a filter let those of `letF` (`filter_meaning`,
   with `FBinds`: the guards and parameters bind the filter), an aggregation those of
   `agg ȳ g s̄ ḡ (clauseF c)` for fresh outputs `ȳ` (`agg_meaning`, with `ABinds`: each
   conjunction of guards binds the same variables). The compiler's check has new
   conditions for `Binds` and `FBinds` (`Check.meaningConds`; all 188 programs pass).
   Done (`readback_means`, `Proof/ReadMean.lean`; axioms `propext`, `Classical.choice`,
   `Quot.sound`): for a program that passes the check (`ok`, `flowOk`, `meaningOk`), on any
   sequence of time-points with nondecreasing timestamps, each definition of the program
   read back means its formula (`DefMeans`) on `outStr`. The order, `Binds`, `FBinds` and
   `ABinds` come from the check (`Proof/Binds.lean`). One hypothesis remains, `Arity`: the
   rows of the interpretations have the arities `S.ι` of their names. `S.ι` is a parameter
   of the semantics, which nothing ties yet to the widths of the program, and inputs and
   the rows of comparisons may have any length; it amounts to well-typed inputs and
   `S.ι` = the widths.
4. **The rules hold at each time-point.** `Keep.saturate_keeps` required that no later rule
   touch what an earlier rule reads at all; one program (`25_since_cau`) does, harmlessly:
   its later rule causes `B`, which the earlier trigger `¬Since0()` reads only negatively.
   So the reads now have polarities (`Mono.filterPN`, `clausePN`, `itemPN`: a table grows
   with what it adds and shrinks with what it removes; an aggregation may change either
   way). If what is read positively grows and what is read negatively shrinks, the
   interpretation follows through the definitions (`interp_mono`, `Proof/Mono.lean`), and
   the effects of a rule shrink, so a rule that held still holds (`keep_pn`,
   `saturate_keeps_pn`, `Proof/KeepPN.lean`). The compiler's check computes the same
   polarities and closes them under the definitions (`Check.readsPN`, `sectionsOrdered`,
   `ruleConds`; all 188 programs pass).
   Done (`readback_keeps`, `Proof/RulesBack.lean`; axioms `propext`, `Classical.choice`,
   `Quot.sound`): for a program that passes `ruleOk`, one step of the enforcer on the
   program read back leaves every rule of a section holding (`Holds`), causes no suppressed
   event, and keeps the duties signed. The polarities of the program read back are within
   those of the check (`clausePN_back`, `defPN_back`, `itemsPN_back`), the check's closed
   polarities are closed for the definitions read back (`pclosed_back`), the sections read
   back correspond rule by rule to the compiler's (`sections_corr`), and the check's order
   gives `OrderOkPN` (`order_back`) and its "no relation both caused and suppressed" gives
   `NoConflict` (`noConflict_back`).
5. **Over a run.** A run of the semantics is a chain of committed time-points: each
   saturates from the tables and duties the previous one left, and commits; times do not
   decrease; the outputs are the events caused and suppressed (`runSpec_chain`,
   `Proof/Trace.lean`). From new tables, the tables before the time-point `i` are
   `Mean.tabs` (`chain_tabs`), the very tables of the meaning lemmas. Done
   (`readback_run_keeps`, `Proof/RunKeeps.lean`): over any run of the program read back, the
   rules hold at every committed time-point, on the interpretation of the meaning lemmas.
   The same for Algorithm 1 itself (`Spec/Enforce.lean`, on infinite inputs): after `k`
   iterations, the output trace has one element per committed time-point, with the input
   events not suppressed and those caused, and the state has the tables and duties at the
   end of the chain; each iteration extends the chain (`iter_inv`, `run_inv`,
   `Proof/EnfChain.lean`). A run that never fails has one infinite chain `tpAt` whose
   prefixes are the chains of the iterations (`W`, `Proof/EnfLimit.lean`): its tables are
   `Mean.tabs` (`tabs_at`), its times do not decrease (`τI_mono`), and the output trace of
   Algorithm 1 has at `j` its time-point `j` (`out_at_get`). Done
   (`readback_enf_keeps`, `Proof/RunKeeps.lean`): on Algorithm 1 with the program read
   back, the rules hold at every time-point of the output.
6. **Algorithm 1 never fails** (done, `readback_never_fails`, `Proof/NeverFails.lean`;
   axioms `propext`, `Classical.choice`, `Quot.sound`): on every infinite input, every
   iteration succeeds, for a program that passes the check, if the functions declared
   strict are stable, the semantics gives each name the width the program gives it
   (`Typed`), and the rules cause only causable names and suppress only suppressable ones
   (`CauSup`). Each saturation from a state with finitely many values and signed duties of
   the right arity succeeds and keeps these (`sat_ok`, from `saturate_step`,
   `saturate_consistent`, and `saturate_evOk` with `effOk_arity`, `Proof/EvOk.lean`,
   `Proof/Arity.lean`); the events caused and suppressed are then finitely many
   (`events_fin`), of causable and suppressable names, so the output database is finite
   and its time is not before the last one (`snoc_ok`, with `ends_last`).
7. **Duties across time-points** (`Proof/Duties.lean`, `Proof/NuLog.lean`). After each
   time-point every rule has recorded the duties it defers (`readback_enf_dholds`, from
   `KeepPN.saturate_dholds`). Duties only grow (`duties_mono`). A duty due at the time-point
   `m` (`next`; the check now asks `next n` with `n ≥ 1`) is excused at `m` or done there
   (`tp_duty_done`). A duty due at the time `t` (`delay`) is excused at `t`, or done at a
   time-point `n` at `t` inserted by `ν`, which comes after all time-points before `t` and
   before all after it (`ts_duty_done`). For this the run carries a log of the calls of `ν`,
   one for every time from that of the first input on (`NuLog`, `iter_log`, `W`).
8. **Rules hold across time-points** (`Proof/RuleSat.lean`, `Proof/ReadSat.lean`). For every
   valuation of its trigger at the time-point `j`, a rule's event is caused (suppressed) at `j`;
   with `next N` at `j + N` unless excused there, and for `N = 1` the next time-point comes at
   most one time unit later (`tp_gap`: `ν` inserts a time-point when one is due, which the
   compiler relies on, as it drops the bound of `next_[0,b]`); with `delay N` at the time-point `n` at the
   time `τⱼ + N` (`AtTime`), unless excused at that time (`rule_sat`; for the program read
   back, `readback_rule_sat`).
   Events done are those of the output trace (`Proof/OutSat.lean`, `done_sat`).
9. **The logic half: local soundness** (`Proof/Logic/`). The enforcement rules of the
   compiler as a relation `Rw α φ 𝒞` on MFOTL with until, sound in the style of the paper's
   Figure 5 (`rw_sound`): cause/suppress an event; negation; conjunction (both, or one with
   the other as a filter); existentials (a constant for the variable when causing,
   `substC`); until (now, if `0 ∈ I`; or by making the left side false); eventually (the
   effects at `τᵢ + b`, `b ∈ I`, excused if it holds already); next (at the next time-point,
   at most one time unit later); chains of nexts; weakening of triggers; alternatives.
   For a closed formula, satisfied clauses at every time-point give `□φ`
   (`enforced_always`). Lets are enforced through obligation events (`letC`/`letS`, as
   the compiler's `Cau_e`/`Sup_e`), which must mean what they ask (`OblSem`); they do if
   each let means its body and its own clauses, which use only the obligations of earlier
   lets, are satisfied where its obligation is asked (`Proof/Logic/Lets.lean`,
   `oblsem_list`).
10. **From rules to clauses** (`Proof/Dl.lean`, `Proof/Bridge.lean`). The time-point at a
   time, `dlI t`, is the one `ν` inserted at `t` (`dl_eq`; every inserted time-point is
   logged, `LastLog`, and at its time, `last_atTime`). A rule that holds across time-points
   satisfies its logic clause (`ruleClause`: trigger `clauseF c`, effect now / `nexts` /
   `ev`) on the structure of the run `OS` (`bridge_rule`), given what `RuleOk` asks of it
   (its trigger binds the variables of its arguments, its event is not a let, caused events
   have their arity, and its excuse means `ξ`).
   On events that are neither lets nor fixed relations (`plainEvents`), `OS` and the output
   trace agree (`os_agree`), so formulas over them hold alike (`os_sat_out`, by
   `sat_agree`, congruence of satisfaction in the names a formula reads).
11. **Excuses** (`Proof/Virtual.lean`, `Proof/Compiler/PastUnder.lean`). `ν` checks the
   excuse of a deadline on the tables read at the deadline's time `t`, which may fall
   between time-points: a table then holds the rows added at a time-point before the next
   one, within its window of `t`, and not removed since (`virtual_rows`). The excuse of a
   deadline of `◇_I φ` is a held table, `◆_[0,b-a] φ'`, where `φ'` is a past-only formula
   for `φ`. The compiler's `make_past_only true` did not always give one that implies `φ`
   (its `SINCE`, `EVENTUALLY` and `ALWAYS` cases); held tables now use `pastUnder`, total,
   which does (`pastUnder_sound`). The output of the compiler is unchanged on all test
   programs.
   The check `_held ≥ _start` reads `_tp(n)`, which the engine's caller adds to the
   `n`-th time-point of the output (`lean/trusted/Program/Rust/core_engine.rs`), inserted ones
   included: the model has it too (`Ext.XProgram.outTp`, added with the fixed relations
   by `enforcer`; `readback` takes its values `tpv`, and the engine's statement holds for
   any).

What remains, in order. Everything above meets at the rules of the program read back; what
is left relates them to the formula the compiler was given.

* **C1, triggers.** A trigger of the compiler (`Efc.Enf.Trigger`: guards and a filter, as
  formulas) becomes a clause of the program through `triggerToClause`, `Load.clause`,
  `liftClause` and `clauseBack`. Its meaning, `clauseF`, must be the trigger's formula
  (`Spec/Formula.lean`), with the numbers that `Load` gives the names. These functions
  must be made total first.
  `filterOf` is not exact: it drops quantifiers, reads `◇_[0,b] g` as `g` and other
  temporal operators as `⊤` (`⊥` for `◯`). Measured on the 188 programs
  (`efc dump-filterstats`): no filter has a quantifier, and the 10 inexact operators (8
  `◇`, 2 `■`) are all where the translation is weaker (`◇` under a negation, `■` without),
  so a trigger implies its clause. C1 is therefore an implication, under a decidable
  polarity condition that the compiler can check.
  Done, first step (`Proof/Compiler/Filter.lean`): the filters of `.ef` programs mean
  formulas (`feF`, given names that agree with the formula's, `Compat`, and comparison
  relations that hold as the functions say, `CmpOk`); a filter that `filterWeaker` accepts
  implies its translation (`filterOf_weaker`). The compiler now rejects the others, and lets
  inside filters (none in the tests). Second step (`Proof/Compiler/Clause.lean`): `.ef`
  clauses hold as `EHolds` says (patterns, with wildcards, and the filter), and a trigger
  implies its clause (`triggerToClause_weaker`; a guard's argument that is neither a
  variable nor a constant becomes a wildcard). Third step, under way: `Load.clause`, now
  total and without loops (output unchanged). Its numbers of names, variables, functions
  and comparisons are read in the final state of `Load`, which extends every earlier one
  (a name keeps its number); a wildcard becomes a fresh variable, numbered down from
  `2³²-1`, apart from the others; a conjunct of the filter that binds a variable becomes a
  guard (`guardFilterVariables`, the same conjunction). `Load` puts the columns of an
  aggregation in the order of its groups then its results (`ordered`; not the identity in
  19 test programs), so the clause holds on the structure whose tuples are in the
  program's order when the `.ef` clause holds on the one in the order of the columns.
  Then the lift and the read-back, which are structural. Done so far
  (`Proof/Compiler/Load.lean`): every operation of the clause translation, and the whole
  `Load.clause`, only extends the state (`clause_step`: no number found changes); what it
  gives, read with the numbers of the final state (`clause_is`): guards whose wildcards have
  numbers of their own, apart from those of variables, and the filter with the arguments of
  lookups in the order of the columns. `Compiler/Guards.lean`: moving the lookups that bind a
  variable into guards weakens the clause (`guardFilterVariables_weaker`).
  `Compiler/LoadSem.lean`: the lifted filter *is* the `.ef` filter in column order
  (`lift_filter`), and if the `.ef` clause holds under `v`, the lifted clause of the loader holds
  (`Mean.clauseF ∘ clauseBack`) under a `v'` that is `v` but for the wildcards (`clause_sem`).
  `Compiler/Order.lean`: the loader now checks that a column order is a permutation; a
  filter means the same in program order on a structure `σP` and in column order on `σC`
  when `σC` is `σP` with its columns reordered (`Reord`, `feF_feC`), and a pattern carries
  over (`eholds_reord`).
  **C1 is done** (`Compiler/C1.lean`, `trigger_loaded`; axioms: propext, choice, Quot.sound):
  if a trigger holds under `v` at `i` on `σP`, the clause the engine runs for it
  (`liftClause` of `Load.clause` of `triggerToClause`, read back by `clauseBack`) holds on
  `σC` under a `v'` that is `v` below the wildcard numbers. Its hypotheses are what C2 and C3
  provide: the names agree with the loader's numbers (`Agree`, `Compat`), comparisons hold as
  the functions say (`CmpOk`), `σC` is `σP` with the columns of aggregations reordered
  (`Reord`), and the trigger's filter passes `filterWeaker`.
* **C2, definitions.** Done so far: the trigger of a let without a temporal operator
  (`snowTriggerToClause`, now total; output unchanged) implies its clause
  (`Compiler/Snow.lean`, `snowTriggerToClause_weaker`): its filter's conjuncts hold
  (`flatten_sat`), the events among them become patterns whose fresh variables `_ep…` take
  the values of their terms (`eventPatterns_sem`; assumed: those numbers are apart from the
  source variables', `FreshOk`, and the comparison `=` holds of equal values, `CmpOk.eqT`),
  and the rest is the filter. `Compiler/FormVars.lean`: a formula of the compiler depends only
  on its variables (`formula_congr`).
  `Compiler/Defs.lean`: a clause that holds gives the formula of its definition, `letF`, under
  any valuation that agrees on the columns (`clauseF_letF_binds`); `LetRow.lean`: so a let's
  trigger gives its row (`let_row`). The converse, for the remove clause of a `since` table
  (which the compiler now requires to be exact; all 107 in the tests are): the engine's clause
  implies its `.ef` clause (`clause_sem_rev`, `eholds_reord_rev`,
  `guardFilterVariables_stronger`) and an exact `.ef` clause its trigger
  (`triggerToClause_exact`): `loaded_trigger_exact` (`C1Rev.lean`).
  `Neg.lean`: `simplifyNeg` negates. `Since.lean`: where the source formula holds, so does the
  formula of the table (`table_meaning`, `lagged_meaning`) on the engine's structure:
  `since_table` (`l S_I r` ⇒ `(¬ letF rm) S_I (letF add)`, for `l`'s free variables among the
  columns), `once_table`, `prev_table`.
  `FilterLet.lean`: a filter let (translated from `triggerFormula`, see the compiler README)
  holds its rows where its trigger holds (`filter_let_row`).
  `Agg.lean`: the clause of an aggregation (which the compiler now requires to be exact; all 37
  test programs with aggregations pass) holds where its trigger's formula does, and only there
  (`agg_clause_iff`), so the aggregations over the two agree (`agg_row`). Assumed for now: the
  two have the same free variables, numbered below the loader's wildcards (`hfv`, `hlt`), a
  syntactic fact about the translation.
  `Held.lean`: the add clause of a held table (`exactTriggerToClause`, see the bug below) holds
  only where its trigger does (`exactTriggerToClause_exact`: a fresh variable equal to a term
  gives back the term, `eventArgs_rev`), so a row of a held table, marked or not, comes from its
  trigger at an earlier time-point of the window (`held_row`). From the trigger to the held
  formula `φ` is the normalization of triggers (C4) and `pastUnder_sound`.
  Axioms of all these: propext, Classical.choice, Quot.sound.
  The whole program (`Compiler/LoadProg.lean`): the loader's loops are now recursions, and it
  sets the column orders of aggregations before any clause, so that orders never change while
  clauses load (outputs unchanged). Every step of `Load.load` only extends its state
  (`items_step`, `sectionList_step`), and `load_out`: every definition of the loaded program
  comes from an item of the `.ef` program (`DefOf`: its name and columns have their numbers in
  the final state, and each of its clauses is `Load.clause` of the item's clause, run between
  the state after the declarations and the final one, `LoadedIn`), and every item gives a
  definition or a filter let (`FilterOf`). This gives the `Loaded` hypothesis of the C2
  theorems, with one final state for all.
  With C1 and `readback_means`, each let, table and aggregation of the
  program means the formula of the let of the compiler it comes from; a held table means
  `◆_[0,b-a] φ'`, so that its excuse at the deadline gives `◇_[a,b] φ` at the trigger
  (with `virtual_rows` and `pastUnder_sound`; `_held ≥ _start` gives a time-point not
  before the trigger, given that `tpv` is ordered as the test `≥` says).
  Three programs have such a filter in a let (`35_non_transparent`: `Exists0` is
  `∃x. C(x) ∧ ¬◇B(x)` but holds when `C(x) ∧ ¬B(x)`), so a let may be weaker than its
  formula. The program then enforces a stronger formula `ψ`, over its own lets: the
  derivation (C3) is for `ψ`, and a polarity check gives `ψ → φ`.
* **C2, assembly** (next). Each definition of the loaded program comes from an item
  (`load_out`), and each item from a let of the compiler (`compileLets`, now a recursion). Left:
  the names (`M` from the final state of the loader, so that `Agree` holds; `Compat` with the
  compiler's names `N`), the structure `σP` with the columns of aggregations put back in program
  order (so that `Reord` holds), `CmpOk` from the fixed comparison relations, and two rewrites of
  the items after `compileLets`: `compressAliasLets` inlines alias lets (96 programs; it now checks
  that no variable is captured) and `reorderProgram` reorders conjunctions of guards.
  Done for single clauses: `Rewrites.lean` (`reorder_eholds`: reordering guards changes
  nothing) and `Inline.lean`. `inline_back`: the inlined clause implies the clause, when every
  row the alias's clause gives is a row of the alias (`RowsIn`). `inline_fwd`: the clause
  implies the inlined clause, for some values of the alias's existential variables (the
  others unchanged), when every row of the alias comes from its clause (`RowsOut`). Both
  assume that the variables have distinct names. For this, `inlineInClause` checks what
  `compressAliasLets` already ensured (arguments are variables, one conjunction, parameters
  bound by guards, no capture, at most one copy per conjunction if the alias has existential
  variables), with the same output on all tests.
  Over the whole program (`Compress.lean`, `InlineVars.lean`, `CompressRef.lean`):
  `compress_chain` shows that `compressAliasLets` is a chain of inlinings of let items, each one
  passing `aliasSafe` (no existential variable of the alias among the names of the items that
  use it; none at all where an aggregation uses it). `inline_vars` shows that inlining
  brings no new names. `compress_ref`: each item of the compressed program is an item of the
  program with refined clauses (`ItemRef`, `CRef`): where the old clause holds, the new one
  holds for values that keep the item's columns, or all values for an aggregation. It
  assumes that the rows of each let come from its clause (`RowsOut`) and that the names of
  the program get distinct numbers (`NamesInj`).
  `ItemRef.lean`: refinement of items is transitive, and `reorderProgram` refines every item
  (`reorder_ref`). `CompileRef.lean`: the items of a compiled program refine those of
  `compileLets` (`compile_ref`).
  Refinement holds both ways (`Ref`): forward as above, and backward at the same values
  (`inline_back`, with `RowsIn`), which the remove clause of a `since` table and the clauses
  of aggregations need. A let means its own clause on the program's structure, so `RowsOut`
  and `RowsIn` hold there by construction.
  All the C2 theorems hold with the refined clauses that the engine runs: `Refined.lean`
  (`let_row_ref`, `since_table_ref`, `once_table_ref`, `prev_table_ref`) and `Refined2.lean`
  (`agg_row_ref`, `filter_let_row_ref`, `held_row_ref`).
  `Kinds.lean`: each item of `compileLets` is the item of a variant of a let of the compiler
  (`compileLets_from`), and `KindOf` says what each switch gives (`compileLet_kind`): the facts
  that the C2 theorems take.
  `Same.lean`: a clause holds alike on two structures that have the same events of the names
  it mentions (`eholds_congr`). `Dropped.lean`: compression drops each alias it inlines, so
  the engine never computes it; `compile_ref_dropped` needs `RowsOut`/`RowsIn` only for the
  dropped lets, whose rows the proof adds (by their clauses, in the order of the items, which
  the compiler now checks, as it checks that names are distinct and that no clause of the
  result mentions a dropped let).
  `Ext.lean`: the structure `σA` is the engine's (`σP`) with the rows of the dropped lets
  added by their clauses, in the order of the items (`extItems`); there the dropped lets have
  `RowsOut`/`RowsIn` and the other events are those of `σP` (`extItems_spec`). Triggers and the
  clauses before the rewrites are read on `σA`, the engine's clauses on `σP`: the refined C2
  theorems take both, with `SameAt σA σP` on the names of the engine's clauses.
  `Unord.lean`: `σP` is the engine's structure with the arguments of each event put back in
  program order (`unord`), so `Reord` holds by construction (`unord_reord`).
  `FreshOk` (`Snow.lean`) asked that infinitely many fresh names `_ep{k}` get distinct `U32`
  numbers, which no names can do, and that no source variable shares a number with them,
  false for a variable named `_ep0`. It is now a property of the names alone below a bound
  (no other string has the number of `_ep{k}`, `k < B`); the compiler checks that no variable
  of a let's trigger is named like a fresh variable (`freshApart`), and the proof keeps only
  such variables apart (`Apart`, `AllVars.lean`: the free variables of a formula come from
  `F.allVars`).
  `NamesM.lean`: the names `M` come from the loader's final state (`mkNames`): its numbers,
  and numbers above them for the names it does not know (dropped aliases, variables it never
  loads, fresh variables). The loader's state now also records that it numbers variables
  injectively, relations by their place in `names`, and comparisons as their names
  (`Ok.varsInj`, `numName`, `cmpNum`), so that `Agree` holds (`mkNames_agree`), distinct names
  get distinct numbers (`mkNames_namesInj`, `mkNames_rel_unique`), the fresh variables below
  any bound have numbers of their own (`mkNames_fresh`), and the column order of a relation
  number is that of its name (`ordE_rel`, `ordE_cmp`: the hypotheses of `unord_reord`). The
  compiler's names are read off `M` (`namesOf`), so `Compat` holds by definition. The compiler
  now checks that the names of items and of the relations their clauses mention are
  identifiers (`namesIdent`; no output changes), so none is that of a comparison
  (`ident_ne_cmp`). `load_out` also gives that only aggregations have column orders, and
  `agg_numbered` that their relations are numbered.
  `CmpOk.lean`: `CmpOk` holds on a structure where the relation of each comparison holds of
  the pairs its test accepts, when the function `lt`, `eq`, … gives `1` exactly there and the
  test of `==` is equality (`cmpOk_of`). These become hypotheses of the final theorem on the
  semantics `S` (what the comparison tests and functions mean).
  `Assembly.lean`: for each kind of definition, from what the compiler (`KindOf`, `ItemRef`)
  and the loader (`DefOf`, `FilterOf`, `LoadedIn`, `ColsIs`) give for it, the engine's rows
  mean its trigger: `let_def_means`, `once_def_means`, `prev_def_means`, `since_def_means`,
  `agg_def_means`, `top_def_means`, `held_def_means`, `filter_def_means`,
  `ftrigger_def_means`. The compiler now checks that no parameter of a let is named like a
  fresh variable, and that the left side of a `since` table has only column variables (no
  output changes; both compilers); `KindOf` records both and the columns of the item, so
  `Apart` and `hfv` of `since` hold. `FilterOf` records the arguments of the test. `sameAt_ext`:
  `SameAt σA σP` on the names that the engine's clauses mention (`refsKept_items`);
  `cmp_events_ext`: the comparison events of `σA` are those of the engine's structure.
  The numbers of the relations the loader does not know (the dropped aliases) are a parameter
  of `mkNames` (`off`): a let's event must have as many arguments as `S.ι` says, in the
  formula's semantics (`letin`) as in `σA`, so the final theorem must assume that `S` has
  unused numbers of the right arities for them.
  `C2.lean`, **`c2_global`** (axioms: propext, choice, Quot.sound): for the compiled program
  and the loader's final state, with `M = mkNames`, `σP = unord (ordE sf) σC` and
  `σA = extItems M kept σP items`, all the global hypotheses of the per-kind theorems hold:
  `Agree`, `Reord`, `σC.τ = σP.τ`, `FreshOk`, `CmpOk` on `σA`, `ItemRef` for every item of the
  program, and `SameAt σA σP` on every clause of the program. The compiler now also checks that
  the final items' names are identifiers. Its remaining hypotheses, to be discharged with the
  final theorem: sizes (the numbers `off` of the names the loader does not know, the variables
  `Xs` below its wildcards, `B`), the dropped lets' names unknown to the loader with numbers of
  their arity in `S`, the events of `σC` in loaded relations, the comparisons of `σC` and the
  comparison functions of `S` agreeing (`T`).
  `AggVars.lean`, `agg_fv_eq`: the free variables of an aggregation are the same on both sides.
  The compiler now checks that the guards of an aggregation's trigger (predicates with
  variables and constants, or `x = c`) bind the same variables in every conjunction and that
  its filter has no others, and records them in the item (`bodyVars`, not printed); the loader
  checks that the variables of the clause it loads are these (both compilers; `.ef` and loaded
  programs unchanged on all 332). So the trigger formula's free variables are those names
  (`aggVars_fv`), and the engine's check makes the clause's free variables their numbers.
  Left for C2: the per-kind theorems applied to every definition of `load_out` (matching the
  `DefOf`/`FilterOf` of each item with its `KindOf`).
* **C3, rules.** The compiler's solutions (clauses: a trigger and effects) come from `φ`
  by the rules of `Rw`. Either `Enf.aux` is proved to follow them, or it emits the
  derivation and a checker in Lean accepts it. Chosen: `Enf.aux` records a derivation
  (`Deriv`) with each solution, and the total function `replay` rebuilds the clauses from it;
  the compiler uses the replayed clauses (and still checks that they are the ones `aux`
  found). What remains is `replay_sound`: replayed clauses are in a set that `Rw` derives.
  Done for it: `AcSimp.lean`, `AcSimp2.lean`, `AcSimp3.lean`, `acSimplify_sound`: the
  simplifier that `replay` applies to every filter keeps the meaning of plain formulas (no
  aggregation or let inside) and does not add free variables, given that equal constants
  (`Dom.beq`) are the same value. On the way, the compiler's simplifier was made total, its
  `and`/`or` steps were given names (`andStep`, `finishAnd`, …), and five of its rewrites
  were found unsound and fixed (see `../compiler/README.md`). `replay_sound`
  (`Replay2.lean`) is proved for every case: the
  clauses of each step are covered (`Covers`: each logic clause has a compiler clause whose
  trigger it implies and whose effect is its own) by an alternative that `Rw` derives. Its
  parts: filters (`covers_filterCls`), picks among disjuncts and conjuncts (`disj_pick`,
  `conj_pick`), tensors of conjunctions (`conj_tensor`), `until` through `untilC0`,
  `untilS` and `imply`; substituting a dummy constant for a caused `∃x`
  (`Subst.lean`, `subst_sound`, given that `N.var` is injective on the variables of the
  formula); guard pulling for a suppressed `∃x` (`Guard.lean`, `covers_quantCls`, through
  `pushNegs_sound` in `PushNegs.lean`, the polarity invariant of `pullGuardAux` and
  `dedup_ok`); deferred effects (`Future.lean`, `ev_sound` for a caused `EVENTUALLY` and a
  suppressed `ALWAYS` by `futEv`; `Next.lean`, `next1_sound`, `nextU_sound`, `nextS_sound`
  by `futNext1`, `futNextU`, `futNextS`), whose clauses of the logic are first weakened to
  trigger `⊤`. Its hypotheses (`Hyp`) are that constants mean distinct values when they
  differ, that renaming the lets keeps the meaning and is idempotent (`FixIdem`), and that
  the lets' obligations are in `Γ`; and (`RS`) that `N.var` is injective on the variables of
  the formula. Some derivations, none used by a benchmark, are refused by `replay` instead,
  and a caused chain of `NEXT`s was unsound (see `../compiler/README.md`). Each rule of the program is then weaker
  than a clause of the derivation (`Weaker`), and `bridge_rule`, `os_sat_out`,
  `oblsem_list` and `enforced_always` give `□φ` on the output.
  Deferred effects: `replay` now checks that the held let of an `EVENTUALLY` (or suppressed
  `ALWAYS`) is the one `heldOf` makes for its formula (`heldOk`, against the held lets made so
  far, `Ctx.held`; `heldOf` is split into its pure part `heldSpec` and the naming). The
  correspondence of effects (`EffCorr`, now with the compiler's `Ctx`) records for a deferred
  effect its delay, the end of its interval, which lies in the formula's interval
  (`setB_delay`), and its excuse `◇_I ψ`, where `ψ` means the formula whose held let `replay`
  checked (`EvOk`). `HeldSem.lean`, `heldOk_sound`: that held let is a `once` table over
  `[0, b-a]` whose trigger, where it holds under `w`, gives the formula under any `v` whose
  arguments of the excuse are the parameters under `w` (both branches of `heldSpec`: the formula
  itself, or a predicate over fresh parameters). On the way: `FvVars.lean`, `formula_fvc` (the
  free variables of a formula come from the compiler's `fv`, given that the number of a
  variable depends only on its identifier, `IdentVar`, as in `namesOf`); `pastUnder` gives
  plain formulas; triggers equal for `==` mean the same (`trigger_beq`; `==` on formulas is not
  equality, floats compare by bits). Left: the excuse at the deadline (the rows of the held
  table at `τ_j + b`, `virtual_rows`; `_held ≥ _start`) gives `◇_I ψ` at `j` (`RuleOk.exDelay`).
* **Assembly, from the compiler's clauses to the enforcer.** `Final.lean`, `readback_sound`: the
  program read back is a sound enforcer of `φ` (`SoundEnforcer`), given, on every run, a
  structure `S'` that agrees with the run's (`AgreesOS`: times and plain events), obligations
  `Γ` that mean what they ask on `S'` (`OblSem`), an alternative `C` that `Rw` derives for `φ`,
  and rules that cover `C` (`Covered`: for each clause a rule of a section on a plain event, with
  `RuleOk`, its effect, and a trigger that the clause's trigger implies on the run, unless the
  clause's effect holds already: the rule causing an obligation does not fire if its let
  holds); and that rows have the arities of their relations (`Mean.Arity`). `out_some`: an
  enforcer that never fails has an output. Done towards `Covered`:
  `Compiler/LoadRules.lean`, `load_full`: the loaded sections are the `.ef` sections
  (`SecsOf`, a `Forall₂`), each rule loaded from the rule it numbers (`RuleOf`: trigger,
  event, sign, arguments, time and excuse clauses, between the same states as the
  definitions). `Compiler/RuleRef.lean`, `compile_rules`: the rules of the compiled program are
  those `clauseRules` makes for the compiler's clauses, with obligations guarded
  (`guardObligation`), each with a trigger that refines its own (`RuleRef`, on the variables of
  its arguments and validation filter) through compression and reordering (a `Forall₂`, so
  both ways). `Compiler/RuleSem.lean`, `rule_trigger_loaded`: where the trigger of the
  compiler's clause holds (with `_start` the time-point if the excuse is marked, and the
  obligation's let false if the rule guards it), the engine's clause of the rule holds, under
  a valuation that keeps the variables of its arguments. `Compiler/RuleEff.lean`, `rule_eff`:
  the effect of the rule read back is the logic's effect of the clause (`EffCorr`: event,
  sign, arguments, and the delay or number of time-points). `RuleBinds.lean`,
  `rule_binds_back`: the trigger of a rule binds a set of variables (`ABinds`, now also for
  clauses without guards) that has those of its arguments; arguments whose applications have
  their functions' arities evaluate where their variables are defined (`evalList_isSome`).
  New in the compilers and the check, all 332 test outputs unchanged: the loader fails on a
  section naming a missing rule; `compile` fails if a rule is in no section
  (`sectionsCover`); the check requires that rules bind the variables of their arguments
  (`ruleBinds`) and do not write `_tp`; the Lean compiler no longer retypes `0` in rule
  arguments (`fixRuleDefaults`, see `../compiler/README.md`).
  **The excuse of `◇_I ψ` (`RuleOk.exDelay`).** `Compiler/ExDelayF.lean`, `ex_delay`: where
  the excuse of a duty deferred to `τⱼ + b` applies at the deadline, `◇_I ψ` held at `j`. In parts:
  `Excuse.lean` (`applies_sat`: a clause of the excuse holds on the one-point structure of the
  tables then, `ptStr`; `SatFrom.lean`), `Compiler/ExcuseEf.lean` (`excuse_eholds`,
  `held_excuse_row`: its `.ef` filter, a row of the held table and `_held ≥ _start`),
  `TableRow.lean` (`readback_table_row`: that row was added at a time-point `j'` in the table's
  window, where its add clause held; `HeldRow.lean`, `ReadProgram.lean` `def_in_readback`),
  `Compiler/ExDelayB.lean`/`ExDelayE.lean` (`held_tab_row`: the held let's trigger held at `j'`
  with the row as parameters, and a marked row's `_held` is `j'`'s value of `_tp`),
  `Compiler/ExDelayD.lean` (`held_ev_core`: `heldOk_sound` gives `ψ` at `j'`; `EvTime.lean`
  `until_of_held` and `ExDelayC.lean` `setB_mem` give `◇_I ψ` at `j`). Its hypotheses, for the
  final assembly: the held let's table as the compiler and loader made it (`hheld`: the C2
  facts, its columns and window), `_tp` rows being exactly the time-points' values (`htp`, so
  the input has no `_tp` events and the rules do not write it) and `σA` agreeing with the run on
  them, comparisons of time-point values (`hge`), `_start` bound to `j`'s value by the rule's
  trigger, and `ψ` meaning the same on `σA` and `S'`. Changes made for it: `RuleOk`'s excuse
  obligations may assume the rule's trigger at `j` and a valuation covering its variables;
  `Typed` constrains only relations of rows (it made comparisons nullary); the check requires
  excuses without empty conjunctions; the loader fails on a table that has the column order of
  an aggregation (so held rows are read back unchanged; `DefOf` records it); `KindOf` records
  the columns of `once` tables. All 332 outputs unchanged.
  **`RuleOk.exNext` and `exfv`**: a rule without a validation filter gets the excuse `0`,
  which is empty (`load_full`), and its index is that of the rule read back
  (`rule_in_readback`, `excuse_index`), so it never applies (`ex_next`). `exfv` (the excuse
  depends only on the trigger's variables) is now stated semantically, and the loader fails
  on an excuse with a variable that the trigger does not bind (other than `_held`).
  **Rule events are plain** (`rule_plain`): with the new check, the event of every rule is
  in `plainEvents` of the program read back, which also gives `RuleOk.notDef`.
  **The static fields of `RuleOk`** (`rule_static`, `arity_plain`): the trigger binds a set
  with the arguments' variables (`rule_binds_back`), the arguments then evaluate when the
  semantics' functions have the arities the rules use (`FunTyped`, a new assumption on `S`,
  like `Typed` for relations), and caused events have their relation's arity (`Mean.Arity`).
  **From an effect to its loaded rule** (`RuleChain.lean`): an effect that corresponds to one
  of the logic has a rule (`effect_rule`), which, guarded, is at some index of the program's
  rules (`rule_in_flatten`, `rule_index` with `compile_rules`), and the loader puts every rule
  in a section (a new loader check), so it is loaded (`rule_loaded`).
  **`S'` and `AgreesOS`.** `S'` must hold the virtual events `Cau_x(ds)` where `x(ds)` holds
  (and `Sup_x(ds)` where it does not), since the rule causing an obligation is guarded by its
  let being false. So `S'` need not agree with the run on every plain event: `AgreesOS` now
  takes a set `E` of events with `φ.names ⊆ E`, and `Covered` asks per rule that what it does
  on the run holds on `S'` (`Signed`), which holds as `S'` only adds obligation events and no
  rule suppresses a caused relation.
  The clauses compiled (`tnf.clauses`, `Extract.trySolution`) are those of the solution of `φ`
  that `replay` gave, followed by those of the lets. `extract` runs in `IO` (the SMT query),
  so the link is to be stated from the solution it returns.
  **The trigger condition** (`Trigger.lean`, `clause_trigger`): where a clause's trigger holds
  on `S'`, either the obligation guard of its rule fails, and its effect must hold on `S'`
  (`withObl_plus`: `S' = withObl σ Γ` holds `Cau_x(ds)` where `x(ds)` holds), or the engine's
  clause holds under a valuation that covers what it binds (`rule_covers`) and keeps the
  variables of the rule's parameters (`argsIn_vars`, below the loader's `fresh`). `Covered` asks
  that the rule's effect, with its own excuse `ξ'`, give the clause's effect: `keep_eff` proves
  it when `ξ'` gives the clause's excuse; `ξ' = ⊥` where the rule has no excuse (then
  `RuleOk.exDelay`/`exNext` hold as excuse `0` never applies), the held excuse otherwise.
  The held case of `keep_eff` is `held_xi_keep` (`Proof/Compiler/HeldVars.lean`): the free
  variables of the held formula are the held let's arguments (`heldSpec_vars`), which the
  validation filter looks up, and the loader numbers every variable of the filter below
  `fresh` (`ExcuseIs`). Where the guard `¬x(ts)` of an obligation rule fails, `Cau_x(ts)`
  holds on `S'` (`obl_guard`, `Proof/Compiler/OblGuard.lean`, through `san`/`dropPrefix`).
  `LetObl` now asks on a base structure `B` (the engine's own events) and needs `AskedIn S' B`:
  every request in `S'` is one in `B` or is already met; `withObl_askedIn` gives it for
  `S' = withObl B Γ` when no let of `Γ` is a request event and each request event has one
  obligation.

  Main triggers hold alike on `S' = withObl σ Γ` and `σ` (`trigger_withObl`): the names of a
  translated formula are those of `fNames` (`formula_names`, `Proof/Compiler/FormNames.lean`),
  and the compiler now rejects main triggers that read an obligation (`compile_reserved`;
  `reserved_ne` turns the check into distinct names).

  For one main clause, `covered_trig` (`Proof/Compiler/CoverOne.lean`) composes
  `clause_trigger` and `keep_eff`. Its hypotheses now come from: `main_trigger_withObl`
  (`htrans`), `hobl_main` (`hobl`: the compiler checks that an immediate cause of `Cau_…` is
  the obligation of a let, `oblEffectsOk`), `c2_global` (`SameAt` for rule triggers too),
  `rule_covers` (`hcov`), `held_xi_keep`/`⊥` (`hξ`). `clause_trigger` no longer assumes
  `_tp(_start)` under every valuation: it sets `_start` to the time-point's `_tp` value, which no
  clause variable can be named (`startFree`). `RuleOk` comes from `ruleok_of`
  (`Proof/Compiler/RuleOkNone.lean`): the static fields from `rule_static`/`rule_plain`, the
  excuse fields from `excuse_none` (`⊥`, rules without validation filter, via `ex_next`) or, for
  held excuses, `held_xi_exfv` (the loader checks that the excuse's variables are numbers of
  the trigger's first conjunction, `firstNums`) and `held_when` (no time-point offset, so
  `exNext` is vacuous), with `exDelay` from `ex_delay`.

  `covered_main` (`Proof/Compiler/CoverMain.lean`) assembles these into `Covered` for every
  clause that the main replayed clauses cover. Each effect's compiled and loaded rule comes from
  `clause_rule` (`Proof/Compiler/RuleDropped.lean`), which needs row facts only for the lets
  that compression drops (`compile_rules_dropped`), as `c2_global` now also gives. Its remaining
  hypotheses are global facts about the run: a `_tp(tpv i)` event at every time-point of `σA`
  (`htpIn`), the run's events of each loaded name without a column order on `σA` (`hev`, now a conclusion of `c2_global`; the loader rejects a rule on an aggregation), (no obligation is named like a suppressing rule's event: `sup_nob`, from `supEffectsOk`), `M.var` injective at `_start`, and, for held excuses, `exDelay`
  (`hexd`, from `ex_delay`).

  The lets' clauses are covered the same way under the let's request (`covered_let`, giving
  `CoveredUnder` of `Proof/CoveredUnder.lean`, whose clauses hold under the request by
  `satrel_under`): `covered_one` is the shared per-clause step; the trigger of a let clause is the
  replayed body clause's with the request first in each conjunction (`addG`,
  `Proof/Compiler/LetTrigger.lean`), which holds on `σA` where the request is asked
  (`asked_pred`) and the body trigger holds (`guarded_trigger`); the body part names no
  obligation (`letTriggersReservedOk`, `let_body_reserved`).

  `let_obl` turns this into a let's obligation (`LetObl`, so `OblSem` by `oblsem_list`) on
  `withObl σA Γ` with base `σA`, given the let's meaning (`LetMeans`), the `Rw` derivation of
  its body with the alternative its replayed clauses cover, and its parameters' well-formedness.

  `Proof/Compiler/Top.lean` assembles these: `run_derivation` is the derivation
  `readback_sound` asks of each run (from `replay_sound` on the formula's clauses, which
  `compileChecked` rebuilds with `replay`, `checked_main`, and `covered_main`), given each
  let's `LetObl`; `let_obl_recipe` gives that from the recipe `compileChecked` rebuilds the
  let's clauses with (`checked_let`, `rebuild_one`, `recipe_covers` in
  `Proof/Compiler/LetRecipe.lean`), for a recipe with one part and no filter conjunct (all
  lets but `since`'s; `hlift` lifts the part's `Rw` to the let's body, e.g. `once_lift`),
  with the let's meaning as a hypothesis: only the direction its obligation needs
  (`LetMeansFor`: the body's models are rows if the let is caused, the rows are models if
  it is suppressed). The engine's rows of a let are those of its compiled clause, which the
  let's trigger implies (`trigger_letF_ref`) but which implies the trigger only when the
  clause is exact (`triggerToClause_exact`; the compiler checks this for `since` remove
  clauses only), so the second direction needs exactness. The `since` lets
  add `¬x` (causing) or `x` (suppressing) to their clauses' filters: `LetObl` asks the clauses
  to hold only where the request is still pending (`Pending`: the let does not hold yet, or
  still holds), which is all `oblsem_one` needs; the logic has `since` rules (`sinceC0`,
  `sinceS`, `sinceS0`, sound in `Proof/Logic/Sound.lean`); and `let_obl_since_cau`,
  `let_obl_since_sup0` (two parts, `sinceS0`), `let_obl_since_sup` (`0 ∉ I`) give their
  obligations, via `covered_let_x` (a clause with a filter conjunct, under a condition where
  it holds) and `let_obl_of_cu`.

  For the lets' meaning: `normalize_iff` (`Proof/Compiler/Normalize.lean`) proves that
  `normalizeTrigger` (with `p = true`, as `typeLet` uses it) keeps the meaning of the trigger,
  from `pullGuard_ok` and `pullGuard_rev`; `makePastOnly` (now total) leaves a past-only
  filter as it is (`makePastOnly_past`, `Proof/Compiler/PastOnly.lean`); every non-filter let
  of the program is loaded into a definition (`items_let_out`); and every model of a let
  definition's formula is one of its rows on the output trace (`engine_let_row`,
  `Proof/EngineLet.lean`, from `readback_means`; and the same for a filter let, read back from
  its engine test: `test_in_readback`, `engine_test_row`, so a forced filter let kept in the
  program has a row wherever its trigger holds: `kept_filter_row`, with `filter_def_means`); so a plain let kept in the program has a
  row on the output trace wherever its trigger holds (`kept_let_row`,
  `Proof/Compiler/KeptLet.lean`, with `let_def_means`); where a let's formula holds, so does
  the trigger of its definition (`now_trigger`); and these give the meaning a caused let
  needs (`let_means_plus`), given that its body's models give its formula's on `σA`, which
  `now_body` shows for a `.now` let (`strip_sat`, `main_trigger_withObl`, `now_trigger`).
  `kept_now_let_means` puts these together for a kept `.now` let, with the engine's columns
  and number of its definition being its parameters and name (`engine_cols`, `engine_rel`).
  Its hypotheses still to discharge: that the let's switch is its normalized body
  (`normalizeTrigger`, `makePastOnly`) with a past-only filter, the compiler's item of the let
  and its program and loaded counterparts (`KindOf`, `c2_global`'s `ItemRef`, `load_full`'s
  `DefOf`), and the facts `c2_global` gives. The first comes from the compiler's `revalidate`,
  which now makes each `.now` switch again from the let's body (`rebuildNow`) and refuses a
  caused let whose normalized filter is not past-only: `rebuildNow_now`
  (`Proof/Compiler/Checked.lean`) gives the normalization, the past-only filter of a caused let
  and the `makePastOnly` result, and `checked_main` the rebuilt let map; `caused_now_switch`
  states them as `kept_now_let_means` takes them (`Past` is now the compiler's `isPast`).
  **Design note.** A suppressed let's rows need not imply its *body*: a switch that reads the
  future is under-approximated (`makePastOnly`), and the future part is enforced by other
  obligations (e.g. a delayed `Cau_` rule for an `EVENTUALLY`). So C3 states a let's meaning
  against its *switch* (the formula `TLet.bodyPos` is made from), and C4 relates the switch to
  the let's body. For the minus direction the compiler now refuses a suppressed `.now` let with
  an inexact switch (`rebuildNow_now` gives the exactness). With it, an exact let clause implies its trigger
  (`snowTriggerToClause_exact`, `Proof/Compiler/SnowRev.lean`: the event conjuncts from their
  patterns and the equalities of the fresh variables, `eventPatterns_rev`, the rest through
  `filterOf_stronger`, the guards through `pattern_guard`). So a row of a kept exact plain let on the output
  trace is a model of its trigger on `σA` (`kept_let_row_rev`, with `engine_let_row_rev`,
  `loaded_ref_eholds`): the minus direction against the switch. The switch formula means the trigger
  (`toF_true_iff`, `Proof/Compiler/Guard.lean`, unconditionally for `toFormula true`), and its
  existential closure (`existsFold_sat`) is a model of it changed on the closed variables, and
  conversely where these have values. For the minus direction, the compiler now checks that
  the closed variables are bound by the trigger's atoms (`switchBinds`, in `rebuildNow_now`).
  Where an atom holds its variables have values (`atom_bound`, `switch_bound`), so where the
  trigger holds on `σA` the closure holds on `withObl σA Γ` (`switch_trigger_body`); with
  `kept_let_row_rev` this is `LetMeansFor … .minus` against the switch.
  `kept_now_switch_means` (`Proof/Compiler/KeptLet.lean`) puts both together: a kept `.now`
  let means, on `withObl σA Γ`, the existential closure of its switch formula, in the
  direction its obligation needs (`.plus`, or `.minus` with the exactness and binding that
  `rebuildNow` checks). For a forced filter let, the plus direction is
  `kept_filter_switch_plus` (with `kept_filter_row`), and for an exact one the minus direction
  is `kept_filter_switch_minus` (with `engine_test_row_rev`, `kept_filter_row_rev`). A filter
  let with a snow clause (a probe, or one without patterns) is loaded as a test of its snow
  clause: `snow_filter_def_means` (Assembly), `kept_snow_filter_row`,
  `kept_snow_filter_switch_plus`, and `kept_snow_filter_switch_minus` for an exact one. So every
  `.now` let kind has its switch meaning in both directions, except the minus direction of the
  suppressed filter lets with inexact guards, which get an exact clause (below). 5 benchmarks (`deletion`, `gdpr`, the
  functions example) suppress a filter let whose guard has a function argument, which the snow
  clause turned into a wildcard: its rows over-approximated its switch (a deletion request with
  another owner caused a deletion). `rebuildNow` now marks such a let (`exactClause`: suppressed,
  not caused, one conjunction of guards) and `compileLet` gives it an exact clause
  (`snowExactTriggerToClause`: a fresh variable equal to the argument, as for held tables); the
  minus direction is `kept_snowx_filter_switch_minus` (`snowExactTriggerToClause_exact`,
  `Proof/Compiler/SnowExact.lean`). Every suppressed let is now exact, and `rebuildNow_now`
  says so; for a suppressed table, `rebuildNow_table` says its add trigger is exact.
  Tables (`Proof/Compiler/KeptTable.lean`): `engine_table_rows` (EngineLet) gives the rows of a
  table on the output trace, both ways, as the models of `(¬ rm) S_I a` in the engine's window;
  `interval_window` (`Window.lean`) says the window the compiler gives a table
  (`intervalToWindow`) is the interval of its formula. `kept_once_switch_plus`: a caused `once`
  table means `∃z̄. ◆_I φ`; `kept_since_switch_plus`: a caused `since` table means
  `∃z̄. (g → f) S_I ψ` (`since_rm_ref'`, `toF_false_imp`: where `g → f` holds, the exact remove
  clause does not, as the guards' variables are columns); `kept_since_switch_minus`: the rows of
  a suppressed `since` table (exact add trigger, `tableBinds`) are models of it
  (`simplifyNeg_complete` in `NegComplete.lean`, `toF_false_iff` in `Guard.lean`); likewise
  `kept_once_switch_minus`.
  `kept_now_means` (`KeptNow.lean`) dispatches a kept `.now` let to the theorem for its kind (forced
  filter, snow or exact snow filter, definition), from `KindOf` (which records `isFilter` and the
  params; the compiler makes a let with an exact clause a filter) and `rebuildNow`'s checks;
  `checked_main` is about `compileChecked (strict := true)` (see the verified fragment in
  `lean/compiler/README.md`): obligated `.now` lets have past-only switches.
  `LetObl` asks nothing of an obligation the base structure never asks (`NeverAsked`,
  `let_obl_never`): `replay_sound` puts `Cau_x` and `Sup_x` in Γ for every let, most never asked.
  **C4 for `.now` lets** (`NowBody.lean`): `now_switch_body_plus`/`now_switch_body_minus` move
  `LetMeansFor` from the closure of a past-only switch to the let's body (`normalize_iff`,
  `strip_intro`, `strip_sat_total`; valuations made total with `Val.ext`).
  **C4 for tables.** `typeLet` now records what the switch of each `once`/`since` table is made
  from (`tableReplays`), and `revalidate` makes it again from the let's body (`rebuildTable`,
  before `rebuildNow`; a table with an obligation needs a past-only switch, which takes the
  nokia `script1` benchmark out of the fragment: 77 programs). `replayBodiesOk` (strict) checks
  that each replay has the body of its let in the formula's let map. `rebuildTable_once`
  (`TableReplay.lean`) and `rebuildTable_since` (`SinceBody.lean`) state the rebuilt switch;
  `once_switch_body_plus`/`_minus` and `since_switch_body_plus`/`_minus` move `LetMeansFor` from
  the closure of the switch to the body `∃x̄. ◆_I f` / `∃x̄. f S_I g`. The left side of a `since`
  is normalized with `p = false`; `normalize_iff_false` (`NormNeg.lean`) proves that this keeps
  `guards → filter` (what `toFormula false` means), from `pg_aux`/`pr_aux` at `p = false`
  (`PGI` no longer assumes the outer trigger, which it never used) and `dedup`
  (`guards_dedup`).
  **Dropped lets.** Compression drops many lets that occur in the formula, so their meaning
  cannot come from the engine: `dropped_now_switch_means` (`DroppedMeans.lean`) reads it from
  their rows on `σA`, which are those of their clause (`RowsIn`/`RowsOut`, given by
  `c2_global`), with the snow clause of the switch (`snowTriggerToClause_weaker`, `_exact`).
  `now_let_switch_means` (`LetMeaning.lean`) dispatches a `.now` let to the kept or dropped
  case; the compiler checks (strict) that compression drops only plain lets (`droppedPlain`).
  **Checks for the assembly** (none rejects any of the 77 programs): `switchReservedOk` (no
  switch reads an obligation), `replayBodiesOk` (a replay has the plain body of its let in the
  formula's let map; `replayBodiesOk_spec`), `linkOk` now also checks that each let of `lf`
  has a plain body, is not named like a held let, and has its name and parameters in the
  enforcement result's let map; `letVarsOk` (`compileFront`, on the revalidated formula):
  the body's free variables are parameters, its leading existentials and the closed variables
  of its switch have no parameter's name, and the left side of a `since` reads only
  parameters (`letVarsOk_spec`). `rebuilt_let` (`Rebuilt.lean`) gives a let of the revalidated
  formula as its let in the enforcement result after `rebuildTable` and `rebuildNow`;
  `stages_let_run` (`Counter.lean`) its `compileLet` run, with the counter below `stagesMax`
  (the bound of the fresh variables, for `FreshOk`).
  **Per let, switch then body**: `now_let_body_means`, `once_let_body_means`,
  `since_let_body_means` (`LetMeaning.lean`) give `LetMeansFor` of the let's own body from the
  engine's run, composing the kept/dropped switch meaning with the switch→body lemmas; what is
  left for EndC2 is to instantiate their side conditions from the compiler's exported facts.
  `now_let_compiled`, `once_let_compiled`, `since_let_compiled` (`LetAssembly.lean`) do that
  from `rebuildNow`/`rebuildTable` (with `rebuildTable_once_obl`/`_since_obl`: an obligated
  table's switch is the normalized trigger of its replayed body, made past-only as it is),
  `compileLet`, the replayed body's link to the let's body (`F.beq`, plain), `letVarsOne`
  (`LetVars.lean`) and `switchReservedOk`; what remains per let is the run's placement facts
  (kept/dropped, `c2_global`) and that the numbering keeps parameters apart.
  `kept_once_means` and `kept_since_means` do the same for tables (held tables have no obligation:
  `compileChecked` checks `heldObl`, which `checked_main` returns). The theorems take the engine's window as `hwin : winOf ws p' = winNat d'.window`, which
  `winOf_table` (`WindowLoad.lean`) proves: the loader's windows are one per table without lag
  that has one (`items_windows` in `LoadWindow.lean`, now part of `load_full`), and numbers of
  distinct names differ (`Ok.numName`), given that the items' names are distinct (which
  `compile` checks).
  The plus direction against the switch: `switch_body_trigger` (with `kept_let_row`, it gives
  `LetMeansFor … .plus` for the closure of the switch formula as the let's body).
  A kept let of the compiler's items has its counterpart in the program (`kept_let_ref`, from
  `c2_global`'s map, unique names and `itemRef_name`), and a non-filter let of the program is
  loaded as a definition (`let_loaded`, from `load_full`). On the compiler's side, a `.now` let that is not forced
  to be a filter has its let item, named after it, with `KindOf`'s facts (`compileLets_now`,
  with `compileLets_has` and `compileLet_now_name` in `Proof/Compiler/Kinds.lean`).

  Left for `Covered`: discharging `ex_delay`'s hypotheses, the agreement of `S'` with the
  engine's structure on triggers (`htrans`, `SameAt`); then `OblSem` (`oblsem_list`, the lets'
  clauses, with obligations asked on the structure without virtual events), `Mean.Arity`, and
  C4.
* **C4, from the main formula to the formula with its lets** (`Proof/Logic/Polarity.lean`,
  `Proof/Logic/LetChain.lean`). `readback_sound_lets` (`Final.lean`) lets the derivation be for
  the main formula `φ'` (with let atoms, read on `S'`, whose events of a let are its rows), given
  that `φ'` gives the user's `φ` on `S'`. `sat_mono`: satisfaction is monotone in the events of
  names by polarity (`Pol`: `eq`, `pos`, `neg`, `absent`; `OccP`, `RelP`). `chain_sat`: if `f`
  holds on `S'`, then `let x₁(xs₁) = B₁ in … in f` holds on `S'` without the lets' events
  (`chain_start`), provided each let's rows include its body's models where it occurs negatively
  (`LetMeansFor … .plus`) and are among them where it occurs positively (`.minus`), each body
  using only earlier lets (`ChainOk`). So a let needs exactness only where it occurs positively.
  The compiler computes the polarities (`letPols`) and, in strict mode, checks exactness where a
  let occurs positively (`needMinus` in `rebuildNow`; `rebuildNow_now`/`rebuildNow_table` give the
  facts under `suppressed ∨ needMinus`). `formula_occ` (`OccTr.lean`): the compiler's polarities
  (`F.occs`) give the logic's (`OccP`), for each name as `P` allows it (`Allow`).
  `transfer` (`Logic/Transfer.lean`) puts these together: from the main formula at every
  time-point of `S'` and `ChainOk`, any `φ` without let names that follows from `□ letins L f` on
  structures without let events holds on `S'` — `readback_sound_lets`'s transfer, up to the normal
  forms. Since a let adds its body's models to the events of its name (`Str.extend`), the end
  theorem needs inputs without events named like a let: the run's invariant (`Out`) records that
  each output event is an input event (`inputs ρ`) or caused, and causable (`REv.InDB`), so a
  name neither in the input nor causable has no output event (`out_free`).
  `readback_sound_chain` (`Final.lean`) is the end theorem in the form the compiler's facts give:
  the derivation is for the main formula, `ChainOk` and the polarities hold on the run's
  structure, the input has no events of the let names `LN` (`Adm`), which are not causable, and
  `φ` follows from `□ (let L in φ')` on structures without `LN` events (the normal forms, still a
  hypothesis).
- **The front end's normal forms** (`Proof/Front/`, C4): `Equiv` (same free variables, same models
  on every structure) is a congruence for every connective, `let` and aggregations included
  (`Front/Equiv.lean`). `formula_push` (`Front/PushNegs.lean`): `pushNegs p f` means `f` if `p`, `¬f`
  otherwise. `convertVars` can capture a variable (see the compiler's README); the fragment
  checks its result is α-equivalent to its input (`F.alpha`), and `convert_equiv`
  (`Front/AlphaTr.lean`, from `alpha_sat` in `Front/Alpha.lean`) gives that the result then means
  what the input means (variables numbered injectively). An aggregation is α-equivalent under
  a pairing of the variables of its scope (`Alpha.agg`); `alpha_sat` carries its groups across
  by a bijection of the valuations of the two bodies (`restrict_rel`, `rel_unique`,
  `bij_multiset`). The check is made after `typeFormula`
  too (`frontOk`: the typed formula without its types, `erase`, is α-equivalent to the formula
  given), and `front_equiv` (`Front/Erase.lean`) gives that the typed formula, its variable
  `(x, t)` numbered as `x` (`liftN`), means what the formula given means.
  `pass_equiv` (`Front/Pass.lean`): a pass whose result passes `passOk` keeps the meaning (the
  translation reads `pred'`/`flet'` as `pred`/`flet`, `formula_spec`). `push_equiv`
  (`Front/PushQuants.lean`, `pushQuants` now total): `pushQuants qs f` means the quantifiers `qs`
  applied to `f`, when variables with the same number are equal; `push_top` gives
  `pushQuants [] f ≡ f` for typed formulas whose names have one type each. Its pieces: quantifier
  prefixes and mini-scoping of `∃`/`∀` blocks over `∧`/`∨` (`minis_conj`, `minis_disj` and their
  duals), commutation with `●`, `◆`, `■` and lets, void quantifiers (nonempty domain)
  (`Front/Quant.lean`), the compiler's free variables cover the formula's (`formula_efv`,
  `Front/QuantFv.lean`; the converse without `pred'`, `formula_efv_rev`, `Front/QuantFvRev.lean`),
  and what `sortQuants` returns (`sortQuants_spec`).
  **`pull_sem`** (`Front/PullMain.lean`): `pullLets` keeps the meaning. When the formula has no
  `pred'` or `flet'` (an aggregation is lifted to a let `Agg`/`Top` at its free variables, its body
  pulled: `pull_aggL`, `good_agg`, `rel_agg`, `agg_case`), inlines a let only where its pulled body is an event of variables and constants (see the inlined
  lets below), the let names are distinct and not
  free event names, the variables of a name have one number (a set `Vs` on which the numbering is
  injective) and each lifted let's name has the arity of its columns, the pulled formula `ψ` and
  the lets `L` (translated by `letsB`) satisfy `PullGood`: `ψ` has the free variables of `φ`,
  uses only the free names and the lets, the lets' bodies only the free names and the earlier
  lets (`WfL`), and on every structure `σ` without events of the let names, `ψ` holds on `σ`
  extended by `L` (`extL`) where `φ` holds on `σ`, at valuations defined on its free variables
  (`Rel`). Pieces: inversion lemmas for each step of `pullLetsF` (`Front/PullInv.lean`), the
  structures extended by lets and their agreement (`Front/LetEnv.lean`: `ext_agree`,
  `sub_agree`, `lift_sat` for a lifted let), `Rel` and its congruences and widening to more lets
  (`Front/PullRel.lean`), and the cases (`Front/PullSem.lean`: unary, binary, lifted past
  operators, `since`, user's lets `good_flet`, `∃` chains, `∀` as `¬∃¬`, `∧`/`∨` lists).
  The compiler checks these conditions in `pullChecks` (79 of the 188 test programs pass all the
  fragment checks).
  **`front_sound`** (`Front/Chain.lean`): the whole front end. `lformulaChecked` succeeding
  gives, through its checks (`frontChecks_spec`, `pullChecks_spec`, `lformula_spec`), the
  passes `pushNegs`, the checked passes (`pass_equiv`), `pushQuants` (`push_top`) and
  `pull_sem`. The final `acSimplify` of the formula and of each let body keeps its meaning
  (`letsB_ac`: the structures that the lets extend do not change), and the `□` strip
  (`stripAlways`, now a named function in the compiler, output unchanged) gives the formula at
  `0` when the stripped formula holds everywhere (`stripAlways_sat`). Conclusion: the lets `L`
  and the closed formula `φ'` that it returns satisfy, on every structure without events of the
  lets' names, `(∀ i, (let L in φ') at i) → φ at 0`.
  **`readback_sound_front`** (`Proof/EndFront.lean`): `readback_sound_chain` with this
  normal-form premise discharged. The formula enforced is now the typed formula that the user
  gives to `lformulaChecked`, and what remains asked of a run is about the formula and lets
  that it returns: the rewriting `Rw` (`run_derivation`) and the lets' `ChainOk`.
  **`Clean`** (`Front/CleanF.lean`, `Front/CleanLets.lean`): the compiler now checks that every
  bound variable of the returned formula and let bodies is bound once and occurs only where it is
  bound, and that no let body binds a parameter (`cleanOk` in `lformulaChecked`; all 79
  programs of the fragment pass). Such a formula is `Clean` in any context that binds none of
  its bound variables (`uniq_clean`), so the formula is `Clean` in the empty context and each
  let's body in the context of its parameters (`front_clean`), and `readback_sound_front` no
  longer asks for it.
  **The lets' chain** (`Front/Pols.lean`): the polarity of a name is what the compiler's
  `letPols` lists for it (`polOf`). `compileFront` (the strict `compileChecked` on the
  enforcement result of `lf`, after `linkOk`: that result replays `lf`'s formula and has its
  lets) checks `polsFrontOk`: `letPols` is closed on `lf`'s formula and on the body of each let
  with each of its polarities, a body has no occurrence of its own or a later let, and the let
  names are distinct; `frontOutOk` (in `lformulaChecked`) adds that the formula and bodies have
  no aggregation or let and that a body's free variables are parameters. Hence the formula
  occurs as `polOf` allows (`occ_main`), and `ChainOk` holds for the lets when each means what
  its polarities ask (`chain_of`). **`readback_sound_compiled`** (`Proof/EndFront.lean`): the
  end theorem from `lformulaChecked` and `compileFront`; what a run must still give is the
  rewriting `Rw` of `lf`'s formula covered by the rules (`run_derivation`), `OblSem`, and
  `LetMeansFor` for each let and each of its polarities (the C3 let lemmas, `KeptNow.lean`,
  `KeptTable.lean`). All 79 programs of the fragment pass the new checks; `.ef` output unchanged.
  **`readback_sound_run`** (`Proof/EndRun.lean`): `readback_sound_compiled` with the derivation
  of each run from `run_derivation` (C3). The replayed formula is that of `lf` (`Front/Link.lean`:
  `linkOk` now also checks that it is plain and has one type per variable name, so it means
  what `lf`'s formula means, `link_formula`, and numbering by name is injective on its
  variables, `link_inj`); the replay of the rebuilt clauses (`checked_main`) and the static
  checks of `compile` (`compile_reserved`) are discharged; `run_derivation` now makes the
  structure agree on any set of names `E0` with the formula's (here: the user formula's and the
  replayed formula's). What remains assumed: the global facts of the loaded program (`hrule`,
  `hexd`, `Agree`, `Compat`, ...) and, per run, the structure `σA`, its obligations `Γ` and what
  `covered_main` and the lets' obligations ask of them (`hrun`).
  **Injectivity on the names used** (fix of a vacuity): these theorems used to assume that the
  numbering of names was injective on *all* strings (`Function.Injective N.var`, `N.ev`). Numbers
  are `U32`, so no numbering is, and the theorems held vacuously. They now assume injectivity
  only on finite lists that the compiler computes: `frontNames false m f` (`frontStages`) lists
  the variable names of every formula of the front-end passes (typed, and as `passOk` reads
  them) and of the lets' parameters, and the event names free in the formula `pullLets` reads
  and of the lets. `front_sound`, `front_clean`, `readback_sound_front`, `readback_sound_compiled`
  and `readback_sound_run` take `VarInj N {x | x ∈ (frontNames false m f).1}` and `EvInj` on its
  second list (with `letPols`' names for the polarities). The lemmas below were localized:
  `convert_equiv`/`pass_equiv`/`push_top`/`front_equiv` (on the variables of both formulas),
  `formula_efv_rev` and `fv_corr` (on the formula's variables; `pull_sem` now also returns that
  the pulled formula's variables are in `Vs`), the `pullLets` cases (`EvInj N E`, with `Pre`
  recording that the free event names and the lets' names are in `E`), `formula_uniq`/`sep_list`
  (on the formula's variables, `bvF_all`), `chain_of`/`polOf_let` (on the lets' and `letPols`'
  names), and `link_inj` (`linkOk` now also checks that the replayed formula's variables are
  `lf`'s). `frontNames_eq` and `frontNames_lf` relate the list to the passes' results.
  The same flaw was in C3: `hinj`/`hinj'` (the number of `Cau_x`/`Sup_x` is no other name's)
  ranged over all strings `x`, which no `U32` numbering satisfies. `x` now ranges over a set `Xs`
  that also bounds the obligations of `Γ` (`hΓ : ∀ o ∈ Γ, ∃ x ∈ Xs, ...`), in practice the
  lets' names (`main_trigger_withObl`, `covered_main` and their callers, `readback_sound_run`).
  No other hypothesis of the end theorems ranges over all names.
  **`readback_sound_loaded`** (`Proof/EndLoad.lean`): `readback_sound_run` on the loaded
  program (`Load.load pg = .ok l`), with the rule of each effect from `clause_rule` instead of the
  hypothesis `hrule`, and the loader's states (`hok0`, `hoksf`, `h0`) from the loader's run, now
  a named function `loadGo` whose final state is `sf`. What `compile` makes before compression
  is the compiler's `compileStages` (items, rules of each clause, `known`; `compile` and it share
  `findLet`, `Item.letDef?`, `Item.table?`; same output). New assumptions in place of `hrule`:
  the names of what `compileStages` returns get distinct numbers (`hNI`, to be discharged by
  `c2_global`'s `NamesInj`), and per run the rows of the lets compression drops come from their
  clause (`RowsOut`/`RowsIn`, also given by `c2_global` for its `σA`).
  **`readback_sound_c2`** (`Proof/EndC2.lean`): `readback_sound_loaded` with the names
  numbered by the loader: `M = mkNames sf off Ys` (the loader's numbers, and `off`/`Ys` for names
  the loader does not number) and `N = strNames M` (`liftN N = namesOf M`). Discharged: `Compat`,
  `DomOk` (assuming floats with the same bits are equal: Lean's `Float` is opaque), `Agree`
  (`mkNames_agree`), `NamesInj` (`mkNames_namesInj`), and per run, through `c2_global` on the
  engine's structure, the structure `σA` itself (`runA`: unordered, extended by the dropped
  lets), `CmpOk`, `Reord` (`Step` keeps the orders), `SameAt`, the dropped lets' rows, the
  events of the loaded names and `σA.τ` (`extItems_τ`). New assumptions: the loader-state facts
  `c2_global` asks (`horders`, `hcalls`, the offsets `off`, `hvs`, and per item list `hstage`),
  the comparison semantics `T` (`heq`, `hfn`), and per run that the engine's events are of
  loaded relations and its comparison events are `T`'s.
  `hsv`, `hinj`, `hinj'` are discharged too (`mkNames_var_unique`, `mkNames_rel_unique`), given
  that the loader numbers `_start` (or it is in `Ys`) and `Cau_x`, `Sup_x` for `x ∈ Xs`.
  `hexd` (the excuse of a deferred effect implies its `ξ`) is asked only of the rule `rd`
  compiled from the effect `e` (`EffRule`, `CoverMain.lean`): stated for every rule it was
  unsatisfiable, as the excuse of an unrelated rule says nothing of `e`.
  It is also a conjunct of the per-run hypothesis `hrun` now (in `EndRun`, `EndLoad`, `EndC2`),
  about the run's own `σA` and `Γ`: stated for every `σA`, `Γ` it was unsatisfiable too.
  The per-run hypotheses (`hAr`, `hder`, `hrun`, from `Final.lean` to `EndC2`) are asked only of
  admissible traces (`Adm ρ`), as `SoundEnforcer` is: facts such as arities or the events being
  of loaded relations hold only for well-formed input. `har` is asked only of the let names.
  **`hexd` is now proved in `EndC2`** (`hexd_of`, `Proof/Compiler/HexdOf.lean`, from
  `ex_delay`): the held let of the effect is the replay's (`heldOk_spec`; the compiler sets the
  let map's entry from it, `heldFix`, and checks `heldNamesOk`), and its trigger's filter has a
  formula (`heldOk_filter`, from `pastUnder_some`: `pastUnder` keeps formulas defined). Its
  table comes from `held_prov` (`Proof/Compiler/HeldProv.lean`): `compileStages` makes it
  (`stages_held_item`), compression keeps it (`kept_table_ref`), the loader loads it with its
  window and without an order (`table_loaded`, `winOf_table`), and the engine has it
  (`table_engine`). In place of `hexd`, `EndC2` assumes `Check.meaningOk l` (like `Check.ok`, a
  check of the loaded program), that the loader numbers `_tp` and gives it no order (`htpn`,
  `htpo`), that the engine's windows are the loaded ones (`hw`), and per run that table rows
  have the relation's arity (`harT`), that the `_tp` rows at `k` are `[tpv k]` (`htp`), and
  that `≥` on time-points in the tables orders them (`hge`).

  **The lets' meaning is now proved in `EndC2`** (it was the conjunct `hmean` of `hrun`):
  `let_means` (`Proof/Compiler/LetGlobal.lean`) gives, for every let of the user's formula and
  each of its polarities, `LetMeansFor` of its body on the run's structure, from
  `now/once/since_let_compiled` with the compiler's exported facts and `c2_global`'s placement
  facts (kept items are loaded, numbered and, not being aggregations, have no order:
  `order_none_of_item`; dropped lets are plain and have the rows of their clause). `c2_global`
  now runs with the fresh-variable bound `stagesMax`. In place of `hmean`, `EndC2` assumes that
  the loader numbers the fresh variables below `stagesMax` and the lets' parameters (`hfresh`,
  `hargN`: static loader facts, like `hstage`), and that the obligations are those of lets
  ; a let's event is not an obligation's by `oblNamesOk` (`oblNamesOk_apart`).
  **Γ, `P`, `Hyp` and `hEo` are proved too**: Γ is the `Cau_`/`Sup_` obligations of all let
  names (`letObls`), `P` is `NegP` (was `True`), `Hyp` comes from `hyp_neg` (was `hyp_noNeg`),
  and no event of the formula is an obligation's by the check `evsApart` (run by `efc
  in-fragment`; an assumption `hapart` of `EndC2`, decidable) with `formula_names`. What `hrun`
  still asks of a run, beyond engine facts (`hσC`, `hTC`, `harT`, `htp`, `hge`), is the list of
  the lets' obligations with `LetObl` (from `let_obl_recipe` and its kin in `Top.lean`, given
  `let_means`).

  **The lets' obligations are now proved, and the end theorem is `readback_sound_static`**
  (`Proof/EndStatic.lean`; C3 complete, no `sorry`, only the standard axioms):
  - `lets_obl_all` (`Proof/Compiler/LetObls.lean`) gives the `LetObl` list over
    `letObls N tnf'.letNames` (`Proof/Logic/OblList.lean`, `letObls_list`): an obligation that an
    effect raises (`Raised`) holds by its recipe (`let_obl_raised`, from `oblRecipesOk`,
    `recipeBodiesOk`, `recipesFrontOk` and `extraOk`, `Efc/Extra.lean`; held excuses: `HeldAll`); the
    others are never asked (`let_obl_never`). `EndRun` proves it from the front end's lets
    (`letsB_mem`, `front_clean`, `fv_args`); `EndC2` proves the names apart (`hdisL`, `hfunL`)
    from `oblNamesOk` (`oblNamesOk_cs`).
  - The loader's static facts (`horders` … `hargN`) are discharged by the check
    `StaticCheck.staticOk` (`Efc/StaticCheck.lean`, `Proof/Static/Facts.lean`, `static_facts`),
    with the numbers of the unnumbered names given explicitly (`staticOff`, `staticYs`).
  - `NeverAsked` for the obligations no effect raises (`Proof/Never/Never.lean`,
    `never_asked`): their events in a run's structure come from the dropped lets, the input, the
    fixed events or the heads of rules (`extItems_src`, `os_event_src` of
    `Proof/Provenance.lean`); the check `Never.neverOk` (`Efc/Never.lean`) excludes all but the
    input, which `Adm` excludes (`hAdmO`).
  - `efc in-fragment` runs `extraOk`, `staticOk` and `neverOk`; the fragment is 71 of 191
    programs (one fewer than before: a since-shaped let recipe).
  - What `readback_sound_static` still assumes of the loader is the arity under `S` of the lets
    that compression drops (`hιD`), a fact about `S`.

  **The end theorem: `endToEnd : EndToEnd`** (statement `Spec/Final.lean`, proof
  `Proof/EndFinal.lean`; no `sorry`, axioms propext, Classical.choice, Quot.sound). For a typed
  formula `f0` that the compiler compiles and loads into `o` (`Fragment.build`) and that is in
  the verified fragment (`Fragment.inFragment`, `../compiler/Efc/Fragment.lean`: the only
  hypothesis on the compiler, and what `efc in-fragment` runs), the engine on the loaded program
  (`EngineOf`) is a sound enforcer (`SoundEnforcer`) of the formula's meaning `φ`. The other
  hypotheses are on the environment, and every definition they name is in `Spec/`
  (`Spec/Env.lean` holds those moved out of `Proof/`):
  - `VocOk`: the semantics `S` types the program's names (`Typed`, `AggArity`, `FunTyped`; filter
    lets have their parameters' arity, comparisons are binary, lets and their obligations the
    arity of their arguments, dropped lets that of their parameters, and so do the lets of the
    formula the front end pulls, inlined or kept (`VocOk.inl`, `Efc.frontLets`); the strict functions are
    stable; equal operators of the program have the same arity and meaning, `VocOk.ops`, since
    the formula's aggregation is numbered by the first of them, `aggNum`);
  - `CmpsOk`: the comparisons mean the functions of the formulas and the engine's tests, and `≥`
    orders the values of the time-points;
  - `AdmOk`: admissible inputs have events of the program's relations only, and none of its
    lets (`AdmOk.inl`: nor of the lets the front end inlines), obligations, checks or `_tp`;
  - `CauSup` and lets (kept or inlined by the front end) not causable; Lean's `Float` with equal bits equal.
  The run facts of `readback_sound_static` are proved: the comparisons' events (`cmp_rows`,
  the loader now declares all six comparison relations, else the theorem held vacuously), `≥`
  (`cmp_tables`), `_tp` (`tp_rows`), the tables' rows' arity (`Run/Tables.lean`, `TabRB.lean`),
  the arity of every interpretation of a run (`Run/Arity.lean`, `readback_arity`: inputs by
  their type, fixed rows by the tests, caused events along the run by `run_evOk`, definitions by
  `DefAr`). The names of the formula are numbered apart and its events not lets' plain
  (`Names/Names.lean`, from `NameCheck.nameOk`). Fragment: 71 of 191 programs (unchanged).
- Lets defined by `SINCE` (`f S_I g`) are in the fragment: their recipes have an extra filter
  (`Sup_x`: the let itself; `Cau_x`: its negation) and one part (cause `g`, `0 ∈ I`; suppress
  `f`, `0 ∉ I`) or two (suppress `f` and `g`, `0 ∈ I`). `EF.sinceRecipeOk` checks this shape
  against the let's body (`F.beq`), `sinceRecipeOk_spec` (`Compiler/SinceRecipe.lean`) reads it
  back, and `lets_obl_all` dispatches to `let_obl_since_cau`/`_sup0`/`_sup` (`Compiler/Top.lean`,
  now for any extra filter `F.beq`-equal to the request). Fragment: 75 of 191 (`25_since_cau`,
  `26_since_sup_lr`, `63_since_metric`, `66_since_lower_sup`); cmpef/cmpcore 337/0.
- Raised lets may carry an enforcement type (`LET x(…)+ = …`): `extraOk` only asks that their
  bodies' free variables be parameters, and `VocOk.lets` (`Spec/Final.lean`) now gives every
  let's name its argument count, typed or not. Fragment: 78 of 191 (`13_let`, `clean_logs`
  twice): every program lost to C4 is back. cmpef/cmpcore 337/0; axioms of `endToEnd`:
  `propext`, `Classical.choice`, `Quot.sound`.
- **Lets that read the future** (`Proof/Future/`). A let whose body reads the future is
  compiled as a suppressed, non-caused let whose switch over-approximates the body
  (`makePastOnly true`, checked `F.beq`-equal to `pastUnder false` and plain: `over_ts`,
  `Switch.lean`); its rows then contain the body's models (`future_let_compiled`,
  `LetPlus.lean`; `future_let_means`, `LetMeans.lean`, the `.plus` meaning). The logic's
  structure is no longer the engine's `withObl σA Γ` but `withObl (withFut σA (withObl σA Γ) Fs) Γ`
  (`Sem.lean`), in which the lets `Fs` that read the future have exactly their bodies' models
  (`withFut_means`); the two structures differ by polarity (`futPol`, `rel_fut`, `Rel.lean`): the
  future lets and their causation grow, their suppression shrinks. The derivation
  (`covered_main_fut`, `let_obl_fut`, `run_derivation`, `lets_obl_all`) is carried out on the
  logic's structure, given four transfer bundles (`OccMain`, `OccLet`, `SigE`, `EffAll`,
  `Cover.lean`), which `Discharge.lean` and `Off.lean` derive from the compiler's check
  `EF.futureOk` (`compileFront_future`): the triggers read the future lets and their causation
  only positively and their suppression only negatively; effects act on none of them but to
  cause a suppression; the bodies of the lets and of the held lets (held excuses) name none of
  them (`heldOk_names`, `HeldNames.lean`); no other let has a future let's sanitized name; let
  names are distinct. The loader's names tell the future lets apart (`hinjF`, from the item each
  is compiled to, in `EndC2`). With no future let, `Fs = []` and the structures coincide
  (`Nil.lean`). Fragment: 81 of 191; cmpef/cmpcore 337/0; axioms of `endToEnd`: `propext`,
  `Classical.choice`, `Quot.sound`.
- **Held excuses in the lets' clauses** (no more `letsHeldFree`). The compiler now rebuilds the
  lets' clauses replaying each recipe part with the formula's held lets (`rebuildLet sg held`,
  `EF.mainHeld`), not the part's own (a prefix of them: `replay` only checks that a held excuse's
  let is there, so the clauses are the same; cmpef/cmpcore 337/0). The excuse hypothesis `hexd`
  of the end theorems is now stated for every context whose held lets are the formula's, and
  the let-obligation theorems take it with the transfer of the excuses to the logic's structure
  (`Future.HeldAll`: `HexdOn` and `EffAll`, `Cover.lean`; `covered_let_fut`, `covered_let_x`,
  `let_obl_*`, `lets_obl_all`). Fragment: 106 of 191; axioms of `endToEnd` standard. Left: 39
  α-renamings (`convertVars`), 14 future lets whose past-only switch is not an
  over-approximation, 8 `pred'`/`flet'`, 7 obligations on a `prev` table, 4+4+2+2+1 lets
  without a switch or with an inexact one, 3 inlined by `pullLets`, 1 `dropDeadParams`.
- **Lets defined by an aggregation** (`let_means`, agg branch; `Compiler/AggLet.lean`). The
  compiler records the replay of an aggregation let's body (`aggReplays`), rebuilds its switch
  from it (`rebuildAgg`: the normalized trigger of the aggregated formula, past-only) and
  checks on the revalidated formula that the switch is the body's (`aggLetsOk`/`aggLetOk`:
  operator, term, groups and result, guards binding the formula's free variables, one type per
  name, no reserved name). `agg_let_compiled` then chains: the let's events on `σA` are the
  engine's events of its relation with columns reordered (new conjunct of `c2_global`); the
  engine aggregates its clause (`engine_agg_rows`); the clause is the trigger's formula
  (`agg_def_means`), which means what the body's formula does (`normalize_iff`) with the same
  free variables (`aggVars_fv`, `fv_corr`); the program's operator is the formula's: the spec
  numbers an aggregation by the first operator of the program that is it (`aggNum`,
  `strNames M ops`), and the new `VocOk.ops` assumption says that equal operators of the program
  have the same arity and meaning (`agg_sat_omega`); and the columns are in the order of the
  groups then the result (`agg_cols`). Logic: an aggregation occurs in its formula with both
  polarities (`OccP` of `.agg`, `sat_mono`; the compiler's `Form.occs` now lists them so).
  Top-k aggregation lets stay outside the fragment (1 program). Fragment: 120 of 191.
- **Float constants in the α check.** `Dom.same` relates floats with equal bits; `convert_equiv`,
  `pass_equiv`, `front_equiv`, `front_sound` and the `readback_sound_*` theorems take the
  hypothesis `hfl : ∀ a b : Float, a.toBits = b.toBits → a = b` (the one `endToEnd` already
  assumes for `DomOk`, so the top-level statement is unchanged). Fragment: 130 of 191.
- **`prev` tables with obligations** (`let_means`, prev branch; `Compiler/PrevTable.lean`,
  `Compiler/KeptPrev.lean`, `Compiler/PrevLet.lean`, `EngineLagged.lean`). The compiler records
  the replay of a `prev` table's body (`tableReplays`), rebuilds its switch from it
  (`rebuildTable`: the past-only normalized trigger of the body under `●_I`), and `oblSwitch`
  admits it. The proof mirrors `once` tables: the loader makes the table a lagged definition
  whose window is the table's (`DefOf` now records it; `lagWin_eq`); the engine's rows of a
  lagged definition are the models of `●_I` its clause (`engine_lagged_rows`, from
  `lagged_meaning`); so the kept table means its switch in both directions
  (`kept_prev_switch_plus`/`_minus`, via `prev_def_means` and `triggerToClause_exact`), and the
  switch means the body (`prev_switch_body_plus`/`_minus`). `KindOf` of a `prev` table now has
  its columns, and `letVarsOne` checks a `prev` table's switch like a `once` table's.
  Fragment: 137 of 191.
- **Lets with only a best-effort trigger** (`let_means`, no-switch branch; `Compiler/BestLet.lean`,
  `Compiler/BestKept.lean`). A let whose body does not normalize is a filter let whose clause is
  its best-effort trigger. `typeLet` now records its body's replay (`nowReplays`), and when the
  let occurs `rebuildNow` makes the trigger again (`normalizeTriggerBestChecked`: the guards
  pulled where they can be, a quantified trigger refused) and requires it exact, binding the
  parameters, if the let occurs positively; caused or suppressed such lets are refused. The
  trigger has the models of the body (`bestChecked_iff`, from `pullGuard_ok`/`_rev`); the let's
  item is a filter with the trigger's clause (`stages_let_none`); where the trigger holds the
  engine has a row (`kept_ftrigger_switch_plus`, via `ftrigger_def_means`) and a row is a model
  of the exact clause, hence of the trigger (`kept_ftrigger_switch_minus`, via
  `triggerToClause_exact`); `now_switch_body_plus_of`/`_minus_of` (the `.now` lemmas for any
  trigger with the body's models) give the body. `letVarsOne` and `switchReservedOk` now also
  check the best-effort trigger. Fragment: 145 of 191.
- **`acSimplify` looks through `pred'` again** (in both compilers, so that the minitwit GDPR
  policies compile). `Form.plain` now excludes `pred'`, `unpr'_plain` says that `unpr'` is the
  form of a plain formula, and `acSimplify_sound` is unchanged. The three `-fix-since` GDPR
  policies are reported apart from the 191 (OCaml and Lean outputs identical); they are not in
  the fragment yet (`dropDeadParams`, then `fixSince`).
- **`fixSince` proved** (`Front/FixSince.lean`). The compiler's `pullLets` rewrote `S` under
  `fixSince` inside its recursion; the rewriting is now a pass of its own before it, `fixS`
  (`Efc/Normalize.lean`; `pullLets false` then runs on its result; output unchanged, 337/337 `.ef`
  files and the three GDPR policies), and `pullChecks` runs on `fixIf fixSince f7` instead of
  refusing `fixSince`. `fixA_equiv`: with a full interval, `f S g ≡ ◆g ∧ ¬((¬g ∨ ¬◆x) S x)` for
  `x = ¬f ∧ ¬g ∧ ●◆g` (the last `g`, `Nat.findGreatest`, is before any `x` that is after it);
  `fixB_equiv`: `f S_I g ≡ (f ∨ ¬◆g) S_I g`. `formula_fixS` lifts both through every connective
  (`Equiv` congruences). `front_sound` and the end theorems take `fixSince` as a parameter
  (`lformulaChecked fs`); `frontNamesAt fs` lists the names of the passes with or without it, and
  `frontNames` (used by the static and name checks) is the union of both, so that the end
  theorem's statement (`Spec/Final.lean`) quantifies over `fixSince` (`Fragment.build`,
  `Fragment.inFragment` take it). The GDPR policies now stop at `dropDeadParams` (the next
  blockers, peeled off one by one: `unrollLet`, `simplify`, `acSimplify` of a let; past those the
  compiler-side checks all pass). Scripts: `../compiler/test/fragment.sh` counts the
  fragment and reports the GDPR policies (with `-fix-since`) apart; `compare.sh` compares them
  too.

Found on the way: suppressing `g U_I h` with `0 ∈ I` made only `g ∧ h` false at the current
time-point, which is unsound; fixed in both compilers (`../compiler/README.md`). The
past-only formula of a held table (`make_past_only true`) did not always imply the held
formula; held tables now use `pastUnder` (no test program changes).
The add clause of a held table made a guard's argument that is neither a variable nor a
constant a wildcard, so that `delete(d, i, "bob")` excused the duty `◇ delete(d, i, owner(d, i))`
(`deletion.mfotl`, `gdpr.mfotl` of the benchmarks); fixed in both compilers (an exact clause,
with a fresh variable equal to the term).
- **The lets `pullLets` inlines proved** (`Front/Inline.lean`, the `flet` case of `pull_sem`).
  `pullLets` inlines a let without a type (enforcement) whose pulled body has height ≤ 1. Its
  normal run keeps such a let in its map and substitutes it at its uses; the compiler now runs
  `pullLets true` (`pullLetsRun`, falling back to the normal run outside the fragment; output
  unchanged, cmpef/cmpcore 337/0), whose inlining substitutes the let in the rest of the formula
  (`subE`) before pulling it, and the proof covers this run. In this run the compiler inlines a
  let only when (else it throws, so the program is outside the fragment): the pulled body is an
  event `r0(ts)` of variables and constants (`F.isAtomPred`) that uses exactly the parameters,
  the let's name is not in it nor bound again, the event `r0` is free in the body or one of
  its lets, the uses of the let have variable or constant arguments (`subAtom`), no later let
  has the name of `r0` or of a let of the body, and all lets of the formula have distinct names
  (`pullChecks`; it no longer counts the lets, `fletCount` and `PullCount.count_le` are gone, and
  it no longer compares the two runs). `good_inline`: the let `e(x̄) := r0(ts) in b` means `b`
  with `r0(ts)[x̄ ↦ us]` for `e(us)` (`sub_formula`, the semantic substitution lemma over every
  connective; `atom_rel`, `substOf_spec`), when the numbering is injective on the names involved,
  `e` has the arity of its parameters and the structure has no `e` events; `syn_formula` gives
  the syntax facts of the result (same lets, no `pred'`, names and variables among the
  original's). `PullGood`'s structures have no events of the lets of the formula (`lnm`, kept or
  inlined), and `pull_sem` takes the list `Ar` of all the lets of the formula with their arities
  (`F.letArs`; distinct names, numbered injectively, of the arities of their parameters).
  End to end: `frontStages` lists the let names of the formula `pullLets` reads among the event
  names (`frontLetsAt`/`frontLets` lists them with their arities), `relD` gives every event
  name of the front end that the loader does not number a number of its own (so the static
  checks' injectivity covers inlined lets), `nameOk` checks that an inlined let has no polarity
  in `tnf` (`inlPolsOk`), and the kept-out names `LN` of `readback_sound_compiled` include the
  inlined lets'. The end theorem's statement gains `VocOk.inl`, `AdmOk.inl` and the hypothesis
  that inlined lets are not causable. Fragment unchanged (145 of 191): the 10 programs with an
  inlined let now pass `pullLets` and stop later (3 static checks, 5 a let left in the formula, 2 a
  future `compute` let); axioms of `endToEnd` standard, no `sorry`.
- **Programs with an inlined let in the fragment** (148 of 191, +3: `agent_banking` b2, b7,
  b8). `eventsOk` and `plainOk` asked every event name of `f0` to be a kept let or numbered by
  the loader; they now also let it be a let of the formula `pullLets` reads (`frontLetsAt
  fixSince`: `staticOk`, `nameOk` and `Fragment.checks` take `fixSince`). In the proofs, the
  premise "not a kept let's number" of `hn`, `hevn` and of the agreement domain (`hnE`, `E0` in
  `EndRun.lean`) is joined by "not the number of a let `pullLets` reads", which the kept-out
  names `LN` of `readback_sound_compiled` cover.
- **`unrollLet`'s instances proved** (`Front/SubstSem.lean`, `Front/Unroll.lean`; 158 of 191, +10:
  the programs with a `pred'`/`flet'`). `unrollLet` keeps a let `r(x̄) = g` of height ≤ 1 as
  `flet'` (dropped) or `flet` and writes each use `r(ts)` as `pred' r ts b`, `b` the body at
  the arguments; `pullLets` reads `pred'` as `b` and `flet'` as its continuation (`F.inl`), so
  the compiler now runs `pullLets` on `F.inl f8` (`lformula`, `frontStages`) and `pullChecks`
  checks, before that, `F.primeOk`: each `pred'` is an instance of the let in scope
  (`instOk`, on names without types: the arguments are variables and constants, the let's body
  read by `F.inl` has no aggregation or let, its free variables are parameters, it binds no
  variable of the arguments, the instance's free variables are the arguments', and `F.inl b` is
  α-equivalent to the body with the arguments substituted, `subst`), no `pred r` reads a dropped
  let, and no let body in scope reads a let's name. `sbs_formula`: on a formula without
  aggregation or let, `subst m g` at `v` means `g` at `v'` when `v` gives what `m` puts for each
  variable the value `v'` gives it (`Ag`) and nothing `m` puts has a variable `g` binds.
  `inst_sem`: an instance means its let's body at the arguments (with `convert_equiv` for the
  α-check and `fv_corr` for the free variables). `unroll_sem`: `F.inl f` means `f` on every
  structure without events of `f`'s lets, by a logical relation (`UInv`: the two structures
  agree but on the dropped lets, every let's events are its body's on the inlined side, no
  events of the lets to come; `UR`). `front_sound` now chains `unroll_sem` before `pull_sem` (on
  `F.inl f8`, with `Ar := F.letArs f8`, `letArs_inl`). `frontStages` lists `F.inl f8` among the
  stages, the instances' variables (`F.primeVars`) among the variables and `F.freeEv (F.inl f8)`,
  `fNames f8` among the event names. cmpef/cmpcore 337/0; axioms of `endToEnd` standard, no
  `sorry`.
- **Table operator lets proved** (`Compiler/TopLet.lean`; 164 of 191, +6: `dbscan` ×2,
  `grubbs` ×2, `52_grubbs`, `83_afun_result_order`). A let whose body is a table operator
  `[ȳ] <- fn(t̄; ḡ; φ)` (`.top`) now passes the front end (`F.aggPlain` accepts `.top`) and
  `aggLetOk` checks its switch as it does an aggregation's: function, terms (`Term.beqList`),
  groups and results, results distinct and none a group (after `san`), one parameter per group
  and result, guards binding the free variables of `φ`. **Spec change:** a table operator `fn`
  is numbered as the program's first Python operator `fn` (`topNum`, `strNames M ops`; it was
  `0`), as `aggNum` numbers aggregations; `VocOk.ops` (equal operators mean the same) is
  unchanged. Proof: `top_let_compiled` follows `agg_let_compiled` with a list of result
  columns (`rebuildAgg_top`, `rebuildTable_top`, `compileLet_top`, `kept_top_ref`, the loader's
  `TopOf`/`items_top_out` in `load_full`, and the existing `top_def_means`). cmpef/cmpcore
  337/0, GDPR 3/3 same; axioms of `endToEnd` standard, no `sorry`.
- **Future lets with a negative switch proved** (`Compiler/NegHyp.lean`, `Compiler/NegOk.lean`,
  `Future/NegP.lean`; 178 of 191, +14: the GDPR-style `Exists…` lets read under a negation that
  look into the future). Such a let `x` gets three relations: `x`, `x_pos` and `x_neg`;
  `fixPredicateNames` makes the triggers read `x_neg` where they read `x` positively and
  `x_pos` where they read it negatively. **Compiler change (strict mode only):** `x` and
  `x_pos` now get the over-approximating switch (`makePastOnly false`, checked `F.beq` to
  `pastUnder false`), like `x_neg`. The OCaml compiler gives them `makePastOnly true`, but no
  trigger reads either of them (`negOk`/`negNamesOk`/`posUnread`), so the programs behave alike;
  `efc dump-ef` in non-strict mode is unchanged (cmpef/cmpcore 337/0). Logic side: `P` is
  `NegP N G` (for `x ∈ G = negLets tnf`, `x → x_neg` and `x_pos → x`); `Hyp` comes from
  `hyp_neg`, which replaces `hyp_noNeg`/`noNegSwitch`. In `EndRun`, `futLets` adds a dead let
  `x_pos := ¬⊤` for each `x ∈ G` (`deadLet`, `DeadOk`), and `negP_fut` proves `P σF`. `hrun`
  gains four conjuncts: injectivity of `san (x_pos)` and `san (x_neg)`, no formula event equal
  to an `x_pos`, and the plus meaning of `x_neg` (`hnegp`, from `future_let_means` with
  `vn = x_neg`). New fragment check `posApart` (formula names apart from `x_pos`; an assumption
  `hposA` of `EndC2`/`EndStatic`). cmpef/cmpcore 337/0, GDPR 3/3 same; axioms of `endToEnd`
  standard, no `sorry`.
- **Exact clauses for lets that occur positively, in both directions** (`Compiler/SnowExactW.lean`;
  183 of 191, +5: GDPR-style `Exists…` lets with a guard such as `ds_deletion_request(d, i,
  owner(d, i))`, and one exact let that also occurs negatively). **Compiler change (strict mode
  only):** a `.now` let with inexact guards that is suppressed *or occurs positively*
  (`needMinus`) gets the exact clause (`snowExactTriggerToClause`: the guard's terms become
  fresh variables equal to them) without having to be a probe filter let, and stays a pattern
  let (`isFilter` no longer forced by `exact`); an exact clause may now also occur negatively.
  The OCaml compiler gives such a guard a wildcard (`ds_deletion_request(d, i, _)`), which
  over-approximates the let and so can cause `notify_proc` for a deletion request whose third
  argument is not the owner; the strict program keeps `_ep0 == owner(d, i)`. Proof:
  `exactPatterns_sem` (guards to patterns with fresh variables, the forward converse of
  `exactPatterns_rev`), `snow_nil_weaker`, `snowExactTriggerToClause_weaker`; `snowC ex` (exact or
  snow clause) with `snowC_weaker`/`snowC_exact` replaces `snowTriggerToClause` in the let
  lemmas (`let_row`, `let_row_ref`, `let_def_means`, `kept_*`, `dropped_now_switch_means`), so
  `kept_now_means` loses `hexc` (exact ⇒ minus) and `KindOf` loses `ex → isFilter`.
  cmpef/cmpcore 337/0 (non-strict output unchanged), GDPR 3/3 same; axioms of `endToEnd`
  standard, no `sorry`.
- **`HISTORICALLY` as `¬ONCE ¬`** (185 of 191, +2: nokia `del-1-2`; a third, `event_platform`,
  was already in but took 112 s against the script's 120 s timeout, now 400 s). **Compiler change
  (both compilers, all modes):** `pushNegs` turns a positive `■_I g` into `¬⧫_I ¬g`, as it
  already did for a negative one (`⧫_I ¬g`). There is no historically switch, and the OCaml
  compiler compiled a positive `■` to `true`, so the old program under-enforced `del-1-2` (an
  **OCaml bug fix**; the 2 cmpef/cmpcore diffs, 64 and 300, are both `del-1-2`, and OCaml and Lean
  agree on the new output). Proofs: `Front/PushNegs.lean` (`Equiv.since … |>.neg`) and
  `Compiler/PushNegs.lean` (`Eqv.neg (Eqv.once I he)`, with `UFormula.historically` unfolded).
- **Dead parameters with renaming** (186 of 191, +1: 229; also the first GDPR blocker). The
  verified mode drops a let's dead parameters under a new name (`ddName`, `E_dd`) and keeps the
  input's let, of its source arity (events have one arity per name). Proof:
  `Front/DropDead.lean`. The invariant `DInv` between the structure of the input (`σ₁`) and that
  of the output (`σ₂`): they agree but on the lets' names; the input's lets out of scope and the
  output's (`W`) have no events; a let in scope has at its arguments the events its new version
  has at the kept ones (`bnd`). `DR env φ ψ`: `ψ.fv ⊆ φ.fv` and `Rel σ₂ σ₁ φ ψ` wherever `DInv`
  holds. `dd_form`/`dd_formula`/`dd_list` (mutual, on `ddForm`): the predicate case (`keepOnly`,
  `evalList_unkeep`: dropped arguments are variables, covered), the let case (`body_rel`,
  `dinv_extend`), aggregations (free variables equal, `fvS`). `drop_sem`: from `dropOk`, on a
  structure without events of the lets' names (before and after), `ψ` means `φ`, `ψ.fv = φ.fv`.
  `front_sound` (Chain) takes the drop as `passOk` (`m = true`) or `drop_sem` (`m = false`); the
  end theorem and the static checks use `m = false`. No `sorry`, standard axioms.

- **minitwit GDPR in the verified fragment** (`efc in-fragment`: yes, about 10 s; 186 of 191
  unchanged; with `-fix-since`). The verified mode's front end now simplifies before `unrollLet`
  (`vsimp false = acPlain ∘ cfold []`), checks the instances `unrollLet` builds against their
  lets with the functions' arities (`F.primeOk FA`, `frontFuns`), pushes quantifiers into the
  instances (`pushQ false = pushInst ∘ pushQuants []`), and runs no `simplify`/`acSimplify` after
  `unrollLet` (`simpIf`/`acIf false` are the identity). Proofs, all without `sorry`:
  - `Front/CFold.lean` (`cfold_sem`): constant folding keeps the meaning on every structure
    where the lets have no events, with fewer free variables. `CR C φ φ'` (fewer free variables,
    same meaning where `C` holds); the environment `CEnv` (a let folded to `⊥` has no events, one
    folded to a parameterless `⊤` has the empty tuple everywhere); `cr_flet` (a let's body with
    fewer free variables has the same events, as its free variables are parameters:
    `F.vsimpOk`); `cf_form`/`cf_formula`/`cf_list` (mutual, on `cfoldForm`).
  - `Front/AcPlain.lean` (`acPlain_sem`): `acSimplify` on each maximal plain part
    (`acs_sound`), the lets and aggregations kept where they are (aggregation bodies are not
    entered: their meaning depends on the body's exact free variables); `cr_letin`.
  - `Front/PushInst.lean` (`formula_pushInst`): pushing quantifiers into instances keeps the
    formula `formula` reads (it reads a `pred'` as its atom).
  - `Front/Unroll.lean`: instances' arguments may be any terms (`eval_upd`, `MapOk`); a function
    keeps its arity (`hFA`, `eval_arOk`); `unroll_sem` gives `ψ.fv ⊆ φ.fv`.
  - `Front/Chain.lean` (`front_sound`): the new passes; `vsimpChecks` (a closed formula after the
    drop, and in the verified mode `F.vsimpOk` before and after `cfold`, distinct let names);
    the closed formula gives `ψ.fv = ∅` all along. New hypotheses: `DomOk (liftN N)` and the
    functions' arities (`frontFunsAt`), carried up to the spec as `VocOk.funs`.
  The fragment check takes seconds: proved `@[csimp]` replacements of the quadratic checks
  (`Efc/Nodup.lean`, `polsFrontOk_fast`, `recipesFrontOk_fast`, `posApart_fast`,
  `evsApart_fast`, `sectionsOrdered_fast`), hash maps in the let graphs, and `in-fragment` runs
  the detailed check only when the fast one fails (GDPR: 19 min 48 s → about 10 s). cmpef/cmpcore
  337 with the 2 known `del-1-2` diffs, GDPR strict `dump-ef` byte-identical; axioms of
  `endToEnd` standard, no `sorry`.
- **TCB: the arities of the program's names leave the spec** (`Spec/Final.lean`). The end theorem
  is now about `withArities sg f0 o S0`: the user's semantics `S0` with each number given the
  arity the compiler gives it (`Efc.Arity.of`, `../compiler/Efc/Arity.lean`: relation
  widths, tests' arguments, checks, lets kept/pulled/dropped, obligations as their lets). The new
  fragment check `Arity.ok` (one arity per number, numbers below `2³²`, obligations of their
  lets' arities; 186 of 191 unchanged, GDPR about 11 s) gives the seven arity fields `VocOk` had
  (`Proof/ArityOf.lean`, `vocFull_of`); `VocOk` keeps the five on functions and operators. Also:
  `enfflash --core --formula` runs the proved program whenever the formula is in the fragment.
- **TCB: the inputs are those of the signature.** `AdmOk` is now one field: every input event
  is named, in the program's table of names (`o.l.names`, which the driver reads the log with),
  by an event of the signature (`SigEvent`, `Efc.Arity.isEvent`); the causable events likewise
  (replacing the two hypotheses that kept lets out of `Cau`). The new fragment check
  `Arity.ownOk` (the program's own names — lets, pulled lets, obligations, checks, `_tp` — are
  no events of the signature; 186 of 191 unchanged) gives the six fields `AdmOk` had
  (`admFull_of`, `cau_lets` in `Proof/ArityOf.lean`).
- **Functions are numbered apart.** `mkNames` takes the numbers of the functions the loader did
  not number (`fnOff`); `fragNames` numbers them after the loader's in the signature's order
  (`Efc.Arity.fnNum`). Before, every such function had number `0`, so `CmpsOk.fn` could ask
  function `0` to be several comparisons at once. New fragment check `Arity.fnOk`: one arity per
  function number and per aggregation operator, the inlined functions and the six comparisons
  in the signature (186/191 unchanged, GDPR 10 s).
- **TCB: the semantics is built from an interpretation by name** (`Spec/Final.lean`). The end
  theorem now quantifies over `I : Interp`: functions by their name in the signature
  (`String → List V → V`), aggregation operators by operator (on lists of rows), comparisons
  (`I.cmp`). `semOf sg f0 o I` gives every number its arity from the compiler (`Efc.Arity`) and its
  meaning from `I`; tests are the comparisons they test. What remains asked of `I` is
  `InterpOk`: `==` is equality, each comparison is where its function gives `1`, `≥` orders the
  time-points, and the strict functions decrease some well-founded order. `VocOk`,
  `CmpsOk` and `withArities` are gone from the spec (they are proof-side in
  `Proof/ArityOf.lean`, proved for `semOf` in `Proof/SemOf.lean` from the check `Arity.fnOk`,
  which now also checks the engine's table of functions is the loader's).
- **TCB: the numbering is hidden.** The end theorem concludes `∃ N, NamesOk sg f0 o I N ∧ ∀ φ,
  formula (liftN N) f0 = some φ → SoundEnforcer …`: `NamesOk` says what the numbering means —
  injective on `f0`'s events (`fNames`) and variables (`F.allVars`), events named by their
  sanitized name in the program's table `o.l.names`, functions the signature's with `I.fn` of
  their name and arity, aggregations/table operators the program's operators of their kind with
  the arities of `f0` (`F.uses`), constants themselves. `fragNames`/`mkNames`/`staticOff` are gone
  from the spec (proof-side, `Proof/NamesOf.lean namesOk_of`). New fragment check `Arity.usesOk`;
  `frontNames` also lists `f0`'s own names. 186/191 unchanged, GDPR 10 s.
- **The end theorem is no longer vacuous; months have the compiler's length.** Before, a
  formula with a span of days, months or years (all of `minitwit_gdpr.mfotl`) had no
  translation, so `EndToEnd`'s `∀ φ, formula … = some φ → …` held trivially for it; an `N`
  sending events to numbers outside the table also satisfied `NamesOk.evName`. Now:
  - `Spec/Formula.lean seconds`: a day, month, year is the compiler's `Span.minSeconds` (86400 s,
    28 days, 365 days, each minus one hour, plus the offset), when it is positive (`0d`, which
    measures −1 h, has none). These are fixed lengths, not calendar units (François's decision):
    `ONCE[1M,∞)` may hold a few days before a calendar month has passed. The compiler uses
    `minSeconds` for all bounds; `Span.leq` (maxSeconds) only rejects intervals.
  - New fragment checks: "the formula is closed and its intervals are in seconds"
    (`(fv f0).isEmpty && F.secsOk f0`, `Span.secs?` is `seconds`: `seconds_eq`) and "the program's
    names are distinct" (`Arity.namesApart`).
  - `EndToEnd` concludes `∃ N, NamesOk … ∧ ∃ φ, formula (liftN N) f0 = some φ ∧ φ.fv = ∅ ∧ ∀ engine,
    Cau, Sup, Adm …, SoundEnforcer … φ` (`Proof/Translate.lean`: `formula_some_secs`,
    `formula_closed`); `N` and `φ` come before the engine, `Cau`, `Sup` and `Adm`.
  - `NamesOk.evNum`: an event whose name is at place `p` of the table has number `p`.
  - 186/191 in the fragment, unchanged. `efc in-fragment` (run, not a Lean proof) says yes for
    `examples/paper_gdpr/minitwit_gdpr` and the identical `eval/vendor/pel/miniTwitter_gdpr/policies`
    (now `tests/benchmarks/vendor/pel/…`) version; the third (`…/baseline/minitwitter_bl/policies`) is a different formula that the
    compiler rejects as not enforceable.
- **Draft of the end-to-end statement** (`Spec/Verified.lean` `Verified`, not yet proved), from
  the policy text to the driver's output: parse (`parseSig`, `parseFormula`, `Formula.init`), the
  verified mode of `compileExport` (now the pure `Efc.verifiedFront` and `Efc.verifiedBuild` of
  `Efc/Export.lean`, which `compileExport` and `efc in-fragment` both run; the fallback to the
  unverified program now always warns on stderr), the meaning `φ` of the user's formula `f`
  (closed, exists), and the driver loop (`Spec/Driver.lean`, a trusted model of
  `CoreEngine::process_one`/`act`) on any input the driver sees as an infinite trace over the
  signature (`Sees`): an infinite `σ' ⊨ φ` of which every run of the first `k` time-points
  outputs a prefix, with every engine call returning. `NoTick` (no time-point is exactly
  `tick()`) is an assumption of the draft, kept apart, pending François.
- **Corrected draft statement; two vacuities fixed.**
  - `EndToEnd` was vacuous since aec1cfcf for every program with obligation rules: `CauSup`
    puts the `Cau_x`/`Sup_x` rule events in `Cau`, and `Cau` had to be signature events. Now, as
    in Theorem 4.3 of the paper, `∀ p ∈ Cau, SigEvent sg o p ∨ Internal o p` (`Internal`: the
    name starts with `Cau_`/`Sup_`, as Rust's `is_internal`). New check "no let and no event of
    the signature has an obligation's name" (`Arity.internalOk`, used by `cau_lets`).
  - New check "no strict function of the signature is without arguments": `InterpOk.stable`
    cannot hold for one (found by Hector, `Proof/Nonvacuous.lean`). No such signature in the
    tree; sweep unchanged, 186/191.
  - `Verified` (Charlie's review): the driver makes rows with `coll::Tuple::make` (the draft's
    `mk` with `cells (mk vs) = vs` contradicted `Rowlike`); outputs hide internal events, as
    `commands` does; `tick()` time-points are left out of the trace by `Sees` (no hypothesis), the
    trace's timestamps are the driver's `now`, `tp` keeps the input's index; the names of `f` are
    those of `f0`, and each signature event of `f` has the number the driver gives its name.
  - `Proof/FrontLink.lean` (Hector): `front_link`, `f` and `f0` mean the same under a numbering
    that agrees with the compiler's on `f0`.
  - Still missing from the statement: `Cau` and `Sup` are any sets containing what the rules
    cause and suppress, not the ones the signature's enforcement types fix.
- **Renamed events and the effects of rules** (found by Hector). A signature event `B!` is
  sanitized to `B_`: the program caused `B_`, which is neither in the signature nor an
  obligation (the end theorem's hypotheses could not hold), and the driver, which looks up input
  events by their raw name, would drop an input `A!`. New checks: "the policy's events of the
  signature keep their names" (`Arity.namesKept`, `EF.san e = e`) and "rules cause causable events
  or obligations and suppress suppressable events" (`Arity.effectsOk`, from the enforcement types
  of the signature). Sweep unchanged, 186/191. Known bug of the unverified path: `enfflash --core`
  outputs `Cause: B_(1)` for a renamed event. `Verified` no longer takes `Cau`, `Sup`: the proof
  uses the signature's causable events with the obligations, and its suppressable events.
  `Verified`'s bound now counts the input's time-points that are not `tick()`.
- **`Verified` proved** (`Proof/Glue.lean`, `verified : Verified`): the driver simulation
  (`Proof/DriverSim.lean`, `Proof/DriverRun.lean`, `driver_sim`) and the new compiler checks
  of `../compiler/Efc/Sizes.lean` (sizes, arities of the signature and of lets, inputs,
  calls, `sigNamed`, `sanApart`). `Verified` and these files
  are gone since the theorem about the tool, below, covers them.
- **The small theorem is proved** for the engine made from the program itself (`OnLoaded.Enforces`,
  `Spec/OnLoaded.lean`; `Proof/Named/Final.lean`, `OnLoaded.enforces`, standard axioms only); from the
  compiler's bytes, see the next entry. It has five lemmas:
  1. `formula_rf`/`rf_sat` (Hector);
  2. lemma 2 (Hector);
  3. `create_new` (`Proof/Named/Create.lean`, Hector);
  4. `engine_ideal` (`Proof/Named/Engine.lean`): the engine as the named enforcer never
     becomes `illegal`, its run is always defined on an infinite trace, and while it has not
     stopped its trace is that of the ideal enforcer of Algorithm 1 with `X`'s `μ`/`ν`
     (`mu_sim`, `nu_sim`, `loop_sim`, `sim_run`; `run_last`: the run's trace stays finite
     and ordered);
  5. `ideal_out` (Hector);
  plus the assembly `enforces_of` (`Proof/Named/Enforces.lean`, Hector). These prove `Ideal.Enforces`
  (`Proof/Named/IdealHost.lean`), for hosts whose calls all return; `enforces_of_ideal`
  (`Proof/Named/RealHost.lean`, with `Monotone.lean`) gives `Enforces`, where a call may fail to return.
  `NamesOk` gained `letAr` (from `letArity` and `Arity.ok`). The sweep is unchanged at 186/191,
  and minitwit_gdpr is in the fragment.
- **The program reaches the engine as bytes, and this is proved** (Alice, Hector). `EnforcesTraces`
  (now `Spec/Alg.lean`, then the statement to read) speaks of the engine that the Rust function
  `load.program` (`enfflash/core/src/load.rs`, translated by Aeneas) makes from the compiler's bytes
  (`Efc.Core.Compiled`). Proved in `Proof/Named/Bytes/Final.lean`, `enforces_traces : EnforcesTraces`, standard
  axioms only, from `OnLoaded.enforces` and, in `Proof/Named/Bytes/`:
  * `load_encode`: for a program that the compiler accepts, the engine that `load.program` (Rust, translated
    by Aeneas) makes from the compiler's bytes is the one that the former `create` made from the program itself.
  * `load_succeeds`: whenever the former `create` gives an engine, and the integer constants fit in 64 bits and the
    program block is shorter than 2^32 bytes, loading succeeds and gives the same engine.
  * `load_tables`: from the second block, `load.tables` gives the names, functions, comparisons, operators, flags and
    events that `Compiled` states (`Same`).
  * `op_columns`: the columns that the tables give for an operator are those of every aggregation that uses it.
  `Encode.checked` refuses the policies that this needs refused: an integer constant beyond 64 bits (refused
  before too), a function, aggregation or event with 2^32 or more arguments or columns, a block of 2^32
  bytes or more.
  The former definitions about `Efc.Core.Loaded` (now in `../compiler/Efc/Loaded.lean`) are in
  `Spec/Loaded.lean` and `Spec/OnLoaded.lean` (namespace `Named.OnLoaded`), with their old names;
  `Numbers.Of` says one thing more (`opOf`).
- **id 2 (all.mfotl, Hector)**: `convertLets` renames a let whose name is already used, which
  `passOk` rejected. The new check `letsOk` accepts a pass or lets renamed (`renOk`), proved in
  `Proof/Front/LetRename.lean`; `stripAlways` drops a full `□` in nested conjunctions. Sweep:
  187/191 (all.mfotl is new). `.ef` outputs unchanged on all 337 formulas, except the two known
  differences (nokia del-1-2).
- **The theorem about the tool** (the former `Enforces`, in `../trusted` until the last step below; Alice, Hector), proved for
  any type of values as `Gen.enforces` (`Proof/Named/Tool/Generic.lean`), standard axioms only. The loop around the engine (the events of an
  entry by name, `tp`, `ts`, `_tp`, the steps over the time units, the commands) is Rust code translated by Aeneas
  (`enfflash/core/src/enforcer.rs`), and the tool stops only for the reasons that the statement gives. The steps, in
  `Proof/Named/Tool/`:
  * the engine's proofs (`../engine/EnfflashCore`) say of each function that it returns, or fails with
    `integerOverflow` or `maximumSizeExceeded` (`Ret`, `Partial.lean`); before, they said nothing of a failure;
  * for a host whose calls all return, `turns` is a run of Algorithm 1 on the trace of the log (`Sim.lean`, `Points.lean`);
  * `Real.lean` goes from such a host to one whose calls may fail, or run forever (`HostMono`);
  * `Setup.lean` and `Generic.lean` put this together with the compiler's checks. New checks: `Sizes.builtinsOk`, and
    delays are below 2^63 seconds.
  The theorem about Algorithm 1 is `Gen.enforces_traces`, above.
- **Stopping and resuming** (`--state`; Alice, Hector), part of `Enforces`: `turns` may stop and resume the tool before
  any entry. `enfflash/core/src/save.rs` and `restore.rs` are translated by Aeneas. In `Proof/Named/State/`:
  * `Format.lean` to `Lives.lean`, one kind of data after the other: what is written is read back. `Whole.lean` and
    `File.lean` put this together (`file_round`): `restore` gets from the bytes everything that `save` wrote;
  * `Same.lean`: an engine between two time-points can be written (`engine_fits`), and the restored one is in the same
    state of the semantics (`engine_same`).
  `Tool/Resume.lean` concludes that the run goes on where it was (`resume_ok`), and `Tool/Twin.lean` that the outputs
  are those of the run that is never stopped, up to the order of the commands within one output (`turns_same`).
- **Any type of values** (Hector). The proofs of the compiler, the engine's use and the loop hold for every type `V` with a
  value for each constant (`Vals`, `Spec/Vals.lean`); `Spec/Tool.lean` and `Spec/Alg.lean` are the definitions of
  `../trusted/Ef` and of the engine as an enforcer for such a `V` (namespace `Gen`). The main results: `Gen.enforces`
  (`Proof/Named/Tool/Generic.lean`), for values with a different one for each natural number, and `Gen.enforces_upto`
  (`Tool/Upto.lean`), for the first entries of a log, where the numbers below 2^63 suffice. `Named/Old.lean` shows that
  for the compiler's values these definitions are those of `../trusted/Ef`; so `runsEF` (`EfFinal.lean`) follows. `Named/FromTexts.lean`, which proved the
  statement of 25 Dec 2026 from the present one, is gone; nothing used it.
- **`.ef` files, with the values of the Rust library** (Hector). `Spec/EF.lean` has the definitions of `../trusted/Ef/EF.lean` and
  `../trusted/Ef/RunsEF.lean` for any type of values (namespace `Gen.Ef`), and the files `Named/Ef*.lean` prove `RunsEF V`
  (`Named/EfGen.lean`). `Named/EfFinal.lean` shows that for the compiler's values these are the definitions of `../trusted`, which
  gives `runsEF`. For the values of the Rust library, `New/EfFeed.lean` gives what holds of `Tool.start`, `restart` and `Tool.feed`,
  which the driver calls: `ef_output` (the output is that of Algorithm 1) and `ef_keepsRunning` (the tool does not stop without a
  reason). `Named/EfCalls.lean`: the loader gives numbers only to functions and comparisons that it puts into its tables.
- **The new text for policies replaces the old one.** The statements to read are `Enforces` and `KeepsRunning`
  (`../trusted/Spec/Tool.lean`), about `Tool.feed` of `enfflash/core/src/tool.rs`; proved in `Proof/New/Final.lean` from
  `Gen.enforces_upto`. Gone are the old `Enforces`, `enforces_texts` and `EnforcesTraces` for the compiler's values,
  with their proofs (`Named/Tool/Final.lean`, `Texts.lean`, `Traces.lean`) and `Spec/Algorithm.lean`. What only `RunsEF`
  needs is in `../trusted/Ef`. What no statement needs any more left `../trusted`: the parser's formulas are in
  `../trusted/Program/Compiler/Syntax.lean`, intervals, valuations and `Str` in `../paper/Paper/MFOTL.lean`, `UFormula` and
  `interval` in `Spec/UFormula.lean`.
