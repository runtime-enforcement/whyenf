# Verification of the Rust engine

This directory verifies Rust code of the EnfFlash engine with
[Aeneas](https://github.com/AeneasVerif/aeneas), which translates it to Lean, against
the semantics of EF in [`../paper`](../paper).

## The main theorem

> **Status (2026-12-21).** `engine_correct` holds for the optimised engine (see "Speed"
> below), with no axioms but the three standard ones of Lean.

`engine_correct` (`EngineRun.lean`): start the engine of `enfflash/core` (`enfflash --core`)
with new tables, and let it react to any time-points and act at the end of any times. It
ends, with an error only if a number or a size is beyond 64 bits; if it returns, it has caused and suppressed exactly the events that the semantics prescribes, and
inserted the same time-points. It rests on

| Rust | Theorem | Statement |
|---|---|---|
| `Engine::new` | `new_spec'` | it is the initial state |
| `Engine::react` | `react_spec` | it is `μ` (`Ext.mu`) |
| `Engine::act` | `act_spec` | it is `ν` (`Ext.nu`) |

The semantics is that of the paper, with a few additions, one of which corrects the
semantics of filter lets: see "The new engine" below. The
proofs use no axioms but the three standard ones of Lean.

What the theorem does **not** say:

* That there is no overflow: a number or a size may be beyond 64 bits (`integerOverflow`, `maximumSizeExceeded`).
* That a program satisfies its assumptions, which nothing checks when `enfflash` runs:
  `Good` (the program is well-formed), `ProgramIs` (it is the program of the semantics),
  `WindowsAre`, and `StepsOk` (times do not decrease, and events have the right arguments).
  `Example.lean` shows that a small program satisfies the first three.
  `ENFFLASH_CHECK=1 enfflash --core …` checks, without proof, the assumption on clauses
  without guards (`ClauseOk`) and notes the filter lets where the paper's semantics
  differs; all 188 programs compiled from the tests and examples pass it.
* Anything about the default engine, which shares only `window.rs` and `table.rs`, or about
  the compiler from MFOTL and the parsing of programs and logs.

## What is proved about each file

The crate [`enfflash/core`](../../enfflash/core), which the engine uses, holds the verified
code.

**`window.rs`**, the sliding windows behind metric `ONCE` and `SINCE`. `Holds w T` states
that the window `w` is right after the observations `T`.

| Rust | Theorem | Statement |
|---|---|---|
| `Window::new` | `new_spec` | a new window is right for no observations |
| `Window::advance` | `advance_spec` | it stays right at a later time; the changes reported are those of the active rows |
| `Window::add` | `add_spec` | it is right after one more observation |
| `Window::remove` | `remove_spec` | it is right after forgetting those of a row |
| `Window::undo` | `undo_spec` | it is right for the observations before the modification |
| `Window::clear` | `clear_spec` | it is right for no observations |
| `Window::is_active` | `is_active_spec` | it tells whether a row is active |

**`table.rs`**, the tables. `Ok cells t s seen` states that the table `t` represents the
state `s` (its rows and, if it is windowed, the observations made), that its indexes are
right, and that its readers have seen the rows `seen`. `Checkpoint cells t s₀ s` states
that undoing the journal of `t` leads from `s` back to `s₀`.

| Rust | Theorem | Statement |
|---|---|---|
| `Table::new`, `set_window` | `table_new_spec`, `set_window_spec` | a new table is empty |
| `Table::add` | `table_add_spec` | the row is inserted, or observed now |
| `Table::remove` | `table_remove_spec` | the row is removed, with its observations |
| `Table::advance` | `table_advance_spec` | the window moves to a later time |
| `Table::clear` | `table_clear_spec` | no row or observation is left |
| `Table::arm`, `disarm`, `restore` | `arm_spec`, `disarm_spec`, `restore_spec` | `restore` returns to the state in which the table was armed |
| `Table::subscribe`, `take_feed` | `subscribe_spec`, `take_feed_spec` | applying what a reader is told to what it has seen gives the rows |
| `Table::matches` | `matches_spec` | it tells whether a row has the given values |
| `Table::scan` | `scan_spec` | all rows with the given values are where it says |

Each theorem includes that the function terminates and does not panic or overflow.

**`eval.rs`**, the evaluation of terms, filters and clauses. Only `--core` uses it.
Here, `Ret m p` states that `m` ends, with a result that satisfies `p`, or with an error because a
number or a size is beyond 64 bits (`Stop`, `Partial.lean`). `envVal e` is the valuation that `e` represents.

| Rust | Theorem | Statement |
|---|---|---|
| `Env::get`, `bind`, `copy` | `env_get_spec`, … | they read, extend and copy the valuation |
| `term`, `terms` | `term_spec`, `terms_spec` | the value is that of `Paper.Term.eval`, for any functions |
| `unify_args`, `with_rows` | `unify_args_spec`, `with_rows_spec` | all extensions with which the arguments are one of the rows, and only these |
| `Table::candidates` | `candidates_spec` | no row that could match is missing |
| `join` | `join_spec` | the valuations of `⋈ ⟦γ⟧_R` |
| `holds`, `contains`, `satisfiable` | `holds_all` | filters hold as in `Paper.Filter.holds`, and relations (events, tables, lets and filter lets) contain the rows that `RI` says |
| `clause` | `clause_spec` | the valuations that satisfy the clause |

`RelsOk cells rels RI` states that the relations `rels` represent the interpretation `RI`.
`clauseSem_guarded` and `clauseSem_filter` show that `clauseSem` is `Paper.Clause.sem`.

A filter let contains the rows of values of its parameters for which its clause holds,
starting from these values (`testRows`, with `Sat`). Assumption: a clause without guards
that is enumerated has no variables. An earlier version also assumed that the parameters
of a filter let are bound by each of its guards or, without guards, are those of the
filter (`TestOk`); this is no longer needed (see the fifth addition below).

**`engine.rs`**, the engine. Its invariants (`Inv` in `EngineState.lean`, with `Mid`
during a time-point, `Rest` between time-points, and `Prep`, `Kept` while preparing and
committing) say what each table holds, and when a definition need not be evaluated again.
Those that the optimisations need:

* a live aggregation (`LiveAgg` in `EngineLive.lean`): the rows it last saw, their groups
  and the results of each group are right, and its table holds the results.
  `update_live_spec` shows that `update_live` keeps this, and that the table then has the
  aggregation of the current rows of its source;
* a lagged table that is not to be filled again has the rows of its clause, as the
  relations are now; `commit` fills the others (`Pending`, `KeptFresh`);
* a table holds the changes that its clauses make (`Stable`), which is true at the end of
  every time-point, so that without window it need not be evaluated at the next one;
* every relation with events is in `eventful` (`Run.listed`, `Idle.listed`), so that
  `forget_events` clears all of them.

Two theorems link this to the paper: `active_rows` (the active rows are those of
`Paper.window`) and `eval_table` (reading an updated table gives what `Paper.Eval`
computes from the previous one).

## Assumptions

The theorems require that the bounds satisfy `a ≤ b` (the engine rejects other
programs), that time does not go backwards (the engine treats an earlier timestamp as the
current one), and that there are fewer observations than
a `usize` can count.

Trusted, hence not proved:

* `coll.rs`, the wrappers around the collections of the standard library. Their models are
  `../trusted/CollectionTypes.lean` and `../trusted/Collections.lean`; `cargo test` compares both on random operations.
* Rows are cloned, hashed and compared faithfully, and memory does not run out.
* Charon, Aeneas, the Rust compiler, and Lean.

* The few lines of `table.rs` under `feature = "runtime"`, which iterate over rows.

## The new engine

`enfflash` runs an engine whose core is entirely in `enfflash/core` (`engine.rs`), and
proved correct (see "The main theorem"); since the tag `before-cleanup` it is the only engine,
and the program comes only from `--formula` (`--core` is accepted and ignored). It gave the
same output as the old default engine on all tests and on random policies; the old engine's
outputs are kept in `tests/reference/` (`tests/reference.py check`). `--label`, `--flat`
and `--program` (the `.ef` input) went with the old engine; `--complexity` prints the estimate of
`efc complexity` (not proved). `--verbose` is output only, on stderr: the program's size once, then after
each time-point its time, the rows of each table and the obligations pending (from read-only
accessors of `enfflash/core` that exist only with the `runtime` feature, so not in the
extracted Lean). `--verbose 2` prints the same, with a note: the engine does not report bindings.

**`--state` with `--core`** (`lean/trusted/Program/Rust/core_state.rs`, trusted, not proved). The engine's
state is never written: the state file holds the text of every time-point received so far,
ticks included, and **a resumed run replays the saved input on a fresh engine** without
printing, then goes on with the new input. Writing and reading the state file and the hash
checks are not proved; no theorem is about `--state`.
- With `--state`, the end of input is not the end of the trace: pending obligations are not
  flushed (a longer log would not flush them either), so part 1 + resumed part 2 print exactly
  what the uninterrupted run prints (`tests/core_state.py`: 280 splits of the tests of
  `tests/config.json`, including next to ticks).
- The file is rejected (exit code 2) and **left as it is**, never overwritten or deleted, if it
  is damaged (checksum), was written for another policy (a SHA-256 of the formula, signature,
  Python functions and `--fix-since`, or of the `.ef` text) or by another version of enfflash,
  was written by the default engine, or if its replay does not give the outputs that were
  printed (their number and a hash chain over them). A missing file means a fresh start.
- The state is saved at the end of input and on SIGINT, atomically (`<file>.tmp`, renamed).
  It is not saved if the run panics (a log that does not parse, a failed call): then the whole
  session's state is lost, and the state file is the one from before the session. Ctrl-C
  while waiting for input takes effect only at the next line, as in the default engine.
  Without `--state` no output is hashed.
- **The file holds the whole input history**, for miniTwitter also the personal data of deleted
  users. It and its `.tmp` file are created with mode 0600.
- **Python functions are called again on replay**: they must be deterministic and without side
  effects. The output hash catches a different output, but not side effects.
- Load time is start-up plus replay. For minitwit_gdpr: start-up (compilation and the fragment
  check) about 20 s here, plus the replay, which costs as much as the first run of the same
  input (about 1.3 s for 6655 time-points).
- The default engine's state files are not accepted; `examples/tests/54_consent_preloaded.state`
  is one, and `tests/core_state.py` checks that it is rejected.

`lean/trusted/Program/Rust/core_engine.rs`, which translates programs and inserts the builtin events, is trusted.

### Speed

On the benchmarks of the paper (`tests/bench.py`, removed after the tag `before-cleanup`,
engine time, best of 2, pinned to one core), it takes 38 s in all against 416 s for the default engine, with the same output for
all 37 policies. It is faster on 35 of them, from -2% to -100% (`ic/finalized_height`:
110 ms against 257 s; `nokia/ins-1-2`: 8.4 s against 87 s; the aggregations `agg/*`: -63%
to -73%; `nokia/ins-2-3` and `ins-3-2`: -6% and -7%), and slower on two that take a few
milliseconds, `fun/gdpr` (+4 ms) and `fun/information` (+2 ms), where it spends about 1 µs
more per time-point. On the miniTwitter GDPR policy, it takes 2.3 s against 2.9 s.

What makes it fast, in `engine.rs` unless said otherwise:

* tables of events are not indexed (`Table::sparse` in `table.rs`), since they are cleared at
  each time-point; `Rows` are hash sets (`coll.rs`);
* a clause is skipped if its filter needs a row of an empty relation, or one of its guards
  reads an empty relation (`may_hold`, `may_fail`, `may_join` in `eval.rs`);
* an aggregation over a single table, `p(x̄)` with distinct variables, keeps the rows of `p`
  it last saw (`Live`), by group, and the results of each group; when `p` changes, it
  compares them with the rows of `p` (`Table::diff`) and recomputes only the groups that
  changed. A first version read the changes from a feed of the table instead, and was
  8–34% faster on the aggregation benchmarks, but its proof needed the feeds of every
  table in the invariants of the engine;
* lets and aggregations change only the rows that differ (`set_rows`);
* lagged tables are filled again only if what they read has changed;
* a table without window is not evaluated again at a new time-point if what it reads has
  not changed;
* the driver (`lean/trusted/Program/Rust/core_engine.rs`) gives it reference-counted rows (`CRow`), which are
  cheap to copy, and `Table::candidates` keeps only the rows that match the constraints;
* the binary uses the `mimalloc` allocator, which helps both engines (6–14% for the
  default one), since the engine allocates many small vectors;
* only the relations that had events are cleared (`eventful`), and the driver passes the
  builtin events `tp`, `ts` and `_tp` only to programs that read them.

It supports more than the EF of the paper, in the following ways. Its specification is
`Ext.lean`, whose `mu` and `nu` have these additions. Theorems `mu_eq_paper` and
`nu_eq_paper` show that they are the `μ` and `ν` of the paper for programs without them.

* Effects that are deferred can be suppressions, and can have excuses (`validate`): they
  are dropped if a condition on the tables holds when they are due.
* `delay 0` takes effect at once at a time-point inserted by `ν`, after which no other has
  the same time.
* Comparisons are relations that a function of the program decides.
* `ν` can be given events, such as the number of the time-point.
* Filter lets (`let_ _ true …`) are evaluated from the values of their parameters (`XEval`
  and `XInterp` in `XSem.lean`): a row is in the let if its clause holds for an extension
  of the valuation that binds the parameters to it. In the paper, `Eval` gives a filter let
  the rows of `⟦c⟧_R` restricted to its parameters, starting from no values. The two agree
  when every guard of the let binds its parameters (`xinterp_eq`), but not otherwise, and
  the compiler emits such lets (`probe_filter`): `filter let Exists0(x) := q(y) & r(z) if
  y == z & x == div(add(y, z), 2)` in `tests/55_rv`, or `filter let Historically2(data)
  := { if true }` in `nokia del-1-2`. The paper gives them no rows, so that the program
  never enforces anything with them; the engine gives them the rows that MFOTL means.
  11 of the 188 programs of the tests and examples have such lets. `mu_eq_paper` and
  `nu_eq_paper` assume (`Plain.filters`) that the filter lets have the same rows in both.

## Building

`lake build` checks the proofs. `../trusted/Program/Tools/extract.sh` translates the Rust code again; do this after
every change of `enfflash/core`, as `lake build` does not notice it. It needs `charon` and
`aeneas` from the release `nightly-2026.10.11-d119a47`, the last one for Lean 4.31, and
the Rust toolchain `nightly-2026-09-17`.

Building `enfflash` itself needs Python 3.8 to 3.13; `PYO3_PYTHON=<path>` selects one.

| File | Contents |
|---|---|
| `Spec.lean` | what a window contains |
| `Invariant.lean` | the invariant, and the effect of each operation on it |
| `Extracted/` | the translation, and the models of the external functions |
| `Proofs.lean` | `advance` |
| `Modify.lean` | the other functions, and the link to the paper |
| `TableParts.lean`, `TableRows.lean` | the indexes, logs, and rows of tables |
| `Table.lean`, `TableOps.lean`, `TableLookup.lean` | the operations of tables |
| `Partial.lean`, `LoopMono.lean` | the rules for `Ret`; recursive functions with loops |
| `EvalBasics.lean` | environments and terms, and the vocabulary `Sem.voc` of a program |
| `EvalMatch.lean`, `EvalJoin.lean` | matching guards: in the semantics, and in Rust |
| `Eval.lean` | joins, filters, lets, and clauses |
| `Ext.lean` | the specification of the engine, and its relation to the paper |
| `TableCount.lean`, `TableMeans.lean` | tables as in the semantics: which table of `Paper` a table represents, and what adding, removing and restoring do to it |
| `Support.lean`, `World.lean` | definitions are evaluated in order, with one result; what the relations of the engine mean, and what a change affects |
| `EngineParts.lean`, `EngineAgg.lean`, `EngineEval.lean` | the engine computes the rows of clauses, aggregations and definitions as in the semantics |
| `EngineState.lean` | the invariant of the engine, and that `refresh` makes all relations those of `Interp` |
| `EngineSpec.lean` | which program of the paper a program of the engine stands for, and `interp_eq`: after `refresh`, the relations are those of `Interp` |
| `EngineHappen.lean`, `EngineRules.lean` | events, rules, passes and sections do what `Update`, `pass` and `runSection` do |
| `EnginePhases.lean`, `EngineStart.lean` | between time-points: moving the tables to a later time, forgetting the events, preparing the definitions |
| `EngineDuties.lean` | receiving events, fulfilling duties, and which duties are excused |
| `Commit.lean`, `EngineCommit.lean` | the tables after a time-point: in the semantics, and in the engine |
| `EngineMain.lean` | `saturate` is `Saturate`, `react` is `μ`, `act` is `ν` |
| `EngineRun.lean` | the initial state, and `engine_correct` |
| `XSem.lean` | the semantics of filter lets from the values of their parameters (`XEval`, `XInterp`) |
| `Example.lean` | a program that satisfies the assumptions |
| `Eager.lean` | updating a table before reading it |

**Excuses may read comparisons (2026-12-21).** The semantics evaluated excuses over the
tables only (`Ext.tablesAt`), so an excuse with a comparison, such as `z >= w` in
`gdpr.mfotl`, never applied there, while the engine (like the OCaml one) evaluates the
comparison. `engine_correct` therefore did not apply to 25 compiled programs (its
assumption `ExcusesAre.reads` failed). `Ext.XProgram` now has the relations that never
change (`fixed`), which `tablesAt` adds to the tables; `ExcusesAre` lets excuses read them
and ties them to the tests of the program (`fixedRows`); `tablesAt_check` is the new case.
