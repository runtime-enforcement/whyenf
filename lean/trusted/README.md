# The trusted part

These nine files hold the statement of the main theorem, `Enforces`, and the definitions it needs; the proof is in
`../proofs/Proof/Named/Tool/Final.lean`. `../check-trusted.sh` checks that nothing is missing or unused, and prints the
line counts below (without blank lines, imports, `open` and `namespace` lines and file headers; other comments count).

## What the theorem says

Take a policy that the compiler accepts, and any infinite log in which time passes every bound (at entries other than
`tick()` alone). Then there is an infinite trace that satisfies the policy at every time-point, and at any moment of
the run, what the tool has put out is a beginning of that trace. The output is the log as changed by the commands
(`points`): a reaction gives its entry without the suppressed events and with the caused ones, and a proactive step may
insert a time-point. The commands name only events that the signature lets the tool cause or suppress. Each entry gets
one proactive step for each time unit since the entry before, and then its reaction, in this order (`due`).

**When the tool stops.** It refuses an entry that has an event with a wrong number of arguments or a name that the
program uses inside (`Entry.wrong`), or whose time, or the number of time-points so far, is beyond 63 bits; there is at
most one time-point for each time unit and one for each entry, hence the bound in the statement. Otherwise the tool
stops only if a function reports an error, such as a division by zero or an exception in Python, or if a number or a size
is beyond 64 bits. The step that stops puts nothing out, and everything before it is correct. This assumes that each
function ends (`Reports`), and does not cover running out of memory. That a number or a size is really beyond 64 bits
when a call fails with `integerOverflow` or `maximumSizeExceeded` is how Aeneas and `Collections.lean` define these two
errors; the theorem does not say it.

"The compiler accepts" is `Efc.Compiles` (`../compiler/Efc/Export.lean`); its checks need not be read, as the theorem
holds whatever they accept. The compiler gives the program as two blocks of bytes (`Compiled`). The tool of the theorem
starts from what the Rust functions of `enfflash/core/src/load.rs` read from these bytes, and the theorem also says that
the names, functions, comparisons, aggregation operators and events in the second block are the compiler's (`Same`).

## Limits, the most important first

1. **Functions give the values of `M`, or report an error** (`Behaves`). Not covered are runs with:
   - **`SUM`, `AVG` and `STD`** in floating-point numbers, for `STD` also of integers, if the result depends on the order
     of the rows (1 + 10^16 - 10^16 gives 1 or 0);
   - **Python functions** that are not deterministic, that do not end, or that are declared `sfun` but not strict
     (`Meaning.Ok`), and table functions (`afun`) that depend on the order of the rows;
   - **NaNs with different bits**: the tool tells them apart, Lean does not.
2. **Built-in functions and aggregations mean what the code computes** (`functions.rs`, and the tests in
   `core_engine.rs`). The theorem fixes only equality, and that `geq` holds of two natural numbers only if the first is
   not smaller. A function that is declared but missing in the Python file is refused. A user's function
   `add_time_span` is not called on two integers: the tool adds them.
3. **The log of the theorem is the log as the tool has read it.** The tool may refuse an entry before the enforcer sees
   it (a line that does not parse, an argument of a wrong type), and it reads a whole number as the declared type: `5` is
   `5.0` for a float and `"5"` for a string. An event that the policy never names is checked for its types but not
   converted: a `5` stays a whole number in the theorem's log, which changes nothing for the policy. A timestamp in the
   past counts as the current time. Events whose name is neither declared nor used by the program are ignored. A line
   `> … <` between two entries is a latency marker, not an entry: the tool answers it on stdout.
4. **Empty time-points that the engine inserts are not printed**: the tool prints "nothing to do proactively", as when it
   inserts none. For `A(x) IMPLIES (NEXT (NOT C(x)) AND NEXT NEXT NEXT B(x))` it can show `B(1)` two time-points after
   `A(1)` instead of three, because an inserted one is not shown. So with `NEXT` or `PREV` a correct output can look wrong.
5. **The end of a log and `--state` are not covered**: logs are infinite here. (The output for a finite log, up to its last
   entry, is that for any infinite log that begins with it.)
6. **Smaller points.** Rows have one fixed order in the Lean model of the collections and varying orders in Rust; that
   this makes no difference is not proved. The tool may change more than needed. Days, months and years are fixed
   numbers of seconds. The compiler refuses integer constants beyond 64 bits, functions, aggregations and events with
   2^32 or more arguments or columns, delays of 2^63 seconds or more, and programs of which one block has 2^32 bytes
   or more.

## Reading order

Start with `Enforces` at the end of `Enforces.lean` and follow the names back. If you know MFOTL, begin with `Policy.lean`.

| file | lines | |
|---|---|---|
| **What the theorem claims** | **517** | |
| `Traces.lean` | 40 | events, traces |
| `MFOTL.lean` | 137 | the logic: formulas, and when a trace satisfies them |
| `Syntax.lean` | 122 | the policy's syntax tree, and the signature |
| `Policy.lean` | 93 | which formula a policy stands for |
| `Enforces.lean` | 125 | what is assumed of the functions; the log; the output; the statement |
| **How the tool is described** | **305** | written by hand to match the Rust code |
| `Program.lean` | 37 | what the compiler gives: the program as bytes, and what its numbers stand for |
| `Engine.lean` | 106 | what the tool reads from the bytes, and its loop |
| `CollectionTypes.lean`, `Collections.lean` | 162 | what the Rust collections do |

Total: 822 lines. The statement also names the enforcer that Aeneas translates from Rust
(`../engine/EnfflashCore/Extracted/`): about 80 lines of its types are worth reading (`coll.Key`, `Tuple`, `Functions`,
the types of `load`, `engine.Engine`, and of `enforcer`: `Event`, `Refusal`, `Out`, `Enforcer`); its functions are not. Nor
is what the compiler writes into the two blocks (`../compiler/Efc/Encode.lean`): if it were wrong, the proof would fail.

## Trusted code outside this folder

- **Lean, about 800 lines** in `../compiler/Efc`: `Lexer` 139, `Parser` 256, `Sig` 208, `Formula.init` 75 (in
  `Formula.lean`), and the Python text of the functions, 110 (in `Compile.lean`, "Declarations"). Also that
  `compileExport` (`Export.lean`) runs `compileWith`, which `Compiles` is about, and that `compileBytes` (`FFI.lean`)
  puts the two blocks unchanged, each after its length, into what the tool gets.
- **Rust and C, 1587 lines** in `enfflash/`, without blank lines, comments and tests: `core/src/coll.rs` 235; the end
  of `core/src/engine.rs` (from line 864) 8, and `finish_step` in `core/src/enforcer.rs` 9 (the steps after a finite
  log); in `src/` `functions.rs` 313, `lean_ffi.rs` 113, `core_engine.rs` 174, `main.rs` 188, `ast.rs` 110,
  `core_state.rs` 97, `output.rs` 79, `fast_log.rs` 77, `log_parser.lalrpop` 72, `names.rs` 39, `stop.rs` 11;
  `lean/shim.c` 29, `build.rs` 31 (of these, about 20 lines are `--complexity`, an estimate that no theorem covers).
  Of them, the errors that depend on the data (`functions.rs`, `stop.rs`, and the reading of the log's arguments in
  `core_engine.rs`) take about 170, with `lean/compiler/Efc/Types.lean` (36 lines), which writes the types they use.
  The loop around
  the engine (`core/src/enforcer.rs`: the events of an entry by name, `tp`, `ts`, `_tp`, the steps over the time
  units, the commands) is translated and proved. What `core_engine.rs` does with it is trusted to be `turn` in `Engine.lean`:
  it gives the entry to `begin` with its events (`impl Event for EventInstance`, 4 lines: `name` is the UTF-8 of the
  event's name, and `row` has the event's arguments as its cells; `logEvent`), and prints the output of each `step`
  before it runs the next. The commands that it prints name the events by `names`. `core/src/load.rs`, which reads the bytes, is translated and proved. Of the hand-over,
  this remains trusted: `shim.c` and `lean_ffi.rs` pass the two blocks unchanged to `load.rs`; `impl Constant for Value`
  makes the constants (`constant` in `Engine.lean`); `lean_ffi.rs` turns the bytes of names into strings, and the
  comparisons and operators into the tool's types; and it reads the third and fourth blocks, the Python declarations
  and the types for the errors, which the theorem does not mention.
- **Tools:** Charon and Aeneas with its Lean library; Lean's kernel, compiler and runtime; the definitions of Mathlib;
  the Rust and C compilers and the crates used; Python and the user's functions.

A second theorem, which says the same of Algorithm 1 of the paper with the engine's functions for its `μ` and `ν`,
is `EnforcesTraces` in `../proofs/Spec/Algorithm.lean`, also checked.

Two checked facts help in reading: functions and a log as the theorem assumes exist (`meaning_exists`, `host_exists`,
`log_exists` in `../proofs/Proof/Named/Nonempty.lean`), and the theorem also holds from the texts of
the policy and the signature (`enforces_texts`, `../proofs/Proof/Named/Tool/Texts.lean`).
