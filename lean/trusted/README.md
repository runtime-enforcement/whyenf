# The trusted part

To read the theorems, open the root folder of the repository in VS Code and start with `../Theorems.lean`: it states
the main theorems in full, `Enforces` first, and proves each by the existing theorem.

These files hold the statements of the two main theorems and the definitions they need:

- **`Enforces`** (`Enforces.lean`), for policies; the proof is in `../proofs/Proof/Named/Tool/Final.lean`;
- **`RunsEF`** (`RunsEF.lean`), for `.ef` programs (`--program`); the proof is in `../proofs/Proof/Named/EfFinal.lean`.

"Reading order" below says which files to read for which. `../check-trusted.sh` checks that nothing is missing or
unused, and prints the line counts below (without blank lines, imports, `open` and `namespace` lines and file headers;
other comments count).

## What the theorem for policies says (`Enforces`)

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

**Stopping and resuming (`--state`).** A run may be stopped between two entries of the log and resumed from the state
file, any number of times (`stops`). All of the above holds for every such run, with one trace for all of them, and its
outputs are those of the run that is never stopped (`SameOutputs`), as long as neither has ended with a failure. A state
file that the tool wrote is never refused. Saving and resuming can fail only because a number or a size is beyond 64 bits.

"The compiler accepts" is `Efc.Compiles` (`../compiler/Efc/Export.lean`); its checks need not be read, as the theorem
holds whatever they accept. The compiler gives the program as two blocks of bytes (`Compiled`). The tool of the theorem
starts from what the Rust functions of `enfflash/core/src/load.rs` read from these bytes, and the theorem also says that
the names, functions, comparisons, aggregation operators and events in the second block are the compiler's (`Same`).

## What the theorem for `.ef` programs says (`RunsEF`)

Take a program that the tool accepts, and a log as above. Then the output of the tool is at any moment a beginning of the
output of Algorithm 1 of the paper (`Algorithm1.lean`), where `μ` and `ν` are those of Algorithm 2 for the program
(`EF.lean`), on the log without the entries that are `tick()` alone. Algorithm 1 never fails on it, and its `fixpoint`
sections end. When the tool stops, stopping and resuming, and `--label` are as above: both theorems use `Runs`.

It says that the tool runs the program as written, not that the program enforces some policy.

"The tool accepts" is `Efc.EfLoad.Loads` (`../compiler/Efc/EfLoad.lean`), the entry to the loader as `Efc.Compiles` is
the entry to the compiler; its checks need not be read. The theorem starts from the program as the reader gives it
(`Source.lean`). That the reader (`ReadEF.lean`) reads the text as its author means it is trusted. `EF.lean` lists at its
beginning where it differs from the paper.

## Limits, the most important first

They are those of both theorems, except that 4 with `NEXT` and `PREV` is about policies.

1. **Functions give the values of `M`, or report an error** (`Behaves`). Not covered are runs with:
   - **Python functions** that are not deterministic, that do not end, or that are declared `sfun` but not strict
     (`Meaning.Ok`), and table functions (`afun`) that depend on the order of the rows. (`SUM`, `AVG` and `STD` in
     floating-point numbers, and `STD` of integers, add the values in one fixed order, so they do not: 10^16, 1 and
     -10^16 give 0 in any order);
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
5. **The end of a log is not covered**: logs are infinite here. (The output for a finite log, up to its last entry, is that
   for any infinite log that begins with it.) For `--state` it is trusted that the bytes read are the bytes written (the
   header, the checksum and the file system), that a file is used only with the policy, signature, Python file and options
   it was written with (the digest), and that the resumed run gets the log from the next entry on. Not covered are files
   not written by the tool, and Python functions that keep data of their own.
6. **Smaller points.** Rows have one fixed order in the Lean model of the collections and varying orders in Rust; that
   this makes no difference is not proved. The tool may change more than needed. Days, months and years are fixed
   numbers of seconds. The compiler refuses integer constants beyond 64 bits, functions, aggregations and events with
   2^32 or more arguments or columns, delays of 2^63 seconds or more, and programs of which one block has 2^32 bytes
   or more.

## Reading order

For policies, start with `Enforces` at the end of `Enforces.lean` and follow the names back. If you know MFOTL, begin
with `Policy.lean`. For `.ef` programs, start with `RunsEF` at the end of `RunsEF.lean`. It needs its four files, all
of `Traces.lean` and `Enforces.lean` (but not `Enforces` itself), the files under "For both" below, and of the others
only: the signature (`Syntax.lean`, without the formulas), `Meaning`, `voc` and `opFn` (`Policy.lean`), and the terms
and vocabularies (`MFOTL.lean`); no formula and no `satTr`. To judge how the text of a program is read, read
`ReadEF.lean` too.

| file | lines | |
|---|---|---|
| **For policies: what the theorem claims** | **531** | |
| `Traces.lean` | 40 | events, traces |
| `MFOTL.lean` | 137 | the logic: formulas, and when a trace satisfies them |
| `Syntax.lean` | 122 | the policy's syntax tree, and the signature |
| `Policy.lean` | 93 | which formula a policy stands for |
| `Enforces.lean` | 139 | what is assumed of the functions; the log; the output; the statement |
| **For both: how the tool is described** | **370** | written by hand to match the Rust code |
| `Program.lean` | 37 | what the compiler gives: the program as bytes, and what its numbers stand for |
| `Engine.lean` | 135 | what the tool reads from the bytes, and its loop, with stopping and resuming |
| `CollectionTypes.lean`, `Collections.lean` | 198 | what the Rust collections do |
| **For `.ef` programs, besides these** | **261** | |
| `Source.lean` | 34 | the program's syntax tree |
| `EF.lean` | 138 | Algorithm 2: what a program does at a time-point (`μ`, `ν`) |
| `Algorithm1.lean` | 47 | Algorithm 1: the loop over the log |
| `RunsEF.lean` | 42 | the signature of a program; the statement |
| **For `.ef` programs, in no statement** | **233** | |
| `ReadEF.lean` | 233 | the reader: from the text of a file to its syntax tree |

Total: 901 lines for policies, 261 more for `.ef` programs, and 233 for their reader. The statements also name the
enforcer that Aeneas translates from Rust (`../engine/EnfflashCore/Extracted/`): about 80 lines of its types are worth
reading (`coll.Key`, `Tuple`, `Functions`, the types of `load`, `save.Inspect` and `save.View`, `engine.Engine`, and
of `enforcer`: `Event`, `Refusal`, `Out`, `Enforcer`); its functions are not. Nor is what the compiler writes into the
two blocks (`../compiler/Efc/Encode.lean`): if it were wrong, the proof would fail.

## The draft in `Spec/` (being proved)

`Spec/Policy.lean`, `Spec/Values.lean` and `Spec/Tool.lean` are a new, shorter text for policies, with two theorems,
`Enforces` and `KeepsRunning`, about the functions of `enfflash/core/src/tool.rs` that take one entry of the log after the other. It is to
replace the text for policies above. Until then the theorems above count, and the rest of this README is about them. What
the draft leaves to trust is said at the beginning of `Spec/Tool.lean`. The proofs of its two theorems are in
`../proofs/Proof/New/Final.lean`; `../check-trusted.sh` checks the draft separately. The translated Rust code uses the definitions
of `Spec/Values.lean`: `../engine/values_subst.py` puts them in the place of the translated ones.

| file | lines | |
|---|---|---|
| `Spec/Policy.lean` | 69 | terms, formulas and the signature, for the compiler too |
| `Spec/Values.lean` | 20 | values, events and functions, as the Rust program has them |
| `Spec/Tool.lean` | 185 | what a policy means, the run of the tool, and the two statements |

## Trusted code outside this folder

- **Lean, about 800 lines** in `../compiler/Efc`: `Lexer` 139, `Parser` 256, `Sig` 208, `Formula.init` 75 (in
  `Formula.lean`), and the Python text of the functions, 110 (in `Compile.lean`, "Declarations"). Also that
  `compileExport` (`Export.lean`) runs `compileWith`, which `Compiles` is about, and that `compileBytes` (`FFI.lean`)
  puts the two blocks unchanged, each after its length, into what the tool gets.
- **Rust and C, 1872 lines** in `enfflash/`, without blank lines, comments and tests: `core/src/coll.rs` 266; the end
  of `core/src/engine.rs` (from line 928) 11, and `finish_step` in `core/src/enforcer.rs` 9 (the steps after a finite
  log); in `src/` `functions.rs` 380, `lean_ffi.rs` 137, `core_engine.rs` 197, `main.rs` 214, `ast.rs` 110,
  `core_state.rs` 72, `output.rs` 104, `fast_log.rs` 77, `log_parser.lalrpop` 72, `labels.rs` 107, `names.rs` 39,
  `stop.rs` 11;
  `lean/shim.c` 33, `build.rs` 31 (of these, about 20 lines are `--complexity`, an estimate that no theorem covers,
  and about 160 are `--label`: `labels.rs` and the label lines of `output.rs` and `core_engine.rs`, which read the
  engine's notes and print an explanation that no theorem covers; the theorem covers the actions with and without
  `--label`).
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
  For a `.ef` file (`--program`), `shim.c` (mode 2) and `lean_ffi.rs` (`load_ef`) pass the blocks of `loadEfBytes`
  (`FFI.lean`) in the same way; trusted is that `EfInput.load` (`../compiler/Efc/EfInput.lean`) runs exactly
  `EfLoad.efLoad` and then `Encode.checked (EfLoad.sig s)` on what the reader gives, which `EfLoad.Loads` is about. The
  rest of `EfInput.lean` (the Python block, the types for the errors, the labels for `--label`) is not covered.
  For `--state`, `core/src/save.rs` and `core/src/restore.rs`, which write and read the state, are translated and proved.
  Trusted are `core_state.rs`, which puts these bytes into the file and takes them out; that `core_engine.rs` saves only
  between two entries and restores into a new enforcer, as `resume` in `Engine.lean` does; `impl Inspect for Value`
  (`inspect` in `Engine.lean`); and the functions of `coll.rs` that list what a collection holds.
- **Tools:** Charon and Aeneas with its Lean library; Lean's kernel, compiler and runtime; the definitions of Mathlib;
  the Rust and C compilers and the crates used; Python and the user's functions.

A second theorem, which says the same of Algorithm 1 of the paper with the engine's functions for its `μ` and `ν`,
is `EnforcesTraces` in `../proofs/Spec/Algorithm.lean`, also checked.

Two checked facts help in reading: functions and a log as the theorem assumes exist (`meaning_exists`, `host_exists`,
`log_exists` in `../proofs/Proof/Named/Nonempty.lean`), and the theorem also holds from the texts of
the policy and the signature (`enforces_texts`, `../proofs/Proof/Named/Tool/Texts.lean`).
