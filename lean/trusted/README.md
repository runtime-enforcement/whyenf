# The trusted part

These ten files hold the statement of the main theorem, `Enforces`, and the definitions it needs; the proof is in
`../proofs/Proof/Named/Bytes/Final.lean`. `../check-trusted.sh` checks that nothing is missing or unused, and prints the
line counts below (without blank lines, imports, `open` and `namespace` lines and file headers; other comments count).

## What the theorem says

Take a policy that the compiler accepts, and any infinite input of events that the signature declares, with the
declared number of arguments. Then there is an infinite trace that satisfies the policy at every time-point, and
until the engine stops, what Algorithm 1 outputs with our engine is always a beginning of that trace. In the output,
the engine causes and suppresses only events that the signature allows. "The compiler accepts" is `Efc.Compiles`
(`../compiler/Efc/Export.lean`); its checks need not be read, as the theorem holds whatever they accept.

The compiler gives the program as two blocks of bytes (`Compiled`). The engine of the theorem is the one that the Rust
functions of `enfflash/core/src/load.rs` read from these bytes, and the theorem also says that the names, functions,
comparisons, aggregation operators and events that they read from the second block are the compiler's (`Same`).

## Limits, the most important first

1. **Functions give the values of `M`, or the engine stops** (`Behaves`). Division by zero, an argument of a wrong type
   that raises an error, and exceptions in Python count as "the engine stopped" (limit 3). Not covered are runs with:
   - **`SUM`, `AVG` and `STD`** in floating-point numbers, for `STD` also of integers, if the result depends on the order
     of the rows (1 + 10^16 - 10^16 gives 1 or 0);
   - **Python functions** that are not deterministic, or declared `sfun` but not strict (`Meaning.Ok`), and table functions
     (`afun`) that depend on the order of the rows or return rows with another number of columns than declared: these
     rows are lost without an error. The tool checks none of this;
   - **NaNs with different bits**: the tool tells them apart, Lean does not.
2. **Built-in functions and aggregations mean what the code computes** (`functions.rs`, and the tests in
   `core_engine.rs`); 64-bit integers wrap around, for example. The theorem fixes only equality, and that `geq` holds of
   two natural numbers only if the first is not smaller. A function that is declared but missing in the Python
   file is refused. A user's function `add_time_span` is not called on two integers: the tool adds them.
3. **The engine may stop** with an error or run forever; nothing is claimed about the output after that. An engine that
   always stopped at once would satisfy the theorem.
4. **Empty time-points that the engine inserts are not visible**: the tool prints "nothing to do proactively", as when it
   inserts none. For `A(x) IMPLIES (NEXT (NOT C(x)) AND NEXT NEXT NEXT B(x))` it can show `B(1)` two time-points after
   `A(1)` instead of three, because an inserted one is not shown. So with `NEXT` or `PREV` a correct output can look wrong.
5. **Inputs** are infinite, and time does not decrease; the tool reads a timestamp in the past as the current time.
   The tool refuses a log event with a wrong number of arguments or an internal name.
   The end of a log, `--state`, `tick()`, `tp` and `ts` are not covered; a second checked theorem, `Verified`
   (`../proofs/Spec/Verified.lean`), covers `tick()`, `tp` and `ts`.
6. **Smaller points.** Rows have one fixed order in the Lean model of the collections and varying orders in Rust; that
   this makes no difference is not proved. The engine may change more than needed. Days, months and years are fixed
   numbers of seconds. The compiler refuses integer constants beyond 64 bits, functions, aggregations and events with
   2^32 or more arguments or columns, delays of 2^63 seconds or more, and programs of which one block has 2^32 bytes
   or more.

## Reading order

| file | lines | |
|---|---|---|
| **What the theorem claims** | **498** | |
| `Traces.lean` | 55 | events, traces, appending a time-point |
| `MFOTL.lean` | 137 | the logic: formulas, and when a trace satisfies them |
| `Algorithm1.lean` | 32 | enforcers, and Algorithm 1 of the paper |
| `Syntax.lean` | 122 | the policy's syntax tree, and the signature |
| `Policy.lean` | 93 | which formula a policy stands for |
| `Enforces.lean` | 59 | what is assumed of the functions, and the statement |
| **How the engine is described** | **329** | written by hand to match the Rust code |
| `Program.lean` | 37 | what the compiler gives: the program as bytes, and what its numbers stand for |
| `Engine.lean` | 130 | what the tool reads from the bytes, the engine as an enforcer |
| `CollectionTypes.lean`, `Collections.lean` | 162 | what the Rust collections do |

Total: 827 lines. The statement also names the engine that Aeneas translates from Rust
(`../engine/EnfflashCore/Extracted/`): about 60 lines of its types are worth reading (`coll.Key`, `Tuple`, `Functions`,
the types of `load`, `engine.Engine`); its functions are not. Nor is what the compiler writes into the two blocks
(`../compiler/Efc/Encode.lean`): if it were wrong, the proof would fail.

## Trusted code outside this folder

- **Lean, about 800 lines** in `../compiler/Efc`: `Lexer` 139, `Parser` 256, `Sig` 208, `Formula.init` 75 (in
  `Formula.lean`), and the Python text of the functions, 125 (in `Compile.lean`, "Declarations"). Also that
  `compileExport` (`Export.lean`) runs `compileWith`, which `Compiles` is about, and that `compileBytes` (`FFI.lean`)
  puts the two blocks unchanged, each after its length, into what the tool gets.
- **Rust and C, 1430 lines** in `enfflash/`, without blank lines, comments and tests: `core/src/coll.rs` 235; the end
  of `core/src/engine.rs` (from line 859) 9; in `src/` `functions.rs` 211, `lean_ffi.rs` 98, `core_engine.rs` 185,
  `main.rs` 163, `ast.rs` 105, `core_state.rs` 97, `output.rs` 79, `fast_log.rs` 77, `log_parser.lalrpop` 68, `names.rs` 43;
  `lean/shim.c` 29, `build.rs` 31 (of these, about 20 lines are `--complexity`, an estimate that no theorem covers). `core/src/load.rs`, which reads the bytes, is translated and proved. Of the hand-over,
  this remains trusted: `shim.c` and `lean_ffi.rs` pass the two blocks unchanged to `load.rs`; `impl Constant for Value`
  makes the constants (`constant` in `Engine.lean`); `lean_ffi.rs` turns the bytes of names into strings, and the
  comparisons and operators into the tool's types; and it reads the third block, the Python declarations, which the
  theorem does not mention.
- **Tools:** Charon and Aeneas with its Lean library; Lean's kernel, compiler and runtime; the definitions of Mathlib;
  the Rust and C compilers and the crates used; Python and the user's functions.

Two checked facts help in reading: functions as the theorem assumes exist (`meaning_exists`, `host_exists` in
`../proofs/Proof/Named/Nonempty.lean`), and the theorem also holds from the texts of
the policy and the signature (`enforces_texts`, `../proofs/Proof/Named/Bytes/Texts.lean`).
