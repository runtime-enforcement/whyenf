# The trusted part

These ten files hold the statement of the main theorem, `Enforces`, and the definitions it needs; the proof is in
`../proofs/Proof/Named/Final.lean`. `../check-trusted.sh` checks that nothing is missing or unused, and prints the line
counts below (without blank lines, imports, `open` and `namespace` lines and file headers; other comments count).

## What the theorem says

Take a policy that the compiler accepts, and any infinite input of events that the signature declares, with the
declared number of arguments. Then there is an infinite trace that satisfies the policy at every time-point, and
until the engine stops, what Algorithm 1 outputs with our engine is always a beginning of that trace. In the output,
the engine causes and suppresses only events that the signature allows. "The compiler accepts" is `Efc.Compiles`
(`../compiler/Efc/Export.lean`); its checks need not be read, as the theorem holds whatever they accept.

## Limits, the most important first

1. **Functions are ideal.** The theorem assumes that every call returns, for all arguments, with the value that `M` gives
   it (`Behaves`). Read strictly, this is false for the tool: division by zero stops it, for example. So the theorem
   describes the tool only in runs in which every call that the engine makes returns, always with the value that one and
   the same `M` gives (that this is enough is clear, but not proved). This can fail for:
   - **an argument of a wrong type**, which the tool does not check in the log and which can stop it;
   - **a comparison inside a term**, as in `B(x = y)`: there 0.0 and -0.0, or 5 and 5.0, are equal, and NaN is not equal to
     itself. As a condition of its own, `x = y` holds only of identical values, as `M` requires, but also tells apart
     NaNs with different bits, which Lean does not. The other comparisons also differ between the two uses;
   - **`SUM`, `AVG` and `STD`** in floating-point numbers, for `STD` also of integers: their result depends on the order
     of the rows (1 + 10^16 - 10^16 gives 1 or 0);
   - **Python functions**: they must be deterministic and not raise, and one declared `sfun` must be strict
     (`Meaning.Ok`). Table functions (`afun`) must not depend on the order of the rows, and must return rows with the
     declared number of columns: other rows are lost without an error. The tool checks none of this.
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
   numbers of seconds. The tool refuses integer constants beyond 32 bits.

## Reading order

| file | lines | |
|---|---|---|
| **What the theorem claims** | **496** | |
| `Traces.lean` | 55 | events, traces, appending a time-point |
| `MFOTL.lean` | 137 | the logic: formulas, and when a trace satisfies them |
| `Algorithm1.lean` | 32 | enforcers, and Algorithm 1 of the paper |
| `Syntax.lean` | 122 | the policy's syntax tree, and the signature |
| `Policy.lean` | 93 | which formula a policy stands for |
| `Enforces.lean` | 57 | what is assumed of the functions, and the statement |
| **How the engine is described** | **443** | written by hand to match the Rust code |
| `Program.lean` | 104 | the program that the compiler gives the engine |
| `Engine.lean` | 177 | this program in the engine's types, its initial state, the engine as an enforcer |
| `CollectionTypes.lean`, `Collections.lean` | 162 | what the Rust collections do |

Total: 939 lines. The statement also names the engine that Aeneas translates from Rust
(`../engine/EnfflashCore/Extracted/`): about 120 lines of its types are worth reading; its functions are not.

## Trusted code outside this folder

- **Lean, about 800 lines** in `../compiler/Efc`: `Lexer` 139, `Parser` 256, `Sig` 208, `Formula.init` 75 (in
  `Formula.lean`), and the Python text of the functions, 125 (in `Compile.lean`, "Declarations"). Also that
  `compileExport` (`Export.lean`) runs `compileWith`, which `Compiles` is about.
- **Rust and C, 1525 lines** in `enfflash/`, without blank lines, comments and tests: `core/src/coll.rs` 235; the end
  of `core/src/engine.rs` (from line 859) 9; in `src/` `functions.rs` 211, `lean_ffi.rs` 181, `core_engine.rs` 183,
  `main.rs` 155, `ast.rs` 105, `core_state.rs` 97, `output.rs` 79, `fast_log.rs` 77, `log_parser.lalrpop` 68, `names.rs` 43;
  `lean/shim.c` 51, `build.rs` 31.
- **Tools:** Charon and Aeneas with its Lean library; Lean's kernel, compiler and runtime; the definitions of Mathlib;
  the Rust and C compilers and the crates used; Python and the user's functions.

Two checked facts help in reading: functions as the theorem assumes exist (`meaning_exists`, `host_exists` in
`../proofs/Proof/Named/Nonempty.lean`), and the theorem also holds from the policy's text (`enforces_texts`, `FromTexts.lean`).
