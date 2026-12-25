# The trusted part

These ten files hold the statement of the main theorem, `Enforces`, and the definitions it needs. There are no
proofs here except one line that a definition needs (`pow32_le_usize`). The theorem is proved in
`../proofs/Proof/Named/Final.lean`. `../check-trusted.sh` checks that the folder is complete and that nothing in
it is unused, and prints the line counts below. They leave out blank lines, imports, `open` and `namespace`
lines, and the file headers; other comments count.

## Reading order

| file | lines | |
|---|---|---|
| **What the theorem claims** | **497** | |
| `Traces.lean` | 55 | events, traces, appending a time-point |
| `MFOTL.lean` | 138 | the logic: formulas, and when a trace satisfies them |
| `Algorithm1.lean` | 32 | enforcers, and Algorithm 1 of the paper |
| `Syntax.lean` | 122 | the policy's syntax tree, and the signature |
| `Policy.lean` | 93 | which formula a policy stands for |
| `Enforces.lean` | 57 | what is assumed of the user's functions, and the statement |
| **How the engine is described** | **442** | written by hand to match the Rust code |
| `Program.lean` | 104 | the program that the compiler gives the engine |
| `Engine.lean` | 176 | this program in the engine's types, its initial state, the engine as an enforcer |
| `CollectionTypes.lean`, `Collections.lean` | 162 | what the Rust collections do |

Total: 939 lines. The statement also names the engine that Aeneas translates from Rust
(`../engine/EnfflashCore/Extracted/`): about 120 lines of its types are worth reading; its functions are not.

## What the theorem says

If the compiler accepts a policy, then for every infinite input there is an infinite trace that satisfies the
policy at every time-point, and what Algorithm 1 outputs with our engine is always a beginning of that trace.
The engine causes and suppresses only events that the signature allows. "The compiler accepts" is
`Efc.Compiles` (`../compiler/Efc/Export.lean`). Its checks need not be read: the theorem holds whatever they accept.

## Limits

- The engine may stop with an error or run forever. The theorem is about its output until then.
- It does not say that the engine changes as little as possible.
- The user's functions must be mathematical functions with the properties in `Meaning.Ok` and `Behaves`. Two floats
  with the same bits are taken to be equal (`Float` is opaque in Lean).
- Days, months and years are fixed numbers of seconds (`Policy.lean`).
- Inputs are infinite here. The end of a log, `--state`, `tick()`, `tp` and `ts` are not covered. A second checked
  theorem, `Verified` (`../proofs/Spec/Verified.lean`), adds `tick()`, `tp`, `ts` and a hand-written model of the
  loop around the engine.
- The headers of `Enforces.lean` and `Policy.lean` give the details.

## Trusted code outside this folder

- **Lean, about 680 lines** in `../compiler/Efc`: `Lexer` 139, `Parser` 256, `Sig` 208, `Formula.init` 75 (in
  `Formula.lean`). Also that `compileExport` (`Export.lean`) runs `compileWith`, which `Compiles` is about.
- **Rust and C, 1475 lines** in `enfflash/`, without blank lines, comments and tests: `core/src/coll.rs` 235; in `src/`
  `functions.rs` 211, `lean_ffi.rs` 179, `core_engine.rs` 150, `main.rs` 149, `ast.rs` 105, `core_state.rs` 97,
  `output.rs` 79, `fast_log.rs` 77, `log_parser.lalrpop` 68, `names.rs` 43; `lean/shim.c` 51, `build.rs` 31.
- **Tools:** Charon and Aeneas with its Lean library; Lean's kernel, compiler and runtime; the definitions of Mathlib;
  the Rust and C compilers and the crates used; Python and the user's functions.

## Checked facts about these definitions

- `snoc?_unique`, `snoc?_isSome` (`../paper/Paper/Proof/Traces.lean`): appending a time-point has at most one result,
  and has one exactly if the database is finite and time does not go back.
- `enforces_texts`, `before_of_enforces` (`../proofs/Proof/Named/FromTexts.lean`): the theorem starting from the
  policy's text, and that this statement implies the longer one that it replaced.
- `meaning_exists`, `host_exists` (`../proofs/Proof/Named/Nonempty.lean`): functions as the theorem assumes exist.
