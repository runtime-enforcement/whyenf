# What to read

This folder holds the statements of the theorems about the tool, and every definition they need: `Spec/` for policies,
`Ef/` for `.ef` programs, and the `Collections` files for both; formulas and what they mean (`Spec/Mfotl.lean`,
`Spec/Semantics.lean`) are for both too. `../Theorems.lean` states the theorems together, in full; start
there. The proofs are in `../proofs` and need not be read: Lean checks them.

`Program/` holds the code of the program that is trusted because no theorem covers it, such as the parsers. Nobody has to read
it to understand the theorems; see "The trusted program code" below.

## Policies

Read `Mfotl.lean`, `Semantics.lean`, `Policy.lean`, `Values.lean` and `Tool.lean` in `Spec/`, in this order
(`Spec/Enforcement.lean` comes third in the folder's order, but only the text for `.ef` programs uses it). Formulas and what
they mean (`Mfotl.lean`, `Semantics.lean`) are one definition, for policies, for `.ef` programs and for the paper.

- **`Enforces`**: if the compiler accepts a policy, then what the tool puts out is at every moment a beginning of a
  trace that satisfies the policy at every time-point.
- **`KeepsRunning`**: the tool starts, and it stops only for one of the reasons in the statement.

What the theorems leave to trust, and what they do not cover, stands at the beginning of `Spec/Tool.lean`.

## `.ef` programs

- **`RunsEF`** (`Ef/RunsEF.lean`): if the tool loads the program that the reader gives from a file, then what the tool puts
  out is at every moment a beginning of what Algorithm 1 (`Spec/Enforcement.lean`) gives with EF's enforcer of the program
  (`Ef/Enforcer.lean`), on the log without the entries that are `tick()` alone; and the other properties of the runs in
  `Enforces` hold.
- **`KeepsRunningEF`** (same file): as `KeepsRunning`.

**Proved.** `../Theorems.lean` states both word for word (`runs_ef`, `keeps_running_ef`) and proves them with the theorems
of `Proof/New/RunsEF.lean`; `../check-trusted.sh` follows their definitions and checks these proofs and their axioms.

The theorem says that the tool runs the program as written, not that the program enforces some policy.

Start with `RunsEF` and follow the names back. The vocabulary of a file is `Meaning.voc` of `Spec/Tool.lean`. Enforcers in general,
traces and Algorithm 1 are in `Spec/Enforcement.lean`; EF's syntax is in `Ef/Syntax.lean`, Algorithm 2 in `Ef/Algorithm2.lean`,
the enforcer of a program and the paper's instance in `Ef/Enforcer.lean`. The text marks each place where it differs from
the paper (`DEPARTURE`). The reader
`Ef/ReadEF.lean` turns the text of a file into the program of the theorem. It is trusted: read it to judge whether it reads a
file as its author means it.

What these statements leave to trust, besides the list "What the theorems leave to trust" in `Spec/Tool.lean`:

1. **The functions** (`EfSetting` in `Ef/RunsEF.lean`): as for policies (`Funs.Give`); `eq` is equality; the functions
   declared `sfun`, and the built-in ones that count as such (`stable`), are strict: for some order of the values in which only
   finitely many are below each one, the result is at most as large as one of the arguments.
2. **The way from the file to the tool**: the reader, and that the program runs the loader of the theorem (`toSource` and
   `efLoad`, `../compiler/Efc/`) on what the reader gives, and hands its result on unchanged (`Program/Compiler/EfInput.lean`,
   `FFI.lean`).
   The theorem is about the program that the reader gives, and holds for whatever `toSource` and the loader make of it, so
   neither needs to be read; that the binary really goes from the file to the reader, `toSource` and the loader is the trusted
   program code of `Program/Compiler/EfInput.lean`.

### Two theorems about `Tool.feed`, not part of the trusted text

`ef_output` and `ef_keepsRunning` (`../proofs/Proof/New/EfFeed.lean`) are about `.ef` programs and the `run` of
`Spec/Tool.lean`, which calls `Tool.feed`: the output is at every moment a beginning of what Algorithm 1 gives for the program,
and the tool stops only for one of the reasons in `KeepsRunning`. Both are proved, and `../check-trusted.sh` checks their axioms.
Their statements are not part of the text to read: they use definitions of the proofs. `RunsEF` and `KeepsRunningEF` are proved
from them (`../proofs/Proof/New/RunsEF.lean`).

## The files

Lines of the whole file (`../check-trusted.sh` prints the number of definitions of each; the net numbers are to be counted again
after the changes of 27 December).

| file | lines | |
|---|---|---|
| **For policies** | **388** | |
| `Spec/Policy.lean` | 68 | the signature, as the parser gives it |
| `Spec/Values.lean` | 37 | values, events, functions, as the Rust program has them |
| `Spec/Tool.lean` | 283 | the vocabulary, what a policy means, the run of the tool, the two theorems |
| **For both** | **493** | |
| `Spec/Mfotl.lean` | 92 | names, terms, intervals, formulas (Figure 1) |
| `Spec/Semantics.lean` | 121 | signatures, vocabularies, what formulas mean |
| `CollectionTypes.lean`, `Collections.lean` | 280 | what the Rust collections do, and shared memory (`Rc`) |
| **For `.ef` programs, besides these** | **777** | |
| `Spec/Enforcement.lean` | 106 | events, databases, enforcers, traces, Algorithm 1 |
| `Ef/Syntax.lean` | 107 | EF's syntax (Figure 3) |
| `Ef/Program.lean` | 48 | what the compiler gives the tool (`Core.Compiled`) |
| `Ef/Source.lean` | 50 | what an `.ef` file says, as the reader gives it (`Source`, the entry of `toSource` and the loader) |
| `Ef/Algorithm2.lean` | 275 | what the program does at a time-point (Algorithm 2) |
| `Ef/Enforcer.lean` | 56 | the enforcer of a program; the paper's instance |
| `Ef/RunsEF.lean` | 135 | the vocabulary of a file, the setting, the two statements |
| **For `.ef` programs, in no statement** | **308** | |
| `Ef/ReadEF.lean` | 308 | the reader |
| **Program code of the compiler, in no statement** | | see below |

Of the translated engine, the text for policies names only the tool (`tool.Tool` and its functions) and its rows; nobody has
to look into them. `../check-trusted.sh` prints what the text for `.ef` programs names of it.

`../check-trusted.sh` checks that nothing is missing here and nothing in the text to read is unused, and prints how many
definitions each file has.
`../check-example.sh` runs an example: a policy, a log and functions for which the assumptions of the theorems for policies
hold, if the compiler computes certain values, and it does so in this run.

## The trusted program code

Nobody has to read it to understand the theorems. It is what one would have to check to trust the program: a mistake in it is
not excluded by any theorem.

### The compiler: `Program/Compiler/`

| file | all | net | |
|---|---|---|---|
| `Syntax.lean` | 223 | 166 | the syntax tree of a policy, units of time, intervals |
| `Lexer.lean`, `Parser.lean` | 468 | 399 | from the text of a policy to its syntax tree |
| `Formula.lean` | 202 | 139 | from the syntax tree to the parser's formula (`Formula.init`) |
| `Signature.lean` | 239 | 191 | the built-in functions; the parser of signatures |
| `EfSignature.lean` | 84 | 52 | the types and values, events and functions of a compiled program |
| `Desugar.lean` | 160 | 113 | from the parser's formula to the formula of the theorem, with the lengths of the units of time |
| `Python.lean` | 182 | 147 | the events and functions of a signature, and the Python text of the functions |
| `Bytes.lean`, `Blocks.lean` | 103 | 61 | the Python text and the types, as bytes |
| `Export.lean` | 113 | 95 | parses, runs the compiler, looks for missing functions |
| `EfInput.lean` | 163 | 131 | the same for a `.ef` file |
| `FFI.lean` | 61 | 43 | what the Rust program calls; the compiler that it runs is that of the theorem (`polVerified`) |

This code also uses `Ef/ReadEF.lean` and types in `Ef/` and `Spec/Policy.lean`.

`../check-trusted.sh` finds this code by following what the functions called from Rust use, and fails if some of it is not in
this folder. It stops at the functions that the theorems speak of, and at the exceptions listed in `../proofs/CheckTrusted.lean`,
each with its reason. **It looks at the Lean code only.** For the Rust code there is no such check: what has to be here was found
by comparing the functions in `enfflash/core/src/` with those in the translation (`Funs.lean`).

### The Rust program: `Program/Rust/`

| files | all | net | |
|---|---|---|---|
| 12 files in `Program/Rust/` | 2344 | 1797 | reading the options and the log, calling Python, the built-in functions, the rows (`CRow`), the output, the state file |
| `shim.c`, `build.rs` | 83 | 66 | how the Rust program calls the compiler in Lean, and how it is linked |
| `core/coll.rs` | 551 | 425 | the hash maps and sets that `CollectionTypes.lean` and `Collections.lean` describe |
| `core/*_runtime.rs`, 5 files | 123 | 75 | parts of the enforcer that are not translated: the steps after the end of a finite log, what `--verbose` and `--label` read, saving |

`log_parser.rs` (3994 lines) is not counted: it is generated from the grammar `log_parser.lalrpop`, which is. In this table and the
next, "net" is without blank lines and lines of comments. The rest of `enfflash/core/src/` is translated by Aeneas and proved, except
what the last section names.

### The tools: `Program/Tools/`

`extract.sh` and `values_subst.py` (59 lines, 49 net) translate the Rust code with Charon and Aeneas, and put the types of
`Spec/Values.lean` into the result. The other tools are in `Spec/Tool.lean`, point 6 of the first list.

### Trusted code that is still outside this folder

- **Inside the compiler, and not separable from it** (`../compiler/Efc`). The theorems speak of the program and the tables that
  the compiler gives, not of the rest of its result:
  - three lines of `EF.compile` (`Compile.lean`; `pyPreamble`, `funDecls`, `tfunDecls`), which choose the text of the
    Python file and the table functions that the Rust program gets;
  - the labels of the rules, which `--label` prints. They are made in many places. A wrong one is shown wrong; it does not
    change what the tool does.
- **Runs with `--unverified`** also use code of the compiler outside this folder (typing, normalizing, enforcing, compiling,
  loading). No theorem covers such a run.
- **What only prints**: the reasons why a policy is refused (`Explain.lean`), warnings about tables (`TableGuards.lean`), and
  the estimate of `--complexity` (`Command.lean`).
- **In `enfflash/core/src/`**, which has to stay whole for the translation: what Rust derives under `feature = "runtime"`
  (`Debug`, `Clone`, `Serialize`, `Deserialize`, in `engine.rs`, `eval.rs`, `table.rs`, `value.rs` and `window.rs`), and the
  field `last` of `Enforcer` (`enforcer.rs`).
- **Two settings**: `overflow-checks = true` in `enfflash/Cargo.toml`, without which a number that is too large would not stop the
  tool, and the feature `runtime` in `enfflash/core/Cargo.toml`.
