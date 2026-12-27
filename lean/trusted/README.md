# What to read

This folder holds the statements of the theorems about the tool, and every definition they need: `Spec/` for policies,
`Ef/` for `.ef` programs, and the `Collections` files for both. `../Theorems.lean` states the theorems together, in full; start
there. The proofs are in `../proofs` and need not be read: Lean checks them.

`Program/` holds the code of the program that is trusted because no theorem covers it, such as the parsers. Nobody has to read
it to understand the theorems; see "The trusted program code" below.

## Policies

Read `Policy.lean`, `Values.lean` and `Tool.lean` in `Spec/`, in this order.

- **`Enforces`**: if the compiler accepts a policy, then what the tool puts out is at every moment a beginning of a
  trace that satisfies the policy at every time-point.
- **`KeepsRunning`**: the tool starts, and it stops only for one of the reasons in the statement.

What the theorems leave to trust, and what they do not cover, stands at the beginning of `Spec/Tool.lean`.

## `.ef` programs

- **`RunsEF`** (`Ef/RunsEF.lean`): if the tool accepts a program, then what the tool puts out is at every moment a
  beginning of what Algorithm 1 of the paper gives, with the `μ` and `ν` of Algorithm 2 for this program.

The theorem says that the tool runs the program as written, not that the program enforces some policy.

Start with `RunsEF` and follow the names back. If you know the paper, begin with `Ef/Algorithm1.lean` and
`Ef/EF.lean`; the latter lists where it differs from the paper. The reader `Ef/ReadEF.lean` turns the text of a file
into the program of the theorem. It is trusted: read it to judge whether it reads a file as its author means it.

This theorem leaves more to trust than those for policies:

1. **The run of the tool is written by hand** (`turn` in `Ef/Engine.lean`): the enforcer takes an entry and does its
   steps one by one, and each output is given out at once. The program calls `Tool.feed`
   (`enfflash/core/src/tool.rs`), which does the steps of an entry in one go; it prints the time-points of an entry
   only when the whole entry has succeeded, so when the tool stops, the last ones may be missing. Two more theorems are
   about `Tool.feed` itself; see below.
2. **The functions** (`Behaves`, `Meaning.Ok` and `Reports` in `Ef/Runs.lean`) are called by number in this text, and
   by name in the program. They must give the values of `M`, or report an error. Not covered are Python functions that
   are not deterministic or do not end, or are declared `sfun` but not strict, table functions that depend on the
   order of the rows, and NaNs with different bits: the tool tells them apart, Lean does not.
3. **The way from the file to the tool**: the reader, and that the program runs the loader of the theorem (`efLoad`,
   `../compiler/Efc/EfLoad.lean`) on what the reader gives, and hands its result on unchanged
   (`Program/Compiler/EfInput.lean`, `FFI.lean`).
4. The list "What the theorems leave to trust" in `Spec/Tool.lean` holds here too, from point 3 on, and point 2 for
   the log. So does the list "What the theorems do not cover", except that `.ef` files are covered here.

### Two theorems about `Tool.feed`, not part of the trusted text

`ef_output` and `ef_keepsRunning` (`../proofs/Proof/New/EfFeed.lean`) are about `.ef` programs and the `run` of
`Spec/Tool.lean`, which calls `Tool.feed`. `ef_output`: the output is at every moment a beginning of what Algorithm 1
gives for the program. `ef_keepsRunning`: the tool starts, and it stops only for one of the reasons in `KeepsRunning`.

Both are proved, and `../check-trusted.sh` checks their axioms. But their statements are not part of the text to read:
they also use definitions in `../proofs`, among them copies of those in `Ef/` for the values of the program
(`../proofs/Spec/EF.lean`). They assume (`EfSetting`):

- The tool accepts the file, and runs the program that the compiler makes of it.
- The function `eq` is equality.
- The functions declared `sfun`, and the built-in ones that count as such (`stable` in `Ef/RunsEF.lean`), are strict:
  for some order of the values in which only finitely many are below each one, the result is at most as large as one of
  the arguments.
- The functions always end, and give the values of `M` or an error (`Funs.Give` in `Spec/Tool.lean`). So they are
  deterministic, and the result of an aggregation does not depend on the order of the rows.
- Time in the log passes every bound, not counting the entries that are `tick()` alone.

## The files

Lines: of the whole file, and without blank lines, imports, namespaces and headers.

| file | all | net | |
|---|---|---|---|
| **For policies** | **428** | **276** | |
| `Spec/Policy.lean` | 92 | 69 | terms, formulas, the signature |
| `Spec/Values.lean` | 37 | 20 | values, events, functions, as the Rust program has them |
| `Spec/Tool.lean` | 299 | 187 | what a policy means, the run of the tool, the two theorems |
| **For both** | **280** | **207** | |
| `CollectionTypes.lean`, `Collections.lean` | 280 | 207 | what the Rust collections do, and shared memory (`Rc`) |
| **For `.ef` programs, besides these** | **1078** | **715** | |
| `Ef/Traces.lean`, `Ef/Terms.lean` | 146 | 91 | events, traces, terms |
| `Ef/Signature.lean`, `Ef/Meaning.lean` | 121 | 78 | the signature; what functions mean |
| `Ef/Source.lean`, `Ef/EF.lean` | 257 | 172 | the program, and what it does at a time-point (Algorithm 2) |
| `Ef/Algorithm1.lean` | 81 | 47 | the loop over the log (Algorithm 1) |
| `Ef/Program.lean`, `Ef/Engine.lean` | 243 | 165 | what the tool gets from the compiler, and its loop |
| `Ef/Runs.lean`, `Ef/RunsEF.lean` | 230 | 162 | what is assumed of the functions, the log, what holds of all runs; the statement |
| **For `.ef` programs, in no statement** | **276** | **233** | |
| `Ef/ReadEF.lean` | 276 | 233 | the reader |
| **Program code of the compiler, in no statement** | **1914** | **1485** | see below |

So 708 lines for policies (483 net), 1358 for `.ef` programs (922 net), 1786 for both (1198 net), and the reader. `RunsEF` also
names types of the translated enforcer (`../engine/EnfflashCore/Extracted/Types.lean`, about 80 lines worth reading). The text
for policies names only the tool (`tool.Tool` and its functions) and its rows; nobody has to look into them.

`../check-trusted.sh` checks that nothing is missing here and nothing in the text to read is unused, and prints these numbers.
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
