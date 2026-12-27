# What to read

This folder holds the statements of the theorems about the tool, and every definition they need. `../Theorems.lean`
states the theorems together, in full; start there. The proofs are in `../proofs` and need not be read: Lean checks
them.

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
   (`../compiler/Efc/EfInput.lean`, `FFI.lean`).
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

| file | lines | |
|---|---|---|
| **For policies** | **276** | |
| `Spec/Policy.lean` | 69 | terms, formulas, the signature |
| `Spec/Values.lean` | 20 | values, events, functions, as the Rust program has them |
| `Spec/Tool.lean` | 187 | what a policy means, the run of the tool, the two theorems |
| **For both** | **207** | |
| `CollectionTypes.lean`, `Collections.lean` | 207 | what the Rust collections do, and shared memory (`Rc`) |
| **For `.ef` programs, besides these** | **715** | |
| `Ef/Traces.lean`, `Ef/Terms.lean` | 91 | events, traces, terms |
| `Ef/Signature.lean`, `Ef/Meaning.lean` | 78 | the signature; what functions mean |
| `Ef/Source.lean`, `Ef/EF.lean` | 172 | the program, and what it does at a time-point (Algorithm 2) |
| `Ef/Algorithm1.lean` | 47 | the loop over the log (Algorithm 1) |
| `Ef/Program.lean`, `Ef/Engine.lean` | 165 | what the tool gets from the compiler, and its loop |
| `Ef/Runs.lean`, `Ef/RunsEF.lean` | 162 | what is assumed of the functions, the log, what holds of all runs; the statement |
| **For `.ef` programs, in no statement** | **233** | |
| `Ef/ReadEF.lean` | 233 | the reader |

So 483 lines for policies, 922 for `.ef` programs, 1198 for both, and the reader. `RunsEF` also names types of the
translated enforcer (`../engine/EnfflashCore/Extracted/Types.lean`, about 80 lines worth reading). The text for
policies names only the tool (`tool.Tool` and its functions) and its rows; nobody has to look into them.

`../check-trusted.sh` checks that nothing is missing here and nothing is unused, and prints these numbers (without
blank lines, imports and headers). `../check-example.sh` runs an example: a policy, a log and functions for which the
assumptions of the theorems for policies hold, if the compiler computes certain values, and it does so in this run.

## Trusted code outside this folder

Nobody has to read it to understand the theorems. It is what one would have to check to trust the program.

- **Lean, about 870 lines** in `../compiler/Efc`: the parsers (`Lexer`, `Parser`, `Sig`, and `Formula.init` in
  `Formula.lean`); in `Pol.lean` the way from the parser's formula to the formula of the theorem (`desugar`, with the
  lengths of the units of time, and `sigEvents`); the Python text of the functions (`Compile.lean`, "Declarations");
  and that `FFI.lean` runs the compiler of the theorem and hands on its result.
- **Rust and C, about 2000 lines** in `enfflash/`: `src/`, `lean/shim.c`, `build.rs`; in `core/src/`, the collections
  (`coll.rs`), what runs after the last entry of a finite log, and the few lines under `feature = "runtime"`. The rest
  of `core/src/` is translated and proved.
- **Tools**: see `Spec/Tool.lean`, point 6 of the first list.
