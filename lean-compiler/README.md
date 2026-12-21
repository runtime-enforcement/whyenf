# The compiler of EnfFlash, in Lean

This directory rewrites the OCaml compiler (`../src`, `../MFOTL`, `../bin/enfflash.ml`),
which translates MFOTL policies to EF programs, in Lean. The aim is a compiler whose output
the verified engine (`../lean-rust`) runs, and whose correctness can be proved against the
paper's compilation (`../lean`, Theorem 4.3).

The port follows the OCaml code stage by stage. Each stage prints its result as the
OCaml one does with `sexp_of` (`Efc/Sexp.lean`), and `ENFFLASH_DUMP=<stage>` makes the
OCaml compiler print the same stage and stop, so that both can be compared on all the
formulas of the repository and of the benchmarks.

## Status

| Stage | OCaml | Lean | Compared |
|---|---|---|---|
| Lexing and parsing formulas | `formula_lexer.mll`, `formula_parser.mly`, `sformula.ml` | `Efc/Lexer.lean`, `Efc/Parser.lean`, `Efc/Syntax.lean` | identical on the 310 formulas that parse; the 22 others fail in both |
| Desugaring (`Formula.init`, `ac_simplify`) | `formula.ml`, `MFOTL/MFOTL.ml`, `src/term.ml` | `Efc/Formula.lean` | identical on the 310 |
| Alpha-conversion (`convert_vars`) | `MFOTL/MFOTL.ml` | `Efc/Convert.lean` | identical on the 310 |
| Signatures | `other_lexer.mll`, `other_parser.ml`, `sig.ml`, `funcs.ml` | `Efc/Sig.lean` | through typing |
| Typing (`Tyformula.of_formula'`) | `tyformula.ml`, `tterm.ml`, `MFOTL/ctxt.ml` | `Efc/Typing.lean` | identical on the 238 formulas that type; the 94 others fail in both |
| Normalisation (`Lformula.make`: `push_negs` … `pull_lets`) | `lformula.ml`, `MFOTL/MFOTL.ml` | `Efc/Normalize.lean` | identical on the 231 formulas that normalise (238 with `-fix-since`; the others fail in both) |
| Enforceability (`Enforceability.enforce`) | `enforceability.ml`, `nformula.ml`, `verdict.ml` | `Efc/Enforce.lean` | identical on the 195 enforceable formulas (200 with `-fix-since`); the others fail in both. Error messages, and the table-guard warnings, are not ported yet: the dump shows only the structure of errors |
| Extraction | `extraction.ml` | | |
| Compilation to EF | `compiler.ml`, `enfflash.ml` | | |

The lexer works on bytes and takes the longest match, the first rule winning ties, as
ocamllex does; the parser resolves the conflicts of the grammar by the precedences of its
tokens, as Menhir does. Floats print as Sexplib prints them (`%.15G`, else `%.17G`),
computed exactly from their bits (`Efc/FloatFmt.lean`).

## Building and testing

`lake build` (Lean 4.31, no Mathlib) builds `.lake/build/bin/efc`.
`efc dump-STAGE FILE` prints a stage, as `ENFFLASH_DUMP=STAGE enfflash.exe -formula FILE`
does; `test/compare.sh STAGE` compares both on all formulas, with their signatures
(`test/pairs.py`; stages: `sformula`, `formula`, `convert`, `typed`, `lformula`, `nformula`, and
`prepull`, the formula before `pull_lets`, after the first `PREPULL_N` passes). Extra OCaml
flags go in `OCAML_FLAGS`; for `-fix-since`, also set `EFC_FIX_SINCE=1` for the Lean side:
`OCAML_FLAGS=-fix-since EFC_FIX_SINCE=1 test/compare.sh lformula`.

The functions use `partial` for now; proofs about them will need total versions.
