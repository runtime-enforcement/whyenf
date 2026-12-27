<p align="center">
  <img src="enfflash.png" alt="EnfFlash" width="520">
</p>

<p align="center">
  Fast runtime enforcement of first-order temporal policies.
</p>

---

EnfFlash sits between a system and its actions. It checks each event against a policy
written in Metric First-Order Temporal Logic (MFOTL), and, when needed, it

- **suppresses** an action that would violate the policy (e.g., using data after consent was revoked), or
- **causes** an action that the policy requires (e.g., deleting data within 30 days of a request).

Policies can refer to data values, to the past and the future, and to time windows. EnfFlash
compiles them into small imperative programs, so a decision typically takes well under a
millisecond, even with long histories.

**Verified.** The compiler (written in Lean) and the engine (written in Rust, translated to Lean
with [Aeneas](https://github.com/AeneasVerif/aeneas)) are proved correct together: for every
policy that the compiler accepts, the tool's output is a prefix of a trace that satisfies the
policy at every time-point, and the tool stops only if a function reports an error, or if a number
or a size no longer fits in 64 bits. To read the theorems, open the root folder in VS Code and
start with [lean/Theorems.lean](lean/Theorems.lean): it states the main theorems in full, the
end-to-end guarantee first, and the paper's theorems after it. What to read and trust is in
`lean/trusted/`, starting with its `README.md`; the proofs are in `lean/proofs/`. A policy
outside the verified fragment is refused; `--unverified` runs it anyway, with a warning, and no
theorem covers that run. The theorem has limits. It says nothing about running out of memory or
Python functions that never end, nor that the engine changes no more than needed. The formula and
log parsers,
the Rust code around the enforcer (log reading, printing, `--state`) and the user's Python
functions are trusted, not proved; the program reaches the engine as bytes, which a verified
decoder reads back. What the theorems leave to trust, and what they do not cover, is listed at the
beginning of [lean/trusted/Spec/Tool.lean](lean/trusted/Spec/Tool.lean), and for `.ef` programs in
[lean/trusted/README.md](lean/trusted/README.md). A timestamp lower than the one before it is
read as that one, so the engine sees the non-decreasing times the theorem speaks of. A log event
that the theorem does not cover is a log error (exit code 1, the output so far kept): an event
of the signature with another number of arguments, `tp` or `ts` with other than one argument,
`tick` with any, or a name that the program uses inside (`_tp` among them). The arguments are
read as the signature declares them: a whole number is a float where a float is declared (`5` is
`5.0`), and a string where a string is declared (`155752964` is `"155752964"`). A number that a
float cannot hold exactly (beyond 2^53), a number written as `007` or `-0` where a string is
declared, and an argument of any other type than declared are log errors. An event of the
signature that the policy never names is checked in the same way, but its numbers stay numbers.
An event that is not in the signature is passed on, unread.

Errors in the data stop the tool with a message, `[enfflash] error, log line L, time T: …`, and
exit code 1: division by zero; integer overflow (in `+`, `-`, `*`, `/`, `**`, unary `-`, `SUM`),
`**` with a negative exponent or one beyond 32 bits, `int_of_float` of a value beyond 64 bits or
NaN; `substr` at a negative position or inside a character; an invalid `match` pattern; a
built-in function or aggregation (`SUM`, `AVG`, `STD`, `MIN`, `MAX`, `MED`) on a value of another
type; a Python function that raises (or calls `sys.exit`) or returns a value of another type than
declared, or an integer beyond 64 bits; a table function that returns no list of rows, a row of
another width than the policy uses, or a cell of another type than declared. Python's `True` and
`False` are 1 and 0 where an int is declared, and a whole number that a Python function returns
is a float where a float is declared, exactly (within 2^53), as in the log. The
time-points of the entries before the one with the error are printed, and the state file is not written.
The time-points of an entry (those that the tool inserts before it, then its own) are printed only once
the whole entry has succeeded: of the entry with the error, nothing is printed.

## Install

On Linux or macOS, clone this repository, or download and unpack its zip archive. Then run
the installation script, which is at the root of the repository:

```sh
cd <repository directory>
./install.sh
```

The script installs what is missing (Rust via [rustup](https://rustup.rs/), Lean via
[elan](https://github.com/leanprover/elan), and the `z3` executable) and builds
`enfflash/target/release/enfflash`. It also needs Python 3.8–3.13 with its development files
(`PYO3_PYTHON=<path>` selects one). Afterwards, rebuild with `make`; `make test` runs the tests,
and `make proofs` checks the proofs (long: it builds Mathlib and Aeneas' library).

## Quick start

A policy has two files: a **signature** declaring the events, and a **formula**.

`examples/quickstart/consent.sig`: data may be used only with consent. The `-` marks `use`
as an event EnfFlash may suppress.

```
consent(user:string, purpose:string)
revoke(user:string, purpose:string)
use(purpose:string, data:string, user:string)-
```

`examples/quickstart/consent.mfotl`: whenever data is used for a purpose, the user has
consented to it and not revoked it since.

```
ALWAYS (FORALL p, d, u. use(p, d, u) IMPLIES (NOT revoke(u, p)) SINCE consent(u, p))
```

Events arrive as a log, one time-point per line (`@timestamp event; …`):

```
@0 consent("alice", "ads");
@5 use("ads", "d1", "alice");
@10 revoke("alice", "ads");
@12 use("ads", "d2", "alice");
```

```sh
$ ./enfflash/target/release/enfflash --sig examples/quickstart/consent.sig \
                                     --formula examples/quickstart/consent.mfotl \
                                     --log examples/quickstart/consent.log
[Enforcer] @0 OK.
[Enforcer] @5 OK.
[Enforcer] @10 OK.
[Enforcer] @12 reactively commands:
Suppress:
use("ads", "d2", "alice")
OK.
```

(Here and below, the lines `[Enforcer] @t nothing to do proactively.` are left out: EnfFlash
prints one for each time unit in which it causes nothing. It prints the same line when it inserts
an empty time-point, which can matter for policies with `NEXT` or `PREV`.)

Obligations work the same way. In `examples/quickstart/erasure.*`, `delete` is marked `+`
(EnfFlash may cause it), and every deletion request must be honored within 30 time units:

```
ALWAYS (FORALL u, d. deletion_request(u, d) IMPLIES EVENTUALLY[0,30] delete(u, d))
```

```sh
$ ./enfflash/target/release/enfflash --sig examples/quickstart/erasure.sig \
                                     --formula examples/quickstart/erasure.mfotl \
                                     --log examples/quickstart/erasure.log
[Enforcer] @0 OK.
[Enforcer] @10 OK.
[Enforcer] @30 proactively commands:
Cause:
delete("alice", "d1")
OK.
[Enforcer] @40 OK.
```

## Writing policies

**Signatures.** One event per line, with typed arguments (`int`, `float`, `string`). A
suffix says what EnfFlash may do with the event: `-` suppress it, `+` cause it, none of
the two: only observe it.

**Formulas.** The main operators:

| | |
|---|---|
| `NOT`, `AND`, `OR`, `IMPLIES`, `IFF` | Boolean connectives |
| `FORALL x.`, `EXISTS x.` | quantifiers over event arguments |
| `ALWAYS φ` | φ holds at every time-point |
| `ONCE[a,b] φ`, `φ SINCE[a,b] ψ`, `PREV φ` | past: φ held between *a* and *b* time units ago, … |
| `EVENTUALLY[a,b] φ`, `NEXT φ` | future: φ must hold within [*a*, *b*] |
| `y <- SUM(x; g; φ)` (also `CNT`, `AVG`, `MIN`, `MAX`, `MED`) | aggregation over the satisfying values of φ, grouped by `g`. In floats (and `STD` of integers), the values are added in one fixed order, so the result does not depend on the order of the rows |
| `LET p(x) = φ IN ψ` | named sub-formula |

Intervals are optional (`ONCE φ` means "at some point in the past") and may be unbounded
(`[0,*)`). `examples/tests/` contains over 70 small policies with their expected output.

**Functions.** Formulas can call the built-in arithmetic and comparison operators
(`+`, `-`, `*`, `/`, `=`, `<`, `^` for string concatenation, …) and your own functions,
written in Python. Declare each function in the signature with its argument and result
types, define it in a Python file, and pass the file with `--func`:

```
# examples/quickstart/access.sig          # examples/quickstart/access.py
grant(user:string, area:string)           def area(path):
access(user:string, path:string)-             # "/admin/users" -> "admin"
fun area(path:string): string                 return path.split("/")[1]
```

```
ALWAYS (FORALL u, p. access(u, p) IMPLIES (EXISTS a. a = area(p) AND ONCE grant(u, a)))
```

```sh
$ ./enfflash/target/release/enfflash --sig examples/quickstart/access.sig \
                                     --formula examples/quickstart/access.mfotl \
                                     --func examples/quickstart/access.py \
                                     --log examples/quickstart/access.log
[Enforcer] @0 OK.
[Enforcer] @1 OK.
[Enforcer] @2 reactively commands:
Suppress:
access("alice", "/billing/invoices")
OK.
```

The file is run as it is, as a module of its own: the declared functions may call the
file's other functions and use its imports and globals. The tool takes each declared
function from the loaded file by its name, and stops before reading the log if the file
does not have it at the top level once loaded (say, a `def` inside an `if` that did not
run) or has it with another number of parameters.

A function's arguments must be known when it is called: bind them through events (here,
`p` comes from `access`), and name its result with `=`, as `a` above. Three kinds of
declarations exist:

| | |
|---|---|
| `fun f(x:int): int` | a function |
| `sfun f(x:int): int` | a *stable* function: applying it repeatedly yields finitely many values. Only stable functions may feed an event back into itself, e.g. `D(x) IMPLIES D(f(x))`; otherwise enforcement might not terminate |
| `afun f(k:int, v:int): (int, int)` | an aggregation: receives the list of tuples satisfying a formula and returns a list of tuples, as in `[k, l] <- f([k, v];; φ)` (see `examples/tests/grubbs.*`). Its result must not depend on the order of the tuples it receives |

Not every formula is enforceable: EnfFlash rejects a policy if it cannot guarantee to
enforce it by suppressing `-` events and causing `+` events, and says why: the signature
or the formula cannot be read, the formula does not fit the signature (an event not declared,
another number of arguments, another type), a variable is not bound, EnfFlash finds no way to
enforce it, or EnfFlash can enforce it but it is outside the verified fragment (see `--unverified`).

## Using EnfFlash in an application

Run EnfFlash as a long-lived process: write each time-point to its standard input as it
happens, and read its decision before letting the action proceed.

| Option | |
|---|---|
| `--program FILE.ef` | instead of `--formula`: an EF program, as `efc dump-ef` writes it, run as its own semantics says (not with `--sig`, `--fix-since`, `--unverified` or `--complexity`). Its Python functions are those of `--func` if given, otherwise the file's (`pyinit`, or else its `fun`, `sfun` and `tfun` bodies). A function that the signature declares `sfun` is written `sfun`, and is stable for the program as for `--sig`; a built-in function stays `fun` and must keep the body that `efc dump-ef` writes. A file that the reader or the loader refuses is refused, with the reason and, for the reader, the line. `efc dump-ef` writes floats exactly; it refuses a string with a quote and a label with `>`, which the format cannot write |
| `--json` | one JSON object per time-point, with the events to suppress or cause |
| `--label` | before each block, one line per action with the labels of the rules that gave it: `[Enforcer:Label] Cause B(1): "Main rule"`; with `--json`, a field `"labels": { "B(1)": [ "Main rule" ] }` on the lines with actions. A subformula is labelled with `{"Main rule"}{φ}`. A rule passes on the labels of the internal events its trigger matched, the first rule that gives an action decides, and a deferred action keeps the labels it was made with. A deferred action made before the state was saved (`--state`) gets the labels of every rule that can defer it, marked `(any of) "a", "b"` (in JSON `{ "any of": [ "a", "b" ] }`). The actions are the same as without `--label` (the theorem covers both); no theorem says that the labels are right |
| `--state FILE` | save the enforcer's state at the end of the log, and resume from it on start (mode 0600). The file holds the state, not the input: its size depends on what the policy keeps. Saving and reading the state are translated and proved; the header and checksum are not. A file written for another policy, signature, Python file or options is refused, and so is `--state` with a Python file that keeps data of its own (a mutable global, or a function that changes a global) |
| `--func FILE` | Python file defining functions used in the formula (deterministic, without side effects). A function that the policy calls must be defined there, by `def`, with the signature's number of parameters; otherwise the policy is refused. The file runs as it is, so the functions may use its other functions, imports and globals |
| `--log FILE` | read events from a file instead of standard input |
| `--fix-since` | the compiler's `-fix-since` option |
| `--unverified` | run a policy outside the verified fragment, with a warning (no theorem covers it) |
| `--verbose 1` | table sizes and pending obligations after each time-point, on stderr |
| `--complexity` | print an estimate of the policy's complexity (as `efc complexity`; an estimate, not proved), also outside the verified fragment, and exit without reading a log |

When EnfFlash compiles a policy it may print `WARNING: table T used as guard (body: …)` on stderr, as the
old compiler did: a rule finds its values by reading the rows of the table `T` (the past formula of the body) at
each time-point, and the complexity estimate counts `|T|`, so a time-point can cost more as this table grows with
the log. The program is the same with or without the warning.

To measure latency, write a line `> text <` between two time-points (as
`eval/enforcement/replayer.py` at the tag `before-cleanup` does). It is not a time-point: EnfFlash answers on stdout,
after the output of the time-points before it, with `> text E T C S I MS <`. Here E and T
are the events (without a lone `tick()`) and time-points read since the last marker, C and
S the events caused and suppressed, I the time-points inserted, and MS the time in
milliseconds. The proactive steps for the time before an entry run when that entry comes, and
are printed with it once it has succeeded, so they count at the next marker.

Run `./enfflash/target/release/enfflash --help` for all options. The OCaml compiler, the old
engine, its `.ef` programs (some in an older syntax, which `--program` refuses) and the option `-flat` are at the tag
`before-cleanup` and on the branch `enfflash`.
[Instrlib](https://doi.org/10.1007/978-3-032-05435-7_10) instruments Python web applications
with EnfFlash as their enforcement backend.

## Reproducing the paper's evaluation

The evaluation (`eval/`, with its Docker image, and `REPRODUCE.md`: one command per table) is at the
tag `before-cleanup` and on the branch `enfflash`; it uses the old tools (the OCaml compiler and the
old engine). This branch keeps the benchmark policies that its tests use, in `tests/benchmarks/`.

**Speed of this branch.** On the 38 benchmarks of `tests/reference/bench.jsonl` (outputs checked against the stored
ones), the tool needs 2.3 % fewer CPU cycles in total than at commit `960377e9`, before the verified core took over the
log and the binary ran the proved compiler (271.3 against 277.7 billion user cycles). Per benchmark, the differences
range from 6.8 % faster (`nokia/ins-3-2`) to 5.1 % slower (`fun/sharing`, which takes 0.14 billion cycles). Starting
the tool with the GDPR policy of `examples/paper_gdpr/minitwit_gdpr`, which is mostly compiling it, takes 0.8 % longer
(52.0 against 51.6 billion cycles). These are single rounds on one machine (user cycles from `perf stat`, pinned on one
core), so differences of a few percent are within the noise. To measure: `tests/benchmarks/large_logs.sh`, then
`LOCK="perf stat -x, -e cycles:u -o cycles.csv --append" python3 tests/reference.py check bench`.

## Repository

| | |
|---|---|
| `lean/compiler/` | the MFOTL-to-EF compiler, in Lean ([lean/compiler/README.md](lean/compiler/README.md)) |
| `enfflash/` | the enforcement engine: `enfflash/core` (verified) and the driver (Rust) |
| `lean/engine/` | the engine translated to Lean by Aeneas, and its proofs ([lean/engine/README.md](lean/engine/README.md)) |
| `lean/Theorems.lean` | the main theorems in one file, where to start (open the root folder: it is a Lean project) |
| `lean/trusted/` | the statements of the theorems about the tool and their definitions: what a human must read; and, in `Program/`, the code of the program that no theorem covers ([lean/trusted/README.md](lean/trusted/README.md)) |
| `lean/proofs/` | the proofs of the end-to-end theorem ([lean/proofs/README.md](lean/proofs/README.md)) |
| `lean/paper/` | the paper's semantics of MFOTL and EF in Lean, and proofs of its theorems |
| `examples/tests/`, `tests/` | regression tests (`make test`); `tests/reference/` holds the old tools' outputs, `tests/benchmarks/` the benchmark policies and logs of the paper's evaluation that the tests use (`tests/benchmarks/large_logs.sh` recreates the two large logs) |

## License

GNU Lesser General Public License v3.0, as EnfGuard, WhyEnf, and WhyMon, from which it borrows some of its (OCaml) code base. See [LICENSE](LICENSE).

## Citing

If you use EnfFlash in your research, please cite:

```bibtex
@misc{EnfFlash,
  title  = {Practical Runtime Enforcement of First-Order Temporal Requirements},
  author = {Hublet, Fran{\c{c}}ois and Krsti{\'c}, Sr{\dj}an and Basin, David},
  year   = {2026},
  note   = {Under review}
}
```