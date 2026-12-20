# Verification of the Rust engine

This directory verifies Rust code of the EnfFlash engine with
[Aeneas](https://github.com/AeneasVerif/aeneas), which translates it to Lean, against
the semantics of EF in [`../lean`](../lean).

## What is proved

The crate [`enfflash/core`](../enfflash/core), which the engine uses, holds the verified
code.

**`window.rs`**, the sliding windows behind metric `ONCE` and `SINCE`. `Holds w T` states
that the window `w` is right after the observations `T`.

| Rust | Theorem | Statement |
|---|---|---|
| `Window::new` | `new_spec` | a new window is right for no observations |
| `Window::advance` | `advance_spec` | it stays right at a later time; the changes reported are those of the active rows |
| `Window::add` | `add_spec` | it is right after one more observation |
| `Window::remove` | `remove_spec` | it is right after forgetting those of a row |
| `Window::undo` | `undo_spec` | it is right for the observations before the modification |
| `Window::clear` | `clear_spec` | it is right for no observations |
| `Window::is_active` | `is_active_spec` | it tells whether a row is active |

**`table.rs`**, the tables. `Ok cells t s seen` states that the table `t` represents the
state `s` (its rows and, if it is windowed, the observations made), that its indexes are
right, and that its readers have seen the rows `seen`. `Checkpoint cells t s₀ s` states
that undoing the journal of `t` leads from `s` back to `s₀`.

| Rust | Theorem | Statement |
|---|---|---|
| `Table::new`, `set_window` | `table_new_spec`, `set_window_spec` | a new table is empty |
| `Table::add` | `table_add_spec` | the row is inserted, or observed now |
| `Table::remove` | `table_remove_spec` | the row is removed, with its observations |
| `Table::advance` | `table_advance_spec` | the window moves to a later time |
| `Table::clear` | `table_clear_spec` | no row or observation is left |
| `Table::arm`, `disarm`, `restore` | `arm_spec`, `disarm_spec`, `restore_spec` | `restore` returns to the state in which the table was armed |
| `Table::subscribe`, `take_feed` | `subscribe_spec`, `take_feed_spec` | applying what a reader is told to what it has seen gives the rows |
| `Table::matches` | `matches_spec` | it tells whether a row has the given values |
| `Table::scan` | `scan_spec` | all rows with the given values are where it says |

Each theorem includes that the function terminates and does not panic or overflow.
Two theorems link this to the paper: `active_rows` (the active rows are those of
`Paper.window`) and `eval_table` (reading an updated table gives what `Paper.Eval`
computes from the previous one).

## Assumptions

The theorems require that the bounds satisfy `a ≤ b` (the engine rejects other
programs), that time does not go backwards (the engine treats an earlier timestamp as the
current one), and that there are fewer observations than
a `usize` can count.

Trusted, hence not proved:

* `coll.rs`, the wrappers around the collections of the standard library. Their models are
  `Model.lean` and `Extracted/*External.lean`; `cargo test` compares both on random operations.
* Rows are cloned, hashed and compared faithfully, and memory does not run out.
* Charon, Aeneas, the Rust compiler, and Lean.

* The few lines of `table.rs` under `feature = "runtime"`, which iterate over rows.

Not verified yet: the rest of the engine, which evaluates clauses and rules, and calls this
code.

## Building

`lake build` checks the proofs. `./extract.sh` translates the Rust code again; do this after
every change of `enfflash/core`, as `lake build` does not notice it. It needs `charon` and
`aeneas` from the release `nightly-2026.10.11-d119a47`, the last one for Lean 4.31, and
the Rust toolchain `nightly-2026-09-17`.

| File | Contents |
|---|---|
| `Spec.lean` | what a window contains |
| `Invariant.lean` | the invariant, and the effect of each operation on it |
| `Extracted/` | the translation, and the models of the external functions |
| `Proofs.lean` | `advance` |
| `Modify.lean` | the other functions, and the link to the paper |
| `TableParts.lean`, `TableRows.lean` | the indexes, logs, and rows of tables |
| `Table.lean`, `TableOps.lean`, `TableLookup.lean` | the operations of tables |
| `Eager.lean` | updating a table before reading it |
