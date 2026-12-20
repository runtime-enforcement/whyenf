# Verification of the Rust engine

This directory verifies Rust code of the EnfFlash engine with
[Aeneas](https://github.com/AeneasVerif/aeneas), which translates it to Lean, against
the semantics of EF in [`../lean`](../lean).

## What is proved

The crate [`enfflash/core`](../enfflash/core), which the engine uses, holds the verified
code. So far, this is `window.rs`: the sliding windows behind metric `ONCE` and `SINCE`.
`Holds w T` states that the window `w` is right after the observations `T`.

| Rust | Theorem | Statement |
|---|---|---|
| `Window::new` | `new_spec` | a new window is right for no observations |
| `Window::advance` | `advance_spec` | it stays right at a later time; the changes reported are those of the active rows |
| `Window::add` | `add_spec` | it is right after one more observation |
| `Window::remove` | `remove_spec` | it is right after forgetting those of a row |
| `Window::undo` | `undo_spec` | it is right for the observations before the modification |
| `Window::clear` | `clear_spec` | it is right for no observations |
| `Window::is_active` | `is_active_spec` | it tells whether a row is active |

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

Not verified yet: the rest of the engine, including `table.rs`, which calls this code,
keeps the set of rows and its indexes, and decides when to undo.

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
| `Eager.lean` | updating a table before reading it |
