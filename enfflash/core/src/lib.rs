//! The part of EnfFlash that is translated to Lean with Aeneas and verified
//! (see `lean/engine/` at the root of the repository).
//!
//! [`table`] and [`window`] are verified.  [`coll`] is trusted: it wraps the collections of the
//! standard library, whose behaviour is modelled by hand in Lean.  Like all trusted code it lives in
//! `lean/trusted/Program/Rust/core/`, with the parts of the other modules that are not translated
//! (feature `runtime`).

#[path = "../../../lean/trusted/Program/Rust/core/coll.rs"]
pub mod coll;
pub mod enforcer;
pub mod engine;
pub mod eval;
pub mod load;
pub mod restore;
pub mod save;
pub mod table;
pub mod tool;
pub mod value;
pub mod window;
