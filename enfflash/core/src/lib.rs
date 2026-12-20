//! The part of EnfFlash that is translated to Lean with Aeneas and verified
//! (see `lean-rust/` at the root of the repository).
//!
//! [`window`] is verified.  [`coll`] is trusted: it wraps the collections of the
//! standard library, whose behaviour is modelled by hand in Lean.

pub mod coll;
pub mod window;
