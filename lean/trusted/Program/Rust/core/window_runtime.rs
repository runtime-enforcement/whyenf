//! Not translated, trusted (feature `runtime`): the observations yet to enter a window (`--state`). A child module of `window`
//! (`enfflash/core/src/window.rs`, by `#[path]`), so that it sees the same fields.

use super::*;

impl<R: Key> Window<R> {
    /// The observations that are yet to enter the window (with repetitions).
    pub fn pending(&self) -> impl Iterator<Item = &R> {
        self.entering.rows()
    }
}
