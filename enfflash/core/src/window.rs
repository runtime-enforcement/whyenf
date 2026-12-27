//! Sliding windows: which rows have been observed between `a` and `b` time units
//! ago.
//!
//! VERIFIED, see `lean/engine/EnfflashCore/Proofs`.  In Lean, the observations
//! made are a set `T` of pairs `(time, row)`, as in the semantics of EF, and the
//! active rows are shown to be `{r | (t, r) ∈ T, a ≤ now - t ≤ b}`.

use crate::coll::{dup, Changes, Counts, Purged, Key, Schedule, Set};

#[cfg(feature = "runtime")]
use serde::{Deserialize, Serialize};

/// The state of a window.  A row is active iff it has a count.
#[cfg_attr(feature = "runtime", derive(Debug, Clone, Serialize, Deserialize))]
#[cfg_attr(feature = "runtime", serde(bound(deserialize = "R: Key + Deserialize<'de>")))]
pub struct Window<R> {
    /// The bounds `[a, b]` of the window; no `b` means no upper bound.
    pub(crate) a: u64,
    pub(crate) b: Option<u64>,
    pub(crate) now: u64,
    /// Number of observations in the window, for each row that has any.
    pub(crate) active: Counts<R>,
    /// Observations that are too recent, by the time at which they enter.
    pub(crate) entering: Schedule<R>,
    /// Observations that have not left the window, by the time at which they do.
    pub(crate) leaving: Schedule<R>,
    /// The rows observed since the last call of `advance`.
    pub(crate) latest: Set<R>,
}

/// A modification of a window, recorded to be undone.
#[cfg_attr(feature = "runtime", derive(Debug, Clone))]
pub enum Op<R> {
    Add { row: R, before: Option<u64>, enters: Option<u64>, leaves: Option<u64> },
    Remove { row: R, before: Option<u64>, latest: bool,
             entering: Purged, leaving: Purged },
}

impl<R> Op<R> {
    /// The row modified.
    #[inline]
    pub fn row(&self) -> &R {
        match self { Op::Add { row, .. } | Op::Remove { row, .. } => row }
    }
}

impl<R: Key> Window<R> {
    pub fn new(a: u64, b: Option<u64>) -> Self {
        Window { a, b, now: 0, active: Counts::new(), entering: Schedule::new(),
                 leaving: Schedule::new(), latest: Set::new() }
    }

    #[inline]
    pub fn is_active(&self, r: &R) -> bool {
        self.active.get(r).is_some()
    }

    /// Move to the time-point at `now`, not before the current one.  The rows
    /// that enter and leave the window are added to `changes`.
    pub fn advance(&mut self, now: u64, changes: &mut Changes<R>) {
        self.now = now;
        self.latest.clear();
        // First, so that observations that skip the window enter before leaving.
        while let Some(rows) = self.entering.pop_until(now) {
            let mut i = 0;
            while i < rows.len() {
                self.enter(&rows[i], changes);
                i += 1;
            }
        }
        while let Some(rows) = self.leaving.pop_until(now) {
            let mut i = 0;
            while i < rows.len() {
                self.leave(&rows[i], changes);
                i += 1;
            }
        }
    }

    #[inline]
    fn enter(&mut self, r: &R, changes: &mut Changes<R>) {
        match self.active.get(r) {
            Some(n) => self.active.set(dup(r), n + 1),
            None => {
                self.active.set(dup(r), 1);
                changes.push(true, dup(r));
            }
        }
    }

    #[inline]
    fn leave(&mut self, r: &R, changes: &mut Changes<R>) {
        match self.active.get(r) {
            Some(n) if n > 1 => self.active.set(dup(r), n - 1),
            Some(_) => {
                self.active.remove(r);
                changes.push(false, dup(r));
            }
            None => {}
        }
    }

    /// Observe `r` now.  Returns `None` if it already has been.
    #[inline]
    pub fn add(&mut self, r: &R) -> Option<Op<R>> {
        if !self.latest.insert(dup(r)) { return None; }
        let before = self.active.get(r);
        let enters = if self.a == 0 {
            match before {
                Some(n) => self.active.set(dup(r), n + 1),
                None => self.active.set(dup(r), 1),
            }
            None
        } else {
            // `None` if the time cannot be represented, hence never comes.
            let t = self.now.checked_add(self.a);
            if let Some(t) = t { self.entering.push(t, r); }
            t
        };
        let leaves = match self.b {
            None => None,
            Some(b) => match self.now.checked_add(b) {
                None => None,
                Some(last) => last.checked_add(1),
            },
        };
        if let Some(t) = leaves { self.leaving.push(t, r); }
        Some(Op::Add { row: dup(r), before, enters, leaves })
    }

    /// Forget all observations of `r`.
    #[inline]
    pub fn remove(&mut self, r: &R) -> Op<R> {
        let entering = self.entering.purge(r);
        let leaving = self.leaving.purge(r);
        let latest = self.latest.remove(r);
        let before = self.active.remove(r);
        Op::Remove { row: dup(r), before, latest, entering, leaving }
    }

    /// Undo the last modification.
    pub fn undo(&mut self, op: &Op<R>) {
        match op {
            Op::Add { row, before, enters, leaves } => {
                self.latest.remove(row);
                if self.a == 0 {
                    match before {
                        Some(n) => self.active.set(dup(row), *n),
                        None => { self.active.remove(row); }
                    }
                }
                if let Some(t) = enters { self.entering.unpush(*t, row); }
                if let Some(t) = leaves { self.leaving.unpush(*t, row); }
            }
            Op::Remove { row, before, latest, entering, leaving } => {
                self.entering.restore(row, entering);
                self.leaving.restore(row, leaving);
                if *latest { self.latest.insert(dup(row)); }
                if let Some(n) = before { self.active.set(dup(row), *n); }
            }
        }
    }

    /// Forget all observations.
    pub fn clear(&mut self) {
        self.active.clear();
        self.entering.clear();
        self.leaving.clear();
        self.latest.clear();
    }
}

// Not translated (feature `runtime`): the observations yet to enter a window (`--state`), in `lean/trusted/Program/Rust/core/window_runtime.rs`.
#[cfg(feature = "runtime")]
#[path = "../../../lean/trusted/Program/Rust/core/window_runtime.rs"]
mod runtime;
