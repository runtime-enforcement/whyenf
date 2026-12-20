/// Tables of the engine: those of `enfflash_core::table`, which are verified, with
/// names for debugging and the gap check of lagged tables.

use std::collections::HashSet;
use serde::{Serialize, Deserialize};
use enfflash_core::{coll::{Rows, Tuple}, table, window::Window};
use crate::ast::{Row, Value};

pub type Feed = table::Feed<Row>;

impl Tuple<Value> for Row {
    #[inline]
    fn cells(&self) -> &[Value] { self }
    #[inline]
    fn make(cells: Vec<Value>) -> Self { Row::from_vec(cells) }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(from = "Saved", into = "Saved")]
pub struct Table {
    pub name: String,
    /// Column names (for debugging / display).
    pub columns: Vec<String>,
    /// Window `(a, b)` in timestamp units.  A tuple observed at time `t` is
    /// valid for a query at time `c` iff `c - t ∈ [a, b]`.  `None` = non-metric
    /// (`[0, ∞)`): accumulate forever, no windowing machinery is used.
    window: Option<(u64, Option<u64>)>,
    /// Whether this is a lagged (Prev) table: cleared and repopulated each
    /// time-point so it reflects only the immediately-preceding one, with the
    /// window (if any) bounding the gap between consecutive time-points.
    pub lagged: bool,
    /// Timestamp at which a lagged table was last populated (for the gap check).
    pub prev_ts: Option<u64>,
    core: table::Table<Value, Row>,
}

/// A saved table.
#[derive(Serialize, Deserialize)]
struct Saved {
    name: String,
    columns: Vec<String>,
    rows: Rows<Row>,
    #[serde(default)]
    window: Option<(u64, Option<u64>)>,
    #[serde(default)]
    lagged: bool,
    #[serde(default)]
    prev_ts: Option<u64>,
    /// The sliding window of a non-lagged windowed table.
    #[serde(default)]
    win: Option<Window<Row>>,
}

impl From<Table> for Saved {
    fn from(t: Table) -> Saved {
        Saved { rows: t.core.rows().clone(), win: t.core.window().clone(), name: t.name,
                columns: t.columns, window: t.window, lagged: t.lagged, prev_ts: t.prev_ts }
    }
}

impl From<Saved> for Table {
    fn from(s: Saved) -> Table {
        let mut win = s.win;
        if let (Some((a, b)), false, None) = (s.window, s.lagged, &win) {
            assert!(s.rows.len() == 0, "table {}: the state was saved by an older version", s.name);
            win = Some(Window::new(a, b));
        }
        Table { core: table::Table::load(s.columns.len(), s.rows, win), name: s.name,
                columns: s.columns, window: s.window, lagged: s.lagged, prev_ts: s.prev_ts }
    }
}

impl Table {
    pub fn new(name: String, columns: Vec<String>) -> Self {
        Table { core: table::Table::new(columns.len()), name, columns, window: None,
                lagged: false, prev_ts: None }
    }

    /// Set the window of the table, which must be empty.
    pub fn set_window(&mut self, window: Option<(u64, Option<u64>)>, lagged: bool) {
        self.window = window;
        self.lagged = lagged;
        if let (Some((a, b)), false) = (window, lagged) { self.core.set_window(a, b); }
    }

    /// Start logging changes for a new reader, which first reads the whole table.
    pub fn subscribe(&mut self) -> usize { self.core.subscribe() }

    /// The changes since the last call for the reader `feed`.
    pub fn take_feed(&mut self, feed: usize) -> Feed { self.core.take_feed(feed) }

    /// Remember the current value of the table, so that [`Self::restore_checkpoint`]
    /// can return to it.  Replaces any previous checkpoint.
    pub fn arm_checkpoint(&mut self) { self.core.arm(); }

    /// Stop tracking modifications.
    pub fn disarm_checkpoint(&mut self) { self.core.disarm(); }

    /// Return to the value the table had when [`Self::arm_checkpoint`] was
    /// called.  The checkpoint stays armed.
    pub fn restore_checkpoint(&mut self) { self.core.restore(); }

    /// Whether this table uses the sliding-window machinery (metric, non-lagged).
    #[inline]
    pub fn is_windowed(&self) -> bool { self.core.is_windowed() }

    /// Changes whenever the rows do.
    #[inline]
    pub fn version(&self) -> u64 { self.core.version() }

    /// Advance a windowed table's clock to `ts`.  No-op for non-windowed and
    /// lagged tables.
    pub fn advance(&mut self, ts: u64) { self.core.advance(ts); }

    /// Apply the gap window of a lagged (Prev) table at the current time.  If
    /// the gap to the time-point where it was last populated falls outside
    /// `[a, b]`, hide its rows (it is repopulated afresh each time-point, so
    /// the data is about to be replaced anyway).  Returns whether it did.
    #[must_use]
    pub fn apply_lag_gap(&mut self, current_ts: u64) -> bool {
        let (Some((a, b)), Some(prev)) = (self.window, self.prev_ts) else { return false; };
        let gap = current_ts.saturating_sub(prev);
        let in_window = gap >= a && b.map_or(true, |b| gap <= b);
        if !in_window {
            self.clear();
        }
        !in_window
    }

    /// Insert a row.  For windowed (metric, non-lagged) tables this registers
    /// an observation at the current anchor time; for ordinary and lagged
    /// tables it is a plain set insert.  Returns true if the active set changed.
    #[inline]
    pub fn add(&mut self, row: Row) -> bool { self.core.add(&row) }

    /// Remove a row.  For windowed tables this withdraws it entirely (drops all
    /// active observations and cancels pending ones).  Returns true if it was
    /// active.
    #[inline]
    pub fn remove(&mut self, row: &Row) -> bool { self.core.remove(row) }

    /// The rows that `remove` affects: those of the table, and those observed
    /// that have yet to enter its window.
    pub fn observed(&self) -> Vec<Row> {
        let mut rows: Vec<Row> = self.iter().cloned().collect();
        if let Some(win) = self.core.window() {
            let mut seen: HashSet<&Row> = HashSet::new();
            rows.extend(win.pending().filter(|r| !self.core.contains(r) && seen.insert(*r)).cloned());
        }
        rows
    }

    /// Number of tuples.
    #[inline]
    pub fn len(&self) -> usize { self.core.rows().len() }

    /// Whether `row` is currently valid (used by the tests).
    #[cfg(test)]
    pub fn contains(&self, row: &Row) -> bool { self.core.contains(row) }

    /// Iterate all rows.
    pub fn iter(&self) -> impl Iterator<Item = &Row> { self.core.rows().iter() }

    /// Remove all rows (and any pending windowing state).
    #[inline]
    pub fn clear(&mut self) { self.core.clear(); }

    /// Whether some row satisfies the equality constraints, given as
    /// `(column, value)` pairs.
    pub fn exists_eq_by_pos(&self, constraints: &[(usize, Value)]) -> bool {
        self.core.any_match(constraints)
    }

    /// Call `f` on every row that satisfies the equality constraints.
    pub fn for_each_matching(&self, constraints: &[(usize, Value)], f: impl FnMut(&Row)) {
        self.core.for_each_match(constraints, f);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use smallvec::smallvec;
    use crate::ast::Value::Int;

    fn windowed(a: u64, b: Option<u64>) -> Table {
        let mut t = Table::new("T".into(), vec!["x".into()]);
        t.set_window(Some((a, b)), false);
        t
    }

    // ONCE[0,b]: a tuple is valid from observation until b time units later.
    #[test]
    fn once_upper_bound() {
        let mut t = windowed(0, Some(20));
        t.advance(30);
        t.add(smallvec![Int(3)]);
        assert!(t.contains(&smallvec![Int(3)]));      // gap 0
        t.advance(40);
        assert!(t.contains(&smallvec![Int(3)]));      // gap 10
        t.advance(50);
        assert!(t.contains(&smallvec![Int(3)]));      // gap 20 (inclusive)
        t.advance(51);
        assert!(!t.contains(&smallvec![Int(3)]));     // gap 21 → evicted
    }

    // ONCE[a,b] with a>0: a tuple is pre-stored, not yet valid, until the lower
    // bound is reached.
    #[test]
    fn once_lower_bound_prestore() {
        let mut t = windowed(20, Some(40));
        t.advance(30);
        t.add(smallvec![Int(3)]);
        assert!(!t.contains(&smallvec![Int(3)]));     // gap 0 < 20: pending
        t.advance(49);
        assert!(!t.contains(&smallvec![Int(3)]));     // gap 19 < 20
        t.advance(50);
        assert!(t.contains(&smallvec![Int(3)]));      // gap 20: now valid
        t.advance(70);
        assert!(t.contains(&smallvec![Int(3)]));      // gap 40 (inclusive)
        t.advance(71);
        assert!(!t.contains(&smallvec![Int(3)]));     // gap 41 → evicted
    }

    // Unbounded upper (Some(a, None)): once active, valid forever.
    #[test]
    fn once_unbounded_upper() {
        let mut t = windowed(0, None);
        t.advance(10);
        t.add(smallvec![Int(1)]);
        for ts in [10u64, 1000, 1_000_000] {
            t.advance(ts);
            assert!(t.contains(&smallvec![Int(1)]));
        }
    }

    // Repeated observations form a union of windows: a later observation keeps
    // the tuple valid past the first observation's expiry.
    #[test]
    fn reobservation_union() {
        let mut t = windowed(0, Some(10));
        t.advance(0);
        t.add(smallvec![Int(1)]);                     // window [0,10]
        t.advance(5);
        t.add(smallvec![Int(1)]);                     // window [5,15]
        t.advance(11);
        assert!(t.contains(&smallvec![Int(1)]));      // first expired, second active
        t.advance(15);
        assert!(t.contains(&smallvec![Int(1)]));
        t.advance(16);
        assert!(!t.contains(&smallvec![Int(1)]));     // both expired
    }

    // remove() withdraws a tuple entirely and cancels pending (re)activations,
    // so a scheduled expiry cannot resurrect it (Since `¬φ` semantics).
    #[test]
    fn remove_purges_pending() {
        let mut t = windowed(0, Some(100));
        t.advance(10);
        t.add(smallvec![Int(1)]);
        assert!(t.contains(&smallvec![Int(1)]));
        assert!(t.remove(&smallvec![Int(1)]));
        assert!(!t.contains(&smallvec![Int(1)]));
        t.advance(50);
        assert!(!t.contains(&smallvec![Int(1)]));     // not resurrected
    }

    // Same tuple added several times within one time-point counts once.
    #[test]
    fn dedup_within_timepoint() {
        let mut t = windowed(0, Some(5));
        t.advance(0);
        t.add(smallvec![Int(7)]);
        t.add(smallvec![Int(7)]);
        t.add(smallvec![Int(7)]);
        assert!(t.contains(&smallvec![Int(7)]));
        t.advance(6);
        assert!(!t.contains(&smallvec![Int(7)]));     // single window, expired together
    }

    // A non-windowed table accumulates as before.
    #[test]
    fn non_windowed_accumulates() {
        let mut t = Table::new("T".into(), vec!["x".into()]);
        t.add(smallvec![Int(1)]);
        t.add(smallvec![Int(2)]);
        assert!(t.contains(&smallvec![Int(1)]));
        assert!(t.contains(&smallvec![Int(2)]));
        assert_eq!(t.len(), 2);
    }

    // Restoring a non-windowed table undoes the inserts and removals made
    // since the checkpoint, indexes included, and can be repeated.
    #[test]
    fn checkpoint_journal_restores() {
        let mut t = Table::new("T".into(), vec!["x".into()]);
        t.add(smallvec![Int(1)]);
        t.add(smallvec![Int(2)]);
        t.arm_checkpoint();
        t.remove(&smallvec![Int(1)]);
        t.add(smallvec![Int(3)]);
        t.restore_checkpoint();
        assert_eq!(t.iter().cloned().collect::<Vec<_>>(), vec![Row::from_iter([Int(1)]), Row::from_iter([Int(2)])]);
        assert!(t.exists_eq_by_pos(&[(0, Int(1))]));
        assert!(!t.exists_eq_by_pos(&[(0, Int(3))]));
        t.clear();
        t.add(smallvec![Int(4)]);
        t.restore_checkpoint();
        assert_eq!(t.len(), 2);
        assert!(!t.exists_eq_by_pos(&[(0, Int(4))]));
        t.disarm_checkpoint();
        t.add(smallvec![Int(5)]);
        t.restore_checkpoint();                   // no-op once disarmed
        assert!(t.contains(&smallvec![Int(5)]));
    }

    /// The complete state of a table, in a comparable form.
    fn state(t: &Table) -> String {
        // The window in a canonical order.
        fn sort(v: serde_json::Value) -> serde_json::Value {
            use serde_json::Value::*;
            match v {
                Array(a) => {
                    let mut a: Vec<_> = a.into_iter().map(sort).collect();
                    a.sort_by_key(|x| x.to_string()); Array(a)
                }
                Object(o) => Object(o.into_iter().map(|(k, v)| (k, sort(v))).collect()),
                v => v,
            }
        }
        sort(serde_json::to_value(t).unwrap()).to_string()
    }

    // Undoing a windowed table's adds and removes restores its whole state,
    // pending activations and expiries included, without a copy.
    #[test]
    fn checkpoint_win_journal_restores() {
        for (a, b) in [(0, Some(10)), (3, Some(10)), (0, None), (2, None)] {
            let mut t = windowed(a, b);
            t.advance(0);
            t.add(smallvec![Int(1)]);
            t.add(smallvec![Int(2)]);
            t.advance(5);
            t.add(smallvec![Int(2)]);          // a second observation of an existing row
            let pre = state(&t);
            t.arm_checkpoint();
            t.add(smallvec![Int(3)]);
            t.add(smallvec![Int(1)]);
            t.remove(&smallvec![Int(2)]);
            t.add(smallvec![Int(2)]);
            t.restore_checkpoint();
            assert_eq!(state(&t), pre, "window ({}, {:?})", a, b);
            t.add(smallvec![Int(4)]);          // still armed: undo again
            t.restore_checkpoint();
            assert_eq!(state(&t), pre, "window ({}, {:?}), second restore", a, b);
        }
    }

    // A windowed table is restored with its windowing state.
    #[test]
    fn checkpoint_full_restores_window() {
        let mut t = windowed(0, Some(10));
        t.advance(0);
        t.add(smallvec![Int(1)]);
        t.advance(5);
        t.arm_checkpoint();
        t.add(smallvec![Int(2)]);
        t.remove(&smallvec![Int(1)]);
        t.restore_checkpoint();
        assert!(t.contains(&smallvec![Int(1)]));
        assert!(!t.contains(&smallvec![Int(2)]));
        t.disarm_checkpoint();
        t.advance(11);                            // Int(1) still expires on time
        assert!(!t.contains(&smallvec![Int(1)]));
    }
}
