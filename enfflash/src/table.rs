/// Runtime tables backed by BTreeSet plus per-column hash indexes.

use std::collections::BTreeSet;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use serde::{Serialize, Deserialize};
use enfflash_core::{coll::Changes, window::{Op, Window}};
use crate::ast::{Row, Value};

/// Tables with at most this many rows are scanned rather than indexed.
const SCAN_MAX: usize = 8;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Table {
    pub name: String,
    /// Column names + types (for debugging / display).
    pub columns: Vec<String>,
    /// The actual data: a sorted set of *currently valid* rows (log-time
    /// lookup).  For a windowed (metric) table this is the active set — rows
    /// whose validity window contains the current time; lookups read it
    /// unchanged.
    pub rows: BTreeSet<Row>,
    /// Per-column index: for each column i, map value -> set of rows with row[i] = value.
    ///
    /// Uses HashSet for O(1) amortized insert/remove instead of BTreeSet's O(log n).
    /// Empty until the table has more than `SCAN_MAX` rows.
    #[serde(skip, default)]
    pub column_indexes: Vec<HashMap<Value, HashSet<Row>>>,

    // ─── Metric windowing (Once / Since / Prev) ──────────────────────────────
    /// Window `(a, b)` in timestamp units.  A tuple observed at time `t` is
    /// valid for a query at time `c` iff `c - t ∈ [a, b]`.  `None` = non-metric
    /// (`[0, ∞)`): accumulate forever, no windowing machinery is used.
    #[serde(default)]
    pub window: Option<(u64, Option<u64>)>,
    /// Whether this is a lagged (Prev) table: cleared and repopulated each
    /// time-point so it reflects only the immediately-preceding one, with the
    /// window (if any) bounding the gap between consecutive time-points.
    #[serde(default)]
    pub lagged: bool,
    /// The sliding window of a non-lagged windowed table (see
    /// [`Self::set_window`]).  Its active rows are `rows`.
    #[serde(default)]
    win: Option<Window<Row>>,
    /// Timestamp at which a lagged table was last populated (for the gap check).
    #[serde(default)]
    pub prev_ts: Option<u64>,
    /// Incremented whenever `rows` may have changed, so that readers can tell
    /// that it has not.
    #[serde(skip, default)]
    pub version: u64,
    /// Pre-image of the table at the start of the current time-point (see
    /// [`Table::arm_checkpoint`]).
    #[serde(skip, default)]
    checkpoint: Checkpoint,
    /// The changes of `rows` that each reader has yet to see.
    #[serde(skip, default)]
    feeds: Vec<Feed>,
}

/// What a reader that follows the changes of a table has yet to see.
#[derive(Debug, Clone)]
pub enum Feed {
    /// The rows gained (`true`) and lost (`false`), in order.
    Changes(Vec<(bool, Row)>),
    /// Too much has changed: read the whole table.
    Stale,
}

/// How a table remembers its value at the start of the current time-point, so
/// that its update can be undone and re-applied when the working set of events
/// changes (an event is caused or suppressed).
#[derive(Debug, Default)]
enum Checkpoint {
    /// Not tracking.
    #[default]
    Off,
    /// Tracking, and not modified since the checkpoint.
    Armed,
    /// Non-windowed table: the rows inserted (`true`) and removed (`false`)
    /// since the checkpoint, in order.  Undoing costs O(changes).
    Journal(Vec<(bool, Row)>),
    /// Windowed table: the `add`/`remove` operations since the checkpoint,
    /// with what is needed to invert them.  Undoing costs O(changes).
    WinJournal(Vec<Op<Row>>),
    /// A full copy: the fallback when a windowed table is cleared or advanced
    /// while checkpointed (the engine does neither).
    Full(Box<Table>),
}

/// A copy of a table does not inherit its checkpoint.
impl Clone for Checkpoint {
    fn clone(&self) -> Self {
        Checkpoint::Off
    }
}

impl Table {
    pub fn new(name: String, columns: Vec<String>) -> Self {
        Table {
            name,
            columns,
            rows: BTreeSet::new(),
            column_indexes: Vec::new(),
            window: None,
            lagged: false,
            win: None,
            prev_ts: None,
            version: 0,
            checkpoint: Checkpoint::Off,
            feeds: Vec::new(),
        }
    }

    /// Set the window of the table, which must be empty.
    pub fn set_window(&mut self, window: Option<(u64, Option<u64>)>, lagged: bool) {
        self.window = window;
        self.lagged = lagged;
        self.win = window.filter(|_| !lagged).map(|(a, b)| Window::new(a, b));
    }

    /// Start logging changes for a new reader, which first reads the whole table.
    pub fn subscribe(&mut self) -> usize {
        self.feeds.push(Feed::Stale);
        self.feeds.len() - 1
    }

    /// The changes since the last call for the reader `feed`.
    pub fn take_feed(&mut self, feed: usize) -> Feed {
        std::mem::replace(&mut self.feeds[feed], Feed::Changes(Vec::new()))
    }

    #[inline]
    fn log_change(&mut self, inserted: bool, row: &Row) {
        for f in &mut self.feeds {
            if let Feed::Changes(log) = f {
                // A reader that lags this far behind had better start afresh.
                if log.len() > 64 + self.rows.len() { *f = Feed::Stale; }
                else { log.push((inserted, row.clone())); }
            }
        }
    }

    /// Remember the current value of the table, so that [`Self::restore_checkpoint`]
    /// can return to it.  Replaces any previous checkpoint.
    pub fn arm_checkpoint(&mut self) {
        self.checkpoint = Checkpoint::Armed;
    }

    /// Stop tracking modifications.
    pub fn disarm_checkpoint(&mut self) {
        self.checkpoint = Checkpoint::Off;
    }

    /// Return to the value the table had when [`Self::arm_checkpoint`] was
    /// called.  The checkpoint stays armed.
    pub fn restore_checkpoint(&mut self) {
        // Taken out, so that the undo itself is not journaled.
        match std::mem::take(&mut self.checkpoint) {
            Checkpoint::Journal(log) => {
                for (inserted, row) in log.into_iter().rev() {
                    if inserted { self.raw_remove(&row); } else { self.raw_insert(row); }
                }
                self.checkpoint = Checkpoint::Journal(Vec::new());
            }
            Checkpoint::WinJournal(log) => {
                for op in log.into_iter().rev() {
                    self.undo_win_op(op);
                }
                self.checkpoint = Checkpoint::WinJournal(Vec::new());
            }
            Checkpoint::Full(pre) => {
                let version = self.version + 1;
                let readers = self.feeds.len();
                *self = (*pre).clone();
                self.version = version;
                self.feeds = vec![Feed::Stale; readers];
                self.checkpoint = Checkpoint::Full(pre);
            }
            other => self.checkpoint = other,
        }
    }

    fn undo_win_op(&mut self, op: Op<Row>) {
        let Some(win) = &mut self.win else { return };
        let row = op.row();
        let was_active = win.is_active(row);
        win.undo(&op);
        match (was_active, win.is_active(row)) {
            (false, true) => { self.raw_insert(row.clone()); }
            (true, false) => { self.raw_remove(row); }
            _ => {}
        }
    }

    /// Called before every modification: start recording the pre-image.
    #[inline]
    fn before_mutation(&mut self) {
        if matches!(self.checkpoint, Checkpoint::Armed) {
            self.checkpoint = if self.is_windowed() {
                Checkpoint::WinJournal(Vec::new())
            } else {
                Checkpoint::Journal(Vec::new())
            };
        }
    }

    /// Before a modification that [`Op`] cannot record (`clear`, `advance`)
    /// of a checkpointed windowed table: fall back to a full copy.  If
    /// operations were already journaled, undo them into the copy first.
    fn before_bulk_mutation(&mut self) {
        if !self.is_windowed() {
            self.before_mutation();
            return;
        }
        match &self.checkpoint {
            Checkpoint::Armed => {
                self.checkpoint = Checkpoint::Full(Box::new(self.clone()));
            }
            Checkpoint::WinJournal(_) => {
                let mut pre = self.clone();
                pre.checkpoint = std::mem::take(&mut self.checkpoint);
                pre.restore_checkpoint();
                pre.checkpoint = Checkpoint::Off;
                self.checkpoint = Checkpoint::Full(Box::new(pre));
            }
            _ => {}
        }
    }

    /// Whether this table uses the sliding-window machinery (metric, non-lagged).
    #[inline]
    pub fn is_windowed(&self) -> bool {
        self.win.is_some()
    }

    /// Low-level insert into the active set + indexes.  Returns true if new.
    #[inline]
    fn raw_insert(&mut self, row: Row) -> bool {
        if row.len() != self.columns.len() {
            return false;
        }
        if !self.rows.insert(row.clone()) {
            return false;
        }
        self.version += 1;
        if let Checkpoint::Journal(log) = &mut self.checkpoint {
            log.push((true, row.clone()));
        }
        self.log_change(true, &row);
        if self.column_indexes.is_empty() {
            self.ensure_indexes();
        } else {
            for (i, val) in row.iter().enumerate() {
                self.column_indexes[i].entry(val.clone()).or_default().insert(row.clone());
            }
        }
        true
    }

    /// Low-level removal from the active set + indexes.  Returns true if present.
    #[inline]
    fn raw_remove(&mut self, row: &Row) -> bool {
        if row.len() != self.columns.len() {
            return false;
        }
        if !self.rows.remove(row) {
            return false;
        }
        self.version += 1;
        if let Checkpoint::Journal(log) = &mut self.checkpoint {
            log.push((false, row.clone()));
        }
        self.log_change(false, row);
        for (index, val) in self.column_indexes.iter_mut().zip(row) {
            if let Some(bucket) = index.get_mut(val) {
                bucket.remove(row);
                if bucket.is_empty() {
                    index.remove(val);
                }
            }
        }
        true
    }

    /// Advance a windowed table's clock to `ts`.  No-op for non-windowed and
    /// lagged tables.
    pub fn advance(&mut self, ts: u64) {
        self.before_bulk_mutation();
        let Some(win) = &mut self.win else { return };
        let mut changes = Changes::new();
        win.advance(ts, &mut changes);
        for (active, row) in changes.0 {
            if active { self.raw_insert(row); } else { self.raw_remove(&row); }
        }
    }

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
    pub fn add(&mut self, row: Row) -> bool {
        self.before_mutation();
        if !self.is_windowed() {
            return self.raw_insert(row);
        }
        if row.len() != self.columns.len() {
            return false;
        }
        let Some(win) = &mut self.win else { unreachable!() };
        let was_active = win.is_active(&row);
        // `None` if the row has already been added in this time-point.
        let Some(op) = win.add(&row) else { return false };
        let became_active = !was_active && win.is_active(&row);
        if became_active { self.raw_insert(row); }
        if let Checkpoint::WinJournal(log) = &mut self.checkpoint { log.push(op); }
        became_active
    }

    /// Remove a row.  For windowed tables this withdraws it entirely (drops all
    /// active observations and cancels pending ones).  Returns true if it was
    /// active.
    #[inline]
    pub fn remove(&mut self, row: &Row) -> bool {
        self.before_mutation();
        let Some(win) = &mut self.win else { return self.raw_remove(row) };
        let was_active = win.is_active(row);
        let op = win.remove(row);
        if was_active { self.raw_remove(row); }
        if let Checkpoint::WinJournal(log) = &mut self.checkpoint { log.push(op); }
        was_active
    }

    /// The rows that `remove` affects: those of the table, and those observed
    /// that have yet to enter its window.
    pub fn observed(&self) -> Vec<Row> {
        let mut rows: Vec<Row> = self.rows.iter().cloned().collect();
        if let Some(win) = &self.win {
            let mut seen: HashSet<&Row> = HashSet::default();
            rows.extend(win.pending().filter(|r| !self.rows.contains(*r) && seen.insert(*r)).cloned());
        }
        rows
    }

    /// Number of tuples.
    #[inline]
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    /// Whether `row` is currently valid (used by the tests).
    #[cfg(test)]
    pub fn contains(&self, row: &Row) -> bool {
        self.rows.contains(row)
    }

    /// Iterate all rows.
    pub fn iter(&self) -> impl Iterator<Item = &Row> {
        self.rows.iter()
    }

    /// Remove all rows (and any pending windowing state).
    #[inline]
    pub fn clear(&mut self) {
        self.before_bulk_mutation();
        if let Checkpoint::Journal(log) = &mut self.checkpoint {
            log.extend(self.rows.iter().map(|r| (false, r.clone())));
        }

        self.version += 1;
        self.feeds.fill(Feed::Stale);
        self.rows.clear();
        self.column_indexes.clear();
        if let Some(win) = &mut self.win { win.clear(); }
    }

    /// Build the per-column indexes if they are absent and the table is large
    /// enough.  They are `#[serde(skip)]`, so absent after a state load too.
    fn ensure_indexes(&mut self) {
        if !self.column_indexes.is_empty() || self.rows.len() <= SCAN_MAX {
            return;
        }

        self.column_indexes = vec![HashMap::default(); self.columns.len()];
        for row in &self.rows {
            if row.len() != self.columns.len() {
                continue;
            }
            for (i, val) in row.iter().enumerate() {
                self.column_indexes[i]
                    .entry(val.clone())
                    .or_default()
                    .insert(row.clone());
            }
        }
    }

    /// Public wrapper: rebuild the per-column hash indexes if they are absent
    /// (e.g. right after a state load).  Call once after `load_state` so the
    /// first lookup does not fall back to a full linear scan over all rows —
    /// with a multi-million-row state that turned every post-restore lookup
    /// into an O(|table|) scan and made each suppressing timepoint cost
    /// hundreds of milliseconds.
    pub fn rebuild_indexes(&mut self) {
        if self.window.is_some() && !self.lagged && self.win.is_none() {
            assert!(self.rows.is_empty(), "table {}: the state was saved by an older version", self.name);
            self.set_window(self.window, self.lagged);
        }
        self.ensure_indexes();
    }

    /// The smallest index bucket among those of the constraints: a superset of
    /// the matching rows.  The table must be indexed, `constraints` non-empty
    /// and its columns valid.  `None`: no row matches.
    fn smallest_bucket(&self, constraints: &[(usize, Value)]) -> Option<&HashSet<Row>> {
        let mut seed: Option<&HashSet<Row>> = None;
        for (col, value) in constraints {
            let bucket = self.column_indexes[*col].get(value)?;
            if seed.map_or(true, |best| bucket.len() < best.len()) { seed = Some(bucket); }
        }
        seed
    }

    /// Whether some row satisfies the equality constraints, given as
    /// `(column, value)` pairs.
    pub fn exists_eq_by_pos(&self, constraints: &[(usize, Value)]) -> bool {
        let matches = |row: &Row| constraints.iter().all(|(col, v)| row.get(*col) == Some(v));
        if constraints.is_empty() {
            !self.rows.is_empty()
        } else if self.column_indexes.is_empty() {
            self.rows.iter().any(matches)
        } else if constraints.iter().any(|(col, _)| *col >= self.columns.len()) {
            false
        } else {
            self.smallest_bucket(constraints).is_some_and(|rows| rows.iter().any(matches))
        }
    }

    /// Call `f` on every row that satisfies the equality constraints.
    pub fn for_each_matching(&self, constraints: &[(usize, Value)], mut f: impl FnMut(&Row)) {
        let matches = |row: &&Row| constraints.iter().all(|(col, v)| row.get(*col) == Some(v));
        if constraints.is_empty() {
            self.rows.iter().for_each(f);
        } else if self.column_indexes.is_empty() {
            self.rows.iter().filter(matches).for_each(f);
        } else if constraints.iter().all(|(col, _)| *col < self.columns.len()) {
            if let Some(rows) = self.smallest_bucket(constraints) {
                for row in rows.iter().filter(matches) { f(row); }
            }
        }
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
        let win = sort(serde_json::to_value(&t.win).unwrap()).to_string();
        let mut idx: Vec<String> = t.column_indexes.iter().map(|m| {
            let mut e: Vec<_> = m.iter().map(|(k, v)| {
                let mut v: Vec<_> = v.iter().cloned().collect(); v.sort(); format!("{:?}{:?}", k, v)
            }).collect();
            e.sort(); e.join(",")
        }).collect();
        idx.sort();
        format!("{:?}|{}|{:?}", t.rows, win, idx)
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
            assert!(matches!(t.checkpoint, Checkpoint::WinJournal(_)));
            t.restore_checkpoint();
            assert_eq!(state(&t), pre, "window ({}, {:?})", a, b);
            t.add(smallvec![Int(4)]);          // still armed: undo again
            t.restore_checkpoint();
            assert_eq!(state(&t), pre, "window ({}, {:?}), second restore", a, b);
        }
    }

    // Clearing a journaled windowed table falls back to a full copy of the
    // state at the checkpoint.
    #[test]
    fn checkpoint_win_journal_then_clear() {
        let mut t = windowed(0, Some(10));
        t.advance(0);
        t.add(smallvec![Int(1)]);
        let pre = state(&t);
        t.arm_checkpoint();
        t.add(smallvec![Int(2)]);
        t.clear();
        t.restore_checkpoint();
        assert_eq!(state(&t), pre);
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
        t.advance(11);                            // Int(1) still expires on time
        assert!(!t.contains(&smallvec![Int(1)]));
    }
}
