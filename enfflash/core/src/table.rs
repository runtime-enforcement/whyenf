//! Tables: sets of rows with indexes, whose changes can be undone and followed.
//!
//! VERIFIED, see `lean/engine/EnfflashCore/Table*.lean`.

use crate::coll::{dup, eq, Buckets, Changes, Key, Rows, Set, Stack, Tuple};
use crate::window::{Op, Window};

/// Tables with at most this many rows are scanned rather than indexed.
const SCAN_MAX: usize = 8;

#[cfg_attr(feature = "runtime", derive(Debug, Clone))]
pub struct Table<V, R> {
    /// The number of columns.
    pub(crate) width: usize,
    pub(crate) rows: Rows<R>,
    /// The rows by the value of each column; empty if there are few rows, or if the
    /// table is never indexed.
    pub(crate) index: Vec<Buckets<V, R>>,
    /// Index the rows if there are more than this.
    pub(crate) scan_max: usize,
    /// If present, the rows are the active ones of this window.
    pub(crate) window: Option<Window<R>>,
    /// Incremented whenever the rows change.
    pub(crate) version: u64,
    /// The number of times a row was added.  It bounds that of the rows and
    /// observations, so that the proofs need not assume that these can be counted.
    pub(crate) added: usize,
    /// Whether the rows have changed since the last call of `take_changed`.
    pub(crate) changed: bool,
    /// If present, how to return to the checkpoint.
    pub(crate) journal: Option<Stack<Change<R>>>,
    /// What each reader has yet to see.
    pub(crate) feeds: Vec<Feed<R>>,
}

/// A modification of a table.
#[cfg_attr(feature = "runtime", derive(Debug, Clone))]
pub enum Change<R> {
    Insert(R),
    Remove(R),
    /// Of the window.
    Window(Op<R>),
}

/// What a reader of a table has yet to see.
#[cfg_attr(feature = "runtime", derive(Debug, Clone))]
pub enum Feed<R> {
    /// These changes.
    Changes(Changes<R>),
    /// The whole table.
    Stale,
}

/// Where to look for the rows that satisfy some constraints.
pub enum Scan<'a, R> {
    /// No row does.
    Nothing,
    /// In this set.
    Bucket(&'a Set<R>),
    /// Among all rows of the table.
    All,
}

/// Tell the readers about a change, after which the table has these `rows`.
fn publish<R: Key>(feeds: &mut Vec<Feed<R>>, rows: &Rows<R>, active: bool, r: &R) {
    let mut i = 0;
    while i < feeds.len() {
        let stale = match &mut feeds[i] {
            Feed::Stale => true,
            Feed::Changes(log) => {
                log.push(active, dup(r));
                log.too_many(rows)
            }
        };
        if stale { feeds[i] = Feed::Stale; }
        i += 1;
    }
}

fn all_stale<R: Key>(feeds: &mut Vec<Feed<R>>) {
    let mut i = 0;
    while i < feeds.len() {
        feeds[i] = Feed::Stale;
        i += 1;
    }
}

fn record_removals<R: Key>(journal: &mut Stack<Change<R>>, rows: &Vec<R>) {
    let mut i = 0;
    while i < rows.len() {
        journal.push(Change::Remove(dup(&rows[i])));
        i += 1;
    }
}

impl<V: Key, R: Tuple<V>> Table<V, R> {
    pub fn new(width: usize) -> Self {
        Table { width, rows: Rows::new(), index: Vec::new(), scan_max: SCAN_MAX, window: None, version: 0, added: 0, changed: false,
                journal: None, feeds: Vec::new() }
    }

    /// A table that is indexed only when it has more than `scan_max` rows, which is
    /// cheaper when it is often cleared, as a table of events is.
    pub fn sparse(width: usize, scan_max: usize) -> Self {
        let mut t = Self::new(width);
        t.scan_max = scan_max;
        t
    }

    /// Make this table, which must be new, the rows observed between `a` and `b`
    /// time units ago.
    pub fn set_window(&mut self, a: u64, b: Option<u64>) {
        self.window = Some(Window::new(a, b));
    }

    #[inline]
    pub fn is_windowed(&self) -> bool { self.window.is_some() }

    #[inline]
    pub fn version(&self) -> u64 { self.version }

    /// Whether the rows may have changed since the last call.
    #[inline]
    pub fn take_changed(&mut self) -> bool {
        let changed = self.changed;
        self.changed = false;
        changed
    }

    #[inline]
    pub fn contains(&self, r: &R) -> bool { self.rows.contains(r) }

    #[inline]
    pub fn is_empty(&self) -> bool { !self.rows.exceed(0) }

    /// The number of columns.
    pub fn width(&self) -> usize { self.width }

    /// The rows that are not in `other`, and the rows of `other` that are not rows.
    pub fn diff(&self, other: &Rows<R>) -> (Vec<R>, Vec<R>) {
        (self.rows.minus(other), other.minus(&self.rows))
    }

    // ─── Indexes ─────────────────────────────────────────────────────────────

    fn index_row(index: &mut Vec<Buckets<V, R>>, r: &R) {
        let mut i = 0;
        while i < index.len() {
            let v = dup(&r.cells()[i]);
            index[i].add(v, dup(r));
            i += 1;
        }
    }

    fn unindex_row(index: &mut Vec<Buckets<V, R>>, r: &R) {
        let mut i = 0;
        while i < index.len() {
            index[i].remove(&r.cells()[i], r);
            i += 1;
        }
    }

    /// Index the rows, unless they are or there are few.
    pub fn build_index(&mut self) {
        if self.index.len() > 0 || !self.rows.exceed(self.scan_max) { return; }
        let mut index = Vec::new();
        while index.len() < self.width { index.push(Buckets::new()); }
        let rows = self.rows.to_vec();
        let mut i = 0;
        while i < rows.len() {
            Self::index_row(&mut index, &rows[i]);
            i += 1;
        }
        self.index = index;
    }

    // ─── Rows ────────────────────────────────────────────────────────────────

    /// Tell the readers about a change.
    fn publish(&mut self, active: bool, r: &R) {
        self.version = self.version.wrapping_add(1);
        self.changed = true;
        publish(&mut self.feeds, &self.rows, active, r);
    }

    fn insert_row(&mut self, r: &R) -> bool {
        if !self.rows.insert(dup(r)) { return false; }
        self.publish(true, r);
        if self.index.len() > 0 { Self::index_row(&mut self.index, r); } else { self.build_index(); }
        true
    }

    fn remove_row(&mut self, r: &R) -> bool {
        if !self.rows.remove(r) { return false; }
        self.publish(false, r);
        Self::unindex_row(&mut self.index, r);
        true
    }

    /// Add a row; for a windowed table, observe it now.  Returns whether the rows
    /// have changed.
    pub fn add(&mut self, r: &R) -> bool {
        if r.cells().len() != self.width { return false; }
        self.added += 1;
        match &mut self.window {
            None => {
                let new = self.insert_row(r);
                if new {
                    if let Some(j) = &mut self.journal { j.push(Change::Insert(dup(r))); }
                }
                new
            }
            Some(w) => match w.add(r) {
                None => false,
                Some(op) => {
                    let active = w.is_active(r);
                    if let Some(j) = &mut self.journal { j.push(Change::Window(op)); }
                    if active { self.insert_row(r) } else { false }
                }
            },
        }
    }

    /// Remove a row; for a windowed table, forget all its observations.  Returns
    /// whether the rows have changed.
    pub fn remove(&mut self, r: &R) -> bool {
        match &mut self.window {
            None => {
                let old = self.remove_row(r);
                if old {
                    if let Some(j) = &mut self.journal { j.push(Change::Remove(dup(r))); }
                }
                old
            }
            Some(w) => {
                let op = w.remove(r);
                if let Some(j) = &mut self.journal { j.push(Change::Window(op)); }
                self.remove_row(r)
            }
        }
    }

    /// Move a windowed table to a later time.  There must be no checkpoint.
    pub fn advance(&mut self, now: u64) {
        if let Some(w) = &mut self.window {
            assert!(self.journal.is_none());
            let mut changes = Changes::new();
            w.advance(now, &mut changes);
            while let Some((active, r)) = changes.next() {
                if active { self.insert_row(&r); } else { self.remove_row(&r); }
            }
        }
    }

    /// Remove all rows, and forget all observations.  A windowed table must not have
    /// a checkpoint.
    pub fn clear(&mut self) {
        if let Some(w) = &mut self.window {
            assert!(self.journal.is_none());
            w.clear();
        }
        if let Some(j) = &mut self.journal {
            record_removals(j, &self.rows.to_vec());
        }
        if self.rows.exceed(0) { self.changed = true; }
        self.rows.clear();
        self.index = Vec::new();
        self.version = self.version.wrapping_add(1);
        all_stale(&mut self.feeds);
    }

    // ─── Checkpoints ─────────────────────────────────────────────────────────

    /// Set the checkpoint to the current state.
    pub fn arm(&mut self) { self.journal = Some(Stack::new()); }

    /// Forget the checkpoint.
    pub fn disarm(&mut self) { self.journal = None; }

    /// Return to the checkpoint, if there is one, and keep it.
    pub fn restore(&mut self) {
        if let Some(mut j) = self.journal.take() {
            while let Some(c) = j.pop() { self.undo(&c); }
            self.journal = Some(j);
        }
    }

    fn undo(&mut self, c: &Change<R>) {
        match c {
            Change::Insert(r) => { self.remove_row(r); }
            Change::Remove(r) => { self.insert_row(r); }
            Change::Window(op) => {
                if let Some(w) = &mut self.window {
                    w.undo(op);
                    let r = op.row();
                    if w.is_active(r) { self.insert_row(r); } else { self.remove_row(r); }
                }
            }
        }
    }

    // ─── Readers ─────────────────────────────────────────────────────────────

    /// Add a reader, which has yet to see the whole table.
    pub fn subscribe(&mut self) -> usize {
        self.feeds.push(Feed::Stale);
        self.feeds.len() - 1
    }

    /// What the reader has yet to see, which it now has.
    pub fn take_feed(&mut self, reader: usize) -> Feed<R> {
        std::mem::replace(&mut self.feeds[reader], Feed::Changes(Changes::new()))
    }

    // ─── Lookups ─────────────────────────────────────────────────────────────

    /// Whether `r` has the value required in each column.
    pub fn matches(r: &R, constraints: &[(usize, V)]) -> bool {
        let cells = r.cells();
        let mut i = 0;
        while i < constraints.len() {
            let (col, v) = &constraints[i];
            if *col >= cells.len() || !eq(&cells[*col], v) { return false; }
            i += 1;
        }
        true
    }

    /// The rows that satisfy a constraint, if there are any.  The table must be
    /// indexed.
    #[inline]
    fn bucket(&self, constraint: &(usize, V)) -> Option<&Set<R>> {
        let (col, v) = constraint;
        if *col < self.index.len() { self.index[*col].get(v) } else { None }
    }

    /// Whether fewer rows satisfy constraint `i` than `j`; `None` if none satisfies
    /// `i`.  The table must be indexed.
    #[inline]
    fn fewer(&self, constraints: &[(usize, V)], i: usize, j: usize) -> Option<bool> {
        match self.bucket(&constraints[i]) {
            None => None,
            Some(rows) => match self.bucket(&constraints[j]) {
                None => Some(false),
                Some(others) => Some(rows.smaller(others)),
            },
        }
    }

    /// The constraint that the fewest rows satisfy, or `None` if no row satisfies
    /// one of them other than the first.  The table must be indexed.
    fn most_selective(&self, constraints: &[(usize, V)]) -> Option<usize> {
        let mut best = 0;
        let mut i = 1;
        while i < constraints.len() {
            best = match self.fewer(constraints, i, best) {
                None => return None,
                Some(true) => i,
                Some(false) => best,
            };
            i += 1;
        }
        Some(best)
    }

    /// Where to look for the rows that match the constraints.
    pub fn scan(&self, constraints: &[(usize, V)]) -> Scan<'_, R> {
        if self.index.len() == 0 || constraints.len() == 0 { return Scan::All; }
        let best = if constraints.len() == 1 { Some(0) } else { self.most_selective(constraints) };
        match best {
            None => Scan::Nothing,
            Some(i) => match self.bucket(&constraints[i]) {
                None => Scan::Nothing,
                Some(rows) => Scan::Bucket(rows),
            },
        }
    }
}

impl<V: Key, R: Tuple<V>> Table<V, R> {
    /// Some rows, once each, with all that match the constraints.
    pub fn candidates(&self, constraints: &[(usize, V)]) -> Vec<R> {
        match self.scan(constraints) {
            Scan::Nothing => Vec::new(),
            Scan::Bucket(rows) => Self::matching(&rows.to_vec(), constraints),
            Scan::All => if constraints.len() == 0 { self.rows.to_vec() } else {
                Self::matching(&self.rows.to_vec(), constraints)
            },
        }
    }

    /// The rows that match the constraints.
    fn matching(rows: &Vec<R>, constraints: &[(usize, V)]) -> Vec<R> {
        let mut out = Vec::new();
        let mut i = 0;
        while i < rows.len() {
            if Self::matches(&rows[i], constraints) { out.push(dup(&rows[i])); }
            i += 1;
        }
        out
    }
}

// Iteration, and saving the state.
#[cfg(feature = "runtime")]
impl<V: Key, R: Tuple<V>> Table<V, R> {
    /// A table with the given contents.
    pub fn load(width: usize, rows: Rows<R>, window: Option<Window<R>>) -> Self {
        let mut t = Table { rows, window, ..Table::new(width) };
        t.build_index();
        t
    }
    pub fn rows(&self) -> &Rows<R> { &self.rows }
    pub fn window(&self) -> &Option<Window<R>> { &self.window }

    /// Whether some row matches the constraints.
    pub fn any_match(&self, constraints: &[(usize, V)]) -> bool {
        let m = |r: &R| Self::matches(r, constraints);
        match self.scan(constraints) {
            Scan::Nothing => false,
            Scan::Bucket(rows) => rows.iter().any(m),
            Scan::All => self.rows.iter().any(m),
        }
    }

    /// Call `f` on every row that matches the constraints.
    pub fn for_each_match(&self, constraints: &[(usize, V)], mut f: impl FnMut(&R)) {
        match self.scan(constraints) {
            Scan::Nothing => {}
            Scan::Bucket(rows) => for r in rows.iter() { if Self::matches(r, constraints) { f(r) } },
            Scan::All => for r in self.rows.iter() { if Self::matches(r, constraints) { f(r) } },
        }
    }
}
