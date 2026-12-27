//! Not translated, trusted (feature `runtime`): iteration over a table, and making one from saved contents. A child module of `table`
//! (`enfflash/core/src/table.rs`, by `#[path]`), so that it sees the same fields.

use super::*;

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
