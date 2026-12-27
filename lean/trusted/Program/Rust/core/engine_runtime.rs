//! Not translated, trusted (feature `runtime`): what the driver reads of the engine (`--verbose`, `--label`, the last deadline). A child module of `engine`
//! (`enfflash/core/src/engine.rs`, by `#[path]`), so that it sees the same fields.

use super::*;

impl<V: Key, R: Tuple<V>> Engine<V, R> {
    /// The last time at which an effect is due.
    pub fn last_deadline(&self) -> Option<u64> { self.timed.last() }


    /// For `--verbose`: the number of rows of each relation that holds rows.
    pub fn sizes(&self) -> Vec<Option<usize>> {
        self.rels.iter().map(|r| match r { Relation::Rows(t) => Some(t.rows().len()), _ => None }).collect()
    }

    /// For `--label`: the notes of the current time-point, if the engine keeps them; the number of time-points so
    /// far; and the variables of a valuation.
    pub fn notes(&self) -> Option<&Vec<Note<V, R>>> { self.notes.as_ref() }
    pub fn len(&self) -> u64 { self.len }
    pub fn vars_of(env: &Env<V>) -> &Vec<(u32, V)> { &env.vars }

    /// For `--verbose`: the number of obligations pending, by time and by time-point.
    pub fn pending(&self) -> (usize, usize) { (self.timed.count(), self.counted.count()) }
}
