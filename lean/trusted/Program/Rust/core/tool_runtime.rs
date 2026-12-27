//! Not translated, trusted (feature `runtime`): what the driver prints besides the outputs, and the steps after a finite log. A child module of `tool`
//! (`enfflash/core/src/tool.rs`, by `#[path]`), so that it sees the same fields.

use super::*;

/// Not translated, and named by no theorem: what the driver prints besides the outputs (`--verbose`, `--label`,
/// `--state`), and the steps after a finite log.
impl<R: Tuple<Value>> Tool<R> {
    /// The enforcer, to read only.
    pub fn enforcer(&self) -> &Enforcer<Value, R> { &self.enf }

    /// The time of the last entry taken (`None` before the first).
    pub fn now(&self) -> Option<u64> { self.enf.now }

    /// `--label`: the engine's notes since the last call (the engine goes on keeping them).
    pub fn take_notes(&mut self) -> Vec<crate::engine::Note<Value, R>> {
        match &mut self.enf.engine.notes { Some(ns) => std::mem::replace(ns, Vec::new()), None => Vec::new() }
    }

    /// After a finite log: the next proactive step until the last deadline (`Enforcer::finish_step`).
    pub fn finish_step<F: Funs>(&mut self, funs: &F) -> Result<Option<Output>, Refused> {
        let tables = std::mem::replace(&mut self.tables, no_tables());
        let names = std::mem::replace(&mut self.names, Names { tests: Vec::new(), ops: Vec::new() });
        let by = ByName { funs, tables, names };
        let r = self.enf.finish_step(&by);
        self.tables = by.tables;
        self.names = by.names;
        match r {
            Err(r) => Err(refused(r)),
            Ok(None) => Ok(None),
            Ok(Some(o)) => Ok(Some(self.output(o))),
        }
    }
}
