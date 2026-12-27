//! Not translated, trusted (feature `runtime`): the steps after a finite log (`finish_step`). A child module of `enforcer`
//! (`enfflash/core/src/enforcer.rs`, by `#[path]`), so that it sees the same fields.

use super::*;

impl<V: Key + Constant, R: Tuple<V>> Enforcer<V, R> {
    /// After a finite log (outside the theorem, which is about infinite logs; not translated): one
    /// proactive step at a time, at the last time and until the last deadline known then (not those
    /// of the obligations that arise from then on, which may never end); `None` at the end.
    pub fn finish_step<F: Functions<V>>(&mut self, funs: &F) -> Result<Option<Out<R>>, Refusal> {
        if self.now.is_none() { return Ok(None); }
        // the first step at the last time (`next`), then up to the last deadline known after it
        if let Some(l) = self.last { if self.next > l { return Ok(None); } }
        let t = self.next;
        let o = self.act(funs, t)?;
        self.next = t + 1;
        if self.last.is_none() { self.last = Some(self.engine.last_deadline().unwrap_or(t)); }
        Ok(Some(o))
    }
}
