//! Interned names.
//!
//! The names of events and functions: a [`Name`] is an index into a global table of distinct
//! strings, so that copying, comparing and hashing it are integer operations.
//!
//! Interned strings are never freed.  Only names are interned, not data, so the table is
//! bounded by the program plus the distinct event names in the log.

use std::fmt;
use std::sync::{LazyLock, RwLock};
use rustc_hash::FxHashMap;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Name(u32);

struct Interner {
    ids: FxHashMap<&'static str, u32>,
    strs: Vec<&'static str>,
}

impl Interner {
    fn intern(&mut self, s: &str) -> Name {
        if let Some(&i) = self.ids.get(s) { return Name(i); }
        let i = u32::try_from(self.strs.len()).expect("too many names");
        let s: &'static str = Box::leak(s.into());
        self.strs.push(s);
        self.ids.insert(s, i);
        Name(i)
    }
}

static INTERNER: LazyLock<RwLock<Interner>> = LazyLock::new(|| {
    let mut t = Interner { ids: FxHashMap::default(), strs: Vec::new() };
    // In the order of the constants of `Name`.
    for s in ["tp", "ts", "tick", "_tp"] { t.intern(s); }
    RwLock::new(t)
});

impl Name {
    pub const TP:    Name = Name(0);
    pub const TS:    Name = Name(1);
    pub const TICK:  Name = Name(2);
    /// The number of the time-point in the output trace (the built-in event `_tp`).
    pub const OUT_TP: Name = Name(3);

    pub fn new(s: &str) -> Name {
        if let Some(&i) = INTERNER.read().unwrap().ids.get(s) { return Name(i); }
        INTERNER.write().unwrap().intern(s)
    }

    /// The string.  Takes a lock: for output, Python and start-up, not for
    /// comparisons on the hot path.
    pub fn as_str(self) -> &'static str {
        INTERNER.read().unwrap().strs[self.0 as usize]
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.pad(self.as_str()) }
}
impl fmt::Debug for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { fmt::Debug::fmt(self.as_str(), f) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names() {
        for (n, s) in [(Name::TP, "tp"), (Name::TS, "ts"), (Name::TICK, "tick"), (Name::OUT_TP, "_tp")] {
            assert_eq!(Name::new(s), n);
            assert_eq!(n.as_str(), s);
        }
        assert_eq!(Name::new("zz_b"), Name::new("zz_b"));
        assert_ne!(Name::new("zz_a"), Name::new("zz_b"));
    }
}
