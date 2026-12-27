//! Interned names.
//!
//! The names of events and functions: a [`Name`] is the one copy of its string in a global table
//! of distinct strings, so that copying, comparing and hashing it are operations on its address,
//! and reading it takes no lock.
//!
//! Interned strings are never freed.  Only names are interned, not data, so the table is
//! bounded by the program plus the distinct event names in the log.

use std::fmt;
use std::sync::{LazyLock, RwLock};
use rustc_hash::FxHashMap;

#[derive(Clone, Copy)]
pub struct Name(&'static str);

/// Equal names are the same string of the table, at the same address.
impl PartialEq for Name {
    #[inline]
    fn eq(&self, o: &Name) -> bool { std::ptr::eq(self.0, o.0) }
}
impl Eq for Name {}
impl std::hash::Hash for Name {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) { (self.0.as_ptr() as usize).hash(h) }
}

struct Interner {
    ids: FxHashMap<&'static str, Name>,
}

impl Interner {
    fn intern(&mut self, s: &str) -> Name {
        if let Some(&n) = self.ids.get(s) { return n; }
        let n = Name(Box::leak(s.into()));
        self.ids.insert(n.0, n);
        n
    }
}

static INTERNER: LazyLock<RwLock<Interner>> = LazyLock::new(|| {
    RwLock::new(Interner { ids: FxHashMap::default() })
});

impl Name {
    pub fn new(s: &str) -> Name {
        if let Some(&n) = INTERNER.read().unwrap().ids.get(s) { return n; }
        INTERNER.write().unwrap().intern(s)
    }

    /// The string.
    #[inline]
    pub fn as_str(self) -> &'static str { self.0 }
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
        for s in ["tp", "ts", "", "zz_c"] { assert_eq!(Name::new(s).as_str(), s); }
        assert_eq!(Name::new("zz_b"), Name::new("zz_b"));
        assert_ne!(Name::new("zz_a"), Name::new("zz_b"));
    }
}
