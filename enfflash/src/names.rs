//! Interned names.
//!
//! Event, table, let, function and variable names are fixed when the program is
//! parsed, but the engine compares and looks them up constantly.  A [`Name`] is
//! an index into a global table of distinct strings: copying, comparing and
//! hashing it are integer operations, and since the indices are dense, maps and
//! sets keyed by names are plain arrays ([`NameMap`], [`NameSet`]).
//!
//! Interned strings are never freed.  Only names are interned, not data, so
//! the table is bounded by the program plus the distinct event names in the log.

use std::fmt;
use std::sync::{LazyLock, RwLock};
use rustc_hash::FxHashMap;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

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
    for s in ["", "tp", "ts", "tick", "_tp"] { t.intern(s); }
    RwLock::new(t)
});

impl Name {
    pub const EMPTY: Name = Name(0);
    pub const TP:    Name = Name(1);
    pub const TS:    Name = Name(2);
    pub const TICK:  Name = Name(3);
    /// The number of the time-point in the output trace: see `Engine::out_tp`.
    pub const OUT_TP: Name = Name(4);

    pub fn new(s: &str) -> Name {
        if let Some(&i) = INTERNER.read().unwrap().ids.get(s) { return Name(i); }
        INTERNER.write().unwrap().intern(s)
    }

    /// The string.  Takes a lock: for output, Python and start-up, not for
    /// comparisons on the hot path.
    pub fn as_str(self) -> &'static str {
        INTERNER.read().unwrap().strs[self.0 as usize]
    }

    #[inline]
    fn idx(self) -> usize { self.0 as usize }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.pad(self.as_str()) }
}
impl fmt::Debug for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { fmt::Debug::fmt(self.as_str(), f) }
}

// Names are ordered as strings, so that sorted output does not depend on the
// order in which names were interned.
impl PartialOrd for Name {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> { Some(self.cmp(other)) }
}
impl Ord for Name {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering { self.as_str().cmp(other.as_str()) }
}

// Serialized as strings: the indices are only meaningful within one process.
impl Serialize for Name {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> { s.serialize_str(self.as_str()) }
}
impl<'de> Deserialize<'de> for Name {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        Ok(Name::new(&String::deserialize(d)?))
    }
}

/// A map keyed by names: an array from names to positions in a dense array of
/// entries, kept in insertion order.
#[derive(Debug, Clone)]
pub struct NameMap<T> {
    /// Position of the entry of each name, plus one; 0 if absent.
    pos: Vec<u32>,
    entries: Vec<(Name, T)>,
}

impl<T> Default for NameMap<T> {
    fn default() -> Self { NameMap { pos: Vec::new(), entries: Vec::new() } }
}

impl<T> NameMap<T> {
    #[inline]
    fn find(&self, n: Name) -> Option<usize> {
        match self.pos.get(n.idx()) {
            None | Some(0) => None,
            Some(p) => Some(*p as usize - 1),
        }
    }
    #[inline]
    pub fn get(&self, n: Name) -> Option<&T> { self.find(n).map(|i| &self.entries[i].1) }
    #[inline]
    pub fn get_mut(&mut self, n: Name) -> Option<&mut T> {
        self.find(n).map(|i| &mut self.entries[i].1)
    }
    #[inline]
    pub fn contains_key(&self, n: Name) -> bool { self.find(n).is_some() }

    pub fn insert(&mut self, n: Name, v: T) {
        match self.find(n) {
            Some(i) => self.entries[i].1 = v,
            None => {
                if self.pos.len() <= n.idx() { self.pos.resize(n.idx() + 1, 0); }
                self.entries.push((n, v));
                self.pos[n.idx()] = self.entries.len() as u32;
            }
        }
    }
    /// Remove the entry of `n`; the last entry takes its place.
    pub fn remove(&mut self, n: Name) {
        let Some(i) = self.find(n) else { return; };
        self.entries.swap_remove(i);
        self.pos[n.idx()] = 0;
        if let Some((moved, _)) = self.entries.get(i) { self.pos[moved.idx()] = i as u32 + 1; }
    }
    pub fn get_or_insert_with(&mut self, n: Name, f: impl FnOnce() -> T) -> &mut T {
        if !self.contains_key(n) { self.insert(n, f()); }
        self.get_mut(n).unwrap()
    }

    pub fn iter(&self) -> impl Iterator<Item = (Name, &T)> { self.entries.iter().map(|(n, v)| (*n, v)) }
    pub fn keys(&self) -> impl Iterator<Item = Name> + '_ { self.entries.iter().map(|(n, _)| *n) }
    pub fn iter_mut(&mut self) -> impl Iterator<Item = (Name, &mut T)> {
        self.entries.iter_mut().map(|(n, v)| (*n, v))
    }
    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut T> { self.entries.iter_mut().map(|(_, v)| v) }
}

impl<T> std::ops::Index<Name> for NameMap<T> {
    type Output = T;
    #[inline]
    fn index(&self, n: Name) -> &T { self.get(n).expect("no entry for name") }
}

impl<T> FromIterator<(Name, T)> for NameMap<T> {
    fn from_iter<I: IntoIterator<Item = (Name, T)>>(it: I) -> Self {
        let mut m = NameMap::default();
        for (n, v) in it { m.insert(n, v); }
        m
    }
}

impl<T: Serialize> Serialize for NameMap<T> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> { s.collect_map(self.iter()) }
}
impl<'de, T: Deserialize<'de>> Deserialize<'de> for NameMap<T> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        Ok(FxHashMap::<Name, T>::deserialize(d)?.into_iter().collect())
    }
}

/// A set of small integers, stored as a bit vector.
#[derive(Debug, Clone, Default)]
pub struct BitSet(Vec<u64>);

impl BitSet {
    #[inline]
    pub fn contains(&self, i: usize) -> bool {
        self.0.get(i / 64).is_some_and(|w| w >> (i % 64) & 1 == 1)
    }
    /// Returns whether `i` was absent.
    #[inline]
    pub fn insert(&mut self, i: usize) -> bool {
        let (w, b) = (i / 64, 1u64 << (i % 64));
        if self.0.len() <= w { self.0.resize((w + 1).max(16), 0); }
        let new = self.0[w] & b == 0;
        self.0[w] |= b;
        new
    }
    #[inline]
    pub fn remove(&mut self, i: usize) {
        if let Some(w) = self.0.get_mut(i / 64) { *w &= !(1u64 << (i % 64)); }
    }
    pub fn clear(&mut self) { self.0.fill(0); }
    pub fn is_empty(&self) -> bool { self.0.iter().all(|w| *w == 0) }
    pub fn union_with(&mut self, o: &BitSet) {
        if self.0.len() < o.0.len() { self.0.resize(o.0.len(), 0); }
        for (a, b) in self.0.iter_mut().zip(&o.0) { *a |= b; }
    }
    pub fn subtract(&mut self, o: &BitSet) {
        for (a, b) in self.0.iter_mut().zip(&o.0) { *a &= !b; }
    }
    pub fn intersects(&self, o: &BitSet) -> bool {
        self.0.iter().zip(&o.0).any(|(a, b)| a & b != 0)
    }

    /// In increasing order.
    pub fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        self.0.iter().enumerate().flat_map(|(i, &w)| {
            let mut w = w;
            std::iter::from_fn(move || {
                if w == 0 { return None; }
                let b = w.trailing_zeros() as usize;
                w &= w - 1;
                Some(i * 64 + b)
            })
        })
    }
}

/// A set of names.
#[derive(Debug, Clone, Default)]
pub struct NameSet(BitSet);

impl NameSet {
    #[inline]
    pub fn contains(&self, n: Name) -> bool { self.0.contains(n.idx()) }
    /// Returns whether `n` was absent.
    #[inline]
    pub fn insert(&mut self, n: Name) -> bool { self.0.insert(n.idx()) }
    #[inline]
    pub fn remove(&mut self, n: Name) { self.0.remove(n.idx()) }
    pub fn clear(&mut self) { self.0.clear() }
    pub fn is_empty(&self) -> bool { self.0.is_empty() }
    pub fn union_with(&mut self, o: &NameSet) { self.0.union_with(&o.0) }
    pub fn subtract(&mut self, o: &NameSet) { self.0.subtract(&o.0) }
    pub fn intersects(&self, o: &NameSet) -> bool { self.0.intersects(&o.0) }
    pub fn iter(&self) -> impl Iterator<Item = Name> + '_ { self.0.iter().map(|i| Name(i as u32)) }
}

impl FromIterator<Name> for NameSet {
    fn from_iter<I: IntoIterator<Item = Name>>(it: I) -> Self {
        let mut s = NameSet::default();
        for n in it { s.insert(n); }
        s
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names() {
        for (n, s) in [(Name::EMPTY, ""), (Name::TP, "tp"), (Name::TS, "ts"), (Name::TICK, "tick"), (Name::OUT_TP, "_tp")] {
            assert_eq!(Name::new(s), n);
            assert_eq!(n.as_str(), s);
        }
        let (b, a) = (Name::new("zz_b"), Name::new("zz_a"));
        assert_eq!(b, Name::new("zz_b"));
        assert!(a < b);
    }

    #[test]
    fn map_and_set() {
        let ns: Vec<Name> = (0..200).map(|i| Name::new(&format!("n{i}"))).collect();
        let mut s = NameSet::default();
        assert!(s.is_empty() && !s.contains(ns[150]));
        assert!(s.insert(ns[150]) && s.insert(ns[3]) && !s.insert(ns[3]));
        assert_eq!(s.iter().collect::<std::collections::BTreeSet<_>>(), [ns[3], ns[150]].into());
        s.remove(ns[3]);
        s.remove(ns[199]);
        assert!(!s.contains(ns[3]) && s.contains(ns[150]));
        s.clear();
        assert!(s.is_empty());

        let m: NameMap<i32> = [(ns[7], 7), (ns[90], 90)].into_iter().collect();
        assert_eq!((m.get(ns[7]), m.get(ns[8]), m.get(ns[199])), (Some(&7), None, None));
        let json = serde_json::to_string(&m).unwrap();
        assert_eq!(json, r#"{"n7":7,"n90":90}"#);
        let back: NameMap<i32> = serde_json::from_str(&json).unwrap();
        assert_eq!((back.get(ns[7]), back.get(ns[90]), back.keys().count()), (Some(&7), Some(&90), 2));
    }
}
