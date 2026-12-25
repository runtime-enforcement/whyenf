//! Thin wrappers around the collections of the standard library.
//!
//! TRUSTED: these functions are opaque to Aeneas, and are modelled by hand in
//! `lean-rust/EnfflashCore/FunsExternal.lean`.  Keep them as small as possible.
//!
//! `R` is a row, and `V` one of its values.  The models assume that their `Clone`,
//! `Eq`, `Hash` and `Ord` agree with equality.

use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::{BTreeMap, VecDeque};
use std::hash::Hash;

#[cfg(feature = "runtime")]
use serde::{Deserialize, Serialize};

/// What a row and a value must support.
pub trait Key: Clone + Ord + Hash {}
impl<T: Clone + Ord + Hash> Key for T {}

/// A row of values.  `cells` must always return the same values, and different ones
/// for different rows; those of `make(v)` must be `v`.
pub trait Tuple<V>: Key {
    fn cells(&self) -> &[V];
    fn make(cells: Vec<V>) -> Self;
}

/// The functions of a program, which must always return the same value.
pub trait Functions<V> {
    /// `f(args)`, or `None` if there are too many or too few arguments.
    fn call(&self, f: u32, args: &Vec<V>) -> Option<V>;
    /// Whether the test `f` holds for `args`.
    fn check(&self, f: u32, args: &Vec<V>) -> bool;
    /// The results of aggregating `rows`, in any order.
    fn aggregate(&self, f: u32, rows: &Vec<Vec<V>>) -> Vec<Vec<V>>;
}

pub fn dup<R: Key>(r: &R) -> R {
    r.clone()
}

#[inline]
pub fn eq<V: Key>(v: &V, w: &V) -> bool {
    v == w
}

/// A set of rows.
#[cfg_attr(any(test, feature = "runtime"), derive(Debug, Clone))]
pub struct Set<R>(FxHashSet<R>);

impl<R: Key> Set<R> {
    pub fn new() -> Self { Set(FxHashSet::default()) }
    /// Returns whether the row is new.
    #[inline]
    pub fn insert(&mut self, r: R) -> bool { self.0.insert(r) }
    /// Returns whether the row was present.
    #[inline]
    pub fn remove(&mut self, r: &R) -> bool { self.0.remove(r) }
    #[inline]
    pub fn clear(&mut self) { self.0.clear() }
}

/// The number of observations of each row; absent rows have none.
#[cfg_attr(any(test, feature = "runtime"), derive(Debug, Clone))]
pub struct Counts<R>(FxHashMap<R, u64>);

impl<R: Key> Counts<R> {
    pub fn new() -> Self { Counts(FxHashMap::default()) }
    #[inline]
    pub fn get(&self, r: &R) -> Option<u64> { self.0.get(r).copied() }
    #[inline]
    pub fn set(&mut self, r: R, n: u64) { self.0.insert(r, n); }
    /// Returns the previous number.
    #[inline]
    pub fn remove(&mut self, r: &R) -> Option<u64> { self.0.remove(r) }
    #[inline]
    pub fn clear(&mut self) { self.0.clear() }
}

/// Rows scheduled for a time.
#[cfg_attr(any(test, feature = "runtime"), derive(Debug, Clone))]
pub struct Schedule<R>(BTreeMap<u64, Vec<R>>);

impl<R: Key> Schedule<R> {
    pub fn new() -> Self { Schedule(BTreeMap::new()) }
    /// Schedule `r` at `time`, after the rows that already are.
    #[inline]
    pub fn push(&mut self, time: u64, r: &R) {
        self.0.entry(time).or_default().push(r.clone());
    }
    /// Take out the rows of the earliest time, if it is at most `until`.
    #[inline]
    pub fn pop_until(&mut self, until: u64) -> Option<Vec<R>> {
        match self.0.first_entry() {
            Some(e) if *e.key() <= until => Some(e.remove()),
            _ => None,
        }
    }
    /// Remove the last occurrence of `r` at `time`.
    pub fn unpush(&mut self, time: u64, r: &R) {
        if let Some(v) = self.0.get_mut(&time) {
            if let Some(i) = v.iter().rposition(|x| x == r) { v.remove(i); }
            if v.is_empty() { self.0.remove(&time); }
        }
    }
    /// Remove all occurrences of `r`.
    pub fn purge(&mut self, r: &R) -> Purged {
        let mut dropped = Vec::new();
        self.0.retain(|time, v| {
            let before = v.len();
            v.retain(|x| x != r);
            if v.len() < before { dropped.push((*time, before - v.len())); }
            !v.is_empty()
        });
        Purged(dropped)
    }
    /// Schedule `r` as often as it was when it was purged.
    pub fn restore(&mut self, r: &R, purged: &Purged) {
        for (time, n) in &purged.0 {
            let v = self.0.entry(*time).or_default();
            for _ in 0..*n { v.push(r.clone()); }
        }
    }
    #[inline]
    pub fn clear(&mut self) { self.0.clear() }
    /// The rows scheduled, possibly several times.
    #[cfg(any(test, feature = "runtime"))]
    pub fn rows(&self) -> impl Iterator<Item = &R> { self.0.values().flatten() }
}

/// The times at which a purged row was scheduled, and how often.
#[cfg_attr(any(test, feature = "runtime"), derive(Debug, Clone))]
pub struct Purged(Vec<(u64, usize)>);

/// The changes of the set of active rows, in order: `(true, r)` if `r` became
/// active, `(false, r)` if it ceased to be.
#[cfg_attr(any(test, feature = "runtime"), derive(Debug, Clone))]
pub struct Changes<R>(VecDeque<(bool, R)>);

impl<R> Changes<R> {
    pub fn new() -> Self { Changes(VecDeque::new()) }
    #[inline]
    pub fn push(&mut self, active: bool, r: R) { self.0.push_back((active, r)) }
    /// Take out the first change.
    #[inline]
    pub fn next(&mut self) -> Option<(bool, R)> { self.0.pop_front() }
    /// Whether there are so many that one had better read all `rows` afresh.
    #[inline]
    pub fn too_many(&self, rows: &Rows<R>) -> bool { self.0.len() > 64 + rows.0.len() }
    #[cfg(feature = "runtime")]
    pub fn iter(&self) -> impl Iterator<Item = &(bool, R)> { self.0.iter() }
}

/// The rows of a table, in no particular order.
#[cfg_attr(any(test, feature = "runtime"), derive(Debug, Clone))]
pub struct Rows<R>(FxHashSet<R>);

impl<R: Key> Rows<R> {
    pub fn new() -> Self { Rows(FxHashSet::default()) }
    /// Returns whether the row is new.
    #[inline]
    pub fn insert(&mut self, r: R) -> bool { self.0.insert(r) }
    /// Returns whether the row was present.
    #[inline]
    pub fn remove(&mut self, r: &R) -> bool { self.0.remove(r) }
    #[inline]
    pub fn contains(&self, r: &R) -> bool { self.0.contains(r) }
    /// Whether there are more than `n` rows.
    #[inline]
    pub fn exceed(&self, n: usize) -> bool { self.0.len() > n }
    /// The number of rows.
    #[inline]
    pub fn len(&self) -> usize { self.0.len() }
    /// All rows, once each.
    pub fn to_vec(&self) -> Vec<R> { self.0.iter().cloned().collect() }
    /// The rows that are not in `other`, once each.
    pub fn minus(&self, other: &Rows<R>) -> Vec<R> {
        self.0.iter().filter(|r| !other.0.contains(*r)).cloned().collect()
    }
    /// Remove all rows, keeping the memory.
    #[inline]
    pub fn clear(&mut self) { self.0.clear() }
}

#[cfg(feature = "runtime")]
impl<R> Rows<R> {
    pub fn iter(&self) -> impl Iterator<Item = &R> { self.0.iter() }
}

/// The rows of a table by their value in some column.
#[cfg_attr(any(test, feature = "runtime"), derive(Debug, Clone))]
pub struct Buckets<V, R>(FxHashMap<V, Set<R>>);

impl<V: Key, R: Key> Buckets<V, R> {
    pub fn new() -> Self { Buckets(FxHashMap::default()) }
    #[inline]
    pub fn add(&mut self, v: V, r: R) {
        self.0.entry(v).or_insert_with(Set::new).insert(r);
    }
    #[inline]
    pub fn remove(&mut self, v: &V, r: &R) {
        if let Some(rows) = self.0.get_mut(v) {
            rows.remove(r);
            if rows.0.is_empty() { self.0.remove(v); }
        }
    }
    /// The rows with value `v`, if there are any.
    #[inline]
    pub fn get(&self, v: &V) -> Option<&Set<R>> { self.0.get(v) }
}

impl<R: Key> Set<R> {
    /// All rows, once each.
    pub fn to_vec(&self) -> Vec<R> { self.0.iter().cloned().collect() }
}

impl<R> Set<R> {
    /// Whether this set has fewer rows than `other`.
    #[inline]
    pub fn smaller(&self, other: &Set<R>) -> bool { self.0.len() < other.0.len() }
    #[cfg(feature = "runtime")]
    pub fn iter(&self) -> impl Iterator<Item = &R> { self.0.iter() }
}

/// Groups of values by key.
pub struct Groups<R, T>(BTreeMap<R, Vec<T>>);

impl<R: Key, T> Groups<R, T> {
    pub fn new() -> Self { Groups(BTreeMap::new()) }
    /// Add `x` to the group `key`.
    pub fn push(&mut self, key: R, x: T) { self.0.entry(key).or_default().push(x); }
    /// Take out a group.
    pub fn next(&mut self) -> Option<(R, Vec<T>)> { self.0.pop_first() }
}

/// A finite map.
#[cfg_attr(any(test, feature = "runtime"), derive(Debug, Clone))]
pub struct Map<K, T>(FxHashMap<K, T>);

impl<K: Key, T> Map<K, T> {
    pub fn new() -> Self { Map(FxHashMap::default()) }
    /// Returns the previous value.
    #[inline]
    pub fn insert(&mut self, k: K, x: T) -> Option<T> { self.0.insert(k, x) }
    #[inline]
    pub fn remove(&mut self, k: &K) -> Option<T> { self.0.remove(k) }
    /// The keys, in no particular order.
    pub fn keys(&self) -> Vec<K> { self.0.keys().cloned().collect() }
}

/// What is planned for each time.
#[cfg_attr(feature = "runtime", derive(Debug, Clone, Serialize, Deserialize))]
pub struct Agenda<T>(BTreeMap<u64, Vec<T>>);

#[cfg(feature = "runtime")]
impl<T> Agenda<T> {
    /// The number of entries.
    pub fn count(&self) -> usize { self.0.values().map(|v| v.len()).sum() }
}

impl<T> Agenda<T> {
    pub fn new() -> Self { Agenda(BTreeMap::new()) }
    #[inline]
    pub fn push(&mut self, time: u64, x: T) { self.0.entry(time).or_default().push(x); }
    /// Take out what is planned for `time`.
    #[inline]
    pub fn take(&mut self, time: u64) -> Vec<T> { self.0.remove(&time).unwrap_or_default() }
}

#[cfg(feature = "runtime")]
impl<T> Agenda<T> {
    /// The last time for which something is planned.
    pub fn last(&self) -> Option<u64> { self.0.keys().next_back().copied() }
}

/// A stack.
#[cfg_attr(any(test, feature = "runtime"), derive(Debug, Clone))]
pub struct Stack<T>(Vec<T>);

impl<T> Stack<T> {
    pub fn new() -> Self { Stack(Vec::new()) }
    #[inline]
    pub fn push(&mut self, x: T) { self.0.push(x) }
    #[inline]
    pub fn pop(&mut self) -> Option<T> { self.0.pop() }
}

// Saved as a list of pairs, since JSON only allows strings as keys.
#[cfg(feature = "runtime")]
mod ser {
    use super::*;
    use serde::{Deserializer, Serializer};

    impl<R: Serialize> Serialize for Counts<R> {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> { s.collect_seq(&self.0) }
    }
    impl<'de, R: Key + Deserialize<'de>> Deserialize<'de> for Counts<R> {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            Ok(Counts(Vec::<(R, u64)>::deserialize(d)?.into_iter().collect()))
        }
    }
    impl<R: Serialize> Serialize for Set<R> {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> { s.collect_seq(&self.0) }
    }
    impl<'de, R: Key + Deserialize<'de>> Deserialize<'de> for Set<R> {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            Ok(Set(Vec::<R>::deserialize(d)?.into_iter().collect()))
        }
    }
    impl<R: Serialize> Serialize for Rows<R> {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> { self.0.serialize(s) }
    }
    impl<'de, R: Key + Deserialize<'de>> Deserialize<'de> for Rows<R> {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            Ok(Rows(FxHashSet::deserialize(d)?))
        }
    }
    impl<R: Serialize> Serialize for Schedule<R> {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> { self.0.serialize(s) }
    }
    impl<'de, R: Deserialize<'de>> Deserialize<'de> for Schedule<R> {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            Ok(Schedule(BTreeMap::deserialize(d)?))
        }
    }
}

/// Compare the collections with transcriptions of their Lean models
/// (`lean-rust/EnfflashCore/Model.lean`) on random operations.
#[cfg(test)]
mod tests {
    use super::*;

    const ROWS: u64 = 4;
    const TIMES: u64 = 6;

    struct Rng(u64);
    impl Rng {
        fn below(&mut self, n: u64) -> u64 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (self.0 >> 33) % n
        }
    }

    /// A row whose hash collides often.
    #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
    struct Bad(u64);
    impl Hash for Bad {
        fn hash<H: std::hash::Hasher>(&self, h: &mut H) { (self.0 % 2).hash(h) }
    }

    /// `Schedule`: the rows of each time.
    type Model = Vec<Vec<Bad>>;

    fn same(s: &Schedule<Bad>, m: &Model) {
        for t in 0..TIMES {
            assert_eq!(s.0.get(&t).cloned().unwrap_or_default(), m[t as usize]);
        }
        assert!(s.0.values().all(|v| !v.is_empty()), "a time without rows is kept");
        assert_eq!(s.rows().cloned().collect::<Vec<_>>(), m.concat());
    }

    #[test]
    fn schedule() {
        for seed in 0..300 {
            let mut g = Rng(seed);
            let (mut s, mut m): (Schedule<Bad>, Model) = (Schedule::new(), vec![vec![]; TIMES as usize]);
            for _ in 0..200 {
                let (t, r) = (g.below(TIMES), Bad(g.below(ROWS)));
                let i = t as usize;
                match g.below(10) {
                    0..=4 => { s.push(t, &r); m[i].push(r); }
                    5 => {
                        // `first`
                        let k = (0..=i).find(|k| !m[*k].is_empty());
                        assert_eq!(s.pop_until(t), k.map(|k| std::mem::take(&mut m[k])));
                    }
                    6 => {
                        s.unpush(t, &r);
                        m[i].reverse();
                        if let Some(j) = m[i].iter().position(|x| *x == r) { m[i].remove(j); }
                        m[i].reverse();
                    }
                    7 | 8 => {
                        let n: Vec<usize> = m.iter().map(|v| v.iter().filter(|x| **x == r).count()).collect();
                        let p = s.purge(&r);
                        for v in &mut m { v.retain(|x| *x != r); }
                        same(&s, &m);
                        if g.below(2) == 0 {
                            s.restore(&r, &p);
                            for (v, n) in m.iter_mut().zip(n) { v.extend(vec![r.clone(); n]); }
                        }
                    }
                    _ => if g.below(8) == 0 { s.clear(); m.iter_mut().for_each(Vec::clear); },
                }
                same(&s, &m);
            }
        }
    }

    #[test]
    fn counts_and_set() {
        for seed in 0..300 {
            let mut g = Rng(seed);
            let (mut c, mut s) = (Counts::new(), Set::new());
            let (mut mc, mut ms) = ([None; ROWS as usize], [false; ROWS as usize]);
            for _ in 0..200 {
                let i = g.below(ROWS) as usize;
                let r = Bad(i as u64);
                match g.below(12) {
                    0..=2 => { let n = g.below(9); c.set(r, n); mc[i] = Some(n); }
                    3..=4 => assert_eq!(c.remove(&r), mc[i].take()),
                    5..=7 => assert_eq!(s.insert(r), !std::mem::replace(&mut ms[i], true)),
                    8..=9 => assert_eq!(s.remove(&r), std::mem::take(&mut ms[i])),
                    10 => { c.clear(); mc = Default::default(); }
                    _ => { s.clear(); ms = Default::default(); }
                }
                for j in 0..ROWS as usize { assert_eq!(c.get(&Bad(j as u64)), mc[j]); }
            }
        }
    }
}
