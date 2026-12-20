//! Thin wrappers around the collections of the standard library.
//!
//! TRUSTED: these functions are opaque to Aeneas, and are modelled by hand in
//! `lean-rust/EnfflashCore/FunsExternal.lean`.  Keep them as small as possible.
//!
//! `R` is a row.  The models assume that its `Clone`, `Eq` and `Hash` agree with
//! equality.

use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;
use std::hash::Hash;

#[cfg(feature = "serde")]
use serde::{Deserialize, Serialize};

/// What a row must support.
pub trait Row: Clone + Eq + Hash {}
impl<T: Clone + Eq + Hash> Row for T {}

pub fn dup<R: Row>(r: &R) -> R {
    r.clone()
}

/// A set of rows.
#[derive(Debug, Clone)]
pub struct Set<R>(FxHashSet<R>);

impl<R: Row> Set<R> {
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
#[derive(Debug, Clone)]
pub struct Counts<R>(FxHashMap<R, u64>);

impl<R: Row> Counts<R> {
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
#[derive(Debug, Clone)]
pub struct Schedule<R>(BTreeMap<u64, Vec<R>>);

impl<R: Row> Schedule<R> {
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
    pub fn rows(&self) -> impl Iterator<Item = &R> { self.0.values().flatten() }
}

/// The times at which a purged row was scheduled, and how often.
#[derive(Debug, Clone)]
pub struct Purged(Vec<(u64, usize)>);

/// The changes of the set of active rows, in order: `(true, r)` if `r` became
/// active, `(false, r)` if it ceased to be.
#[derive(Debug, Clone)]
pub struct Changes<R>(pub Vec<(bool, R)>);

impl<R> Changes<R> {
    pub fn new() -> Self { Changes(Vec::new()) }
    #[inline]
    pub fn push(&mut self, active: bool, r: R) { self.0.push((active, r)) }
}

// Saved as a list of pairs, since JSON only allows strings as keys.
#[cfg(feature = "serde")]
mod ser {
    use super::*;
    use serde::{Deserializer, Serializer};

    impl<R: Serialize> Serialize for Counts<R> {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> { s.collect_seq(&self.0) }
    }
    impl<'de, R: Row + Deserialize<'de>> Deserialize<'de> for Counts<R> {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            Ok(Counts(Vec::<(R, u64)>::deserialize(d)?.into_iter().collect()))
        }
    }
    impl<R: Serialize> Serialize for Set<R> {
        fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> { s.collect_seq(&self.0) }
    }
    impl<'de, R: Row + Deserialize<'de>> Deserialize<'de> for Set<R> {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            Ok(Set(Vec::<R>::deserialize(d)?.into_iter().collect()))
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
