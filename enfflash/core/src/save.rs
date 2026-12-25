//! **The state file, written**: the state of the enforcer between two log entries (`idle`), after
//! `forget_events`, which keeps the abstract state (`forget_events_spec`) and empties the events.
//! `restore.rs` reads it back. Written: the rows, the windows (with their bounds), `added`, and
//! the live aggregations (with their sources and columns), so that the restored state is taken from
//! the file as a whole. Not written, because the program or the invariant gives it back: the
//! clauses and widths, the indexes (rebuilt from the rows); the events (empty); the readers'
//! changes (those of the new engine, made `Stale`); `last` (set before it is read); `version` and
//! `changed` (not read after `forget_events` marks the readers dirty).
//!
//! Layout. A *number* is written in 7-bit groups, the lowest first, the high bit of each byte saying
//! that another follows (LEB128). A *list* is its length, then its elements; an *option* `0`, or `1`
//! and the value; a *bool* one byte. A *value* is a tag and: `0` an integer (zigzag: `2n` for
//! `n ≥ 0`, `-2n-1` for `n < 0`), `1` the position of its text, `2` the eight bytes of a float, the
//! lowest first, `3` a bool. A *row* is a list of values. The file is the state, then the texts in
//! the order of their positions (a list of lists of bytes), then the place where they start (eight
//! bytes, the lowest first). Each text is written once.
//! Written in the shape that Aeneas translates (loops without returns, no iterators or closures).

use crate::coll::{Agenda, Counts, Key, Map, Rows, Schedule, Set, Tuple, dup, eq, sorted_rows};
use crate::enforcer::Enforcer;
use crate::engine::{Engine, Live, Obligation, Program};
use crate::eval::{Env, Relation};
use crate::load::Constant;
use crate::table::Table;
use crate::window::Window;

/// A value as the file writes it.
pub enum View { Int(i64), Str(Vec<u8>), Float(u64), Bool(bool) }

/// What a value is (trusted, like `load::Constant`: `Constant::int(i)` is seen as `Int(i)`,
/// `Constant::str(b)` as `Str(b)`, `Constant::float(u)` as `Float(u)`, `Constant::bool(b)` as `Bool(b)`).
pub trait Inspect {
    fn view(&self) -> View;
}

/// The strings so far, each with its position.
pub struct Texts<V> { at: Map<V, u64>, all: Vec<V> }

impl<V: Key> Texts<V> {
    pub fn new() -> Texts<V> { Texts { at: Map::new(), all: Vec::new() } }

    fn position(&mut self, v: &V) -> u64 {
        match self.at.find(v) {
            Some(p) => p,
            None => {
                let p = self.all.len() as u64;
                self.at.insert(dup(v), p);
                self.all.push(dup(v));
                p
            }
        }
    }
}

pub fn number(out: &mut Vec<u8>, n: u64) {
    let mut n = n;
    while n >= 128 { out.push((n % 128 + 128) as u8); n = n / 128; }
    out.push(n as u8);
}

fn usize_(out: &mut Vec<u8>, n: usize) { number(out, n as u64) }
fn bool_(out: &mut Vec<u8>, b: bool) { out.push(if b { 1 } else { 0 }); }
fn opt_u64(out: &mut Vec<u8>, x: &Option<u64>) {
    match x { None => out.push(0), Some(n) => { out.push(1); number(out, *n) } }
}

fn value<V: Key + Inspect>(out: &mut Vec<u8>, t: &mut Texts<V>, v: &V) {
    match v.view() {
        View::Int(i) => { out.push(0); number(out, if i >= 0 { 2 * (i as u64) } else { 2 * ((-1 - i) as u64) + 1 }) }
        View::Str(_) => { out.push(1); let p = t.position(v); number(out, p) }
        View::Float(u) => {
            out.push(2);
            let mut u = u;
            let mut k = 0;
            while k < 8 { out.push((u % 256) as u8); u = u / 256; k += 1; }
        }
        View::Bool(b) => { out.push(3); bool_(out, b) }
    }
}

fn row<V: Key + Inspect, R: Tuple<V>>(out: &mut Vec<u8>, t: &mut Texts<V>, r: &R) {
    let cells = r.cells();
    usize_(out, cells.len());
    let mut i = 0;
    while i < cells.len() { value(out, t, &cells[i]); i += 1; }
}

fn rows_list<V: Key + Inspect, R: Tuple<V>>(out: &mut Vec<u8>, t: &mut Texts<V>, rs: &Vec<R>) {
    usize_(out, rs.len());
    let mut i = 0;
    while i < rs.len() { row(out, t, &rs[i]); i += 1; }
}

fn rows<V: Key + Inspect, R: Tuple<V>>(out: &mut Vec<u8>, t: &mut Texts<V>, rs: &Rows<R>) { rows_list(out, t, &rs.sorted()); }

fn set<V: Key + Inspect, R: Tuple<V>>(out: &mut Vec<u8>, t: &mut Texts<V>, rs: &Set<R>) { rows_list(out, t, &rs.sorted()); }

fn counts<V: Key + Inspect, R: Tuple<V>>(out: &mut Vec<u8>, t: &mut Texts<V>, c: &Counts<R>) {
    let v = c.sorted();
    usize_(out, v.len());
    let mut i = 0;
    while i < v.len() { row(out, t, &v[i].0); number(out, v[i].1); i += 1; }
}

/// Whether two rows have the same cells.
fn same<V: Key, R: Tuple<V>>(a: &R, b: &R) -> bool {
    let x = a.cells();
    let y = b.cells();
    if x.len() != y.len() { return false; }
    let mut ok = true;
    let mut i = 0;
    while i < x.len() { if !eq(&x[i], &y[i]) { ok = false; } i += 1; }
    ok
}

/// Rows with their numbers of copies: each distinct row once, then its number.
fn copies<V: Key + Inspect, R: Tuple<V>>(out: &mut Vec<u8>, t: &mut Texts<V>, rs: &Vec<R>) {
    let v = sorted_rows(rs);
    let mut groups = 0;
    let mut i = 0;
    while i < v.len() { if i == 0 || !same(&v[i], &v[i - 1]) { groups += 1; } i += 1; }
    usize_(out, groups);
    let mut i = 0;
    while i < v.len() {
        let mut j = i + 1;
        while j < v.len() && same(&v[j], &v[i]) { j += 1; }
        row(out, t, &v[i]);
        usize_(out, j - i);
        i = j;
    }
}

fn schedule<V: Key + Inspect, R: Tuple<V>>(out: &mut Vec<u8>, t: &mut Texts<V>, s: &Schedule<R>) {
    let v = s.entries();
    usize_(out, v.len());
    let mut i = 0;
    while i < v.len() { number(out, v[i].0); copies(out, t, &v[i].1); i += 1; }
}

fn window<V: Key + Inspect, R: Tuple<V>>(out: &mut Vec<u8>, t: &mut Texts<V>, w: &Window<R>) {
    number(out, w.a);
    opt_u64(out, &w.b);
    number(out, w.now);
    counts(out, t, &w.active);
    schedule(out, t, &w.entering);
    schedule(out, t, &w.leaving);
    set(out, t, &w.latest);
}

/// A table: its rows, window and `added`.
fn table<V: Key + Inspect, R: Tuple<V>>(out: &mut Vec<u8>, t: &mut Texts<V>, x: &Table<V, R>) {
    rows(out, t, &x.rows);
    match &x.window { None => out.push(0), Some(w) => { out.push(1); window(out, t, w) } }
    usize_(out, x.added);
}

fn env<V: Key + Inspect>(out: &mut Vec<u8>, t: &mut Texts<V>, e: &Env<V>) {
    usize_(out, e.vars.len());
    let mut i = 0;
    while i < e.vars.len() { number(out, e.vars[i].0 as u64); value(out, t, &e.vars[i].1); i += 1; }
}

fn obligation<V: Key + Inspect, R: Tuple<V>>(out: &mut Vec<u8>, t: &mut Texts<V>, o: &Obligation<V, R>) {
    bool_(out, o.cause);
    number(out, o.event as u64);
    row(out, t, &o.row);
    usize_(out, o.excuse);
    env(out, t, &o.env);
}

fn agenda<V: Key + Inspect, R: Tuple<V>>(out: &mut Vec<u8>, t: &mut Texts<V>, a: &Agenda<Obligation<V, R>>) {
    let times = a.times();
    usize_(out, times.len());
    let mut i = 0;
    while i < times.len() {
        number(out, times[i]);
        let os = a.at(times[i]);
        usize_(out, os.len());
        let mut j = 0;
        while j < os.len() { obligation(out, t, &os[j]); j += 1; }
        i += 1;
    }
}

fn live<V: Key + Inspect, R: Tuple<V>>(out: &mut Vec<u8>, t: &mut Texts<V>, l: &Live<R>) {
    number(out, l.source as u64);
    usize_(out, l.cols.len());
    let mut i = 0;
    while i < l.cols.len() { number(out, l.cols[i] as u64); i += 1; }
    rows(out, t, &l.snap);
    let keys = l.members.sorted_keys();
    usize_(out, keys.len());
    let mut i = 0;
    while i < keys.len() { row(out, t, &keys[i]); rows_list(out, t, &l.members.rows_at(&keys[i])); i += 1; }
    let keys = l.results.sorted_keys();
    usize_(out, keys.len());
    let mut i = 0;
    while i < keys.len() { row(out, t, &keys[i]); rows_list(out, t, &l.results.vec_at(&keys[i])); i += 1; }
}

fn bools(out: &mut Vec<u8>, v: &Vec<bool>) {
    usize_(out, v.len());
    let mut i = 0;
    while i < v.len() { bool_(out, v[i]); i += 1; }
}

/// Whether no table has a journal (none has, between two entries).
fn settled<V, R>(e: &Engine<V, R>) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < e.rels.len() {
        match &e.rels[i] {
            Relation::Rows(x) => match &x.journal { Some(_) => ok = false, None => {} },
            _ => {}
        }
        i += 1;
    }
    ok
}

fn engine<V: Key + Inspect, R: Tuple<V>>(out: &mut Vec<u8>, t: &mut Texts<V>, e: &Engine<V, R>, prog: &Program<V>) {
    usize_(out, e.rels.len());
    let mut i = 0;
    while i < e.rels.len() {
        match &e.rels[i] {
            Relation::Rows(x) => { out.push(1); table(out, t, x) }
            _ => out.push(0),
        }
        i += 1;
    }
    bools(out, &e.dirty);
    bools(out, &e.active);
    usize_(out, e.filled.len());
    let mut i = 0;
    while i < e.filled.len() { opt_u64(out, &e.filled[i]); i += 1; }
    agenda(out, t, &e.timed);
    agenda(out, t, &e.counted);
    number(out, e.len);
    // one for each definition (the invariant: `live` has at least as many)
    usize_(out, prog.defs.len());
    let mut i = 0;
    while i < prog.defs.len() {
        match &e.live[i] { None => out.push(0), Some(l) => { out.push(1); live(out, t, l) } }
        i += 1;
    }
}

/// The state of `x`, written in `out` (with `t` the texts so far).
pub fn write<V: Key + Constant + Inspect, R: Tuple<V>>(out: &mut Vec<u8>, t: &mut Texts<V>, x: &Enforcer<V, R>) {
    opt_u64(out, &x.now);
    // non-negative, below 2^63
    number(out, x.received as u64);
    number(out, x.output as u64);
    engine(out, t, &x.engine, &x.program);
}

/// `out`, followed by the texts and the place where they start.
pub fn finish<V: Key + Inspect>(out: Vec<u8>, t: Texts<V>) -> Vec<u8> {
    let mut out = out;
    let start = out.len() as u64;
    usize_(&mut out, t.all.len());
    let mut i = 0;
    while i < t.all.len() {
        match t.all[i].view() {
            View::Str(s) => {
                usize_(&mut out, s.len());
                let mut j = 0;
                while j < s.len() { out.push(s[j]); j += 1; }
            }
            _ => usize_(&mut out, 0),
        }
        i += 1;
    }
    let mut u = start;
    let mut k = 0;
    while k < 8 { out.push((u % 256) as u8); u = u / 256; k += 1; }
    out
}

/// `x` after `forget_events`, if it is between two log entries; `None` otherwise.
pub fn prepare<V: Key + Constant, R: Tuple<V>>(x: Enforcer<V, R>) -> Option<Enforcer<V, R>> {
    if !x.idle() || !settled(&x.engine) { return None; }
    let mut x = x;
    x.engine.forget_events(&x.program);
    Some(x)
}

/// The state of `x`, if it is between two log entries; `None` otherwise (in the middle of one).
/// It takes `x`: `forget_events` changes it, and nothing goes on with it.
pub fn save<V: Key + Constant + Inspect, R: Tuple<V>>(x: Enforcer<V, R>) -> Option<Vec<u8>> {
    match prepare(x) {
        None => None,
        Some(x) => {
            let mut out = Vec::new();
            let mut t = Texts::new();
            write(&mut out, &mut t, &x);
            Some(finish(out, t))
        }
    }
}

