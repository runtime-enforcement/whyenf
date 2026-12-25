//! **The state file, read back** (`save.rs` writes it, and describes the layout): into an enforcer
//! just made from the same program (`load::program`, `Enforcer::new`), whose clauses, widths, readers
//! and events (empty) it keeps. The windows and the live aggregations are taken from the file as they
//! are. The readers' changes become `Stale`, the indexes are rebuilt. What could make a later step
//! panic is checked: the numbers of relations, events and excuses, the kinds of the relations, the
//! widths of the rows, the positions of the texts; for a live aggregation, that it is one of an
//! aggregation, that its source is a table of as many columns as it has, and that these hold the
//! variables of the groups and of the arguments. `None`: the state cannot be one of this program. Written in the shape that Aeneas translates (loops without returns, no iterators or
//! closures).

use crate::coll::{Agenda, Counts, Key, Map, Rows, Schedule, Set, Tuple, dup};
use crate::enforcer::Enforcer;
use crate::engine::{Def, Engine, Live, Obligation, Program};
use crate::eval::{Env, Relation, Term, Terms};
use crate::window::Window;
use crate::load::{byte, Constant};
use crate::table::{Feed, Table};

/// A number of at most 64 bits.
fn number(b: &[u8], i: usize) -> Option<(u64, usize)> {
    let mut n: u64 = 0;
    let mut m: u64 = 1;
    let mut k = 0;
    let mut i = i;
    let mut done = false;
    let mut ok = true;
    while ok && !done {
        if i >= b.len() { ok = false; } else {
            let x = b[i];
            i += 1;
            let g = (x % 128) as u64;
            // the tenth group holds the last bit
            if k == 9 && (g > 1 || x >= 128) { ok = false; } else {
                n += g * m;
                if x < 128 { done = true; } else { m = m * 128; k += 1; }
            }
        }
    }
    if ok { Some((n, i)) } else { None }
}

fn usize_(b: &[u8], i: usize) -> Option<(usize, usize)> {
    match number(b, i) {
        Some((n, j)) => if n <= usize::MAX as u64 { Some((n as usize, j)) } else { None },
        None => None,
    }
}

fn u32_(b: &[u8], i: usize) -> Option<(u32, usize)> {
    match number(b, i) {
        Some((n, j)) => if n <= 4294967295 { Some((n as u32, j)) } else { None },
        None => None,
    }
}

fn bool_(b: &[u8], i: usize) -> Option<(bool, usize)> {
    match byte(b, i) {
        Some((0, j)) => Some((false, j)),
        Some((1, j)) => Some((true, j)),
        _ => None,
    }
}

fn opt_u64(b: &[u8], i: usize) -> Option<(Option<u64>, usize)> {
    match byte(b, i) {
        Some((0, j)) => Some((None, j)),
        Some((1, j)) => match number(b, j) { Some((n, k)) => Some((Some(n), k)), None => None },
        _ => None,
    }
}

/// `len` bytes from `i`.
fn bytes(b: &[u8], i: usize, len: usize) -> Option<(Vec<u8>, usize)> {
    if len > b.len() || i > b.len() - len { return None; }
    let mut s = Vec::new();
    let mut k = 0;
    while k < len { s.push(b[i + k]); k += 1; }
    Some((s, i + len))
}

/// The texts, from `i` to the end `end`.
fn texts<V: Constant>(b: &[u8], i: usize, end: usize) -> Option<Vec<V>> {
    let (n, i) = match usize_(b, i) { Some(x) => x, None => return None };
    let mut v = Vec::new();
    let mut i = i;
    let mut ok = true;
    while ok && v.len() < n {
        match usize_(b, i) {
            None => ok = false,
            Some((len, j)) => match bytes(b, j, len) {
                None => ok = false,
                Some((s, k)) => match V::str(&s) { Some(x) => { v.push(x); i = k; } None => ok = false },
            },
        }
    }
    if ok && i == end { Some(v) } else { None }
}

fn value<V: Key + Constant>(b: &[u8], ts: &Vec<V>, i: usize) -> Option<(V, usize)> {
    match byte(b, i) {
        Some((0, j)) => match number(b, j) {
            Some((n, k)) => {
                let h = (n / 2) as i64;
                Some((V::int(if n % 2 == 0 { h } else { -1 - h }), k))
            }
            None => None,
        },
        Some((1, j)) => match usize_(b, j) {
            Some((p, k)) => if p < ts.len() { Some((dup(&ts[p]), k)) } else { None },
            None => None,
        },
        Some((2, j)) => match bytes(b, j, 8) {
            Some((s, k)) => {
                let mut u: u64 = 0;
                let mut m = 8;
                while m > 0 { m -= 1; u = u * 256 + s[m] as u64; }
                match V::float(u) { Some(v) => Some((v, k)), None => None }
            }
            None => None,
        },
        Some((3, j)) => match bool_(b, j) { Some((v, k)) => Some((V::bool(v), k)), None => None },
        _ => None,
    }
}

/// A row, of `width` cells if `width` is given.
fn row<V: Key + Constant, R: Tuple<V>>(b: &[u8], ts: &Vec<V>, i: usize, width: Option<usize>) -> Option<(R, usize)> {
    let (n, i) = match usize_(b, i) { Some(v) => v, None => return None };
    let fits = match width { Some(w) => n == w, None => true };
    if !fits { return None; }
    let mut cells = Vec::new();
    let mut i = i;
    let mut ok = true;
    while ok && cells.len() < n {
        match value::<V>(b, ts, i) { Some((v, j)) => { cells.push(v); i = j; } None => ok = false }
    }
    if ok { Some((R::make(cells), i)) } else { None }
}

fn rows_list<V: Key + Constant, R: Tuple<V>>(b: &[u8], ts: &Vec<V>, i: usize, width: Option<usize>) -> Option<(Vec<R>, usize)> {
    let (n, i) = match usize_(b, i) { Some(v) => v, None => return None };
    let mut v = Vec::new();
    let mut i = i;
    let mut ok = true;
    while ok && v.len() < n {
        match row::<V, R>(b, ts, i, width) { Some((r, j)) => { v.push(r); i = j; } None => ok = false }
    }
    if ok { Some((v, i)) } else { None }
}

fn rows<V: Key + Constant, R: Tuple<V>>(b: &[u8], ts: &Vec<V>, i: usize, width: usize) -> Option<(Rows<R>, usize)> {
    let (n, i) = match usize_(b, i) { Some(v) => v, None => return None };
    let mut s = Rows::new();
    let mut i = i;
    let mut k = 0;
    let mut ok = true;
    while ok && k < n {
        match row::<V, R>(b, ts, i, Some(width)) { Some((r, j)) => { s.insert(r); i = j; k += 1; } None => ok = false }
    }
    if ok { Some((s, i)) } else { None }
}

fn set<V: Key + Constant, R: Tuple<V>>(b: &[u8], ts: &Vec<V>, i: usize, width: usize) -> Option<(Set<R>, usize)> {
    let (n, i) = match usize_(b, i) { Some(v) => v, None => return None };
    let mut s = Set::new();
    let mut i = i;
    let mut k = 0;
    let mut ok = true;
    while ok && k < n {
        match row::<V, R>(b, ts, i, Some(width)) { Some((r, j)) => { s.insert(r); i = j; k += 1; } None => ok = false }
    }
    if ok { Some((s, i)) } else { None }
}

/// Observation counts, all positive.
fn counts<V: Key + Constant, R: Tuple<V>>(b: &[u8], ts: &Vec<V>, i: usize, width: usize) -> Option<(Counts<R>, usize)> {
    let (n, i) = match usize_(b, i) { Some(v) => v, None => return None };
    let mut c = Counts::new();
    let mut i = i;
    let mut k = 0;
    let mut ok = true;
    while ok && k < n {
        match row::<V, R>(b, ts, i, Some(width)) {
            None => ok = false,
            Some((r, j)) => match number(b, j) {
                Some((m, j)) => { if m == 0 { ok = false; } else { c.set(r, m); i = j; k += 1; } }
                None => ok = false,
            },
        }
    }
    if ok { Some((c, i)) } else { None }
}

/// Rows due at `t`, each with its number of copies, into `s`.
fn due<V: Key + Constant, R: Tuple<V>>(b: &[u8], ts: &Vec<V>, i: usize, width: usize, t: u64, s: &mut Schedule<R>) -> Option<usize> {
    let (n, i) = match usize_(b, i) { Some(v) => v, None => return None };
    let mut i = i;
    let mut k = 0;
    let mut ok = true;
    while ok && k < n {
        match row::<V, R>(b, ts, i, Some(width)) {
            None => ok = false,
            Some((r, j)) => match usize_(b, j) {
                Some((c, j)) => { if c == 0 { ok = false; } else { push_copies(s, t, &r, c); i = j; k += 1; } }
                None => ok = false,
            },
        }
    }
    if ok { Some(i) } else { None }
}

/// `c` copies of `r` at `t`.
fn push_copies<R: Key>(s: &mut Schedule<R>, t: u64, r: &R, c: usize) {
    let mut k = 0;
    while k < c { s.push(t, r); k += 1; }
}

fn schedule<V: Key + Constant, R: Tuple<V>>(b: &[u8], ts: &Vec<V>, i: usize, width: usize) -> Option<(Schedule<R>, usize)> {
    let (n, i) = match usize_(b, i) { Some(v) => v, None => return None };
    let mut s = Schedule::new();
    let mut i = i;
    let mut k = 0;
    let mut ok = true;
    while ok && k < n {
        match number(b, i) {
            None => ok = false,
            Some((t, j)) => match due::<V, R>(b, ts, j, width, t, &mut s) { Some(j) => { i = j; k += 1; } None => ok = false },
        }
    }
    if ok { Some((s, i)) } else { None }
}

/// A window whose rows have width `width`.
fn window<V: Key + Constant, R: Tuple<V>>(b: &[u8], ts: &Vec<V>, i: usize, width: usize) -> Option<(Window<R>, usize)> {
    let (a, i) = match number(b, i) { Some(v) => v, None => return None };
    let (up, i) = match opt_u64(b, i) { Some(v) => v, None => return None };
    let (now, i) = match number(b, i) { Some(v) => v, None => return None };
    let (active, i) = match counts::<V, R>(b, ts, i, width) { Some(v) => v, None => return None };
    let (entering, i) = match schedule::<V, R>(b, ts, i, width) { Some(v) => v, None => return None };
    let (leaving, i) = match schedule::<V, R>(b, ts, i, width) { Some(v) => v, None => return None };
    let (latest, i) = match set::<V, R>(b, ts, i, width) { Some(v) => v, None => return None };
    Some((Window { a, b: up, now, active, entering, leaving, latest }, i))
}

/// Into the table `t` of the program: its rows, window and `added`; its readers' changes `Stale`.
fn table<V: Key + Constant, R: Tuple<V>>(b: &[u8], ts: &Vec<V>, i: usize, t: &mut Table<V, R>) -> Option<usize> {
    let width = t.width;
    let (rs, i) = match rows::<V, R>(b, ts, i, width) { Some(v) => v, None => return None };
    let (w, i) = match byte(b, i) {
        Some((0, j)) => (None, j),
        Some((1, j)) => match window::<V, R>(b, ts, j, width) { Some((w, k)) => (Some(w), k), None => return None },
        _ => return None,
    };
    let (added, i) = match usize_(b, i) { Some(v) => v, None => return None };
    t.rows = rs;
    t.window = w;
    t.added = added;
    let mut k = 0;
    while k < t.feeds.len() { t.feeds[k] = Feed::Stale; k += 1; }
    t.index = Vec::new();
    t.build_index();
    Some(i)
}

fn env<V: Key + Constant>(b: &[u8], ts: &Vec<V>, i: usize) -> Option<(Env<V>, usize)> {
    let (n, i) = match usize_(b, i) { Some(v) => v, None => return None };
    let mut vars = Vec::new();
    let mut i = i;
    let mut ok = true;
    while ok && vars.len() < n {
        match u32_(b, i) {
            None => ok = false,
            Some((p, j)) => match value::<V>(b, ts, j) { Some((v, j)) => { vars.push((p, v)); i = j; } None => ok = false },
        }
    }
    if ok { Some((Env { vars }, i)) } else { None }
}

/// The width of relation `p`, if it is a table.
fn width<V, R>(rels: &Vec<Relation<V, R>>, p: usize) -> Option<usize> {
    if p >= rels.len() { return None; }
    match &rels[p] { Relation::Rows(t) => Some(t.width), _ => None }
}

fn obligation<V: Key + Constant, R: Tuple<V>>(b: &[u8], ts: &Vec<V>, i: usize, rels: &Vec<Relation<V, R>>, excuses: usize)
    -> Option<(Obligation<V, R>, usize)>
{
    let (cause, i) = match bool_(b, i) { Some(v) => v, None => return None };
    let (event, i) = match u32_(b, i) { Some(v) => v, None => return None };
    let w = match width(rels, event as usize) { Some(w) => w, None => return None };
    let (r, i) = match row::<V, R>(b, ts, i, Some(w)) { Some(v) => v, None => return None };
    let (excuse, i) = match usize_(b, i) { Some(v) => v, None => return None };
    if excuse >= excuses { return None; }
    let (e, i) = match env::<V>(b, ts, i) { Some(v) => v, None => return None };
    Some((Obligation { cause, event, row: r, excuse, env: e }, i))
}

/// The obligations due at `t`, into `a`.
fn obligations<V: Key + Constant, R: Tuple<V>>(b: &[u8], ts: &Vec<V>, i: usize, rels: &Vec<Relation<V, R>>, excuses: usize,
                                               t: u64, a: &mut Agenda<Obligation<V, R>>) -> Option<usize> {
    let (n, i) = match usize_(b, i) { Some(v) => v, None => return None };
    let mut i = i;
    let mut k = 0;
    let mut ok = true;
    while ok && k < n {
        match obligation::<V, R>(b, ts, i, rels, excuses) { Some((o, j)) => { a.push(t, o); i = j; k += 1; } None => ok = false }
    }
    if ok { Some(i) } else { None }
}

fn agenda<V: Key + Constant, R: Tuple<V>>(b: &[u8], ts: &Vec<V>, i: usize, rels: &Vec<Relation<V, R>>, excuses: usize)
    -> Option<(Agenda<Obligation<V, R>>, usize)>
{
    let (n, i) = match usize_(b, i) { Some(v) => v, None => return None };
    let mut a = Agenda::new();
    let mut i = i;
    let mut k = 0;
    let mut ok = true;
    while ok && k < n {
        match number(b, i) {
            None => ok = false,
            Some((t, j)) => match obligations::<V, R>(b, ts, j, rels, excuses, t, &mut a) { Some(j) => { i = j; k += 1; } None => ok = false },
        }
    }
    if ok { Some((a, i)) } else { None }
}

fn bools(b: &[u8], i: usize, n: usize) -> Option<(Vec<bool>, usize)> {
    let (m, i) = match usize_(b, i) { Some(v) => v, None => return None };
    if m != n { return None; }
    let mut v = Vec::new();
    let mut i = i;
    let mut ok = true;
    while ok && v.len() < n { match bool_(b, i) { Some((y, j)) => { v.push(y); i = j; } None => ok = false } }
    if ok { Some((v, i)) } else { None }
}

fn filled(b: &[u8], i: usize, n: usize) -> Option<(Vec<Option<u64>>, usize)> {
    let (m, i) = match usize_(b, i) { Some(v) => v, None => return None };
    if m != n { return None; }
    let mut v = Vec::new();
    let mut i = i;
    let mut ok = true;
    while ok && v.len() < n { match opt_u64(b, i) { Some((y, j)) => { v.push(y); i = j; } None => ok = false } }
    if ok { Some((v, i)) } else { None }
}

/// The groups (any width) and their rows of the source (width `w`).
fn members<V: Key + Constant, R: Tuple<V>>(b: &[u8], ts: &Vec<V>, i: usize, w: usize) -> Option<(Map<R, Rows<R>>, usize)> {
    let (n, i) = match usize_(b, i) { Some(v) => v, None => return None };
    let mut m = Map::new();
    let mut i = i;
    let mut k = 0;
    let mut ok = true;
    while ok && k < n {
        match row::<V, R>(b, ts, i, None) {
            None => ok = false,
            Some((key, j)) => match rows::<V, R>(b, ts, j, w) { Some((rs, j)) => { m.insert(key, rs); i = j; k += 1; } None => ok = false },
        }
    }
    if ok { Some((m, i)) } else { None }
}

fn results<V: Key + Constant, R: Tuple<V>>(b: &[u8], ts: &Vec<V>, i: usize) -> Option<(Map<R, Vec<R>>, usize)> {
    let (n, i) = match usize_(b, i) { Some(v) => v, None => return None };
    let mut m = Map::new();
    let mut i = i;
    let mut k = 0;
    let mut ok = true;
    while ok && k < n {
        match row::<V, R>(b, ts, i, None) {
            None => ok = false,
            Some((key, j)) => match rows_list::<V, R>(b, ts, j, None) { Some((rs, j)) => { m.insert(key, rs); i = j; k += 1; } None => ok = false },
        }
    }
    if ok { Some((m, i)) } else { None }
}

fn vars(b: &[u8], i: usize) -> Option<(Vec<u32>, usize)> {
    let (n, i) = match usize_(b, i) { Some(v) => v, None => return None };
    let mut v = Vec::new();
    let mut i = i;
    let mut ok = true;
    while ok && v.len() < n { match u32_(b, i) { Some((x, j)) => { v.push(x); i = j; } None => ok = false } }
    if ok { Some((v, i)) } else { None }
}

fn among(xs: &Vec<u32>, x: u32) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < xs.len() { if xs[i] == x { found = true; } i += 1; }
    found
}

fn all_among(xs: &Vec<u32>, ys: &Vec<u32>) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < xs.len() { if !among(ys, xs[i]) { ok = false; } i += 1; }
    ok
}

/// Whether the variables of `t` are among `cols`.
fn term_in<V>(t: &Term<V>, cols: &Vec<u32>) -> bool {
    match t {
        Term::Var(x) => among(cols, *x),
        Term::Const(_) => true,
        Term::App(_, ts) => terms_in(ts, cols),
    }
}

fn terms_in<V>(ts: &Terms<V>, cols: &Vec<u32>) -> bool {
    match ts {
        Terms::Nil => true,
        Terms::Cons(t, ts) => term_in(t, cols) && terms_in(ts, cols),
    }
}

/// Whether a live aggregation over `cols` can be one of definition `d`: `update_live` would panic
/// otherwise.
fn fits<V>(prog: &Program<V>, d: usize, cols: &Vec<u32>) -> bool {
    if d >= prog.defs.len() { return false; }
    match &prog.defs[d] {
        Def::Agg { args, groups, .. } => all_among(groups, cols) && terms_in(args, cols),
        _ => false,
    }
}

/// A live aggregation, for definition `d`: its source must be a table with a column for each of its
/// variables.
fn live<V: Key + Constant, R: Tuple<V>>(b: &[u8], ts: &Vec<V>, i: usize, rels: &Vec<Relation<V, R>>, prog: &Program<V>, d: usize)
    -> Option<(Live<R>, usize)>
{
    let (source, i) = match u32_(b, i) { Some(v) => v, None => return None };
    let (cols, i) = match vars(b, i) { Some(v) => v, None => return None };
    let w = match width(rels, source as usize) { Some(w) => w, None => return None };
    if w != cols.len() || !fits(prog, d, &cols) { return None; }
    let (snap, i) = match rows::<V, R>(b, ts, i, w) { Some(v) => v, None => return None };
    let (members, i) = match members::<V, R>(b, ts, i, w) { Some(v) => v, None => return None };
    let (results, i) = match results::<V, R>(b, ts, i) { Some(v) => v, None => return None };
    Some((Live { source, snap, cols, members, results }, i))
}

/// Relation `p`: `0` not a table, `1` a table.
fn relation<V: Key + Constant, R: Tuple<V>>(b: &[u8], ts: &Vec<V>, i: usize, r: &mut Relation<V, R>) -> Option<usize> {
    match byte(b, i) {
        Some((0, k)) => match r { Relation::Rows(_) => None, _ => Some(k) },
        Some((1, k)) => match r { Relation::Rows(t) => table::<V, R>(b, ts, k, t), _ => None },
        _ => None,
    }
}

fn aggregation<V: Key + Constant, R: Tuple<V>>(b: &[u8], ts: &Vec<V>, i: usize, rels: &Vec<Relation<V, R>>, prog: &Program<V>, d: usize)
    -> Option<(Option<Live<R>>, usize)>
{
    match byte(b, i) {
        Some((0, k)) => Some((None, k)),
        Some((1, k)) => match live::<V, R>(b, ts, k, rels, prog, d) { Some((l, j)) => Some((Some(l), j)), None => None },
        _ => None,
    }
}


fn engine<V: Key + Constant, R: Tuple<V>>(b: &[u8], ts: &Vec<V>, i: usize, e: &mut Engine<V, R>, prog: &Program<V>) -> Option<usize> {
    let (n, i) = match usize_(b, i) { Some(v) => v, None => return None };
    if n != e.rels.len() { return None; }
    let mut i = i;
    let mut p = 0;
    let mut ok = true;
    while ok && p < n {
        match relation::<V, R>(b, ts, i, &mut e.rels[p]) { Some(j) => { i = j; p += 1; } None => ok = false }
    }
    if !ok { return None; }
    let (dirty, i) = match bools(b, i, e.dirty.len()) { Some(v) => v, None => return None };
    let (active, i) = match bools(b, i, e.active.len()) { Some(v) => v, None => return None };
    let (fl, i) = match filled(b, i, e.filled.len()) { Some(v) => v, None => return None };
    let (timed, i) = match agenda::<V, R>(b, ts, i, &e.rels, prog.excuses.len()) { Some(v) => v, None => return None };
    let (counted, i) = match agenda::<V, R>(b, ts, i, &e.rels, prog.excuses.len()) { Some(v) => v, None => return None };
    let (len, i) = match number(b, i) { Some(v) => v, None => return None };
    e.dirty = dirty; e.active = active; e.filled = fl; e.timed = timed; e.counted = counted; e.len = len;
    let (m, i) = match usize_(b, i) { Some(v) => v, None => return None };
    // one for each definition
    if m != prog.defs.len() { return None; }
    let mut lives = Vec::new();
    let mut i = i;
    while ok && lives.len() < m {
        match aggregation::<V, R>(b, ts, i, &e.rels, prog, lives.len()) { Some((l, j)) => { lives.push(l); i = j; } None => ok = false }
    }
    if ok { e.live = lives; Some(i) } else { None }
}

/// Read the state `b` (as `save` wrote it) into `x`, an enforcer just made from the program.
/// `None`: `b` is not a state of this program; `x` must then be thrown away.
pub fn restore<V: Key + Constant, R: Tuple<V>>(x: &mut Enforcer<V, R>, b: &[u8]) -> Option<()> {
    if b.len() < 8 { return None; }
    let end = b.len() - 8;
    let mut start: u64 = 0;
    let mut k = 8;
    while k > 0 { k -= 1; start = start * 256 + b[end + k] as u64; }
    if start > end as u64 { return None; }
    let start = start as usize;
    let ts = match texts::<V>(b, start, end) { Some(v) => v, None => return None };
    let b = &b[..start];
    let (now, i) = match opt_u64(b, 0) { Some(v) => v, None => return None };
    let (received, i) = match number(b, i) { Some(v) => v, None => return None };
    let (output, i) = match number(b, i) { Some(v) => v, None => return None };
    if received > 9223372036854775807 || output > 9223372036854775807 { return None; }
    match now { Some(t) => if t > 9223372036854775807 { return None; }, None => {} }
    let i = match engine::<V, R>(b, &ts, i, &mut x.engine, &x.program) { Some(j) => j, None => return None };
    if i != start { return None; }
    x.now = now;
    x.received = received as i64;
    x.output = output as i64;
    x.next = match now { Some(t) => t, None => 0 };
    x.react = false;
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A count that `save` writes, beyond 32 bits, is read back (`added` can pass 2^32 on a long run).
    #[test]
    fn counts_beyond_32_bits() {
        for n in [0u64, 127, 128, 4294967295, 4294967296, 1 << 40, usize::MAX as u64 - 1, usize::MAX as u64] {
            let mut b = Vec::new();
            crate::save::number(&mut b, n);
            assert_eq!(number(&b, 0), Some((n, b.len())));
            assert_eq!(usize_(&b, 0), Some((n as usize, b.len())));
            let small = if n <= 4294967295 { Some((n as u32, b.len())) } else { None };
            assert_eq!(u32_(&b, 0), small);
        }
        // beyond 64 bits, and cut short
        assert_eq!(number(&[255, 255, 255, 255, 255, 255, 255, 255, 255, 2], 0), None);
        assert_eq!(number(&[128], 0), None);
    }
}
