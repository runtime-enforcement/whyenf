//! **The tool at its interface** (DRAFT, interface plan step 1): the enforcer made from the compiler's two blocks of
//! bytes, the log entries taken with their events by name, the outputs given with their events by name, the
//! user's functions called by name, and the state as bytes. `lean/trusted` names only this module's functions
//! and its two traits, never the enforcer's types: the state of a `Tool` is not shown.
//!
//! Written in the shape that Aeneas translates (loops, no iterators or closures).

use crate::coll::{dup, Functions, Key, Tuple};
use crate::enforcer::{Enforcer, Event, Out, Refusal};
use crate::load::{self, AggOp, Cmp, Operator, Tables};
use crate::save;
use crate::value::Value;

/// The functions that the tool calls, the user's and the built-in ones (comparisons too: `eq`, `neq`, `lt`, `leq`,
/// `gt`, `geq`, which give `1` where they hold), by name.
pub trait Funs {
    /// The function `name` on `args` (of the number of arguments that the program gives it).
    fn call(&self, name: &Vec<u8>, args: &Vec<Value>) -> Value;
    /// The aggregation `name` (`SUM`, `AVG`, `MED`, `CNT`, `MIN`, `MAX`, `STD`, or a Python table function) of the
    /// rows, giving rows of `width` columns.
    fn aggregate(&self, name: &Vec<u8>, width: usize, rows: &Vec<Vec<Value>>) -> Vec<Vec<Value>>;
}


/// An event by name, with its arguments.
pub type Named = (Vec<u8>, Vec<Value>);

/// An output: its time, whether it is proactive, whether it is a time-point (always for a reactive one), and the
/// events to cause and to suppress. The events come in no particular order.
pub type Output = (u64, bool, bool, Vec<Named>, Vec<Named>);

/// An event of an entry, inside: its name, and its row.
struct Entered<R>(Vec<u8>, R);

impl<R: Key> Event<R> for Entered<R> {
    fn name(&self) -> &[u8] { &self.0 }
    fn row(&self) -> R { dup(&self.1) }
}

/// Why `begin` or `step` refuses, as a code, with the place of the event in the entry for the first two:
/// `0` the event has another number of arguments than the signature declares, `1` its name is one that the
/// program uses inside, `2` a time, a number of entries or of outputs beyond `2^63`, `3` `begin` while the
/// steps of the last entry are not all done.
pub type Refused = (u8, usize);

fn refused(r: Refusal) -> Refused {
    match r {
        Refusal::Arity(i, _, _) => (0, i),
        Refusal::Internal(i) => (1, i),
        Refusal::Overflow => (2, 0),
        Refusal::Pending => (3, 0),
    }
}

/// The enforcer, and what the numbers of its program stand for. `R`: the rows (`value::Row` in the theorems; the
/// driver shares its rows, and is trusted to treat them as `Row`).
pub struct Tool<R> {
    enf: Enforcer<Value, R>,
    tables: Tables,
    names: Names,
}

/// The engine's functions by number, as calls of `F` by name (`tables`).
struct ByName<'a, F> {
    funs: &'a F,
    tables: Tables,
    names: Names,
}

fn word(bs: &[u8]) -> Vec<u8> {
    let mut v = Vec::new();
    let mut i = 0;
    while i < bs.len() { v.push(bs[i]); i += 1; }
    v
}

fn cmp_name(c: &Cmp) -> Vec<u8> {
    match c {
        Cmp::Eq => word(&[101, 113]), Cmp::Neq => word(&[110, 101, 113]), Cmp::Lt => word(&[108, 116]),
        Cmp::Le => word(&[108, 101, 113]), Cmp::Gt => word(&[103, 116]), Cmp::Ge => word(&[103, 101, 113]),
    }
}

fn agg_name(a: &AggOp) -> Vec<u8> {
    match a {
        AggOp::Sum => word(&[83, 85, 77]), AggOp::Avg => word(&[65, 86, 71]), AggOp::Med => word(&[77, 69, 68]),
        AggOp::Cnt => word(&[67, 78, 84]), AggOp::Min => word(&[77, 73, 78]), AggOp::Max => word(&[77, 65, 88]),
        AggOp::Std => word(&[83, 84, 68]),
    }
}

/// The names of the tests and of the operators, by number.
fn names_of(t: &Tables) -> Names {
    let mut tests = Vec::new();
    let mut i = 0;
    while i < t.tests.len() { tests.push(cmp_name(&t.tests[i])); i += 1; }
    let mut ops = Vec::new();
    let mut i = 0;
    while i < t.operators.len() {
        match &t.operators[i].0 { Operator::Builtin(a) => ops.push(agg_name(a)), Operator::Python(n) => ops.push(word(n)) }
        i += 1;
    }
    Names { tests, ops }
}

struct Names {
    tests: Vec<Vec<u8>>,
    ops: Vec<Vec<u8>>,
}

impl<'a, F: Funs> Functions<Value> for ByName<'a, F> {
    fn call(&self, f: u32, args: &Vec<Value>) -> Option<Value> {
        let (name, arity) = &self.tables.calls[f as usize];
        if args.len() != *arity { return None; }
        Some(self.funs.call(name, args))
    }
    fn check(&self, f: u32, args: &Vec<Value>) -> bool {
        if args.len() != 2 { return false; }
        match self.funs.call(&self.names.tests[f as usize], args) { Value::Int(1) => true, _ => false }
    }
    fn aggregate(&self, f: u32, rows: &Vec<Vec<Value>>) -> Vec<Vec<Value>> {
        let (_, _, width) = &self.tables.operators[f as usize];
        let w = *width;
        of_width(self.funs.aggregate(&self.names.ops[f as usize], w, rows), w)
    }
}

/// The rows of `w` values of `rows`: the others match nothing (as in `sat`).
fn of_width(rows: Vec<Vec<Value>>, w: usize) -> Vec<Vec<Value>> {
    let mut rows = rows;
    let mut kept = Vec::new();
    let mut i = 0;
    while i < rows.len() {
        let r = std::mem::replace(&mut rows[i], Vec::new());
        if r.len() == w { kept.push(r); }
        i += 1;
    }
    kept
}

fn no_tables() -> Tables {
    Tables { names: Vec::new(), calls: Vec::new(), tests: Vec::new(), operators: Vec::new(), tp: false, ts: false,
             out_tp: false, declared: Vec::new() }
}

fn copy(s: &[u8]) -> Vec<u8> {
    let mut v = Vec::new();
    let mut i = 0;
    while i < s.len() { v.push(s[i]); i += 1; }
    v
}

fn cells<R: Tuple<Value>>(r: &R) -> Vec<Value> {
    let c = r.cells();
    let mut v = Vec::new();
    let mut i = 0;
    while i < c.len() { v.push(dup(&c[i])); i += 1; }
    v
}

/// The commands `xs` by name, with their arguments.
fn named<R: Tuple<Value>>(names: &Vec<Vec<u8>>, xs: &Vec<(u32, R)>) -> Vec<Named> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < xs.len() { out.push((copy(&names[xs[i].0 as usize]), cells(&xs[i].1))); i += 1; }
    out
}

impl<R: Tuple<Value>> Tool<R> {
    /// The tool for the compiler's two blocks: the program and the tables. `log`: the engine keeps notes of
    /// which rules apply (`--label`); the outputs are the same either way. `None` if the blocks cannot be read.
    pub fn start(p: &(Vec<u8>, Vec<u8>), log: bool) -> Option<Tool<R>> {
        let (program, tables) = p;
        let t = match load::tables(tables) { Some(t) => t, None => return None };
        let (prog, engine) = match load::program::<Value, R>(program) { Some(x) => x, None => return None };
        let enf = Enforcer::new(prog, engine, &t, log);
        let names = names_of(&t);
        Some(Tool { enf, tables: t, names })
    }

    /// Take the log entry at `ts` with the events `evs`; then `step` until it gives `None`. Refused, with nothing
    /// changed, as `Refused` says.
    fn begin(&mut self, ts: u64, evs: Vec<Named>) -> Result<(), Refused> {
        let mut evs = evs;
        let mut entered = Vec::new();
        let mut i = 0;
        while i < evs.len() {
            let name = std::mem::replace(&mut evs[i].0, Vec::new());
            let args = std::mem::replace(&mut evs[i].1, Vec::new());
            entered.push(Entered(name, R::make(args)));
            i += 1;
        }
        match self.enf.begin(ts, &entered) { Ok(()) => Ok(()), Err(r) => Err(refused(r)) }
    }

    /// The next output of the entry that `begin` took; `None` when the entry is done.
    fn step<F: Funs>(&mut self, funs: &F) -> Result<Option<Output>, Refused> {
        let tables = std::mem::replace(&mut self.tables, no_tables());
        let names = std::mem::replace(&mut self.names, Names { tests: Vec::new(), ops: Vec::new() });
        let by = ByName { funs, tables, names };
        let r = self.enf.step(&by);
        self.tables = by.tables;
        self.names = by.names;
        match r {
            Err(r) => Err(refused(r)),
            Ok(None) => Ok(None),
            Ok(Some(o)) => Ok(Some(self.output(o))),
        }
    }

    fn output(&self, o: Out<R>) -> Output {
        let Out { time, proactive, inserted, cause, suppress } = o;
        (time, proactive, inserted, named(&self.enf.names, &cause), named(&self.enf.names, &suppress))
    }

    /// Take the log entry at `time` with the events `events`, and do all its steps: first the proactive ones, of
    /// which it gives the time-points that it inserts (their times and the events caused there), then the reaction,
    /// whose events to cause and to suppress it gives (none for `tick()` alone). `None`: the entry is refused.
    pub fn feed<F: Funs>(self, funs: F, time: u64, events: Vec<Named>)
        -> Option<(Tool<R>, Vec<(u64, Vec<Named>)>, Vec<Named>, Vec<Named>)> {
        let mut t = self;
        let mut out = Vec::new();
        match t.begin(time, events) { Ok(()) => {}, Err(_) => return None }
        loop {
            match t.step(&funs) {
                Err(_) => return None,
                Ok(None) => return Some((t, out, Vec::new(), Vec::new())),
                Ok(Some((time, proactive, inserted, cause, suppress))) => {
                    if !proactive { return Some((t, out, cause, suppress)); }
                    if inserted { out.push((time, cause)); }
                }
            }
        }
    }

    /// Read the state `state` (as `save` wrote it) into this tool, just started. `None`: it is not a state of this
    /// program.
    pub fn restore(self, state: &Vec<u8>) -> Option<Tool<R>> {
        let mut t = self;
        match crate::restore::restore(&mut t.enf, state) { Some(()) => Some(t), None => None }
    }
}

impl<R: Tuple<Value>> Tool<R> {
    /// The state, if the steps of the last entry are all done; `None` otherwise. It takes the tool: nothing goes on
    /// with it.
    pub fn save(self) -> Option<Vec<u8>> { save::save(self.enf) }
}

/// Not translated, and named by no theorem: what the driver prints besides the outputs (`--verbose`, `--label`,
/// `--state`), and the steps after a finite log.
#[cfg(feature = "runtime")]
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
