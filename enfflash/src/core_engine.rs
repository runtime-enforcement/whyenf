/// The driver of the verified engine, `enfflash_core::engine`: it translates programs,
/// inserts the builtin events, and calls `μ` and `ν` as Algorithm 1 does.

use std::time::Instant;
use enfflash_core::coll;
use enfflash_core::engine::Note;
use enfflash_core::tool::{Funs, Named, Output, Refused, Tool};
use crate::ast::*;
use crate::output::{is_internal, EnfOutput};
use crate::functions::{agg_reduce, fits, type_name, Functions, Ty};

/// TRIAL (b): the engine's values are the core's own.
pub type EV = enfflash_core::value::Value;

/// The rows of the verified engine: shared, so that copying one costs a counter.
///
/// TRUSTED: the theorem is about the core's `value::Row` (a vector of values); the program runs `Tool<CRow>`. What must
/// hold of `CRow` for it to behave as `Row` (tested by `crow_as_row`):
/// - `make(v).cells()` is `v`, and `cells` of a row always gives the same values;
/// - `clone` gives a row with the same cells;
/// - `a == b` exactly when the cells of `a` and `b` are equal (as values: floats by their bits, strings by their bytes);
/// - equal rows have equal hashes (so that the hash sets behave as their models);
/// - `cmp` is a total order, `Equal` exactly when `==`.
/// What is proved and what is tested: the core's own comparison and copying of values and rows (`cmp`, `eq`, `clone` of
/// `value.rs`) are proved right (lean/proofs/Proof/New/Order.lean). `CRow`'s own `Hash` and `PartialEq` below, and its
/// derived `Ord` (Rust's order of vectors, over the core's `cmp` of values), are only tested, by `crow_as_row`.
#[derive(Clone, PartialOrd, Ord, Debug)]
pub struct CRow(std::rc::Rc<Vec<EV>>);

/// Equality of the cells, as `EV`'s own (floats by their bits, strings by their bytes), without going through `cmp`.
impl PartialEq for CRow {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        use enfflash_core::value::Value as V;
        std::rc::Rc::ptr_eq(&self.0, &other.0) || (self.0.len() == other.0.len()
            && self.0.iter().zip(other.0.iter()).all(|(a, b)| match (a, b) {
                (V::Int(a), V::Int(b)) => a == b,
                (V::Bool(a), V::Bool(b)) => a == b,
                (V::Float(a), V::Float(b)) => a == b,
                (V::Str(a), V::Str(b)) => a[..] == b[..],
                _ => false,
            }))
    }
}
impl Eq for CRow {}

/// A hash of the cells with one word per number (the hash of `EV`, which the translated core has, writes bytes only,
/// and FxHasher hashes each such write as a whole string). Equal rows have equal hashes.
impl std::hash::Hash for CRow {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, s: &mut H) {
        use enfflash_core::value::Value as V;
        s.write_usize(self.0.len());
        for v in self.0.iter() {
            match v {
                V::Int(i) => { s.write_u8(0); s.write_u64(*i as u64) }
                V::Bool(b) => { s.write_u8(1); s.write_u8(*b as u8) }
                V::Float(u) => { s.write_u8(2); s.write_u64(*u) }
                V::Str(b) => { s.write_u8(3); s.write(b) }
            }
        }
    }
}

impl coll::Tuple<EV> for CRow {
    #[inline]
    fn cells(&self) -> &[EV] { &self.0 }
    #[inline]
    fn make(cells: Vec<EV>) -> Self { CRow(std::rc::Rc::new(cells)) }
}

/// A value of the log for the engine, and back.
fn to_core(v: &Value) -> EV {
    match v {
        Value::Int(i) => EV::Int(*i),
        Value::Bool(b) => EV::Bool(*b),
        Value::Float(OrderedFloat(f)) => EV::Float(f.to_bits()),
        Value::Str(s) => EV::Str(std::rc::Rc::new(s.as_bytes().to_vec())),
    }
}
fn of_core(v: &EV) -> Value {
    match v {
        EV::Int(i) => Value::Int(*i),
        EV::Bool(b) => Value::Bool(*b),
        EV::Float(u) => Value::Float(OrderedFloat(f64::from_bits(*u))),
        EV::Str(s) => Value::Str(std::sync::Arc::from(std::str::from_utf8(s).unwrap_or(""))),
    }
}
fn of_cores(v: &[EV]) -> Vec<Value> { v.iter().map(of_core).collect() }

/// The order of `of_core(a)` and `of_core(b)` (the derived order of `Value`: integers, floats by `total_cmp`, strings by
/// their bytes, truth values; in this order of kinds), without making them. The core's strings are UTF-8: they come from
/// the log, the compiler or `to_core`.
#[inline]
fn order(a: &EV, b: &EV) -> std::cmp::Ordering {
    fn kind(v: &EV) -> u8 { match v { EV::Int(_) => 0, EV::Float(_) => 1, EV::Str(_) => 2, EV::Bool(_) => 3 } }
    match (a, b) {
        (EV::Int(x), EV::Int(y)) => x.cmp(y),
        (EV::Float(x), EV::Float(y)) => f64::from_bits(*x).total_cmp(&f64::from_bits(*y)),
        (EV::Str(x), EV::Str(y)) => x[..].cmp(&y[..]),
        (EV::Bool(x), EV::Bool(y)) => x.cmp(y),
        _ => kind(a).cmp(&kind(b)),
    }
}

/// The functions, by name (`tool::Funs`): the built-ins and the Python functions of `Functions`.
struct Interpretation {
    functions: Functions,
}

/// The name whose bytes the tool gives (the names of the compiler's tables, in UTF-8).
fn name_of(b: &[u8]) -> Name { Name::new(std::str::from_utf8(b).unwrap_or("")) }

impl Funs for &Interpretation {
    fn call(&self, name: &Vec<u8>, args: &Vec<EV>) -> EV {
        // the comparisons, without a lookup
        if args.len() == 2 {
            let c = match name.as_slice() {
                b"eq" => Some(0), b"neq" => Some(1), b"lt" => Some(2), b"leq" => Some(3), b"gt" => Some(4),
                b"geq" => Some(5), _ => None,
            };
            if let Some(c) = c {
                let o = order(&args[0], &args[1]);
                use std::cmp::Ordering::*;
                let b = match c { 0 => o == Equal, 1 => o != Equal, 2 => o == Less, 3 => o != Greater, 4 => o == Greater,
                                  _ => o != Less };
                return EV::Int(b as i64);
            }
        }
        to_core(&self.functions.call(name_of(name), &of_cores(args)))
    }
    fn aggregate(&self, name: &Vec<u8>, width: usize, rows: &Vec<Vec<EV>>) -> Vec<Vec<EV>> {
        let op = match name.as_slice() {
            b"SUM" => Some(AggOp::Sum), b"AVG" => Some(AggOp::Avg), b"MED" => Some(AggOp::Med), b"CNT" => Some(AggOp::Cnt),
            b"MIN" => Some(AggOp::Min), b"MAX" => Some(AggOp::Max), b"STD" => Some(AggOp::Std), _ => None,
        };
        match op {
            Some(op) => {
                let vals: Vec<Value> = rows.iter().map(|r| of_core(&r[0])).collect();
                agg_reduce(op, &vals).into_iter().map(|v| vec![to_core(&v)]).collect()
            }
            None => {
                let rows: Vec<Vec<Value>> = rows.iter().map(|r| of_cores(r)).collect();
                self.functions.call_table(name_of(name), &rows, width).iter().map(|r| r.iter().map(to_core).collect()).collect()
            }
        }
    }
}


/// The reading of the whole number `i`, the argument `k` of the event `name` (with the mask `odd`), where the signature declares a
/// string (the one place for this rule): its usual text, if the event is read (`read`); an error if
/// it is written with a leading zero or as `-0`, whose text would not be the one in the log.
fn string_of_int(name: &str, odd: u64, k: usize, i: i64, read: bool) -> Result<Option<Value>, String> {
    // bit 63 stands for all the arguments from 64 on
    if k >= 63 && odd >> 63 != 0 {
        return Err(format!("an argument of {} from the 64th on is a number written with a leading zero or as -0, \
                            where the signature declares string at place {}; write it in quotes", name, k + 1));
    }
    if odd & (1 << k.min(63)) != 0 {
        return Err(format!("the argument {} of {} is a number written with a leading zero or as -0, where the \
                            signature declares string; write it in quotes", k + 1, name));
    }
    Ok(if read { Some(Value::Str(decimal(i))) } else { None })
}

/// The decimal text of `i`, in one allocation.
fn decimal(i: i64) -> std::sync::Arc<str> {
    let mut buf = [0u8; 20];
    let mut k = buf.len();
    let mut n = i.unsigned_abs();
    loop {
        k -= 1;
        buf[k] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 { break; }
    }
    if i < 0 { k -= 1; buf[k] = b'-'; }
    // ASCII digits and '-'
    std::sync::Arc::from(std::str::from_utf8(&buf[k..]).unwrap_or(""))
}

pub struct CoreEngine {
    /// `None` only after `feed` or `restore` has refused (the driver then stops).
    enforcer: Option<Tool<CRow>>,
    functions: Interpretation,
    names: Vec<Name>,
    /// For `--label`: the number of each name.
    numbers: rustc_hash::FxHashMap<Name, u32>,
    /// The types of the events of the signature, and whether the program reads each (otherwise
    /// nothing sees its values: they are checked, not converted). Few: a list is faster than a map.
    event_types: Vec<(Name, Vec<Ty>, bool)>,
    start: Instant,
    /// With `--label`: the labels of the rules, and of the effects so far.
    labels: Option<crate::labels::Labels>,
}

impl CoreEngine {
    /// The engine for the program that the compiler in Lean gives (`lean_ffi`).
    /// `label`: work out the labels of the actions (`--label`); the engine must keep notes (`compile`'s `log`).
    pub fn from_compiled(c: crate::lean_ffi::Compiled, label: bool) -> CoreEngine {
        let labels = if label { Some(crate::labels::Labels::new(c.labels, &c.enforcer.enforcer().program)) } else { None };
        CoreEngine {
            labels,
            event_types: c.event_types.into_iter().map(|(n, (ts, used))| (n, ts, used)).collect(),
            numbers: c.names.iter().enumerate().map(|(i, n)| (*n, i as u32)).collect(),
            enforcer: Some(c.enforcer), names: c.names,
            functions: Interpretation { functions: Functions::new(&c.python, c.fun_types, c.columns, &c.calls) },
            start: Instant::now(),
        }
    }

    /// `--verbose`: what the program has, once.
    pub fn print_program(&self) {
        let p = &self.tool().enforcer().program;
        let rules: usize = p.sections.iter().map(|s| s.rules.len()).sum();
        eprintln!("[enfflash] Loaded program: {} relations, {} definitions, {} sections, {} rules",
                  self.names.len(), p.defs.len(), p.sections.len(), rules);
    }

    /// `--verbose`: the size of each table and the obligations pending.
    pub fn print_stats(&self, ts: u64, nanos: Option<u64>) {
        if let Some(n) = nanos { eprintln!("── Timing @{}: total {:.1?}", ts, std::time::Duration::from_nanos(n)); }
        eprintln!("=== Engine state at timestamp {} ===", ts);
        eprintln!("Tables:");
        for (p, n) in self.tool().enforcer().engine.sizes().iter().enumerate() {
            if let Some(n) = n { if !is_internal(self.names[p]) || n > &0 { eprintln!("  {}: {} rows", self.names[p], n); } }
        }
        let (timed, counted) = self.tool().enforcer().engine.pending();
        eprintln!("Pending obligations: {} by time, {} by time-point", timed, counted);
        eprintln!("===============================");
    }

    /// `--state`: the state, if the steps of the last time-point are all done. It takes the engine,
    /// which `save` changes: nothing goes on with it.
    pub fn save(self) -> Option<Vec<u8>> { self.enforcer.and_then(|t| t.save()) }

    /// `--state`: read the state `b` into this engine, just made; false if it cannot be one of the program.
    pub fn restore(&mut self, b: &[u8]) -> bool {
        match self.enforcer.take().and_then(|t| t.restore(&b.to_vec())) { Some(t) => { self.enforcer = Some(t); true } None => false }
    }

    fn tool(&self) -> &Tool<CRow> { self.enforcer.as_ref().expect("the tool has refused") }

    /// `--state`: why the Python functions keep data of their own, if they do.
    pub fn own_state(&self) -> Option<String> { self.functions.functions.own_state() }

    /// Whether the steps of the last time-point are all done (for `--state`).
    pub fn idle(&self) -> bool { self.tool().enforcer().idle() }

    /// The output `o`; `notes`: those of its step, and `len`: the number of time-points after it (`--label`).
    fn output(&mut self, o: Output, notes: &[Note<EV, CRow>], len: u64) -> EnfOutput {
        let (time, proactive, inserted, o_cause, o_suppress) = o;
        // `--label`: the notes are those of this step after a reaction or an inserted time-point only
        if let Some(l) = &mut self.labels {
            let enf = self.enforcer.as_ref().expect("the tool has refused").enforcer();
            l.read(&enf.program, notes, time, proactive, !proactive || inserted, len);
        }
        let labels = &self.labels;
        let numbers = &self.numbers;
        let event = |cause: bool| move |(n, r): (Vec<u8>, Vec<EV>)| {
            let name = name_of(&n);
            let ls = labels.as_ref().map(|l| l.of(cause, numbers[&name], &CRow(std::rc::Rc::new(r.clone()))));
            (EventInstance { name, args: r.iter().map(of_core).collect(), odd: 0 }, ls)
        };
        let mut cause: Vec<_> = o_cause.into_iter().map(event(true)).collect();
        let mut suppress: Vec<_> = o_suppress.into_iter().map(event(false)).collect();
        // The rows are in no particular order.
        cause.sort_by(|(a, _), (b, _)| (a.name.as_str(), &a.args).cmp(&(b.name.as_str(), &b.args)));
        suppress.sort_by(|(a, _), (b, _)| (a.name.as_str(), &a.args).cmp(&(b.name.as_str(), &b.args)));
        let labels = if self.labels.is_some() {
            Some((cause.iter().map(|(_, l)| l.clone().unwrap_or_default()).collect(),
                  suppress.iter().map(|(_, l)| l.clone().unwrap_or_default()).collect()))
        } else { None };
        let dur_nanos = if proactive { None } else { Some(self.start.elapsed().as_nanos() as u64) };
        EnfOutput { ts: time, proactive, inserted, cause: cause.into_iter().map(|(e, _)| e).collect(),
                    suppress: suppress.into_iter().map(|(e, _)| e).collect(), dur_nanos,
                    latency_micros: self.start.elapsed().as_micros() as u64, labels }
    }

    fn refusal(types: &[(Name, Vec<Ty>, bool)], tp: Option<&TimePoint>, (code, i): Refused) -> String {
        let at = |i: usize| tp.map(|t| &t.events[i]);
        match code {
            0 => match at(i) {
                Some(e) => format!("the event {} has {} argument(s), but the signature declares {}", e.name, e.args.len(),
                                   match e.name.as_str() {
                                       "tp" | "ts" => 1,  // the built-in events
                                       _ => types.iter().find(|(n, _, _)| *n == e.name).map_or(0, |(_, ts, _)| ts.len()),
                                   }),
                None => "an event has another number of arguments than the signature declares".into(),
            },
            1 => format!("{} is not an event of the signature, but a name that the program uses inside",
                         at(i).map_or(Name::new("?"), |e| e.name)),
            2 => "beyond the limits of 2^63 time units, time-points or outputs".into(),
            _ => "internal error: a time-point is still in progress".into(),
        }
    }

    /// The time-point `tp`: each output is given to `emit` as soon as it is made, so that what
    /// was done before an error is kept. On an error in the time-point's events, nothing is done.
    pub fn process_one(&mut self, tp: &mut TimePoint, emit: &mut dyn FnMut(EnfOutput)) -> Result<(), String> {
        self.start = Instant::now();
        // The arguments as the signature declares them, before `begin`: a whole number is read as a
        // float or a string where one is declared (exactly: within 2^53, and in its usual spelling);
        // another type is refused.
        for e in tp.events.iter_mut() {
            if let Some((_, ts, read)) = self.event_types.iter().find(|(n, _, _)| *n == e.name) {
                let read = *read;
                if ts.len() != e.args.len() { continue; }  // refused by `begin`
                let (odd, name) = (e.odd, e.name);
                for (k, (v, t)) in e.args.iter_mut().zip(ts).enumerate() {
                    if let Value::Int(i) = v {
                        match t {
                            Ty::Str => { if let Some(x) = string_of_int(name.as_str(), odd, k, *i, read)? { *v = x; } continue; }
                            Ty::Float if i.unsigned_abs() > 1 << 53 => return Err(format!(
                                "the argument {} of {} is the integer {}, which is not exact as a float \
                                 (beyond 2^53), where the signature declares float", k + 1, e.name, i)),
                            Ty::Float => { if read { *v = Value::Float(OrderedFloat(*i as f64)); } continue; }
                            _ => {}
                        }
                    }
                    if fits(v, *t) == Some(false) {
                        let an = if type_name(v) == "int" { "an" } else { "a" };
                        return Err(format!("the argument {} of {} is {} {}, but the signature declares {}",
                                           k + 1, e.name, an, type_name(v), t.name()));
                    }
                }
            }
        }
        let evs: Vec<Named> = tp.events.iter().map(|e| (e.name.as_str().as_bytes().to_vec(), e.args.iter().map(to_core).collect())).collect();
        let tool = self.enforcer.take().expect("the tool has refused");
        let from = tool.now();
        let Some((tool, inserted, cause, suppress)) = tool.feed(&self.functions, tp.timestamp, evs) else {
            return Err(Self::refusal(&self.event_types, Some(tp), self.why(tp)));
        };
        let now = tool.now().unwrap_or(tp.timestamp);
        self.enforcer = Some(tool);
        // The steps, in order: one at each time unit from the last time to this one (excluded), inserting a
        // time-point or not, then the reaction (none for `tick()` alone). Printed only now that the entry is
        // taken: what is printed is what the theorem is about.
        let tick = tp.events.len() == 1 && tp.events[0].name.as_str() == "tick";
        let ran = inserted.len() as u64 + if tick { 0 } else { 1 };
        let (notes, len) = match &self.labels {
            Some(_) => {
                let tool = self.enforcer.as_mut().expect("the tool has refused");
                let len = tool.enforcer().engine.len();
                (tool.take_notes(), len)
            }
            None => (Vec::new(), 0),
        };
        // the notes of each step: after its marker, up to the next
        let mut marks = notes.iter().enumerate().filter(|(_, n)| matches!(n, Note::Step(..))).map(|(i, _)| i).collect::<Vec<_>>();
        marks.push(notes.len());
        let mut step = 0;
        let seg = |step: usize| -> std::ops::Range<usize> {
            if step + 1 < marks.len() { marks[step] + 1..marks[step + 1] } else { 0..0 }
        };
        let mut done = 0u64;
        let mut inserted = inserted.into_iter().peekable();
        for t in from.unwrap_or(now)..now {
            let o = match inserted.peek() {
                Some((u, _)) if *u == t => {
                    let (_, c) = inserted.next().unwrap();
                    done += 1;
                    (t, true, true, c, Vec::new())
                }
                _ => (t, true, false, Vec::new(), Vec::new()),
            };
            let r = seg(step);
            step += 1;
            let o = self.output(o, &notes[r], len.saturating_sub(ran - done));
            emit(o);
        }
        if !tick {
            let r = seg(step);
            let o = self.output((now, false, false, cause, suppress), &notes[r], len);
            emit(o);
        }
        Ok(())
    }

    /// Why `feed` refused the entry `tp`, as `Refused` says (for the message only).
    fn why(&self, tp: &TimePoint) -> Refused {
        for (i, e) in tp.events.iter().enumerate() {
            match e.name.as_str() {
                "tp" | "ts" => if e.args.len() != 1 { return (0, i); },
                "tick" => if !e.args.is_empty() { return (0, i); },
                _ => match self.event_types.iter().find(|(n, _, _)| *n == e.name) {
                    Some((_, ts, _)) => if ts.len() != e.args.len() { return (0, i); },
                    None => if self.numbers.contains_key(&e.name) { return (1, i); },
                },
            }
        }
        (2, 0)
    }

    /// After a finite log: the proactive steps until the last deadline, each given to `emit`.
    pub fn finish(&mut self, emit: &mut dyn FnMut(EnfOutput)) -> Result<(), String> {
        self.start = Instant::now();
        loop {
            let tool = self.enforcer.as_mut().expect("the tool has refused");
            let Some(o) = tool.finish_step(&&self.functions).map_err(|r| Self::refusal(&self.event_types, None, r))? else { break };
            // the notes of this step: after the last marker
            // the notes of this step (after its marker): those since the last call
            let (notes, len) = match &self.labels {
                Some(_) => {
                    let len = tool.enforcer().engine.len();
                    let mut ns = tool.take_notes();
                    if !ns.is_empty() { ns.remove(0); }
                    (ns, len)
                }
                None => (Vec::new(), 0),
            };
            let o = self.output(o, &notes, len);
            emit(o);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    /// `order` is the order of the values that `of_core` makes.
    #[test]
    fn cmp_order() {
        let f = |x: f64| EV::Float(x.to_bits());
        let s = |x: &str| EV::Str(std::rc::Rc::new(x.as_bytes().to_vec()));
        let vs = vec![EV::Int(-3), EV::Int(0), EV::Int(7), f(-0.0), f(0.0), f(-1.5), f(2.5), f(f64::NAN), f(-f64::NAN),
                      f(f64::INFINITY), f(f64::NEG_INFINITY), s(""), s("a"), s("ab"), s("b"), s("é"), s("z"),
                      EV::Bool(false), EV::Bool(true)];
        for a in &vs { for b in &vs { assert_eq!(order(a, b), of_core(a).cmp(&of_core(b))); } }
    }

    /// `CRow` behaves as the core's `Row` (see `CRow`): a few hundred rows of values with -0.0, NaN, strings and truth values.
    #[test]
    fn crow_as_row() {
        use enfflash_core::coll::Tuple;
        use std::hash::{BuildHasher, Hash, Hasher};
        let f = |x: f64| EV::Float(x.to_bits());
        let s = |x: &str| EV::Str(std::rc::Rc::new(x.as_bytes().to_vec()));
        let pool = vec![EV::Int(0), EV::Int(-1), EV::Int(i64::MAX), f(0.0), f(-0.0), f(f64::NAN), f(-f64::NAN), f(1.5),
                        s(""), s("a"), s("é"), EV::Bool(false), EV::Bool(true)];
        let mut cells: Vec<Vec<EV>> = vec![vec![]];
        for a in &pool { cells.push(vec![a.clone()]); for b in &pool { cells.push(vec![a.clone(), b.clone()]); } }
        let rows: Vec<CRow> = cells.iter().map(|c| CRow::make(c.clone())).collect();
        assert!(rows.len() > 150);
        let h = |r: &CRow| { let mut x = rustc_hash::FxBuildHasher.build_hasher(); r.hash(&mut x); x.finish() };
        let same = |a: &[EV], b: &[EV]| a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x == y);
        for (r, c) in rows.iter().zip(&cells) {
            assert!(same(r.cells(), c));
            let r2 = r.clone();
            assert!(same(r2.cells(), r.cells()) && r2 == *r && h(&r2) == h(r));
        }
        for (a, ca) in rows.iter().zip(&cells) { for (b, cb) in rows.iter().zip(&cells) {
            let b2 = CRow::make(cb.clone());
            assert_eq!(*a == b2, same(ca, cb));
            if *a == b2 { assert_eq!(h(a), h(&b2)); }
            assert_eq!(a.cmp(&b2) == std::cmp::Ordering::Equal, *a == b2);
            assert_eq!(a.cmp(&b2), b2.cmp(a).reverse());
        } }
    }
}
