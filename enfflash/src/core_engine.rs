/// The driver of the verified engine, `enfflash_core::engine`: it translates programs,
/// inserts the builtin events, and calls `μ` and `ν` as Algorithm 1 does.

use std::time::Instant;
use enfflash_core::coll;
use enfflash_core::enforcer::{Enforcer, Event, Out, Refusal};
use crate::ast::*;
use crate::output::{is_internal, EnfOutput};
use crate::functions::{agg_reduce, fits, type_name, Functions, Ty};

/// The rows of the verified engine: shared, so that copying one costs a counter.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct CRow(std::rc::Rc<Row>);

impl coll::Tuple<Value> for CRow {
    #[inline]
    fn cells(&self) -> &[Value] { &self.0 }
    #[inline]
    fn make(cells: Vec<Value>) -> Self { CRow(std::rc::Rc::new(Row::from_vec(cells))) }
}

/// What the numbers of functions, tests and aggregation operators stand for.
struct Interpretation {
    functions: Functions,
    /// With their numbers of arguments.
    calls: Vec<(Name, usize)>,
    tests: Vec<CmpOp>,
    operators: Vec<Operator>,
    /// The number of columns that each operator gives.
    widths: Vec<usize>,
}

pub enum Operator { Builtin(AggOp), Python(Name) }

impl coll::Functions<Value> for Interpretation {
    fn call(&self, f: u32, args: &Vec<Value>) -> Option<Value> {
        let (name, arity) = self.calls[f as usize];
        if args.len() != arity { return None; }
        Some(self.functions.call(name, args))
    }
    fn check(&self, f: u32, args: &Vec<Value>) -> bool {
        let [l, r] = &args[..] else { return false };
        match self.tests[f as usize] {
            CmpOp::Eq => l == r,
            CmpOp::Neq => l != r,
            CmpOp::Lt => l < r,
            CmpOp::Le => l <= r,
            CmpOp::Gt => l > r,
            CmpOp::Ge => l >= r,
        }
    }
    fn aggregate(&self, f: u32, rows: &Vec<Vec<Value>>) -> Vec<Vec<Value>> {
        match &self.operators[f as usize] {
            Operator::Python(name) => self.functions.call_table(*name, rows, self.widths[f as usize]),
            Operator::Builtin(op) => {
                let vals: Vec<Value> = rows.iter().map(|r| r[0].clone()).collect();
                agg_reduce(*op, &vals).into_iter().map(|v| vec![v]).collect()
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
    enforcer: Enforcer<Value, CRow>,
    functions: Interpretation,
    names: Vec<Name>,
    /// The types of the events of the signature, and whether the program reads each (otherwise
    /// nothing sees its values: they are checked, not converted). Few: a list is faster than a map.
    event_types: Vec<(Name, Vec<Ty>, bool)>,
    start: Instant,
    /// With `--label`: the labels of the rules, and of the effects so far.
    labels: Option<crate::labels::Labels>,
}

/// An event of the log for the verified loop: its name's bytes, and its row (trusted: the row's
/// cells are the event's arguments).
impl Event<CRow> for EventInstance {
    #[inline]
    fn name(&self) -> &[u8] { self.name.as_str().as_bytes() }
    #[inline]
    fn row(&self) -> CRow { CRow(std::rc::Rc::new(self.args.clone())) }
}

impl CoreEngine {
    /// The engine for the program that the compiler in Lean gives (`lean_ffi`).
    /// `label`: work out the labels of the actions (`--label`); the engine must keep notes (`compile`'s `log`).
    pub fn from_compiled(c: crate::lean_ffi::Compiled, label: bool) -> CoreEngine {
        let labels = if label { Some(crate::labels::Labels::new(c.labels, &c.enforcer.program)) } else { None };
        CoreEngine {
            labels,
            event_types: c.event_types.into_iter().map(|(n, (ts, used))| (n, ts, used)).collect(),
            enforcer: c.enforcer, names: c.names,
            functions: Interpretation { functions: Functions::new(&c.python, c.fun_types, c.columns, &c.calls), calls: c.calls,
                                        tests: c.tests, operators: c.operators, widths: c.widths },
            start: Instant::now(),
        }
    }

    /// `--verbose`: what the program has, once.
    pub fn print_program(&self) {
        let p = &self.enforcer.program;
        let rules: usize = p.sections.iter().map(|s| s.rules.len()).sum();
        eprintln!("[enfflash] Loaded program: {} relations, {} definitions, {} sections, {} rules",
                  self.names.len(), p.defs.len(), p.sections.len(), rules);
    }

    /// `--verbose`: the size of each table and the obligations pending.
    pub fn print_stats(&self, ts: u64, nanos: Option<u64>) {
        if let Some(n) = nanos { eprintln!("── Timing @{}: total {:.1?}", ts, std::time::Duration::from_nanos(n)); }
        eprintln!("=== Engine state at timestamp {} ===", ts);
        eprintln!("Tables:");
        for (p, n) in self.enforcer.engine.sizes().iter().enumerate() {
            if let Some(n) = n { if !is_internal(self.names[p]) || n > &0 { eprintln!("  {}: {} rows", self.names[p], n); } }
        }
        let (timed, counted) = self.enforcer.engine.pending();
        eprintln!("Pending obligations: {} by time, {} by time-point", timed, counted);
        eprintln!("===============================");
    }

    /// `--state`: the state, if the steps of the last time-point are all done. It takes the engine,
    /// which `save` changes: nothing goes on with it.
    pub fn save(self) -> Option<Vec<u8>> { enfflash_core::save::save(self.enforcer) }

    /// `--state`: read the state `b` into this engine, just made; false if it cannot be one of the program.
    pub fn restore(&mut self, b: &[u8]) -> bool { enfflash_core::restore::restore(&mut self.enforcer, b).is_some() }

    /// `--state`: why the Python functions keep data of their own, if they do.
    pub fn own_state(&self) -> Option<String> { self.functions.functions.own_state() }

    /// Whether the steps of the last time-point are all done (for `--state`).
    pub fn idle(&self) -> bool { self.enforcer.idle() }

    fn output(&mut self, o: Out<CRow>) -> EnfOutput {
        // `--label`: the notes are those of this step after a reaction or an inserted time-point only
        if let Some(l) = &mut self.labels {
            let notes = self.enforcer.engine.notes().map(|n| n.as_slice()).unwrap_or(&[]);
            l.read(&self.enforcer.program, notes, o.time, o.proactive, !o.proactive || o.inserted,
                   self.enforcer.engine.len());
        }
        let labels = &self.labels;
        let names = &self.names;
        let event = |cause: bool| move |(p, r): (u32, CRow)| {
            let ls = labels.as_ref().map(|l| l.of(cause, p, &r));
            (EventInstance { name: names[p as usize], args: (*r.0).clone(), odd: 0 }, ls)
        };
        let mut cause: Vec<_> = o.cause.into_iter().map(event(true)).collect();
        let mut suppress: Vec<_> = o.suppress.into_iter().map(event(false)).collect();
        // The rows are in no particular order.
        cause.sort_by(|(a, _), (b, _)| (a.name.as_str(), &a.args).cmp(&(b.name.as_str(), &b.args)));
        suppress.sort_by(|(a, _), (b, _)| (a.name.as_str(), &a.args).cmp(&(b.name.as_str(), &b.args)));
        let labels = if self.labels.is_some() {
            Some((cause.iter().map(|(_, l)| l.clone().unwrap_or_default()).collect(),
                  suppress.iter().map(|(_, l)| l.clone().unwrap_or_default()).collect()))
        } else { None };
        let dur_nanos = if o.proactive { None } else { Some(self.start.elapsed().as_nanos() as u64) };
        EnfOutput { ts: o.time, proactive: o.proactive, cause: cause.into_iter().map(|(e, _)| e).collect(),
                    suppress: suppress.into_iter().map(|(e, _)| e).collect(), dur_nanos,
                    latency_micros: self.start.elapsed().as_micros() as u64, labels }
    }

    fn refusal(tp: Option<&TimePoint>, r: Refusal) -> String {
        match r {
            Refusal::Arity(i, n, k) => format!("the event {} has {} argument(s), but the signature declares {}",
                                               tp.map_or(Name::new("?"), |t| t.events[i].name), n, k),
            Refusal::Internal(i) => format!("{} is not an event of the signature, but a name that the program uses inside",
                                            tp.map_or(Name::new("?"), |t| t.events[i].name)),
            Refusal::Overflow => "beyond the limits of 2^63 time units, time-points or outputs".into(),
            Refusal::Pending => "internal error: a time-point is still in progress".into(),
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
        self.enforcer.begin(tp.timestamp, &tp.events).map_err(|r| Self::refusal(Some(tp), r))?;
        while let Some(o) = self.enforcer.step(&self.functions).map_err(|r| Self::refusal(None, r))? {
            let o = self.output(o);
            emit(o);
        }
        Ok(())
    }

    /// After a finite log: the proactive steps until the last deadline, each given to `emit`.
    pub fn finish(&mut self, emit: &mut dyn FnMut(EnfOutput)) -> Result<(), String> {
        self.start = Instant::now();
        while let Some(o) = self.enforcer.finish_step(&self.functions).map_err(|r| Self::refusal(None, r))? {
            let o = self.output(o);
            emit(o);
        }
        Ok(())
    }
}
