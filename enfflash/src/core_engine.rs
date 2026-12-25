/// The driver of the verified engine, `enfflash_core::engine`: it translates programs,
/// inserts the builtin events, and calls `μ` and `ν` as Algorithm 1 does.

use std::time::Instant;
use enfflash_core::coll;
use enfflash_core::enforcer::{Enforcer, Event, Out, Refusal};
use crate::ast::*;
use crate::output::{is_internal, EnfOutput};
use crate::functions::{agg_reduce, Functions};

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
            Operator::Python(name) => self.functions.call_table(*name, rows),
            Operator::Builtin(op) => {
                let vals: Vec<Value> = rows.iter().map(|r| r[0].clone()).collect();
                agg_reduce(*op, &vals).into_iter().map(|v| vec![v]).collect()
            }
        }
    }
}


pub struct CoreEngine {
    enforcer: Enforcer<Value, CRow>,
    functions: Interpretation,
    names: Vec<Name>,
    start: Instant,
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
    pub fn from_compiled(c: crate::lean_ffi::Compiled) -> CoreEngine {
        CoreEngine {
            enforcer: c.enforcer, names: c.names,
            functions: Interpretation { functions: Functions::new(&c.python), calls: c.calls, tests: c.tests,
                                        operators: c.operators },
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

    /// Whether the steps of the last time-point are all done (for `--state`).
    pub fn idle(&self) -> bool { self.enforcer.idle() }

    fn output(&self, o: Out<CRow>) -> EnfOutput {
        let event = |(p, r): (u32, CRow)| EventInstance { name: self.names[p as usize], args: (*r.0).clone() };
        let mut cause: Vec<_> = o.cause.into_iter().map(event).collect();
        let mut suppress: Vec<_> = o.suppress.into_iter().map(event).collect();
        // The rows are in no particular order.
        cause.sort_by(|a, b| (a.name.as_str(), &a.args).cmp(&(b.name.as_str(), &b.args)));
        suppress.sort_by(|a, b| (a.name.as_str(), &a.args).cmp(&(b.name.as_str(), &b.args)));
        let dur_nanos = if o.proactive { None } else { Some(self.start.elapsed().as_nanos() as u64) };
        EnfOutput { ts: o.time, proactive: o.proactive, cause, suppress, dur_nanos,
                    latency_micros: self.start.elapsed().as_micros() as u64 }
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
    pub fn process_one(&mut self, tp: &TimePoint, emit: &mut dyn FnMut(EnfOutput)) -> Result<(), String> {
        self.start = Instant::now();
        self.enforcer.begin(tp.timestamp, &tp.events).map_err(|r| Self::refusal(Some(tp), r))?;
        while let Some(o) = self.enforcer.step(&self.functions).map_err(|r| Self::refusal(None, r))? {
            emit(self.output(o));
        }
        Ok(())
    }

    /// After a finite log: the proactive steps until the last deadline, each given to `emit`.
    pub fn finish(&mut self, emit: &mut dyn FnMut(EnfOutput)) -> Result<(), String> {
        self.start = Instant::now();
        while let Some(o) = self.enforcer.finish_step(&self.functions).map_err(|r| Self::refusal(None, r))? {
            emit(self.output(o));
        }
        Ok(())
    }
}
