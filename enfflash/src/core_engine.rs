/// The driver of the verified engine, `enfflash_core::engine`: it translates programs,
/// inserts the builtin events, and calls `μ` and `ν` as Algorithm 1 does.

use std::collections::HashMap;
use std::time::Instant;
use enfflash_core::coll;
use enfflash_core::engine as core;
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
    calls: Vec<Name>,
    tests: Vec<CmpOp>,
    operators: Vec<Operator>,
}

pub enum Operator { Builtin(AggOp), Python(Name) }

impl coll::Functions<Value> for Interpretation {
    fn call(&self, f: u32, args: &Vec<Value>) -> Option<Value> {
        Some(self.functions.call(self.calls[f as usize], args))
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

type Res<T> = Result<T, String>;


pub struct CoreEngine {
    program: core::Program<Value>,
    engine: core::Engine<Value, CRow>,
    functions: Interpretation,
    names: Vec<Name>,
    numbers: HashMap<Name, u32>,
    now: Option<u64>,
    /// The number of time-points received, and in the output.
    received: i64,
    output: i64,
    start: Instant,
    /// Whether the program reads the builtin events `tp`, `ts` and `_tp`.  They have no
    /// effect otherwise.
    builtins: [bool; 3],
}

impl CoreEngine {
    /// The engine for the program that the compiler in Lean gives as objects.
    pub fn from_compiled(c: crate::lean_ffi::Compiled) -> CoreEngine {
        let mut numbers = HashMap::new();
        for (i, n) in c.names.iter().enumerate() { numbers.insert(*n, i as u32); }
        let engine = core::Engine::new(&c.prog, c.rels, &c.windows);
        CoreEngine {
            engine, program: c.prog, names: c.names, numbers, now: None, received: 0, output: 0,
            functions: Interpretation { functions: Functions::new(&c.program), calls: c.calls, tests: c.tests,
                                        operators: c.operators },
            start: Instant::now(), builtins: c.builtins,
        }
    }

    /// `--verbose`: what the program has, once.
    pub fn print_program(&self) {
        let rules: usize = self.program.sections.iter().map(|s| s.rules.len()).sum();
        eprintln!("[enfflash] Loaded program: {} relations, {} definitions, {} sections, {} rules",
                  self.names.len(), self.program.defs.len(), self.program.sections.len(), rules);
    }

    /// `--verbose`: the size of each table and the obligations pending.
    pub fn print_stats(&self, ts: u64, nanos: Option<u64>) {
        if let Some(n) = nanos { eprintln!("── Timing @{}: total {:.1?}", ts, std::time::Duration::from_nanos(n)); }
        eprintln!("=== Engine state at timestamp {} ===", ts);
        eprintln!("Tables:");
        for (p, n) in self.engine.sizes().iter().enumerate() {
            if let Some(n) = n { if !is_internal(self.names[p]) || n > &0 { eprintln!("  {}: {} rows", self.names[p], n); } }
        }
        let (timed, counted) = self.engine.pending();
        eprintln!("Pending obligations: {} by time, {} by time-point", timed, counted);
        eprintln!("===============================");
    }

    fn builtin(&self, name: Name, i: i64) -> (u32, CRow) {
        (self.numbers[&name], CRow(std::rc::Rc::new([Value::Int(i)].into_iter().collect())))
    }

    pub fn process_one(&mut self, tp: &TimePoint) -> Vec<EnfOutput> {
        self.start = Instant::now();
        let mut out = Vec::new();
        // A time in the past is taken for the current one.
        let now = self.now.map_or(tp.timestamp, |t| t.max(tp.timestamp));
        if let Some(t) = self.now { for t in t..now { self.act(t, &mut out); } }
        self.now = Some(now);
        let index = self.received;
        self.received += 1;
        if tp.events.len() == 1 && tp.events[0].name == Name::TICK && tp.events[0].args.is_empty() { return out; }
        let mut events: Vec<(u32, CRow)> = tp.events.iter()
            .filter_map(|e| Some((*self.numbers.get(&e.name)?, CRow(std::rc::Rc::new(e.args.clone()))))).collect();
        if self.builtins[0] { events.push(self.builtin(Name::TP, index)); }
        if self.builtins[1] { events.push(self.builtin(Name::TS, now as i64)); }
        if self.builtins[2] { events.push(self.builtin(Name::OUT_TP, self.output)); }
        self.output += 1;
        self.engine.react(&self.program, &self.functions, now, &events);
        let nanos = self.start.elapsed().as_nanos() as u64;
        out.push(self.commands(now, false, Some(nanos)));
        out
    }

    fn act(&mut self, now: u64, out: &mut Vec<EnfOutput>) {
        let events = if self.builtins[2] { vec![self.builtin(Name::OUT_TP, self.output)] } else { vec![] };
        if self.engine.act(&self.program, &self.functions, now, &events) {
            self.output += 1;
            out.push(self.commands(now, true, None));
        } else {
            out.push(EnfOutput { ts: now, proactive: true, cause: vec![], suppress: vec![], dur_nanos: None,
                                 latency_micros: self.start.elapsed().as_micros() as u64 });
        }
    }

    pub fn finish(&mut self) -> Vec<EnfOutput> {
        self.start = Instant::now();
        let mut out = Vec::new();
        if let Some(mut t) = self.now {
            self.act(t, &mut out);
            // Not the obligations that arise from now on, which may never end.
            let last = self.engine.last_deadline().unwrap_or(t);
            while t < last { t += 1; self.act(t, &mut out); }
        }
        out
    }

    fn commands(&self, ts: u64, proactive: bool, dur_nanos: Option<u64>) -> EnfOutput {
        let mut cause = Vec::new();
        let mut suppress = Vec::new();
        let mut eventful = self.engine.eventful().clone();
        eventful.sort_unstable();
        eventful.dedup();
        for p in eventful {
            let (p, name) = (p as usize, &self.names[p as usize]);
            if is_internal(*name) { continue; }
            let event = |r: &CRow| (EventInstance { name: *name, args: (*r.0).clone() }, vec![]);
            let (input, caused) = (&self.engine.input[p], &self.engine.caused[p]);
            cause.extend(caused.iter().filter(|r| !input.contains(r)).map(event));
            suppress.extend(self.engine.suppressed[p].iter()
                .filter(|r| input.contains(r) && !caused.contains(r)).map(event));
        }
        // The rows are in no particular order.
        cause.sort_by(|a, b| (a.0.name.as_str(), &a.0.args).cmp(&(b.0.name.as_str(), &b.0.args)));
        suppress.sort_by(|a, b| (a.0.name.as_str(), &a.0.args).cmp(&(b.0.name.as_str(), &b.0.args)));
        EnfOutput { ts, proactive, cause, suppress, dur_nanos, latency_micros: self.start.elapsed().as_micros() as u64 }
    }
}

