/// The driver of the verified engine, `enfflash_core::engine`: it translates programs,
/// inserts the builtin events, and calls `μ` and `ν` as Algorithm 1 does.

use std::collections::{HashMap, HashSet};
use std::time::Instant;
use enfflash_core::coll;
use enfflash_core::engine as core;
use enfflash_core::eval::{Arg, Atom, Clause as CClause, Filter, Relation, Term, Terms};
use enfflash_core::table::Table;
use crate::ast::*;
use crate::engine::{is_internal, EnfOutput};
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

/// Translates a program.
struct Loader {
    /// The number of each relation.
    numbers: HashMap<Name, u32>,
    names: Vec<Name>,
    /// How an aggregation orders its columns: those of the program, as positions in
    /// the groups followed by the results.
    orders: HashMap<Name, Vec<usize>>,
    relations: Vec<Relation<Value, CRow>>,
    reads: HashMap<u32, HashSet<u32>>,
    /// The relations that some clause reads.
    used: HashSet<u32>,
    calls: Vec<Name>,
    tests: Vec<CmpOp>,
    test_relations: Vec<(CmpOp, u32)>,
    variables: HashMap<Name, u32>,
    fresh: u32,
}

impl Loader {
    fn relation(&mut self, name: Name, r: Relation<Value, CRow>) -> u32 {
        let p = self.names.len() as u32;
        self.names.push(name);
        self.numbers.insert(name, p);
        self.relations.push(r);
        p
    }

    fn number(&self, name: Name) -> Res<u32> {
        self.numbers.get(&name).copied().ok_or(format!("unknown relation {}", name))
    }

    fn var(&mut self, x: Name) -> u32 {
        let n = self.variables.len() as u32;
        *self.variables.entry(x).or_insert(n)
    }

    fn fresh(&mut self) -> u32 { self.fresh -= 1; self.fresh }

    fn term(&mut self, t: &TermExpr) -> Term<Value> {
        match t {
            TermExpr::Var(x) => Term::Var(self.var(*x)),
            TermExpr::Lit(v) => Term::Const(v.clone()),
            TermExpr::FunCall { name, args } => {
                let f = self.calls.iter().position(|c| c == name).unwrap_or_else(|| {
                    self.calls.push(*name);
                    self.calls.len() - 1
                });
                Term::App(f as u32, self.terms(args.iter()))
            }
        }
    }

    fn terms<'a>(&mut self, ts: impl DoubleEndedIterator<Item = &'a TermExpr>) -> Box<Terms<Value>> {
        let ts: Vec<_> = ts.map(|t| self.term(t)).collect();
        ts.into_iter().rev().fold(Box::new(Terms::Nil), |acc, t| Box::new(Terms::Cons(Box::new(t), acc)))
    }

    /// The arguments of `name` in the order of its relation.
    fn ordered<'a, T>(&self, name: Name, args: &'a [T]) -> Vec<&'a T> {
        match self.orders.get(&name) {
            None => args.iter().collect(),
            Some(order) => {
                let mut out: Vec<Option<&T>> = vec![None; args.len()];
                for (i, a) in args.iter().enumerate() { out[order[i]] = Some(a); }
                out.into_iter().map(|a| a.unwrap()).collect()
            }
        }
    }

    fn test(&mut self, op: CmpOp) -> u32 {
        if let Some((_, p)) = self.test_relations.iter().find(|(o, _)| *o == op) { return *p; }
        let f = self.tests.len() as u32;
        self.tests.push(op);
        let p = self.relation(Name::new(&format!("{}", op)), Relation::Check(f));
        self.test_relations.push((op, p));
        p
    }

    fn filter(&mut self, f: &FilterExpr, reads: &mut HashSet<u32>) -> Res<Filter<Value>> {
        Ok(match f {
            FilterExpr::BoolLit(true) => Filter::True,
            FilterExpr::BoolLit(false) => Filter::False,
            FilterExpr::TableLookup { name, args } => {
                let p = self.number(*name)?;
                reads.insert(p);
                self.used.insert(p);
                let args = self.ordered(*name, args);
                Filter::Pred(p, self.terms(args.into_iter()))
            }
            FilterExpr::Compare { lhs, op, rhs } => {
                let p = self.test(*op);
                // The comparison never changes, but the proof wants its readers too.
                reads.insert(p);
                Filter::Pred(p, self.terms([lhs, rhs].into_iter()))
            }
            FilterExpr::And(f, g) => Filter::And(Box::new(self.filter(f, reads)?), Box::new(self.filter(g, reads)?)),
            FilterExpr::Or(f, g) => Filter::Or(Box::new(self.filter(f, reads)?), Box::new(self.filter(g, reads)?)),
            FilterExpr::Not(f) => Filter::Not(Box::new(self.filter(f, reads)?)),
        })
    }

    fn conjunction(&mut self, guards: &[GuardPattern], reads: &mut HashSet<u32>) -> Res<Vec<Atom<Value>>> {
        guards.iter().map(|g| Ok(match g {
            GuardPattern::EqConst(x, v) => Atom::Eq(self.var(*x), v.clone()),
            GuardPattern::Event(ep) => {
                let p = self.number(ep.name)?;
                if !matches!(self.relations[p as usize], Relation::Rows(_)) {
                    return Err(format!("{} is enumerated", ep.name));
                }
                reads.insert(p);
                self.used.insert(p);
                let args = self.ordered(ep.name, &ep.args).into_iter().map(|a| match a {
                    PatternArg::Var(x) => Arg::Var(self.var(*x)),
                    PatternArg::Literal(v) => Arg::Val(v.clone()),
                    PatternArg::Wildcard => Arg::Var(self.fresh()),
                }).collect();
                Atom::Pred(p, args)
            }
        })).collect()
    }

    /// `params`: the variables that have a value already.
    fn clause(&mut self, c: &Clause, params: &HashSet<Name>, reads: &mut HashSet<u32>)
        -> Res<CClause<Value>> {
        let c = &guard_filter_variables(c, params);
        let conjunctions: Vec<&Vec<GuardPattern>> = c.patterns.iter().filter(|g| !g.is_empty()).collect();
        if !conjunctions.is_empty() && conjunctions.len() < c.patterns.len() {
            return Err("a conjunction of guards is empty".into());
        }
        let mut used = HashSet::new();
        filter_vars(&c.filter, &mut used);
        let mut bound = vec![params.clone()];
        if !conjunctions.is_empty() {
            bound = conjunctions.iter().map(|g| { let mut b = params.clone(); guard_vars(g, &mut b); b }).collect();
        }
        for b in &bound {
            if let Some(x) = used.iter().find(|x| !b.contains(x)) {
                return Err(format!("variable {} is only bound by a filter", x));
            }
        }
        Ok(CClause {
            guards: conjunctions.into_iter().map(|g| self.conjunction(g, reads)).collect::<Res<_>>()?,
            filter: self.filter(&c.filter, reads)?,
        })
    }

    /// The clauses that make the validation filter `f` false.
    fn excuses(&mut self, f: &FilterExpr, env: &HashSet<Name>, out: &mut Vec<CClause<Value>>) -> Res<()> {
        match f {
            FilterExpr::And(f, g) => { self.excuses(f, env, out)?; self.excuses(g, env, out) }
            FilterExpr::Not(f) => {
                let mut reads = HashSet::new();
                let c = self.clause(&Clause { patterns: vec![], filter: (**f).clone() }, env, &mut reads)?;
                out.push(c);
                Ok(())
            }
            _ => Err("unsupported validation filter".into()),
        }
    }
}

/// Turn the atoms of the filter that give a value to a variable into guards.
fn guard_filter_variables(c: &Clause, params: &HashSet<Name>) -> Clause {
    let mut parts = Vec::new();
    split(&c.filter, &mut parts);
    let mut patterns = if c.patterns.is_empty() { vec![vec![]] } else { c.patterns.clone() };
    let mut filter = FilterExpr::BoolLit(true);
    let mut used = HashSet::new();
    filter_vars(&c.filter, &mut used);
    let bound = |g: &[GuardPattern]| { let mut b = params.clone(); guard_vars(g, &mut b); b };
    for part in parts {
        if let FilterExpr::TableLookup { name, args } = part {
            let mut vars = HashSet::new();
            filter_vars(part, &mut vars);
            let binds = patterns.iter().any(|g| { let b = bound(g); vars.iter().any(|x| !b.contains(x)) });
            if binds && args.iter().all(|a| !matches!(a, TermExpr::FunCall { .. })) {
                let args: Vec<PatternArg> = args.iter().map(|a| match a {
                    TermExpr::Var(x) => PatternArg::Var(*x),
                    TermExpr::Lit(v) => PatternArg::Literal(v.clone()),
                    TermExpr::FunCall { .. } => unreachable!(),
                }).collect();
                for g in &mut patterns { g.push(GuardPattern::Event(EventPattern::new(*name, args.clone()))); }
                continue;
            }
        }
        filter = match filter {
            FilterExpr::BoolLit(true) => part.clone(),
            f => FilterExpr::And(Box::new(f), Box::new(part.clone())),
        };
    }
    if patterns.iter().all(|g| g.is_empty()) { patterns.clear(); }
    Clause { patterns, filter }
}

fn split<'a>(f: &'a FilterExpr, out: &mut Vec<&'a FilterExpr>) {
    if let FilterExpr::And(f, g) = f { split(f, out); split(g, out); } else { out.push(f); }
}

fn guard_vars(g: &[GuardPattern], out: &mut HashSet<Name>) {
    for g in g {
        match g {
            GuardPattern::EqConst(x, _) => { out.insert(*x); }
            GuardPattern::Event(ep) => for a in &ep.args {
                if let PatternArg::Var(x) = a { out.insert(*x); }
            },
        }
    }
}

fn filter_vars(f: &FilterExpr, out: &mut HashSet<Name>) {
    match f {
        FilterExpr::BoolLit(_) => {}
        FilterExpr::TableLookup { args, .. } => for a in args { out.extend(a.clone().fvs()); },
        FilterExpr::Compare { lhs, rhs, .. } => { out.extend(lhs.clone().fvs()); out.extend(rhs.clone().fvs()); }
        FilterExpr::And(f, g) | FilterExpr::Or(f, g) => { filter_vars(f, out); filter_vars(g, out); }
        FilterExpr::Not(f) => filter_vars(f, out),
    }
}

/// Lists the clauses that break an assumption of the proof (`ClauseOk`), and notes the
/// filter lets where the semantics of the paper may differ from that of the proof
/// (`lean-rust/README.md`).  Not verified: a diagnostic for `ENFFLASH_CHECK`.
fn assumption_violations(prog: &core::Program<Value>, rels: &[Relation<Value, CRow>], names: &[Name]) -> Vec<String> {
    fn term_vars(t: &Term<Value>, out: &mut HashSet<u32>) {
        match t { Term::Var(x) => { out.insert(*x); } Term::Const(_) => {} Term::App(_, ts) => terms_vars(ts, out) }
    }
    fn terms_vars(ts: &Terms<Value>, out: &mut HashSet<u32>) {
        if let Terms::Cons(t, rest) = ts { term_vars(t, out); terms_vars(rest, out); }
    }
    fn fv(f: &Filter<Value>, out: &mut HashSet<u32>) {
        match f {
            Filter::True | Filter::False => {}
            Filter::Pred(_, ts) => terms_vars(ts, out),
            Filter::And(a, b) | Filter::Or(a, b) => { fv(a, out); fv(b, out); }
            Filter::Not(a) => fv(a, out),
        }
    }
    fn conj_vars(k: &[Atom<Value>]) -> HashSet<u32> {
        let mut out = HashSet::new();
        for a in k { match a { Atom::Pred(_, args) => for x in args { if let Arg::Var(x) = x { out.insert(*x); } },
                               Atom::Eq(x, _) => { out.insert(*x); } } }
        out
    }
    let name = |p: usize| names.get(p).map(|n| format!("{:?}", n)).unwrap_or_else(|| p.to_string());
    let mut out = Vec::new();
    let clause_ok = |what: String, c: &CClause<Value>, out: &mut Vec<String>| {
        let mut f = HashSet::new(); fv(&c.filter, &mut f);
        if c.guards.is_empty() && !f.is_empty() { out.push(format!("ClauseOk: {} has no guards but variables", what)); }
    };
    for (q, r) in rels.iter().enumerate() {
        if let Relation::Test(args, c) = r {
            let mut params = HashSet::new();
            let mut vars = true;
            for a in args { match a { Arg::Var(x) => { params.insert(*x); } _ => vars = false } }
            if !vars { out.push(format!("note: filter let {} has a parameter that is not a variable; the semantics of the paper may differ", name(q))); }
            if c.guards.is_empty() {
                let mut f = HashSet::new(); fv(&c.filter, &mut f);
                if f != params { out.push(format!("note: filter let {} has no guards and its parameters are not the variables of its filter; the semantics of the paper differs", name(q))); }
            } else {
                for k in &c.guards {
                    let g = conj_vars(k);
                    if !params.iter().all(|x| g.contains(x)) {
                        out.push(format!("note: filter let {} has a conjunction of guards that does not bind all its parameters; the semantics of the paper may differ", name(q)));
                        break;
                    }
                }
            }
        }
    }
    for d in &prog.defs {
        match d {
            core::Def::Table { p, add, remove, .. } => {
                clause_ok(format!("the add clause of {}", name(*p as usize)), add, &mut out);
                if let Some(c) = remove { clause_ok(format!("the remove clause of {}", name(*p as usize)), c, &mut out); }
            }
            core::Def::Lagged { p, add, .. } => clause_ok(format!("the clause of {}", name(*p as usize)), add, &mut out),
            core::Def::Let { p, body, .. } | core::Def::Agg { p, body, .. } =>
                clause_ok(format!("the clause of {}", name(*p as usize)), body, &mut out),
        }
    }
    for s in &prog.sections { for r in &s.rules { clause_ok(format!("the trigger of a rule for {}", name(r.event as usize)), &r.trigger, &mut out); } }
    out
}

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
    pub fn new(program: &Program) -> Res<CoreEngine> {
        let mut l = Loader {
            numbers: HashMap::new(), names: Vec::new(), orders: HashMap::new(), relations: Vec::new(),
            reads: HashMap::new(), used: HashSet::new(), calls: Vec::new(), tests: Vec::new(), test_relations: Vec::new(),
            variables: HashMap::new(), fresh: u32::MAX,
        };
        for e in &program.event_decls { l.relation(e.name, Relation::Rows(Table::sparse(e.param_types.len(), usize::MAX))); }
        for n in [Name::TP, Name::TS, Name::OUT_TP] {
            if !l.numbers.contains_key(&n) { l.relation(n, Relation::Rows(Table::new(1))); }
        }
        // Lagged tables can be read before they are defined.
        for t in &program.tables { l.relation(t.name, Relation::Rows(Table::new(t.columns.len()))); }
        let mut defs = Vec::new();
        let mut def_reads: Vec<HashSet<u32>> = Vec::new();
        let mut windows = Vec::new();
        let mut operators = Vec::new();
        let none = HashSet::new();
        for item in &program.items {
            let mut reads = HashSet::new();
            let def = match item {
                ProgramItem::Table(t) => {
                    let p = l.number(t.name)?;
                    let cols = t.columns.iter().map(|(x, _)| l.var(*x)).collect();
                    let add = l.clause(&t.add_clause, &none, &mut reads)?;
                    if t.lagged {
                        if t.remove_clause.is_some() { return Err("a lagged table has a remove clause".into()); }
                        let (a, b) = t.window.unwrap_or((0, None));
                        core::Def::Lagged { p, cols, a, b, add }
                    } else {
                        if let Some((a, b)) = t.window { windows.push((p, a, b)); }
                        let remove = match &t.remove_clause {
                            None => None,
                            Some(c) => Some(l.remove_clause(c, t, &mut reads)?),
                        };
                        core::Def::Table { p, cols, add, remove }
                    }
                }
                ProgramItem::Let(d) if d.is_filter => {
                    let params: HashSet<Name> = d.params.iter().map(|(x, _)| *x).collect();
                    let args = d.params.iter().map(|(x, _)| Arg::Var(l.var(*x))).collect();
                    let body = l.clause(&d.clause, &params, &mut reads)?;
                    let p = l.relation(d.name, Relation::Test(args, body));
                    l.reads.insert(p, reads);
                    continue;
                }
                ProgramItem::Let(d) => {
                    let cols: Vec<u32> = d.params.iter().map(|(x, _)| l.var(*x)).collect();
                    let body = l.clause(&d.clause, &none, &mut reads)?;
                    let p = l.relation(d.name, Relation::Rows(Table::new(cols.len())));
                    core::Def::Let { p, cols, body }
                }
                ProgramItem::Agg(d) => {
                    operators.push(Operator::Builtin(d.op));
                    l.aggregation(d.name, &d.columns, operators.len() - 1, std::slice::from_ref(&d.term),
                                  &d.groups, std::slice::from_ref(&d.result), &d.clause, &mut reads)?
                }
                ProgramItem::Top(d) => {
                    operators.push(Operator::Python(d.fn_name));
                    l.aggregation(d.name, &d.columns, operators.len() - 1, &d.args, &d.groups,
                                  &d.results, &d.clause, &mut reads)?
                }
                ProgramItem::Rule(_) | ProgramItem::SectionMark(_) | ProgramItem::WaveSync => continue,
            };
            defs.push(def);
            def_reads.push(reads);
        }
        let mut excuses = vec![Vec::new()];
        let computed: Vec<(bool, Vec<usize>)> = if program.waves.is_empty() {
            crate::sections::compute_sections(program).into_iter().flatten().map(|s| (s.recursive, s.rules)).collect()
        } else {
            program.waves.iter().flatten().map(|s| (s.recursive, s.rules.clone())).collect()
        };
        let mut sections = Vec::new();
        for (fixpoint, indices) in computed {
            let mut rules = Vec::new();
            for i in indices {
                let r = &program.rules[i];
                let mut reads = HashSet::new();
                let trigger = l.clause(&r.trigger, &none, &mut reads)?;
                let mut excuse = 0;
                if let Some(f) = &r.validate {
                    let mut env = HashSet::new();
                    for g in &r.trigger.patterns { guard_vars(g, &mut env); }
                    let mut clauses = Vec::new();
                    l.excuses(f, &env, &mut clauses)?;
                    excuses.push(clauses);
                    excuse = excuses.len() - 1;
                }
                let cause = match r.action {
                    RuleAction::Cause => true,
                    RuleAction::Suppress => false,
                    RuleAction::Observe => return Err("a rule has no sign".into()),
                };
                let when = match (r.delay, r.tp_offset) {
                    (None, None) => core::When::Now,
                    (Some(n), None) => core::When::Delay(n, excuse),
                    (None, Some(n)) => core::When::Next(n, excuse),
                    (Some(_), Some(_)) => return Err("a rule has a delay and an offset".into()),
                };
                if excuse > 0 && matches!(when, core::When::Now) {
                    return Err("an immediate rule has a validation filter".into());
                }
                rules.push(core::Rule { cause, event: l.number(r.event)?, args: l.terms(r.params.iter()), when, trigger });
            }
            sections.push(core::Section { fixpoint, rules });
        }
        // Who reads a relation, through filter lets too.
        let mut readers = vec![Vec::new(); l.relations.len()];
        for (i, reads) in def_reads.iter().enumerate() {
            let mut all: HashSet<u32> = HashSet::new();
            let mut todo: Vec<u32> = reads.iter().copied().collect();
            while let Some(p) = todo.pop() {
                if all.insert(p) { if let Some(more) = l.reads.get(&p) { todo.extend(more); } }
            }
            for p in all { readers[p as usize].push(i); }
        }
        let builtins = [Name::TP, Name::TS, Name::OUT_TP].map(|n| l.used.contains(&l.numbers[&n]));
        let prog = core::Program { defs, sections, readers, excuses };
        if std::env::var_os("ENFFLASH_DUMP_CORE").is_some() {
            print!("{}", dump::program(&prog, &l.relations, &windows, &l.names, &l.calls, &l.tests));
            std::process::exit(0);
        }
        if std::env::var_os("ENFFLASH_CHECK").is_some() {
            for v in assumption_violations(&prog, &l.relations, &l.names) { eprintln!("[check] {}", v); }
        }
        let engine = core::Engine::new(&prog, l.relations, &windows);
        Ok(CoreEngine {
            engine, program: prog, names: l.names, numbers: l.numbers, now: None, received: 0, output: 0,
            functions: Interpretation { functions: Functions::new(program), calls: l.calls, tests: l.tests, operators },
            start: Instant::now(), builtins,
        })
    }

    /// The engine for the program that the compiler in Lean gives as objects.
    #[cfg(lean_compiler)]
    pub fn from_compiled(c: crate::lean_ffi::Compiled) -> CoreEngine {
        if std::env::var_os("ENFFLASH_DUMP_CORE").is_some() {
            print!("{}", dump::program(&c.prog, &c.rels, &c.windows, &c.names, &c.calls, &c.tests));
            std::process::exit(0);
        }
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

impl Loader {
    /// A remove clause without guards applies to all rows of the table.
    fn remove_clause(&mut self, c: &Clause, t: &TableDef, reads: &mut HashSet<u32>) -> Res<CClause<Value>> {
        if c.patterns.iter().all(|g| g.is_empty()) && !t.columns.is_empty() {
            return Err(format!("the remove clause of {} has no guards", t.name));
        }
        self.clause(c, &HashSet::new(), reads)
    }

    #[allow(clippy::too_many_arguments)]
    fn aggregation(&mut self, name: Name, columns: &[(Name, Ty)], f: usize, args: &[TermExpr], groups: &[Name],
                   results: &[(Name, Ty)], body: &Clause, reads: &mut HashSet<u32>) -> Res<core::Def<Value>> {
        let order = columns.iter().map(|(c, _)| {
            groups.iter().position(|g| g == c)
                .or_else(|| results.iter().position(|(r, _)| r == c).map(|i| groups.len() + i))
                .ok_or(format!("column {} of {} is not defined", c, name))
        }).collect::<Res<Vec<usize>>>()?;
        if order.iter().collect::<HashSet<_>>().len() != groups.len() + results.len() {
            return Err(format!("the columns of {} are not its groups and results", name));
        }
        let mut vars: Option<HashSet<Name>> = None;
        for g in &body.patterns {
            let mut vs = HashSet::new();
            guard_vars(g, &mut vs);
            if vars.as_ref().is_some_and(|w| *w != vs) { return Err(format!("the guards of {} bind different variables", name)); }
            vars = Some(vs);
        }
        let vars = vars.ok_or(format!("the body of {} has no guards", name))?;
        let args = self.terms(args.iter());
        let groups = groups.iter().map(|g| self.var(*g)).collect();
        let mut vars: Vec<Name> = vars.into_iter().collect();
        vars.sort_by_key(|x| x.to_string());
        let vars = vars.into_iter().map(|x| self.var(x)).collect();
        let body = self.clause(body, &HashSet::new(), reads)?;
        let p = self.relation(name, Relation::Rows(Table::new(columns.len())));
        self.orders.insert(name, order);
        Ok(core::Def::Agg { p, f: f as u32, args, groups, vars, body })
    }
}

/// The program of the engine as text, to compare with that of the Lean loader
/// (`efc dump-core`; `lean-compiler/test/core.sh`).  Floats are not printed.
mod dump {
    use super::*;
    fn val(v: &Value) -> String {
        match v {
            Value::Int(i) => i.to_string(),
            Value::Str(s) => format!("{:?}", &**s),
            Value::Bool(b) => b.to_string(),
            Value::Float(_) => "<float>".into(),
        }
    }
    fn list<T>(xs: &[T], f: impl Fn(&T) -> String) -> String {
        format!("({})", xs.iter().map(f).collect::<Vec<_>>().join(" "))
    }
    fn terms(ts: &Terms<Value>) -> String {
        let mut out = Vec::new();
        let mut t = ts;
        while let Terms::Cons(x, rest) = t { out.push(term(x)); t = rest; }
        format!("({})", out.join(" "))
    }
    fn term(t: &Term<Value>) -> String {
        match t {
            Term::Var(x) => format!("(v {})", x),
            Term::Const(v) => format!("(c {})", val(v)),
            Term::App(f, ts) => format!("(app {} {})", f, terms(ts)),
        }
    }
    fn arg(a: &Arg<Value>) -> String {
        match a { Arg::Var(x) => format!("(v {})", x), Arg::Val(v) => format!("(c {})", val(v)) }
    }
    fn atom(a: &Atom<Value>) -> String {
        match a {
            Atom::Pred(p, args) => format!("(pred {} {})", p, list(args, arg)),
            Atom::Eq(x, v) => format!("(eq {} {})", x, val(v)),
        }
    }
    fn filter(f: &Filter<Value>) -> String {
        match f {
            Filter::True => "tt".into(),
            Filter::False => "ff".into(),
            Filter::Pred(p, ts) => format!("(pred {} {})", p, terms(ts)),
            Filter::And(a, b) => format!("(and {} {})", filter(a), filter(b)),
            Filter::Or(a, b) => format!("(or {} {})", filter(a), filter(b)),
            Filter::Not(a) => format!("(not {})", filter(a)),
        }
    }
    fn clause(c: &CClause<Value>) -> String {
        format!("(clause {} {})", list(&c.guards, |k| list(k, atom)), filter(&c.filter))
    }
    fn opt<T>(x: &Option<T>, f: impl Fn(&T) -> String) -> String {
        match x { None => "none".into(), Some(x) => format!("(some {})", f(x)) }
    }
    fn nums(xs: &[u32]) -> String { list(xs, |x| x.to_string()) }
    pub fn program(prog: &core::Program<Value>, rels: &[Relation<Value, CRow>], windows: &[(u32, u64, Option<u64>)],
                   names: &[Name], calls: &[Name], tests: &[CmpOp]) -> String {
        let mut out = String::new();
        out += &format!("names {}\n", list(names, |n| format!("{:?}", n.to_string())));
        out += &format!("calls {}\n", list(calls, |n| format!("{:?}", n.to_string())));
        out += &format!("tests {}\n", list(tests, |t| format!("{:?}", t.to_string())));
        for r in rels {
            out += &match r {
                Relation::Rows(t) => format!("rel (rows {})\n", t.width()),
                Relation::Test(args, c) => format!("rel (test {} {})\n", list(args, arg), clause(c)),
                Relation::Check(f) => format!("rel (check {})\n", f),
            };
        }
        for w in windows { out += &format!("window {} {} {}\n", w.0, w.1, opt(&w.2, |b| b.to_string())); }
        for d in &prog.defs {
            out += &match d {
                core::Def::Table { p, cols, add, remove } =>
                    format!("def (table {} {} {} {})\n", p, nums(cols), clause(add), opt(remove, clause)),
                core::Def::Lagged { p, cols, a, b, add } =>
                    format!("def (lagged {} {} {} {} {})\n", p, nums(cols), a, opt(b, |b| b.to_string()), clause(add)),
                core::Def::Let { p, cols, body } => format!("def (let {} {} {})\n", p, nums(cols), clause(body)),
                core::Def::Agg { p, f, args, groups, vars, body } =>
                    format!("def (agg {} {} {} {} {} {})\n", p, f, terms(args), nums(groups), nums(vars), clause(body)),
            };
        }
        for s in &prog.sections {
            out += &format!("section {}\n", s.fixpoint);
            for r in &s.rules {
                let when = match r.when {
                    core::When::Now => "now".to_string(),
                    core::When::Delay(n, e) => format!("(delay {} {})", n, e),
                    core::When::Next(n, e) => format!("(next {} {})", n, e),
                };
                out += &format!("rule {} {} {} {} {}\n", r.cause, r.event, terms(&r.args), when, clause(&r.trigger));
            }
        }
        for (p, rs) in prog.readers.iter().enumerate() { out += &format!("readers {} {}\n", p, list(rs, |x| x.to_string())); }
        for e in &prog.excuses { out += &format!("excuse {}\n", list(e, clause)); }
        out
    }
}
