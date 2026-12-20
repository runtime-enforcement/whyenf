//! The enforcer of an EF program.
//!
//! [`Engine::react`] is `μ`, and [`Engine::act`] is `ν`.

use crate::coll::{dup, Agenda, Functions, Groups, Key, Rows, Tuple};
use crate::eval::{clause, satisfiable, terms, Clause, Env, Relation, Terms};
use crate::table::Table;

/// A program.  Relations are numbered from 0 to `readers.len() - 1`.
pub struct Program<V> {
    /// The definitions, in order.  Each may only read events, earlier definitions,
    /// and lagged tables.
    pub defs: Vec<Def<V>>,
    pub sections: Vec<Section<V>>,
    /// For each relation, the definitions that read it, perhaps through tests.
    pub readers: Vec<Vec<usize>>,
    /// Conditions that make deferred effects unnecessary: that one of the clauses is
    /// satisfied.  They may only read tables.
    pub excuses: Vec<Vec<Clause<V>>>,
}

pub enum Def<V> {
    /// `table p(cols) := add {add} remove {remove}`.
    Table { p: u32, cols: Vec<u32>, add: Clause<V>, remove: Option<Clause<V>> },
    /// `lagged table p(cols) [window a b] := add {add}`.
    Lagged { p: u32, cols: Vec<u32>, a: u64, b: Option<u64>, add: Clause<V> },
    /// `let p(cols) := {body}`.
    Let { p: u32, cols: Vec<u32>, body: Clause<V> },
    /// `agg let p(groups, _) := f(args) group_by groups over {body}`.  The body
    /// must give values to `vars`, and to no other variables.
    Agg { p: u32, f: u32, args: Box<Terms<V>>, groups: Vec<u32>, vars: Vec<u32>, body: Clause<V> },
}

pub struct Section<V> {
    /// Whether to repeat the rules until nothing changes.
    pub fixpoint: bool,
    pub rules: Vec<Rule<V>>,
}

/// `rule ± event(args) := trigger {trigger}`.
pub struct Rule<V> {
    pub cause: bool,
    pub event: u32,
    pub args: Box<Terms<V>>,
    pub when: When,
    pub trigger: Clause<V>,
}

pub enum When {
    Now,
    /// In this many time units, unless this excuse applies then.  With 0 time units,
    /// this is now if no other time-point can follow at this time.
    Delay(u64, usize),
    /// In this many time-points, unless this excuse applies then.
    Next(u64, usize),
}

/// A deferred effect.
#[cfg_attr(feature = "runtime", derive(Debug, Clone, serde::Serialize, serde::Deserialize))]
pub struct Obligation<V, R> {
    cause: bool,
    event: u32,
    row: R,
    excuse: usize,
    env: Env<V>,
}

/// The state of an enforcer.
pub struct Engine<V, R> {
    /// The current value of each relation.
    rels: Vec<Relation<V, R>>,
    /// The events of this time-point, by name: those that happened, and those caused
    /// and suppressed so far.
    pub input: Vec<Rows<R>>,
    pub caused: Vec<Rows<R>>,
    pub suppressed: Vec<Rows<R>>,
    /// Definitions that must be evaluated again.
    dirty: Vec<bool>,
    /// Tables whose clauses were satisfied when last evaluated.
    active: Vec<bool>,
    /// When each lagged table was filled.
    filled: Vec<Option<u64>>,
    /// Obligations by time, and by the number of the time-point.
    timed: Agenda<Obligation<V, R>>,
    counted: Agenda<Obligation<V, R>>,
    /// The number of time-points so far.
    len: u64,
    /// Whether the current time-point is the last one at its time.
    last: bool,
}

fn table_mut<'a, V, R>(rels: &'a mut Vec<Relation<V, R>>, p: u32) -> &'a mut Table<V, R> {
    match &mut rels[p as usize] {
        Relation::Rows(t) => t,
        Relation::Test(_, _) => panic!(),
        Relation::Check(_) => panic!(),
    }
}

/// The values of `xs` in `env`, if they all have one.
fn project<V: Key>(env: &Env<V>, xs: &Vec<u32>) -> Option<Vec<V>> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < xs.len() {
        match env.get(xs[i]) {
            None => return None,
            Some(v) => out.push(dup(v)),
        }
        i += 1;
    }
    Some(out)
}

fn push_row<V: Key, R: Tuple<V>>(out: &mut Vec<R>, row: Option<Vec<V>>) {
    if let Some(row) = row { out.push(R::make(row)); }
}

/// The values of `xs` in the valuations that satisfy `c`.
fn rows_of<V: Key, R: Tuple<V>, F: Functions<V>>(
    rels: &Vec<Relation<V, R>>, funs: &F, c: &Clause<V>, xs: &Vec<u32>,
) -> Vec<R> {
    let envs = clause(rels, funs, c);
    let mut out = Vec::new();
    let mut i = 0;
    while i < envs.len() {
        push_row(&mut out, project(&envs[i], xs));
        i += 1;
    }
    out
}

fn add_all<V: Key, R: Tuple<V>>(t: &mut Table<V, R>, rows: &Vec<R>) {
    let mut i = 0;
    while i < rows.len() {
        t.add(&rows[i]);
        i += 1;
    }
}

fn remove_all<V: Key, R: Tuple<V>>(t: &mut Table<V, R>, rows: &Vec<R>) {
    let mut i = 0;
    while i < rows.len() {
        t.remove(&rows[i]);
        i += 1;
    }
}

/// The rows of an aggregation.
fn aggregate<V: Key, R: Tuple<V>, F: Functions<V>>(
    rels: &Vec<Relation<V, R>>, funs: &F, f: u32, args: &Terms<V>, groups: &Vec<u32>,
    vars: &Vec<u32>, body: &Clause<V>,
) -> Vec<R> {
    // Each valuation counts once.
    let all = rows_of(rels, funs, body, vars);
    let mut seen: Rows<R> = Rows::new();
    let mut by_group: Groups<R, Vec<V>> = Groups::new();
    let mut i = 0;
    while i < all.len() {
        if seen.insert(dup(&all[i])) { group(&mut by_group, funs, &all[i], args, groups, vars); }
        i += 1;
    }
    let mut out = Vec::new();
    while let Some((key, rows)) = by_group.next() {
        append_results(&mut out, &key, funs.aggregate(f, &rows));
    }
    out
}

/// Put the values of `args` for a valuation into its group.
fn group<V: Key, R: Tuple<V>, F: Functions<V>>(
    by_group: &mut Groups<R, Vec<V>>, funs: &F, row: &R, args: &Terms<V>, groups: &Vec<u32>,
    vars: &Vec<u32>,
) {
    let env = valuation(vars, row.cells());
    let mut vals = Vec::new();
    // The program is not well-formed otherwise.
    assert!(terms(funs, &env, args, &mut vals));
    match project(&env, groups) {
        None => panic!(),
        Some(key) => by_group.push(R::make(key), vals),
    }
}

fn valuation<V: Key>(vars: &Vec<u32>, cells: &[V]) -> Env<V> {
    let mut env = Env::new();
    let mut i = 0;
    while i < vars.len() {
        env.bind(vars[i], dup(&cells[i]));
        i += 1;
    }
    env
}

fn append_results<V: Key, R: Tuple<V>>(out: &mut Vec<R>, key: &R, results: Vec<Vec<V>>) {
    let mut i = 0;
    while i < results.len() {
        out.push(R::make(concat(key.cells(), &results[i])));
        i += 1;
    }
}

fn concat<V: Key>(a: &[V], b: &Vec<V>) -> Vec<V> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < a.len() { out.push(dup(&a[i])); i += 1; }
    let mut j = 0;
    while j < b.len() { out.push(dup(&b[j])); j += 1; }
    out
}

/// Evaluate a definition.  Returns whether a table has been modified.
fn evaluate<V: Key, R: Tuple<V>, F: Functions<V>>(
    rels: &mut Vec<Relation<V, R>>, funs: &F, d: &Def<V>,
) -> bool {
    match d {
        Def::Table { p, cols, add, remove } => {
            let removed = match remove {
                None => Vec::new(),
                Some(c) => rows_of(rels, funs, c, cols),
            };
            let added = rows_of(rels, funs, add, cols);
            let t = table_mut(rels, *p);
            t.restore();
            remove_all(t, &removed);
            add_all(t, &added);
            added.len() > 0 || removed.len() > 0
        }
        // These only change between time-points.
        Def::Lagged { .. } => false,
        Def::Let { p, cols, body } => {
            let rows = rows_of(rels, funs, body, cols);
            let t = table_mut(rels, *p);
            t.clear();
            add_all(t, &rows);
            false
        }
        Def::Agg { p, f, args, groups, vars, body } => {
            let rows = aggregate(rels, funs, *f, args, groups, vars, body);
            let t = table_mut(rels, *p);
            t.clear();
            add_all(t, &rows);
            false
        }
    }
}

/// The relation that a definition defines.
fn defined<V>(d: &Def<V>) -> u32 {
    match d {
        Def::Table { p, .. } => *p,
        Def::Lagged { p, .. } => *p,
        Def::Let { p, .. } => *p,
        Def::Agg { p, .. } => *p,
    }
}

/// Whether one of the clauses holds for some extension of `env`.
fn excused<V: Key, R: Tuple<V>, F: Functions<V>>(
    rels: &Vec<Relation<V, R>>, funs: &F, env: &Env<V>, clauses: &Vec<Clause<V>>,
) -> bool {
    let mut i = 0;
    while i < clauses.len() {
        if satisfiable(rels, funs, env.copy(), &clauses[i]) { return true; }
        i += 1;
    }
    false
}

/// Schedule the definitions that read `p` for evaluation.
fn mark(dirty: &mut Vec<bool>, readers: &Vec<usize>) {
    let mut i = 0;
    while i < readers.len() {
        dirty[readers[i]] = true;
        i += 1;
    }
}

impl<V: Key, R: Tuple<V>> Engine<V, R> {
    // ─── Definitions ─────────────────────────────────────────────────────────

    /// Evaluate the definitions that need it, in order.
    fn refresh<F: Functions<V>>(&mut self, prog: &Program<V>, funs: &F) {
        let mut i = 0;
        while i < prog.defs.len() {
            if self.dirty[i] { self.refresh_one(prog, funs, i); }
            i += 1;
        }
    }

    fn refresh_one<F: Functions<V>>(&mut self, prog: &Program<V>, funs: &F, i: usize) {
        self.dirty[i] = false;
        self.active[i] = evaluate(&mut self.rels, funs, &prog.defs[i]);
        let p = defined(&prog.defs[i]);
        if table_mut(&mut self.rels, p).take_changed() {
            mark(&mut self.dirty, &prog.readers[p as usize]);
        }
    }

    // ─── Rules ───────────────────────────────────────────────────────────────

    /// Cause or suppress an event.  Returns whether it had not been yet.
    fn happen(&mut self, prog: &Program<V>, cause: bool, event: u32, row: &R) -> bool {
        let p = event as usize;
        if cause {
            if !self.caused[p].insert(dup(row)) { return false; }
            if table_mut(&mut self.rels, event).add(row) { mark(&mut self.dirty, &prog.readers[p]); }
            true
        } else {
            if !self.suppressed[p].insert(dup(row)) { return false; }
            if !self.caused[p].contains(row) {
                if table_mut(&mut self.rels, event).remove(row) {
                    mark(&mut self.dirty, &prog.readers[p]);
                }
            }
            true
        }
    }

    fn apply_for<F: Functions<V>>(
        &mut self, prog: &Program<V>, funs: &F, now: u64, rule: &Rule<V>, env: &Env<V>,
    ) -> bool {
        let mut args = Vec::new();
        if !terms(funs, env, &rule.args, &mut args) { return false; }
        let row = R::make(args);
        match &rule.when {
            When::Now => self.happen(prog, rule.cause, rule.event, &row),
            When::Delay(n, x) => {
                if self.last && *n == 0 { return self.happen(prog, rule.cause, rule.event, &row); }
                self.timed.push(now + *n, obligation(rule, row, *x, env));
                false
            }
            When::Next(n, x) => {
                self.counted.push(self.len + *n, obligation(rule, row, *x, env));
                false
            }
        }
    }

    /// Apply a rule.  Returns whether it causes or suppresses a new event.
    fn apply<F: Functions<V>>(&mut self, prog: &Program<V>, funs: &F, now: u64, rule: &Rule<V>)
        -> bool {
        let envs = clause(&self.rels, funs, &rule.trigger);
        let mut changed = false;
        let mut i = 0;
        while i < envs.len() {
            let c = self.apply_for(prog, funs, now, rule, &envs[i]);
            changed = changed || c;
            i += 1;
        }
        if changed { self.refresh(prog, funs); }
        changed
    }

    /// Apply each rule of a section once.
    fn pass<F: Functions<V>>(&mut self, prog: &Program<V>, funs: &F, now: u64, s: &Section<V>)
        -> bool {
        let mut changed = false;
        let mut i = 0;
        while i < s.rules.len() {
            let c = self.apply(prog, funs, now, &s.rules[i]);
            changed = changed || c;
            i += 1;
        }
        changed
    }

    fn run<F: Functions<V>>(&mut self, prog: &Program<V>, funs: &F, now: u64, s: &Section<V>) {
        let mut again = self.pass(prog, funs, now, s);
        while again && s.fixpoint { again = self.pass(prog, funs, now, s); }
    }

    // ─── Time-points ─────────────────────────────────────────────────────────

    /// Move the tables to a later time.
    fn advance(&mut self, prog: &Program<V>, now: u64) {
        let mut i = 0;
        while i < prog.defs.len() {
            self.advance_one(prog, now, i);
            i += 1;
        }
    }

    fn advance_one(&mut self, prog: &Program<V>, now: u64, i: usize) {
        match &prog.defs[i] {
            Def::Table { p, .. } => {
                let t = table_mut(&mut self.rels, *p);
                t.advance(now);
                if t.take_changed() { mark(&mut self.dirty, &prog.readers[*p as usize]); }
            }
            Def::Lagged { .. } => {}
            Def::Let { .. } => {}
            Def::Agg { .. } => {}
        }
    }

    /// Prepare the definitions for a new time-point.
    fn prepare(&mut self, prog: &Program<V>, now: u64) {
        let mut i = 0;
        while i < prog.defs.len() {
            self.prepare_one(prog, now, i);
            i += 1;
        }
    }

    fn prepare_one(&mut self, prog: &Program<V>, now: u64, i: usize) {
        match &prog.defs[i] {
            Def::Table { p, .. } => {
                table_mut(&mut self.rels, *p).arm();
                // What its clauses observed or removed, they do again.
                if self.active[i] { self.dirty[i] = true; }
            }
            Def::Lagged { p, a, b, .. } => {
                if !in_window(self.filled[i], *a, *b, now) {
                    let t = table_mut(&mut self.rels, *p);
                    t.clear();
                    if t.take_changed() { mark(&mut self.dirty, &prog.readers[*p as usize]); }
                }
            }
            Def::Let { .. } => {}
            Def::Agg { .. } => {}
        }
    }

    /// Forget the events of the previous time-point.
    fn forget_events(&mut self, prog: &Program<V>) {
        let mut p = 0;
        while p < self.input.len() {
            if self.has_events(p) { self.forget_one(prog, p); }
            p += 1;
        }
    }

    /// Whether `p` has happened, or been caused or suppressed.
    fn has_events(&self, p: usize) -> bool {
        if self.input[p].exceed(0) { return true; }
        if self.caused[p].exceed(0) { return true; }
        self.suppressed[p].exceed(0)
    }

    fn forget_one(&mut self, prog: &Program<V>, p: usize) {
        self.input[p] = Rows::new();
        self.caused[p] = Rows::new();
        self.suppressed[p] = Rows::new();
        match &mut self.rels[p] {
            Relation::Rows(t) => t.clear(),
            Relation::Test(_, _) => {}
            Relation::Check(_) => {}
        }
        mark(&mut self.dirty, &prog.readers[p]);
    }

    fn receive(&mut self, prog: &Program<V>, events: &Vec<(u32, R)>) {
        let mut i = 0;
        while i < events.len() {
            let (p, row) = &events[i];
            self.receive_one(prog, *p, row);
            i += 1;
        }
    }

    fn receive_one(&mut self, prog: &Program<V>, event: u32, row: &R) {
        let p = event as usize;
        if !self.input[p].insert(dup(row)) { return; }
        if table_mut(&mut self.rels, event).add(row) { mark(&mut self.dirty, &prog.readers[p]); }
    }

    fn fulfil(&mut self, prog: &Program<V>, due: &Vec<Obligation<V, R>>) {
        let mut i = 0;
        while i < due.len() {
            self.happen(prog, due[i].cause, due[i].event, &due[i].row);
            i += 1;
        }
    }

    /// The obligations that are not excused.
    fn required<F: Functions<V>>(
        &self, prog: &Program<V>, funs: &F, due: Vec<Obligation<V, R>>,
    ) -> Vec<Obligation<V, R>> {
        let mut out = Vec::new();
        let mut i = 0;
        while i < due.len() {
            if !excused(&self.rels, funs, &due[i].env, &prog.excuses[due[i].excuse]) {
                out.push(due[i].copy());
            }
            i += 1;
        }
        out
    }

    /// `Saturate`: react to `events` at the time `now`, when the effects `due` are
    /// required.  The tables must have been moved to this time.
    fn saturate<F: Functions<V>>(
        &mut self, prog: &Program<V>, funs: &F, now: u64, events: &Vec<(u32, R)>,
        due: &Vec<Obligation<V, R>>,
    ) {
        self.forget_events(prog);
        self.prepare(prog, now);
        self.receive(prog, events);
        self.fulfil(prog, due);
        self.refresh(prog, funs);
        let mut i = 0;
        while i < prog.sections.len() {
            self.run(prog, funs, now, &prog.sections[i]);
            i += 1;
        }
        self.commit(prog, funs, now);
        self.len += 1;
    }

    /// Keep the tables as they are now, and fill the lagged ones.
    fn commit<F: Functions<V>>(&mut self, prog: &Program<V>, funs: &F, now: u64) {
        // All lagged tables read the others as they are now.
        let mut fills: Vec<Vec<R>> = Vec::new();
        let mut i = 0;
        while i < prog.defs.len() {
            fills.push(fill(&self.rels, funs, &prog.defs[i]));
            i += 1;
        }
        i = 0;
        while i < prog.defs.len() {
            self.commit_one(prog, now, i, &fills[i]);
            i += 1;
        }
    }

    fn commit_one(&mut self, prog: &Program<V>, now: u64, i: usize, rows: &Vec<R>) {
        match &prog.defs[i] {
            Def::Table { p, .. } => table_mut(&mut self.rels, *p).disarm(),
            Def::Lagged { p, .. } => {
                let t = table_mut(&mut self.rels, *p);
                t.clear();
                add_all(t, rows);
                self.filled[i] = Some(now);
                if t.take_changed() { mark(&mut self.dirty, &prog.readers[*p as usize]); }
            }
            Def::Let { .. } => {}
            Def::Agg { .. } => {}
        }
    }

    // ─── The enforcer ────────────────────────────────────────────────────────

    /// `μ`: react to a time-point.  The events to cause and suppress are then in
    /// `caused` and `suppressed`.
    pub fn react<F: Functions<V>>(
        &mut self, prog: &Program<V>, funs: &F, now: u64, events: &Vec<(u32, R)>,
    ) {
        self.advance(prog, now);
        let due = self.counted.take(self.len);
        let due = self.required(prog, funs, due);
        self.last = false;
        self.saturate(prog, funs, now, events, &due);
    }

    /// `ν`: insert a time-point at the end of `now` if an effect is due, and return
    /// whether it has been.  Its events are those of `events`, and as in [`Self::react`].
    pub fn act<F: Functions<V>>(
        &mut self, prog: &Program<V>, funs: &F, now: u64, events: &Vec<(u32, R)>,
    ) -> bool {
        let due = self.timed.take(now);
        let next = self.counted.take(self.len);
        if due.len() == 0 && next.len() == 0 { return false; }
        self.advance(prog, now);
        let mut required = self.required(prog, funs, due);
        if required.len() == 0 && next.len() == 0 { return false; }
        let mut next = self.required(prog, funs, next);
        append(&mut required, &mut next);
        self.last = true;
        self.saturate(prog, funs, now, events, &required);
        true
    }
}

/// The new rows of a lagged table.
fn fill<V: Key, R: Tuple<V>, F: Functions<V>>(
    rels: &Vec<Relation<V, R>>, funs: &F, d: &Def<V>,
) -> Vec<R> {
    match d {
        Def::Lagged { cols, add, .. } => rows_of(rels, funs, add, cols),
        _ => Vec::new(),
    }
}

/// Whether `a ≤ now - filled ≤ b`.
fn in_window(filled: Option<u64>, a: u64, b: Option<u64>, now: u64) -> bool {
    match filled {
        None => false,
        Some(t) => {
            let gap = now - t;
            if gap < a { return false; }
            match b {
                None => true,
                Some(b) => gap <= b,
            }
        }
    }
}

fn obligation<V: Key, R: Tuple<V>>(rule: &Rule<V>, row: R, excuse: usize, env: &Env<V>)
    -> Obligation<V, R> {
    Obligation { cause: rule.cause, event: rule.event, row, excuse, env: env.copy() }
}

impl<V: Key, R: Key> Obligation<V, R> {
    fn copy(&self) -> Self {
        Obligation { cause: self.cause, event: self.event, row: dup(&self.row),
                     excuse: self.excuse, env: self.env.copy() }
    }
}

fn append<V: Key, R: Key>(a: &mut Vec<Obligation<V, R>>, b: &mut Vec<Obligation<V, R>>) {
    let mut i = 0;
    while i < b.len() {
        a.push(b[i].copy());
        i += 1;
    }
}

/// `n` empty sets.
fn no_rows<R: Key>(n: usize) -> Vec<Rows<R>> {
    let mut out = Vec::new();
    while out.len() < n { out.push(Rows::new()); }
    out
}

fn all_true(n: usize) -> Vec<bool> {
    let mut out = Vec::new();
    while out.len() < n { out.push(true); }
    out
}

fn never(n: usize) -> Vec<Option<u64>> {
    let mut out = Vec::new();
    while out.len() < n { out.push(None); }
    out
}

impl<V: Key, R: Tuple<V>> Engine<V, R> {
    /// The initial state.  The tables must be new; `windows` are those that have a window.
    pub fn new(prog: &Program<V>, mut rels: Vec<Relation<V, R>>,
               windows: &Vec<(u32, u64, Option<u64>)>) -> Self {
        let mut i = 0;
        while i < windows.len() {
            let (p, a, b) = windows[i];
            table_mut(&mut rels, p).set_window(a, b);
            i += 1;
        }
        let names = rels.len();
        let defs = prog.defs.len();
        Engine {
            rels, input: no_rows(names), caused: no_rows(names), suppressed: no_rows(names),
            dirty: all_true(defs), active: all_true(defs), filled: never(defs),
            timed: Agenda::new(), counted: Agenda::new(), len: 0, last: false,
        }
    }
}

#[cfg(feature = "runtime")]
impl<V: Key, R: Tuple<V>> Engine<V, R> {
    /// The last time at which an effect is due.
    pub fn last_deadline(&self) -> Option<u64> { self.timed.last() }
}
