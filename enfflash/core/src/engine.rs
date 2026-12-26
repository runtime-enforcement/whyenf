//! The enforcer of an EF program.
//!
//! [`Engine::react`] is `μ`, and [`Engine::act`] is `ν`.

use crate::coll::{dup, Agenda, Functions, Groups, Key, Map, Rows, Tuple};
use crate::eval::{clause, satisfiable, terms, Arg, Atom, Clause, Env, Filter, Relation, Terms};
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
    pub(crate) cause: bool,
    pub(crate) event: u32,
    pub(crate) row: R,
    pub(crate) excuse: usize,
    pub(crate) env: Env<V>,
}

/// For `--label`: what the engine did in the current time-point, in order. The engine only writes these; the
/// driver reads them, after a reaction or an inserted time-point, to tell which rules gave an action.
pub enum Note<V, R> {
    /// The rules of section `i` of the program come next.
    Section(usize),
    /// Rule `j` of that section comes next.
    Rule(usize),
    /// That rule, with the valuation `env`, gave the effect `row` of `event`, due when `due` says, unless the excuse
    /// `excuse` applies then (if it is deferred).
    Apply { due: Due, excuse: usize, cause: bool, event: u32, row: R, env: Env<V> },
    /// A deferred effect was carried out: the one with this excuse and valuation.
    Fulfil { cause: bool, event: u32, row: R, excuse: usize, env: Env<V> },
    /// The step at this time begins (`true`: a proactive one); the notes after it, up to the next, are its own.
    Step(u64, bool),
}

/// When an effect is due: in this time-point, at the end of a time, or at a time-point (by its number).
pub enum Due {
    Now,
    Time(u64),
    Point(u64),
}

/// When the effect of a rule applied at the time `now` and in the time-point `len` is due (`last`: no other
/// time-point can follow at its time), as `apply_for` decides it.
fn due_of(w: &When, last: bool, now: u64, len: u64) -> Due {
    match w {
        When::Now => Due::Now,
        When::Delay(n, _) => if last && *n == 0 { Due::Now } else { Due::Time(now + *n) },
        When::Next(n, _) => Due::Point(len + *n),
    }
}

/// The excuse of a deferred effect (0 for one that is not deferred).
fn excuse_of(w: &When) -> usize {
    match w {
        When::Now => 0,
        When::Delay(_, x) => *x,
        When::Next(_, x) => *x,
    }
}

/// An aggregation over a single table, maintained from the changes of that table.
pub struct Live<R> {
    /// The table, and the rows it had when last seen.
    pub(crate) source: u32,
    pub(crate) snap: Rows<R>,
    /// The variable of each of its columns.
    pub(crate) cols: Vec<u32>,
    /// The rows of the table, by group.
    pub(crate) members: Map<R, Rows<R>>,
    /// The rows of the result, by group.
    pub(crate) results: Map<R, Vec<R>>,
}

/// The state of an enforcer.
pub struct Engine<V, R> {
    /// The current value of each relation.
    pub(crate) rels: Vec<Relation<V, R>>,
    /// The events of this time-point, by name: those that happened, and those caused
    /// and suppressed so far.
    pub input: Vec<Rows<R>>,
    pub caused: Vec<Rows<R>>,
    pub suppressed: Vec<Rows<R>>,
    /// The relations that have events in `input`, `caused` or `suppressed`, perhaps twice.
    pub(crate) eventful: Vec<u32>,
    /// Definitions that must be evaluated again, or lagged tables that must be filled
    /// again at the end of the time-point.
    pub(crate) dirty: Vec<bool>,
    /// Tables whose clauses were satisfied when last evaluated.
    pub(crate) active: Vec<bool>,
    /// When each lagged table was filled.
    pub(crate) filled: Vec<Option<u64>>,
    /// Obligations by time, and by the number of the time-point.
    pub(crate) timed: Agenda<Obligation<V, R>>,
    pub(crate) counted: Agenda<Obligation<V, R>>,
    /// The number of time-points so far.
    pub(crate) len: u64,
    /// Whether the current time-point is the last one at its time.
    pub(crate) last: bool,
    /// For each definition, if it is an aggregation maintained from the changes of its
    /// table, its state.
    pub(crate) live: Vec<Option<Live<R>>>,
    /// With `--label`, the notes of the steps since the driver last took them (`Tool::take_notes`, after each entry);
    /// `None` without it.
    pub(crate) notes: Option<Vec<Note<V, R>>>,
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

fn insert_all<R: Key>(set: &mut Rows<R>, rows: &Vec<R>) {
    let mut i = 0;
    while i < rows.len() {
        set.insert(dup(&rows[i]));
        i += 1;
    }
}

/// Make `rows` the rows of a table that has no window, changing only what differs.
fn set_rows<V: Key, R: Tuple<V>>(t: &mut Table<V, R>, rows: &Vec<R>) {
    let mut new: Rows<R> = Rows::new();
    insert_all(&mut new, rows);
    let stale = absent(&t.candidates(&Vec::new()), &new);
    remove_all(t, &stale);
    add_all(t, rows);
}

/// The rows that are not in `set`.
fn absent<R: Key>(rows: &Vec<R>, set: &Rows<R>) -> Vec<R> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < rows.len() {
        if !set.contains(&rows[i]) { out.push(dup(&rows[i])); }
        i += 1;
    }
    out
}

/// The variables of an atom `p(x̄)`, if they are distinct.
fn distinct_vars<V>(args: &Vec<Arg<V>>) -> Option<Vec<u32>> {
    let mut out: Vec<u32> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match &args[i] {
            Arg::Val(_) => return None,
            Arg::Var(x) => {
                if has_var(&out, *x) { return None; }
                out.push(*x);
            }
        }
        i += 1;
    }
    Some(out)
}

fn has_var(xs: &Vec<u32>, x: u32) -> bool {
    let mut i = 0;
    while i < xs.len() {
        if xs[i] == x { return true; }
        i += 1;
    }
    false
}

/// If `d` is an aggregation over a single table, `p(x̄)` with distinct variables `x̄`, one
/// for each column, then `p` and `x̄`.
fn live_source<V: Key, R: Tuple<V>>(rels: &Vec<Relation<V, R>>, d: &Def<V>) -> Option<(u32, Vec<u32>)> {
    match d {
        Def::Agg { body, .. } => {
            if body.guards.len() != 1 || body.guards[0].len() != 1 { return None; }
            if !matches!(body.filter, Filter::True) { return None; }
            match &body.guards[0][0] {
                Atom::Pred(p, args) => {
                    match &rels[*p as usize] {
                        Relation::Rows(t) => if t.width() != args.len() { return None; },
                        _ => return None,
                    }
                    match distinct_vars(args) {
                        None => None,
                        Some(cols) => Some((*p, cols)),
                    }
                }
                Atom::Eq(_, _) => None,
            }
        }
        _ => None,
    }
}

/// Bring an aggregation up to date with the changes of its table.
fn update_live<V: Key, R: Tuple<V>, F: Functions<V>>(
    rels: &mut Vec<Relation<V, R>>, funs: &F, d: &Def<V>, l: &mut Live<R>,
) {
    let (p, f, args, groups) = match d {
        Def::Agg { p, f, args, groups, .. } => (*p, *f, args, groups),
        _ => panic!(),
    };
    let mut touched: Rows<R> = Rows::new();
    let (added, removed) = table_mut(rels, l.source).diff(&l.snap);
    let mut j = 0;
    while j < added.len() {
        l.snap.insert(dup(&added[j]));
        member(l, groups, true, &added[j], &mut touched);
        j += 1;
    }
    j = 0;
    while j < removed.len() {
        l.snap.remove(&removed[j]);
        member(l, groups, false, &removed[j], &mut touched);
        j += 1;
    }
    let keys = touched.to_vec();
    let mut k = 0;
    while k < keys.len() {
        regroup(rels, funs, p, f, args, l, &keys[k]);
        k += 1;
    }
}

/// Add a row of the table to its group, or remove it.
fn member<V: Key, R: Tuple<V>>(
    l: &mut Live<R>, groups: &Vec<u32>, active: bool, r: &R, touched: &mut Rows<R>,
) {
    let env = valuation(&l.cols, r.cells());
    let key = match project(&env, groups) { Some(k) => R::make(k), None => panic!() };
    let mut rows = match l.members.remove(&key) { Some(rows) => rows, None => Rows::new() };
    if active { rows.insert(dup(r)); } else { rows.remove(r); }
    if rows.exceed(0) { l.members.insert(dup(&key), rows); }
    touched.insert(key);
}

/// Compute the result of a group again.
fn regroup<V: Key, R: Tuple<V>, F: Functions<V>>(
    rels: &mut Vec<Relation<V, R>>, funs: &F, p: u32, f: u32, args: &Terms<V>, l: &mut Live<R>, key: &R,
) {
    let t = table_mut(rels, p);
    let old = match l.results.remove(key) { Some(old) => old, None => Vec::new() };
    remove_all(t, &old);
    if let Some(rows) = l.members.remove(key) {
        let out = group_results(funs, f, args, &l.cols, key, &rows);
        add_all(t, &out);
        l.members.insert(dup(key), rows);
        l.results.insert(dup(key), out);
    }
}

/// The rows of the result of a group.
fn group_results<V: Key, R: Tuple<V>, F: Functions<V>>(
    funs: &F, f: u32, args: &Terms<V>, cols: &Vec<u32>, key: &R, rows: &Rows<R>,
) -> Vec<R> {
    let members = rows.to_vec();
    let mut vals = Vec::new();
    let mut i = 0;
    while i < members.len() {
        let env = valuation(cols, members[i].cells());
        let mut v = Vec::new();
        assert!(terms(funs, &env, args, &mut v));
        vals.push(v);
        i += 1;
    }
    let mut out = Vec::new();
    append_results(&mut out, key, funs.aggregate(f, &vals));
    out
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
            set_rows(table_mut(rels, *p), &rows);
            false
        }
        Def::Agg { p, f, args, groups, vars, body } => {
            let rows = aggregate(rels, funs, *f, args, groups, vars, body);
            set_rows(table_mut(rels, *p), &rows);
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
            if self.dirty[i] && !is_lagged(&prog.defs[i]) { self.refresh_one(prog, funs, i); }
            i += 1;
        }
    }

    fn refresh_one<F: Functions<V>>(&mut self, prog: &Program<V>, funs: &F, i: usize) {
        self.dirty[i] = false;
        self.active[i] = match &mut self.live[i] {
            Some(l) => { update_live(&mut self.rels, funs, &prog.defs[i], l); false }
            None => evaluate(&mut self.rels, funs, &prog.defs[i]),
        };
        let p = defined(&prog.defs[i]);
        if table_mut(&mut self.rels, p).take_changed() {
            mark(&mut self.dirty, &prog.readers[p as usize]);
        }
    }

    // ─── Rules ───────────────────────────────────────────────────────────────

    /// Whether the engine keeps notes (`--label`).
    fn noting(&self) -> bool {
        match &self.notes { Some(_) => true, None => false }
    }

    /// Add a note, if the engine keeps them.
    pub(crate) fn note(&mut self, n: Note<V, R>) {
        match &mut self.notes { Some(ns) => ns.push(n), None => {} }
    }

    /// Cause or suppress an event.  Returns whether it had not been yet.
    fn happen(&mut self, prog: &Program<V>, cause: bool, event: u32, row: &R) -> bool {
        let p = event as usize;
        if cause {
            if !self.caused[p].insert(dup(row)) { return false; }
            self.eventful.push(event);
            if table_mut(&mut self.rels, event).add(row) { mark(&mut self.dirty, &prog.readers[p]); }
            true
        } else {
            if !self.suppressed[p].insert(dup(row)) { return false; }
            self.eventful.push(event);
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
        if self.noting() {
            let due = due_of(&rule.when, self.last, now, self.len);
            let excuse = excuse_of(&rule.when);
            self.note(Note::Apply { due, excuse, cause: rule.cause, event: rule.event, row: dup(&row), env: env.copy() });
        }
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
            if self.noting() { self.note(Note::Rule(i)); }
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
                let t = table_mut(&mut self.rels, *p);
                t.arm();
                // What its clauses observed, they observe again.  Without a window, this
                // changes nothing.
                if self.active[i] && t.is_windowed() { self.dirty[i] = true; }
            }
            Def::Lagged { p, a, b, .. } => {
                if !in_window(self.filled[i], *a, *b, now) {
                    self.dirty[i] = true;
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
    pub(crate) fn forget_events(&mut self, prog: &Program<V>) {
        let eventful = std::mem::replace(&mut self.eventful, Vec::new());
        let mut i = 0;
        while i < eventful.len() {
            let p = eventful[i] as usize;
            if self.has_events(p) { self.forget_one(prog, p); }
            i += 1;
        }
    }

    /// Whether `p` has happened, or been caused or suppressed.
    fn has_events(&self, p: usize) -> bool {
        if self.input[p].exceed(0) { return true; }
        if self.caused[p].exceed(0) { return true; }
        self.suppressed[p].exceed(0)
    }

    fn forget_one(&mut self, prog: &Program<V>, p: usize) {
        self.input[p].clear();
        self.caused[p].clear();
        self.suppressed[p].clear();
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
        self.eventful.push(event);
        if table_mut(&mut self.rels, event).add(row) { mark(&mut self.dirty, &prog.readers[p]); }
    }

    fn fulfil(&mut self, prog: &Program<V>, due: &Vec<Obligation<V, R>>) {
        let mut i = 0;
        while i < due.len() {
            if self.noting() {
                self.note(Note::Fulfil { cause: due[i].cause, event: due[i].event, row: dup(&due[i].row),
                                         excuse: due[i].excuse, env: due[i].env.copy() });
            }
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
            if self.noting() { self.note(Note::Section(i)); }
            self.run(prog, funs, now, &prog.sections[i]);
            i += 1;
        }
        self.commit(prog, funs, now);
        self.len += 1;
    }

    /// Keep the tables as they are now, and fill the lagged ones.
    fn commit<F: Functions<V>>(&mut self, prog: &Program<V>, funs: &F, now: u64) {
        // All lagged tables read the others as they are now.
        let mut fills: Vec<Option<Vec<R>>> = Vec::new();
        let mut i = 0;
        while i < prog.defs.len() {
            fills.push(if self.dirty[i] && is_lagged(&prog.defs[i]) {
                self.dirty[i] = false;
                Some(fill(&self.rels, funs, &prog.defs[i]))
            } else { None });
            i += 1;
        }
        i = 0;
        while i < prog.defs.len() {
            self.commit_one(prog, now, i, &fills[i]);
            i += 1;
        }
    }

    fn commit_one(&mut self, prog: &Program<V>, now: u64, i: usize, rows: &Option<Vec<R>>) {
        match &prog.defs[i] {
            Def::Table { p, .. } => table_mut(&mut self.rels, *p).disarm(),
            Def::Lagged { p, .. } => {
                self.filled[i] = Some(now);
                let rows = match rows { Some(rows) => rows, None => return };
                let t = table_mut(&mut self.rels, *p);
                set_rows(t, rows);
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

fn is_lagged<V>(d: &Def<V>) -> bool {
    match d {
        Def::Lagged { .. } => true,
        _ => false,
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
        let mut live = Vec::new();
        while live.len() < defs {
            let l = match live_source(&rels, &prog.defs[live.len()]) {
                None => None,
                Some((source, cols)) => {
                    Some(Live { source, snap: Rows::new(), cols, members: Map::new(), results: Map::new() })
                }
            };
            live.push(l);
        }
        Engine {
            rels, input: no_rows(names), caused: no_rows(names), suppressed: no_rows(names),
            eventful: Vec::new(), dirty: all_true(defs), active: all_true(defs), filled: never(defs),
            timed: Agenda::new(), counted: Agenda::new(), len: 0, last: false, live, notes: None,
        }
    }
}

impl<V: Key, R: Tuple<V>> Engine<V, R> {
    /// The relations that may have events, perhaps several times.
    pub fn eventful(&self) -> &Vec<u32> { &self.eventful }
}

#[cfg(feature = "runtime")]
impl<V: Key, R: Tuple<V>> Engine<V, R> {
    /// The last time at which an effect is due.
    pub fn last_deadline(&self) -> Option<u64> { self.timed.last() }


    /// For `--verbose`: the number of rows of each relation that holds rows.
    pub fn sizes(&self) -> Vec<Option<usize>> {
        self.rels.iter().map(|r| match r { Relation::Rows(t) => Some(t.rows().len()), _ => None }).collect()
    }

    /// For `--label`: the notes of the current time-point, if the engine keeps them; the number of time-points so
    /// far; and the variables of a valuation.
    pub fn notes(&self) -> Option<&Vec<Note<V, R>>> { self.notes.as_ref() }
    pub fn len(&self) -> u64 { self.len }
    pub fn vars_of(env: &Env<V>) -> &Vec<(u32, V)> { &env.vars }

    /// For `--verbose`: the number of obligations pending, by time and by time-point.
    pub fn pending(&self) -> (usize, usize) { (self.timed.count(), self.counted.count()) }
}
