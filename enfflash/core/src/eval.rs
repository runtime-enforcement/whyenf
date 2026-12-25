//! The evaluation of terms, filters and clauses.
//!
//! In Lean, see `lean/engine/EnfflashCore/Eval*.lean`.

use crate::coll::{dup, eq, Functions, Key, Tuple};
use crate::table::Table;

/// A term.  Variables and functions are numbered.
pub enum Term<V> {
    Var(u32),
    Const(V),
    App(u32, Box<Terms<V>>),
}

pub enum Terms<V> {
    Nil,
    Cons(Box<Term<V>>, Box<Terms<V>>),
}

/// A filter.  Relations (events, tables and lets) are numbered.
pub enum Filter<V> {
    True,
    False,
    Pred(u32, Box<Terms<V>>),
    And(Box<Filter<V>>, Box<Filter<V>>),
    Or(Box<Filter<V>>, Box<Filter<V>>),
    Not(Box<Filter<V>>),
}

/// An argument of a guard.
pub enum Arg<V> {
    Var(u32),
    Val(V),
}

pub enum Atom<V> {
    Pred(u32, Vec<Arg<V>>),
    Eq(u32, V),
}

/// `κ₁ or … or κₙ if φ`, or `if φ` if there are no guards.
pub struct Clause<V> {
    pub guards: Vec<Vec<Atom<V>>>,
    pub filter: Filter<V>,
}

/// What a relation contains.
pub enum Relation<V, R> {
    /// These rows.
    Rows(Table<V, R>),
    /// The values of the parameters that satisfy the clause.  It may only read
    /// relations with a smaller number.
    Test(Vec<Arg<V>>, Clause<V>),
    /// The rows that satisfy a test of the program.
    Check(u32),
}

/// The values of some variables.
#[cfg_attr(feature = "runtime", derive(Debug, Clone, serde::Serialize, serde::Deserialize))]
pub struct Env<V> {
    pub(crate) vars: Vec<(u32, V)>,
}

impl<V: Key> Env<V> {
    pub fn new() -> Self { Env { vars: Vec::new() } }

    pub fn get(&self, x: u32) -> Option<&V> {
        let mut i = 0;
        while i < self.vars.len() {
            if self.vars[i].0 == x { return Some(&self.vars[i].1); }
            i += 1;
        }
        None
    }

    /// Set a variable that has no value yet.
    pub fn bind(&mut self, x: u32, v: V) { self.vars.push((x, v)); }

    pub fn copy(&self) -> Self {
        let mut vars = Vec::with_capacity(self.vars.len() + 1);
        let mut i = 0;
        while i < self.vars.len() {
            vars.push((self.vars[i].0, dup(&self.vars[i].1)));
            i += 1;
        }
        Env { vars }
    }
}

/// The value of a term, if its variables have one.
pub fn term<V: Key, F: Functions<V>>(funs: &F, env: &Env<V>, t: &Term<V>) -> Option<V> {
    match t {
        Term::Var(x) => match env.get(*x) {
            Some(v) => Some(dup(v)),
            None => None,
        },
        Term::Const(v) => Some(dup(v)),
        Term::App(f, ts) => {
            let mut args = Vec::new();
            if terms(funs, env, ts, &mut args) { funs.call(*f, &args) } else { None }
        }
    }
}

/// Append the values of terms to `out`, if their variables have one.
pub fn terms<V: Key, F: Functions<V>>(funs: &F, env: &Env<V>, ts: &Terms<V>, out: &mut Vec<V>)
    -> bool {
    match ts {
        Terms::Nil => true,
        Terms::Cons(t, ts) => match term(funs, env, t) {
            None => false,
            Some(v) => { out.push(v); terms(funs, env, ts, out) }
        },
    }
}

/// Whether a filter holds.
pub fn holds<V: Key, R: Tuple<V>, F: Functions<V>>(
    rels: &Vec<Relation<V, R>>, funs: &F, env: &Env<V>, f: &Filter<V>,
) -> bool {
    match f {
        Filter::True => true,
        Filter::False => false,
        Filter::And(f, g) => holds(rels, funs, env, f) && holds(rels, funs, env, g),
        Filter::Or(f, g) => holds(rels, funs, env, f) || holds(rels, funs, env, g),
        Filter::Not(f) => !holds(rels, funs, env, f),
        Filter::Pred(p, ts) => {
            let mut args = Vec::new();
            if !terms(funs, env, ts, &mut args) { return false; }
            contains(rels, funs, *p, args)
        }
    }
}

/// Whether a relation has no rows, as far as is cheap to know.
fn empty<V: Key, R: Tuple<V>>(rels: &Vec<Relation<V, R>>, p: u32) -> bool {
    match &rels[p as usize] {
        Relation::Rows(t) => t.is_empty(),
        Relation::Test(_, _) => false,
        Relation::Check(_) => false,
    }
}

/// `false` only if the filter cannot hold, because it needs a row of an empty relation.
pub fn may_hold<V: Key, R: Tuple<V>>(rels: &Vec<Relation<V, R>>, f: &Filter<V>) -> bool {
    match f {
        Filter::True => true,
        Filter::False => false,
        Filter::Pred(p, _) => !empty(rels, *p),
        Filter::And(f, g) => may_hold(rels, f) && may_hold(rels, g),
        Filter::Or(f, g) => may_hold(rels, f) || may_hold(rels, g),
        Filter::Not(f) => may_fail(rels, f),
    }
}

/// `false` only if the filter cannot fail.
pub fn may_fail<V: Key, R: Tuple<V>>(rels: &Vec<Relation<V, R>>, f: &Filter<V>) -> bool {
    match f {
        Filter::True => false,
        Filter::False => true,
        Filter::Pred(_, _) => true,
        Filter::And(f, g) => may_fail(rels, f) || may_fail(rels, g),
        Filter::Or(f, g) => may_fail(rels, f) && may_fail(rels, g),
        Filter::Not(f) => may_hold(rels, f),
    }
}

/// `false` only if no valuation satisfies the atoms, because one reads an empty relation.
fn may_join<V: Key, R: Tuple<V>>(rels: &Vec<Relation<V, R>>, atoms: &Vec<Atom<V>>) -> bool {
    let mut i = 0;
    while i < atoms.len() {
        if let Atom::Pred(p, _) = &atoms[i] {
            if empty(rels, *p) { return false; }
        }
        i += 1;
    }
    true
}

/// Whether a relation contains a row.
pub fn contains<V: Key, R: Tuple<V>, F: Functions<V>>(
    rels: &Vec<Relation<V, R>>, funs: &F, p: u32, row: Vec<V>,
) -> bool {
    match &rels[p as usize] {
        Relation::Rows(t) => t.contains(&R::make(row)),
        Relation::Check(f) => funs.check(*f, &row),
        Relation::Test(params, c) => match with_cells(&Env::new(), params, &row) {
            None => false,
            Some(env) => satisfiable(rels, funs, env, c),
        },
    }
}

/// Whether `x` has the value `v`, if it has one.
fn agrees<V: Key>(env: &Env<V>, x: u32, v: &V) -> Option<bool> {
    match env.get(x) {
        None => None,
        Some(w) => Some(eq(v, w)),
    }
}

/// Make sure that `x` has the value `v`, if this is possible.
fn unify<V: Key>(env: &mut Env<V>, x: u32, v: &V) -> bool {
    match agrees(env, x, v) {
        None => { env.bind(x, dup(v)); true }
        Some(b) => b,
    }
}

/// Whether a clause holds for some extension of `env`.
pub fn satisfiable<V: Key, R: Tuple<V>, F: Functions<V>>(
    rels: &Vec<Relation<V, R>>, funs: &F, env: Env<V>, c: &Clause<V>,
) -> bool {
    if c.guards.len() == 0 { return holds(rels, funs, &env, &c.filter); }
    if !may_hold(rels, &c.filter) { return false; }
    let mut i = 0;
    while i < c.guards.len() {
        if may_join(rels, &c.guards[i]) && any_holds(rels, funs, &join(rels, env.copy(), &c.guards[i]), &c.filter) { return true; }
        i += 1;
    }
    false
}

/// Whether a filter holds for one of `envs`.
fn any_holds<V: Key, R: Tuple<V>, F: Functions<V>>(
    rels: &Vec<Relation<V, R>>, funs: &F, envs: &Vec<Env<V>>, f: &Filter<V>,
) -> bool {
    let mut i = 0;
    while i < envs.len() {
        if holds(rels, funs, &envs[i], f) { return true; }
        i += 1;
    }
    false
}

/// The extensions of `env` that satisfy all atoms.
fn join<V: Key, R: Tuple<V>>(
    rels: &Vec<Relation<V, R>>, env: Env<V>, atoms: &Vec<Atom<V>>,
) -> Vec<Env<V>> {
    let mut envs = Vec::new();
    envs.push(env);
    let mut i = 0;
    while i < atoms.len() {
        let mut next = Vec::new();
        let mut j = 0;
        while j < envs.len() {
            extend(rels, &envs[j], &atoms[i], &mut next);
            j += 1;
        }
        envs = next;
        i += 1;
    }
    envs
}

/// Append the extensions of `env` that satisfy `atom` to `out`.
fn extend<V: Key, R: Tuple<V>>(
    rels: &Vec<Relation<V, R>>, env: &Env<V>, atom: &Atom<V>, out: &mut Vec<Env<V>>,
) {
    match atom {
        Atom::Eq(x, v) => {
            if let Some(e) = with_value(env, *x, v) { out.push(e); }
        }
        Atom::Pred(p, args) => match &rels[*p as usize] {
            // Guards only read relations with rows.
            Relation::Test(_, _) => panic!(),
            Relation::Check(_) => panic!(),
            Relation::Rows(t) => with_rows(env, args, &t.candidates(&constraints(env, args)), out),
        },
    }
}

fn with_value<V: Key>(env: &Env<V>, x: u32, v: &V) -> Option<Env<V>> {
    let mut e = env.copy();
    if unify(&mut e, x, v) { Some(e) } else { None }
}

/// Append the extensions of `env` with which `args` is one of `rows` to `out`.
fn with_rows<V: Key, R: Tuple<V>>(
    env: &Env<V>, args: &Vec<Arg<V>>, rows: &Vec<R>, out: &mut Vec<Env<V>>,
) {
    let mut i = 0;
    while i < rows.len() {
        push_some(out, with_row(env, args, rows, i));
        i += 1;
    }
}

/// The extension of `env` with which `args` is row `i`, if there is one.
fn with_row<V: Key, R: Tuple<V>>(
    env: &Env<V>, args: &Vec<Arg<V>>, rows: &Vec<R>, i: usize,
) -> Option<Env<V>> {
    with_cells(env, args, rows[i].cells())
}

fn push_some<T>(out: &mut Vec<T>, x: Option<T>) {
    if let Some(x) = x { out.push(x); }
}

fn with_cells<V: Key>(env: &Env<V>, args: &Vec<Arg<V>>, cells: &[V]) -> Option<Env<V>> {
    if cells.len() != args.len() { return None; }
    let mut e = env.copy();
    if unify_args(&mut e, args, cells) { Some(e) } else { None }
}

/// The columns whose value is known.
fn constraints<V: Key>(env: &Env<V>, args: &Vec<Arg<V>>) -> Vec<(usize, V)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < args.len() {
        if let Some(v) = known(env, &args[i]) { out.push((i, v)); }
        i += 1;
    }
    out
}

fn known<V: Key>(env: &Env<V>, arg: &Arg<V>) -> Option<V> {
    match arg {
        Arg::Val(v) => Some(dup(v)),
        Arg::Var(x) => match env.get(*x) {
            Some(v) => Some(dup(v)),
            None => None,
        },
    }
}

fn unify_args<V: Key>(env: &mut Env<V>, args: &Vec<Arg<V>>, cells: &[V]) -> bool {
    let mut i = 0;
    while i < args.len() {
        let ok = match &args[i] {
            Arg::Val(v) => eq(v, &cells[i]),
            Arg::Var(x) => unify(env, *x, &cells[i]),
        };
        if !ok { return false; }
        i += 1;
    }
    true
}

/// The valuations that satisfy a clause, perhaps several times.  Without guards, the
/// filter must have no variables.
pub fn clause<V: Key, R: Tuple<V>, F: Functions<V>>(
    rels: &Vec<Relation<V, R>>, funs: &F, c: &Clause<V>,
) -> Vec<Env<V>> {
    let mut out = Vec::new();
    if c.guards.len() == 0 {
        let env = Env::new();
        if holds(rels, funs, &env, &c.filter) { out.push(env); }
    }
    if !may_hold(rels, &c.filter) { return out; }
    let mut i = 0;
    while i < c.guards.len() {
        if !may_join(rels, &c.guards[i]) { i += 1; continue; }
        let envs = join(rels, Env::new(), &c.guards[i]);
        let mut j = 0;
        while j < envs.len() {
            if holds(rels, funs, &envs[j], &c.filter) { out.push(envs[j].copy()); }
            j += 1;
        }
        i += 1;
    }
    out
}
