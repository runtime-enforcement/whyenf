//! `--label`: which labelled rules gave each action. No theorem says that the labels are right: they explain
//! the output, which the theorem covers with or without `--label`.
//!
//! The engine notes, in each time-point, the section and rule it applies, each effect a rule gives with its
//! valuation and when it is due, and each deferred effect it carries out (`engine::Note`). From them, as the old
//! engine did:
//! - an effect gets the labels of its rule, and those of the rows of internal events (`Cau_…`, `Sup_…`) that the
//!   rule's guards matched, if an earlier rule of the same time-point caused them with labels;
//! - the first rule that gives an effect in a time-point decides its labels;
//! - a deferred effect gets its labels when it is made, and keeps them until it is due: the one carried out is the
//!   one due then, with the same excuse and valuation. Once its due has passed (carried out or excused), it is gone.
//!
//! A deferred effect whose making was not seen (it was made before the state file was saved) gets the labels of
//! every rule that can defer it, marked as uncertain.

use crate::core_engine::EV as Value;
use crate::core_engine::CRow;
use enfflash_core::engine::{Due, Engine, Note, Program, When};
use enfflash_core::eval::{Arg, Atom, Clause, Env};
use std::collections::{BTreeMap, BTreeSet};

/// An effect: cause or suppress, the relation, the row.
type Key = (bool, u32, CRow);
/// A deferred effect: when it is due (by time: true; by time-point: false), the effect, its excuse and valuation.
type Pending = ((bool, u64), bool, u32, CRow, usize, Vec<(u32, Value)>);

pub struct Labels {
    /// The labels of each rule, section by section.
    rules: Vec<Vec<Vec<String>>>,
    /// For each effect, the labels of the rules that can defer it, and those that they can inherit.
    deferring: BTreeMap<(bool, u32), Vec<String>>,
    /// The labels of deferred effects, from when they were made.
    pending: BTreeMap<Pending, Vec<String>>,
    /// The labels of the effects of the last time-point read, and whether they are uncertain.
    now: BTreeMap<Key, (Vec<String>, bool)>,
}

fn union(out: &mut Vec<String>, ls: &[String]) {
    for l in ls { if !out.contains(l) { out.push(l.clone()); } }
}

fn vars(env: &Env<Value>) -> Vec<(u32, Value)> { Engine::<Value, CRow>::vars_of(env).clone() }

/// The relations that the guards of a clause read.
fn reads(c: &Clause<Value>) -> BTreeSet<u32> {
    c.guards.iter().flatten().filter_map(|a| match a { Atom::Pred(p, _) => Some(*p), _ => None }).collect()
}

impl Labels {
    pub fn new(rules: Vec<Vec<Vec<String>>>, prog: &Program<Value>) -> Labels {
        // what each rule can pass on: its labels, and those of the rules that can cause what its guards read
        let all: Vec<(&enfflash_core::engine::Rule<Value>, Vec<String>)> = prog.sections.iter().enumerate()
            .flat_map(|(i, s)| s.rules.iter().enumerate().map(move |(j, r)| (i, j, r)))
            .map(|(i, j, r)| (r, rules.get(i).and_then(|x| x.get(j)).cloned().unwrap_or_default()))
            .collect();
        let mut can: Vec<Vec<String>> = all.iter().map(|(_, l)| l.clone()).collect();
        loop {
            let mut caused: BTreeMap<u32, Vec<String>> = BTreeMap::new();
            for ((r, _), l) in all.iter().zip(&can) { if r.cause { union(caused.entry(r.event).or_default(), l); } }
            let mut changed = false;
            for ((r, _), l) in all.iter().zip(can.iter_mut()) {
                for p in reads(&r.trigger) {
                    if let Some(ls) = caused.get(&p) {
                        let n = l.len(); union(l, ls); changed |= l.len() != n;
                    }
                }
            }
            if !changed { break; }
        }
        let mut deferring: BTreeMap<(bool, u32), Vec<String>> = BTreeMap::new();
        for ((r, _), l) in all.iter().zip(&can) {
            if !matches!(r.when, When::Now) { union(deferring.entry((r.cause, r.event)).or_default(), l); }
        }
        Labels { rules, deferring, pending: BTreeMap::new(), now: BTreeMap::new() }
    }

    /// After a step at the time `time`: `ran` if the engine ran its rules (a reaction, or an inserted time-point),
    /// and `len` the number of time-points after it. Only then are the notes those of this step.
    pub fn read(&mut self, prog: &Program<Value>, notes: &[Note<Value, CRow>], time: u64, proactive: bool, ran: bool,
                len: u64) {
        // the number of the time-point whose effects were due in this step
        let point = if ran { len.saturating_sub(1) } else { len };
        if ran {
            self.now.clear();
            let (mut s, mut r) = (0, 0);
            for n in notes {
                match n {
                    Note::Section(i) => s = *i,
                    Note::Step(..) => {}
                    Note::Rule(j) => r = *j,
                    Note::Apply { due, excuse, cause, event, row, env } => {
                        let mut ls = self.rules.get(s).and_then(|x| x.get(r)).cloned().unwrap_or_default();
                        if let Some(rule) = prog.sections.get(s).and_then(|x| x.rules.get(r)) {
                            self.inherited(&rule.trigger, env, &mut ls);
                        }
                        match due {
                            Due::Now => { self.now.entry((*cause, *event, row.clone())).or_insert((ls, false)); }
                            Due::Time(t) => { self.pending.entry(((true, *t), *cause, *event, row.clone(), *excuse, vars(env))).or_insert(ls); }
                            Due::Point(k) => { self.pending.entry(((false, *k), *cause, *event, row.clone(), *excuse, vars(env))).or_insert(ls); }
                        }
                    }
                    Note::Fulfil { cause, event, row, excuse, env } => {
                        let key = |d| (d, *cause, *event, row.clone(), *excuse, vars(env));
                        // by time only in a proactive step (`act`); by time-point in both
                        let found = (if proactive { self.pending.remove(&key((true, time))) } else { None })
                            .or_else(|| self.pending.remove(&key((false, point))));
                        let v = match found {
                            Some(ls) => (ls, false),
                            None => (self.deferring.get(&(*cause, *event)).cloned().unwrap_or_default(), true),
                        };
                        self.now.entry((*cause, *event, row.clone())).or_insert(v);
                    }
                }
            }
        }
        // what was due in this step is gone from the engine: carried out above, or excused
        self.pending.retain(|(d, ..), _| match d {
            (true, t) => !(proactive && *t <= time),
            (false, k) => *k > point,
        });
    }

    /// The labels of the caused rows of internal events that the guards match with `env`.
    fn inherited(&self, c: &Clause<Value>, env: &Env<Value>, out: &mut Vec<String>) {
        for g in &c.guards {
            for a in g {
                if let Atom::Pred(rel, args) = a {
                    let mut cells = Vec::new();
                    for x in args {
                        match x {
                            Arg::Var(v) => match env.get(*v) { Some(y) => cells.push(y.clone()), None => break },
                            Arg::Val(y) => cells.push(y.clone()),
                        }
                    }
                    if cells.len() != args.len() { continue; }
                    let row = <CRow as enfflash_core::coll::Tuple<Value>>::make(cells);
                    if let Some((ls, _)) = self.now.get(&(true, *rel, row)) { union(out, ls); }
                }
            }
        }
    }

    /// The labels of an action of the last time-point read, and whether they are uncertain.
    pub fn of(&self, cause: bool, event: u32, row: &CRow) -> (Vec<String>, bool) {
        self.now.get(&(cause, event, row.clone())).cloned().unwrap_or_default()
    }
}
