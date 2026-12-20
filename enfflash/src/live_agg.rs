//! Aggregations maintained from the changes of the table they range over.
//!
//! An `agg let` whose operand is just a table, such as `SUM(v; a; ONCE[0,31d] P(a,k,v))`,
//! need not be recomputed at every time-point.  The table logs the rows that it
//! gains and loses (see [`crate::table::Feed`]), also when they expire or when an
//! update is undone, and only the groups of these rows are updated.  The cost is
//! thus that of the changes, whatever the size of the table.

use std::collections::BTreeMap;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use crate::ast::*;
use crate::names::Name;
use crate::table::{Feed, Table};

/// Where a column of the result comes from.
#[derive(Debug, Clone, Copy)]
enum Col { Group(usize), Result }

/// The state of one group; `count` is positive.
#[derive(Debug, Default)]
struct Group {
    count: i64,
    /// Modulo 2^64, as in [`GroupAccum`](crate::engine), so it can be decreased.
    sum: i64,
    /// The values with their multiplicities (`MIN` and `MAX` only).
    values: BTreeMap<Value, usize>,
}

#[derive(Debug)]
pub struct LiveAgg {
    /// The table aggregated, and the index of our feed there.
    pub source: Name,
    pub feed: usize,
    op: AggOp,
    /// The positions in the source of the aggregated value and the group columns.
    value: usize,
    group_cols: Vec<usize>,
    columns: Vec<Col>,
    groups: HashMap<Vec<Value>, Group>,
    /// The current row of each group in the result table.
    results: HashMap<Vec<Value>, Row>,
}

impl LiveAgg {
    /// The state for `ad`, if it can be maintained: its operand must be a single
    /// table with a distinct variable in every column, so that rows and valuations
    /// correspond, and its operator must be exactly invertible, which excludes
    /// sums of floats.
    pub fn new(ad: &AggLetDef, tables: &[TableDef]) -> Option<LiveAgg> {
        let [conj] = ad.clause.patterns.as_slice() else { return None; };
        let [GuardPattern::Event(pat)] = conj.as_slice() else { return None; };
        if !matches!(ad.clause.filter, FilterExpr::BoolLit(true)) { return None; }
        let td = tables.iter().find(|t| t.name == pat.name && !t.lagged)?;
        if pat.args.len() != td.columns.len() { return None; }
        let vars: Vec<Name> = pat.args.iter()
            .map(|a| match a { PatternArg::Var(v) => Some(*v), _ => None })
            .collect::<Option<_>>()?;
        if vars.iter().collect::<HashSet<_>>().len() != vars.len() { return None; }
        let position = |n: Name| vars.iter().position(|v| *v == n);
        let TermExpr::Var(v) = &ad.term else { return None; };
        let value = position(*v)?;
        match ad.op {
            AggOp::Cnt | AggOp::Min | AggOp::Max => {}
            AggOp::Sum | AggOp::Avg if td.columns[value].1 == Ty::Int => {}
            _ => return None,
        }
        let group_cols = ad.groups.iter().map(|g| position(*g)).collect::<Option<_>>()?;
        let columns = ad.columns.iter().map(|(n, _)| {
            if *n == ad.result.0 { Some(Col::Result) }
            else { ad.groups.iter().position(|g| g == n).map(Col::Group) }
        }).collect::<Option<_>>()?;
        Some(LiveAgg {
            source: pat.name, feed: 0, op: ad.op, value, group_cols, columns,
            groups: HashMap::default(), results: HashMap::default(),
        })
    }

    /// Bring the result table `out` up to date with `source`, whose changes since
    /// the last call are `feed`.  Returns false if a value is not of the declared
    /// type, in which case this state must no longer be used.
    #[must_use]
    pub fn update(&mut self, feed: Feed, source: &Table, out: &mut Table) -> bool {
        let mut dirty: HashSet<Vec<Value>> = HashSet::default();
        match feed {
            Feed::Changes(changes) => {
                for (inserted, row) in changes.iter() {
                    if !self.apply(*inserted, row, &mut dirty) { return false; }
                }
            }
            Feed::Stale => {
                self.groups.clear();
                self.results.clear();
                out.clear();
                for row in source.iter() {
                    if !self.apply(true, row, &mut dirty) { return false; }
                }
            }
        }
        for key in dirty {
            let new = self.groups.get(&key).map(|g| self.result_row(&key, g));
            if self.results.get(&key) == new.as_ref() { continue; }
            if let Some(old) = self.results.remove(&key) { out.remove(&old); }
            if let Some(row) = new {
                out.add(row.clone());
                self.results.insert(key, row);
            }
        }
        true
    }

    fn apply(&mut self, inserted: bool, row: &Row, dirty: &mut HashSet<Vec<Value>>) -> bool {
        let v = &row[self.value];
        let n = match (self.op, v) {
            (AggOp::Sum | AggOp::Avg, Value::Int(n)) => *n,
            (AggOp::Sum | AggOp::Avg, _) => return false,
            _ => 0,
        };
        let ordered = matches!(self.op, AggOp::Min | AggOp::Max);
        let key: Vec<Value> = self.group_cols.iter().map(|c| row[*c].clone()).collect();
        let g = self.groups.entry(key.clone()).or_default();
        if inserted {
            g.count += 1;
            g.sum = g.sum.wrapping_add(n);
            if ordered { *g.values.entry(v.clone()).or_insert(0) += 1; }
        } else {
            g.count -= 1;
            g.sum = g.sum.wrapping_sub(n);
            if ordered {
                if let Some(c) = g.values.get_mut(v) {
                    *c -= 1;
                    if *c == 0 { g.values.remove(v); }
                }
            }
        }
        if g.count == 0 { self.groups.remove(&key); }
        dirty.insert(key);
        true
    }

    fn result_row(&self, key: &[Value], g: &Group) -> Row {
        let result = match self.op {
            AggOp::Cnt => Value::Int(g.count),
            AggOp::Sum => Value::Int(g.sum),
            AggOp::Avg => Value::Int(g.sum / g.count),
            AggOp::Min => g.values.keys().next().unwrap().clone(),
            AggOp::Max => g.values.keys().next_back().unwrap().clone(),
            AggOp::Med | AggOp::Std => unreachable!("excluded by LiveAgg::new"),
        };
        self.columns.iter().map(|c| match c {
            Col::Group(i) => key[*i].clone(),
            Col::Result => result.clone(),
        }).collect()
    }
}
