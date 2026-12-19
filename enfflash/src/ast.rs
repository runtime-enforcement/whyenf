/// AST types for enfflash programs and logs.

use std::fmt;
use std::sync::Arc;
use std::collections::HashSet;
use serde::{Serialize, Deserialize};
pub use crate::names::{BitSet, Name, NameMap, NameSet};

// ─── Value types ─────────────────────────────────────────────────────────────

#[derive(Debug, Clone, PartialOrd, Eq, Ord, Hash, Serialize, Deserialize)]
pub enum Value {
    Int(i64),
    Float(OrderedFloat),
    // `Arc<str>` rather than `String`: Values are cloned constantly (every env
    // extension, table-row match, key tuple), and a refcount bump is far cheaper
    // than a heap allocation + memcpy.  Arc<str> is Send+Sync so parallel mode is
    // unaffected.
    Str(Arc<str>),
    Bool(bool),
}

// Manual PartialEq so equal interned strings short-circuit on pointer identity
// before falling back to a content compare.  Consistent with the derived
// Ord/Hash because pointer equality implies content equality.
impl PartialEq for Value {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Value::Int(a), Value::Int(b)) => a == b,
            (Value::Float(a), Value::Float(b)) => a == b,
            (Value::Str(a), Value::Str(b)) => Arc::ptr_eq(a, b) || a == b,
            (Value::Bool(a), Value::Bool(b)) => a == b,
            _ => false,
        }
    }
}

/// Intern a string into a shared `Arc<str>`.  All equal strings parsed from the
/// log or program share one allocation, so `Value` equality is usually a single
/// pointer compare.  Thread-local pool: each thread (parallel workers) interns
/// independently, which only costs some sharing, never correctness.
pub fn intern(s: &str) -> Arc<str> {
    use std::cell::RefCell;
    thread_local! {
        static POOL: RefCell<rustc_hash::FxHashSet<Arc<str>>> = RefCell::new(Default::default());
    }
    POOL.with(|p| {
        let mut p = p.borrow_mut();
        if let Some(a) = p.get(s) {
            a.clone()
        } else {
            let a: Arc<str> = Arc::from(s);
            p.insert(a.clone());
            a
        }
    })
}

/// Wrapper for f64 that implements Eq + Ord (total order, NaN == NaN).
#[derive(Debug, Clone, Copy)]
pub struct OrderedFloat(pub f64);

impl PartialEq for OrderedFloat {
    fn eq(&self, other: &Self) -> bool {
        self.0.to_bits() == other.0.to_bits()
    }
}
impl Eq for OrderedFloat {}

impl PartialOrd for OrderedFloat {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for OrderedFloat {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0.total_cmp(&other.0)
    }
}
impl std::hash::Hash for OrderedFloat {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.to_bits().hash(state);
    }
}

impl Serialize for OrderedFloat {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_f64(self.0)
    }
}
impl<'de> Deserialize<'de> for OrderedFloat {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let v = f64::deserialize(deserializer)?;
        Ok(OrderedFloat(v))
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::Int(i) => write!(f, "{}", i),
            Value::Float(OrderedFloat(v)) => write!(f, "{}", v),
            Value::Str(s) => write!(f, "\"{}\"", s),
            Value::Bool(b) => write!(f, "{}", b),
        }
    }
}

/// A tuple of values: a table row (in column order) or the arguments of an
/// event.  Most are short, and are stored without a heap allocation.
pub type Row = smallvec::SmallVec<[Value; 3]>;

// ─── Types ───────────────────────────────────────────────────────────────────

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Ty {
    Int,
    Float,
    Str,
    Bool,
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Ty::Int => write!(f, "int"),
            Ty::Float => write!(f, "float"),
            Ty::Str => write!(f, "str"),
            Ty::Bool => write!(f, "bool"),
        }
    }
}

// ─── Log ─────────────────────────────────────────────────────────────────────

/// A single event instance, e.g. `Login("alice", 42)`
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EventInstance {
    pub name: Name,
    pub args: Row,
}

impl fmt::Display for EventInstance {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}(", self.name)?;
        for (i, a) in self.args.iter().enumerate() {
            if i > 0 { write!(f, ", ")?; }
            write!(f, "{}", a)?;
        }
        write!(f, ")")
    }
}

impl EventInstance {
    /// Produce a JSON representation matching the OCaml `Event.to_json` format:
    /// `{ "name": "...", "args": [ ... ] }`
    pub fn to_json(&self) -> String {
        // String values are escaped (quotes, backslashes, control characters),
        // so that every output line is valid JSON whatever the data.
        let args: Vec<String> = self.args.iter().map(|a| match a {
            Value::Str(s) => serde_json::to_string(&**s).unwrap_or_else(|_| format!("\"{}\"", s)),
            _ => format!("{}", a),
        }).collect();
        format!("{{ \"name\": \"{}\", \"args\": [ {} ] }}", self.name, args.join(", "))
    }
}

/// One time‐point in the log: timestamp + events.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TimePoint {
    pub timestamp: u64,
    pub events: Vec<EventInstance>,
}

// ─── Program AST ─────────────────────────────────────────────────────────────

/// Top‐level program.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Program {
    pub event_decls: Vec<EventDecl>,
    /// Module-level Python preamble (imports + shared globals) from the `--func`
    /// file, exec'd once in the single shared module that hosts every function.
    #[serde(default)]
    pub py_preamble: String,
    pub fun_decls: Vec<FunDecl>,
    pub tfun_decls: Vec<TfunDecl>,
    pub let_defs: Vec<LetDef>,
    pub agg_lets: Vec<AggLetDef>,
    pub top_lets: Vec<TopLetDef>,
    pub tables: Vec<TableDef>,
    pub rules: Vec<RuleDef>,
    /// Interleaved order of tables and let-defs for correct evaluation
    pub items: Vec<ProgramItem>,
    /// EDG-ordered evaluation waves (from `section …;` / `sync;` markers in the .ef).
    /// Each wave is a list of independent sections that can run concurrently.
    /// Empty when the program carries no section markers (engine recomputes).
    pub waves: Vec<Vec<SectionSpec>>,
}

/// One evaluation section: a group of rule indices (into [`Program::rules`])
/// processed together — once if `recursive` is false, else to a local fixpoint.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SectionSpec {
    pub recursive: bool,
    pub rules: Vec<usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EventDecl {
    pub name: Name,
    pub param_types: Vec<Ty>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FunDecl {
    pub name: Name,
    pub param_names: Vec<Name>,
    pub param_types: Vec<Ty>,
    pub ret_type: Ty,
    /// Python source code body (between { })
    pub body: String,
}

// ─── Let definitions ─────────────────────────────────────────────────────────

/// Named boolean predicate: `let Name(x:type, ...) := { expr }`
/// If `is_filter` is true, this is a `filter let` — it has no event guards
/// and can only be used as a filter condition, not as a guard that binds variables.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LetDef {
    pub label: Option<String>,
    pub is_filter: bool,
    pub name: Name,
    pub params: Vec<(Name, Ty)>,
    pub clause: Clause,
}

/// Aggregation operators (SQL-style column reductions).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum AggOp { Sum, Avg, Med, Cnt, Min, Max, Std }

/// `agg let Name(groups…, result) := OP(term) group_by [groups] (incremental T)? over { clause }`
/// Evaluates `clause` to valuations, groups by `groups`, reduces the `term`
/// column with `op` per group.  When `incremental = Some t`, the subformula is
/// an unbounded `Once` whose rows live in table `t`; the engine maintains a
/// running per-group accumulator instead of recomputing.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AggLetDef {
    pub label: Option<String>,
    pub name: Name,
    pub columns: Vec<(Name, Ty)>,
    pub op: AggOp,
    pub term: TermExpr,
    pub groups: Vec<Name>,
    pub result: (Name, Ty),
    pub clause: Clause,
    pub incremental: Option<Name>,
}

/// `tableop let Name(groups…, results…) := fn(args) group_by [groups] over { clause }`
/// Per group, the rows' `args` tuples are passed to the `tfun` `fn`, which
/// returns output tuples bound to `results`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TopLetDef {
    pub label: Option<String>,
    pub name: Name,
    pub columns: Vec<(Name, Ty)>,
    pub fn_name: Name,
    pub args: Vec<TermExpr>,
    pub groups: Vec<Name>,
    pub results: Vec<(Name, Ty)>,
    pub clause: Clause,
}

/// A Python table function: `tfun name { <body> }`.  Body is statement text;
/// the engine wraps it as `def name(rows): <body>` (rows = list of value-lists).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TfunDecl {
    pub name: Name,
    pub body: String,
}

/// Helper for parsing interleaved tables, rules and let definitions.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum ProgramItem {
    Table(TableDef),
    Rule(RuleDef),
    Let(LetDef),
    Agg(AggLetDef),
    Top(TopLetDef),
    /// Section boundary marker: `section fixpoint;` (true) or `section once;` (false).
    SectionMark(bool),
    /// Wave boundary marker: `sync;` — all preceding sections form one wave.
    WaveSync,
}

// ─── Patterns & Expressions ──────────────────────────────────────────────────

/// Pattern that matches against events, e.g. `Login(x, y) & Access(x, z)`
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EventPattern {
    pub name: Name,
    pub args: Vec<PatternArg>,
    pub lookup: FilterExpr,
}

impl EventPattern {
    /// Create a new EventPattern, automatically computing the lookup from the pattern arguments.
    pub fn new(name: Name, args: Vec<PatternArg>) -> Self {
        let args_as_terms: Vec<TermExpr> = args.iter().map(|a| match a {
            PatternArg::Var(name) => TermExpr::Var(*name),
            PatternArg::Literal(v) => TermExpr::Lit(v.clone()),
            PatternArg::Wildcard => TermExpr::Lit(Value::Bool(false)),
        }).collect();
        let lookup = FilterExpr::TableLookup {
            name,
            args: args_as_terms,
        };
        EventPattern { name, args, lookup }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum PatternArg {
    Var(Name),
    Literal(Value),
    Wildcard,
}

/// A guard element: either an event pattern or an equality constraint (var == const).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum GuardPattern {
    Event(EventPattern),
    EqConst(Name, Value),
}

/// Boolean filter expression (used after `if`).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum FilterExpr {
    /// true / false literal
    BoolLit(bool),
    /// Reference to a table: `TableName(expr, expr, ...)`
    TableLookup { name: Name, args: Vec<TermExpr> },
    /// Comparison: `x == 42`, `x != y`, `x < 3`, etc.
    Compare {
        lhs: TermExpr,
        op: CmpOp,
        rhs: TermExpr,
    },
    And(Box<FilterExpr>, Box<FilterExpr>),
    Or(Box<FilterExpr>, Box<FilterExpr>),
    Not(Box<FilterExpr>),
}

#[derive(Debug, Clone, Hash, PartialEq, Eq, Serialize, Deserialize)]
pub enum TermExpr {
    Var(Name),
    Lit(Value),
    FunCall { name: Name, args: Vec<TermExpr> },
}

impl TermExpr {
    pub fn fvs(self) -> HashSet<Name> {
        return match self {
            TermExpr::Var(s) => HashSet::from([s]),
            TermExpr::Lit(_) => HashSet::new(),
            TermExpr::FunCall { name: _, args} => {
                let mut vars = HashSet::new();
                for arg in args {
                    for var in arg.fvs() {
                        vars.insert(var);
                    }
                }
                vars
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum CmpOp {
    Eq,
    Neq,
    Lt,
    Le,
    Gt,
    Ge,
}

// ─── Display implementations for expressions ─────────────────────────────────

impl fmt::Display for TermExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TermExpr::Var(name) => write!(f, "{}", name),
            TermExpr::Lit(v) => write!(f, "{}", v),
            TermExpr::FunCall { name, args } => {
                write!(f, "{}(", name)?;
                for (i, a) in args.iter().enumerate() {
                    if i > 0 { write!(f, ", ")?; }
                    write!(f, "{}", a)?;
                }
                write!(f, ")")
            }
        }
    }
}

impl fmt::Display for CmpOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CmpOp::Eq => write!(f, "=="),
            CmpOp::Neq => write!(f, "!="),
            CmpOp::Lt => write!(f, "<"),
            CmpOp::Le => write!(f, "<="),
            CmpOp::Gt => write!(f, ">"),
            CmpOp::Ge => write!(f, ">="),
        }
    }
}

impl fmt::Display for FilterExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FilterExpr::BoolLit(b) => write!(f, "{}", b),
            FilterExpr::TableLookup { name, args } => {
                write!(f, "{}(", name)?;
                for (i, a) in args.iter().enumerate() {
                    if i > 0 { write!(f, ", ")?; }
                    write!(f, "{}", a)?;
                }
                write!(f, ")")
            }
            FilterExpr::Compare { lhs, op, rhs } => write!(f, "{} {} {}", lhs, op, rhs),
            FilterExpr::And(l, r) => write!(f, "({} ∧ {})", l, r),
            FilterExpr::Or(l, r) => write!(f, "({} ∨ {})", l, r),
            FilterExpr::Not(inner) => write!(f, "¬{}", inner),
        }
    }
}

impl fmt::Display for PatternArg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PatternArg::Var(name) => write!(f, "{}", name),
            PatternArg::Literal(v) => write!(f, "{}", v),
            PatternArg::Wildcard => write!(f, "_"),
        }
    }
}

impl fmt::Display for EventPattern {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}(", self.name)?;
        for (i, a) in self.args.iter().enumerate() {
            if i > 0 { write!(f, ", ")?; }
            write!(f, "{}", a)?;
        }
        write!(f, ")")
    }
}

impl fmt::Display for GuardPattern {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            GuardPattern::Event(ep) => write!(f, "{}", ep),
            GuardPattern::EqConst(var, val) => write!(f, "{}={}", var, val),
        }
    }
}

// ─── Table definitions ───────────────────────────────────────────────────────

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TableDef {
    pub label: Option<String>,
    pub lagged: bool,
    pub name: Name,
    pub columns: Vec<(Name, Ty)>,
    pub add_clause: Clause,
    pub remove_clause: Option<Clause>,
    /// Metric window `(a, b)` in timestamp units for Once/Since/Prev tables.
    /// A tuple added at time `t` is valid for a query at the current time `c`
    /// iff `c - t ∈ [a, b]`.  `None` = the non-metric `[0, ∞)` case
    /// (accumulate forever, never evict); `Some((a, None))` = unbounded upper.
    #[serde(default)]
    pub window: Option<(u64, Option<u64>)>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Clause {
    /// Disjunction of conjunctions: each inner Vec is an AND of guard patterns,
    /// the outer Vec is an OR of those conjunctions.
    pub patterns: Vec<Vec<GuardPattern>>,
    pub filter: FilterExpr,
}

// ─── Rule definitions ────────────────────────────────────────────────────────

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RuleDef {
    pub label: Option<String>,
    pub event: Name,
    pub params: Vec<TermExpr>,
    pub action: RuleAction,
    pub delay: Option<u64>,
    pub tp_offset: Option<u64>,
    pub trigger: Clause,
    pub validate: Option<FilterExpr>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum RuleAction {
    Cause,    // +
    Suppress, // -
    Observe,  // none
}
