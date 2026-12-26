//! The compiler in Lean (`lean/compiler`, linked as a library: see `build.rs`) gives the engine its
//! program as one block of bytes (`Efc.compileBytes`): `0` and a message, or `1` and five blocks,
//! each after its length in eight bytes. The engine reads the first two (`enfflash_core::load`,
//! verified): the tables (names, functions, tests, operators, built-in events, the events of the
//! signature) and the program. The third holds the Python declarations, and the fourth the types of
//! the functions and events, for the errors (`Efc/Types.lean`), and the fifth the labels of the rules,
//! for `--label`; no theorem uses these three. A `.ef` file (`--program`) gives the same five blocks
//! (`Efc.loadEfBytes`).

use std::ffi::{c_char, c_void, CString};
use std::sync::Arc;
use enfflash_core::enforcer::Enforcer;
use enfflash_core::load::{self, Code, Constant};
use crate::ast::*;
use crate::core_engine::{CRow, Operator};
use crate::functions::{FunTypes, NameMap, PyDecls, PyFun, PyTable, Ty};

type O = *mut c_void;

extern "C" {
    fn efc_init();
    fn efc_compile_c(formula: *const c_char, sig: *const c_char, py: *const c_char, has_py: u8, fix_since: u8, unverified: u8, mode: u8) -> O;
    fn efc_size(o: O) -> usize;
    fn efc_bytes(o: O) -> *const u8;
    fn efc_dec(o: O);
}

/// What a value is, for the state file (trusted: the value that `Constant` makes is seen as made).
impl enfflash_core::save::Inspect for Value {
    fn view(&self) -> enfflash_core::save::View {
        use enfflash_core::save::View;
        match self {
            Value::Int(i) => View::Int(*i),
            Value::Str(s) => View::Str(s.as_bytes().to_vec()),
            Value::Float(OrderedFloat(f)) => View::Float(f.to_bits()),
            Value::Bool(b) => View::Bool(*b),
        }
    }
}

impl Constant for Value {
    fn int(i: i64) -> Self { Value::Int(i) }
    fn bool(b: bool) -> Self { Value::Bool(b) }
    fn float(u: u64) -> Option<Self> { Some(Value::Float(OrderedFloat(f64::from_bits(u)))) }
    fn str(b: &Vec<u8>) -> Option<Self> { std::str::from_utf8(b).ok().map(|s| Value::Str(Arc::from(s))) }
}

/// What the compiler gives the engine.
pub struct Compiled {
    /// The verified loop around the engine, with the program.
    pub enforcer: Enforcer<Value, CRow>,
    pub names: Vec<Name>,
    /// The functions that the program calls, and their numbers of arguments.
    pub calls: Vec<(Name, usize)>,
    pub tests: Vec<CmpOp>,
    pub operators: Vec<Operator>,
    /// The number of columns that each operator gives.
    pub widths: Vec<usize>,
    /// The declarations that the Python functions need (`Functions::new`).
    pub python: PyDecls,
    /// The types of the functions (for the errors).
    pub fun_types: NameMap<FunTypes>,
    /// The types of the events of the signature, and whether the policy uses each (for the errors).
    pub event_types: NameMap<(Vec<Ty>, bool)>,
    /// The types of the columns of the table functions.
    pub columns: NameMap<Vec<Ty>>,
    /// For `--label`: the labels of each rule, section by section, as in the engine's program. A clause of
    /// several labelled parts has them joined with ", " by the compiler.
    pub labels: Vec<Vec<Vec<String>>>,
}

type Res<T> = Result<T, String>;

fn text(b: Vec<u8>) -> Res<String> { String::from_utf8(b).map_err(|_| "a text of the compiler is not UTF-8".to_string()) }
fn name(b: Vec<u8>) -> Res<Name> { Ok(Name::new(&text(b)?)) }

/// The five blocks of a result.
fn blocks(b: &[u8]) -> Option<[&[u8]; 5]> {
    let mut out: [&[u8]; 5] = [&[], &[], &[], &[], &[]];
    let mut i = 1;
    for k in 0..5 {
        let (n, j) = load::dword(b, i)?;
        let end = j.checked_add(usize::try_from(n).ok()?)?;
        out[k] = b.get(j..end)?;
        i = end;
    }
    if i == b.len() { Some(out) } else { None }
}

/// The bytes that the compiler gives for `formula`, `sig` and `py`, after the leading `1`; its message if
/// it gives `0`. `mode`: 0 compile, 1 complexity, 2 a .ef file (its text in `formula`), 3 the
/// same with the labels of its rules (`--label`).
fn call(formula: &str, sig: &str, py: Option<&str>, fix_since: bool, unverified: bool, mode: u8) -> Res<Vec<u8>> {
    let c = |s: &str| CString::new(s).map_err(|_| "a NUL character in the input".to_string());
    let (f, s, p) = (c(formula)?, c(sig)?, c(py.unwrap_or(""))?);
    let bytes = unsafe {
        efc_init();
        let r = efc_compile_c(f.as_ptr(), s.as_ptr(), p.as_ptr(), py.is_some() as u8, fix_since as u8, unverified as u8,
                              mode);
        if r.is_null() { return Err("the compiler failed".into()); }
        let v = std::slice::from_raw_parts(efc_bytes(r), efc_size(r)).to_vec();
        efc_dec(r);
        v
    };
    match bytes.first() {
        Some(0) => Err(text(bytes[1..].to_vec())?),
        Some(1) => Ok(bytes),
        _ => Err("the compiler gave no result".into()),
    }
}

/// `--complexity`: what `efc complexity` prints, an estimate (not proved), also outside the verified fragment.
pub fn complexity(formula: &str, sig: &str, py: Option<&str>, fix_since: bool) -> Res<String> {
    text(call(formula, sig, py, fix_since, false, 1)?[1..].to_vec())
}

/// Compile `formula` (MFOTL) with the signature `sig` and the Python functions `py`. Outside the
/// verified fragment, an error, unless `unverified`.
/// `log`: the engine keeps notes of which rules apply, for `--label`.
pub fn compile(formula: &str, sig: &str, py: Option<&str>, fix_since: bool, unverified: bool, log: bool) -> Res<Compiled> {
    of_bytes(call(formula, sig, py, fix_since, unverified, 0)?, log)
}

/// A .ef file (`--program`): its text, and the Python file of --func if given.
pub fn load_ef(text: &str, py: Option<&str>, log: bool) -> Res<Compiled> {
    of_bytes(call(text, "", py, false, false, if log { 3 } else { 2 })?, log)
}

fn of_bytes(bytes: Vec<u8>, log: bool) -> Res<Compiled> {
    let [t, p, y, z, w] = blocks(&bytes).ok_or("the result of the compiler cannot be split")?;
    let t = load::tables(t).ok_or("the tables of the program cannot be read")?;
    let (prog, engine) = load::program::<Value, CRow>(p)
        .ok_or("the program cannot be read: a number of it is too large for the engine")?;
    let enforcer = Enforcer::new(prog, engine, &t, log);
    let names = t.names.into_iter().map(name).collect::<Res<Vec<_>>>()?;
    let calls = t.calls.into_iter().map(|(n, k)| Ok((name(n)?, k))).collect::<Res<Vec<_>>>()?;
    let tests = t.tests.into_iter().map(|c| match c {
        load::Cmp::Eq => CmpOp::Eq, load::Cmp::Neq => CmpOp::Neq, load::Cmp::Lt => CmpOp::Lt,
        load::Cmp::Le => CmpOp::Le, load::Cmp::Gt => CmpOp::Gt, load::Cmp::Ge => CmpOp::Ge,
    }).collect();
    let widths = t.operators.iter().map(|(_, _, w)| *w).collect();
    let operators = t.operators.into_iter().map(|(o, _, _)| Ok(match o {
        load::Operator::Builtin(op) => Operator::Builtin(match op {
            load::AggOp::Sum => AggOp::Sum, load::AggOp::Avg => AggOp::Avg, load::AggOp::Med => AggOp::Med,
            load::AggOp::Cnt => AggOp::Cnt, load::AggOp::Min => AggOp::Min, load::AggOp::Max => AggOp::Max,
            load::AggOp::Std => AggOp::Std,
        }),
        load::Operator::Python(n) => Operator::Python(name(n)?),
    })).collect::<Res<Vec<_>>>()?;
    // the Python block: the whole Python file, the functions (name, parameters, body), the table functions
    // (name, body), the events of the signature (name, number of arguments)
    type Py = (Vec<u8>, Vec<(Vec<u8>, Vec<Vec<u8>>, Vec<u8>)>, Vec<(Vec<u8>, Vec<u8>)>);
    let ((preamble, funs, tfuns), i) = <Py as Code>::read(y, 0).ok_or("the Python block cannot be read")?;
    if i != y.len() { return Err("the Python block cannot be read".into()); }
    let funs = funs.into_iter().map(|(n, ps, b)| Ok(PyFun {
        name: name(n)?, params: ps.into_iter().map(name).collect::<Res<Vec<_>>>()?, body: text(b)?,
    })).collect::<Res<Vec<_>>>()?;
    let tables = tfuns.into_iter().map(|(n, b)| { text(b)?; Ok(PyTable { name: name(n)? }) }).collect::<Res<Vec<_>>>()?;
    let python = PyDecls { preamble: text(preamble)?, funs, tables, origin: "the Python file".into() };
    // the types block (`Efc/Types.lean`), for the errors only: the functions (name, the types of the
    // parameters and of the result, whether a built-in), the events of the signature (name, types,
    // whether used), the table functions (name, the types of the columns)
    type Types = (Vec<(Vec<u8>, Vec<u8>, (u8, bool))>, (Vec<(Vec<u8>, (Vec<u8>, bool))>, Vec<(Vec<u8>, Vec<u8>)>));
    let bad = || "the types block cannot be read".to_string();
    let ((fs, (es, cs)), i) = <Types as Code>::read(z, 0).ok_or_else(bad)?;
    if i != z.len() { return Err(bad()); }
    let tys = |v: Vec<u8>| v.into_iter().map(Ty::of_byte).collect::<Option<Vec<_>>>().ok_or_else(bad);
    let mut fun_types = NameMap::default();
    for (n, ps, (r, builtin)) in fs {
        fun_types.insert(name(n)?, FunTypes { params: tys(ps)?, ret: Ty::of_byte(r).ok_or_else(bad)?, builtin });
    }
    let mut event_types = NameMap::default();
    for (n, (ts, used)) in es { event_types.insert(name(n)?, (tys(ts)?, used)); }
    let mut columns = NameMap::default();
    for (n, ts) in cs { columns.insert(name(n)?, tys(ts)?); }
    // the labels block: for each section, for each rule, its label if any
    let bad = || "the labels block cannot be read".to_string();
    let (ls, i) = <Vec<Vec<Option<Vec<u8>>>> as Code>::read(w, 0).ok_or_else(bad)?;
    if i != w.len() { return Err(bad()); }
    let labels = ls.into_iter().map(|s| s.into_iter().map(|l| match l {
        None => Ok(Vec::new()),
        Some(b) => Ok(text(b)?.split(", ").map(|x| x.to_string()).collect()),
    }).collect::<Res<Vec<_>>>()).collect::<Res<Vec<_>>>()?;
    Ok(Compiled { enforcer, names, calls, tests, operators, widths, python, fun_types, event_types, columns, labels })
}
