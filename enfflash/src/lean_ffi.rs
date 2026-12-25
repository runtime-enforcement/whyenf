//! The compiler in Lean (`lean/compiler`, linked as a library: see `build.rs`) gives the engine its
//! program as one block of bytes (`Efc.compileBytes`): `0` and a message, or `1` and three blocks,
//! each after its length in eight bytes. The engine reads the first two (`enfflash_core::load`,
//! verified): the tables (names, functions, tests, operators, built-in events, the events of the
//! signature) and the program; the third holds the Python declarations, which no theorem uses.

use std::ffi::{c_char, c_void, CString};
use std::sync::Arc;
use enfflash_core::engine as core;
use enfflash_core::load::{self, Code, Constant};
use crate::ast::*;
use crate::core_engine::{CRow, Operator};
use crate::functions::{PyDecls, PyFun, PyTable};

type O = *mut c_void;

extern "C" {
    fn efc_init();
    fn efc_compile_c(formula: *const c_char, sig: *const c_char, py: *const c_char, has_py: u8, fix_since: u8, unverified: u8, complexity: u8) -> O;
    fn efc_size(o: O) -> usize;
    fn efc_bytes(o: O) -> *const u8;
    fn efc_dec(o: O);
}

impl Constant for Value {
    fn int(i: i64) -> Self { Value::Int(i) }
    fn bool(b: bool) -> Self { Value::Bool(b) }
    fn float(u: u64) -> Option<Self> { Some(Value::Float(OrderedFloat(f64::from_bits(u)))) }
    fn str(b: &Vec<u8>) -> Option<Self> { std::str::from_utf8(b).ok().map(|s| Value::Str(Arc::from(s))) }
}

/// What the compiler gives the engine.
pub struct Compiled {
    pub prog: core::Program<Value>,
    pub engine: core::Engine<Value, CRow>,
    pub names: Vec<Name>,
    /// The functions that the program calls, and their numbers of arguments.
    pub calls: Vec<(Name, usize)>,
    pub tests: Vec<CmpOp>,
    pub operators: Vec<Operator>,
    pub builtins: [bool; 3],
    /// The events of the signature and their numbers of arguments.
    pub declared: Vec<(Name, usize)>,
    /// The declarations that the Python functions need (`Functions::new`).
    pub python: PyDecls,
}

type Res<T> = Result<T, String>;

fn text(b: Vec<u8>) -> Res<String> { String::from_utf8(b).map_err(|_| "a text of the compiler is not UTF-8".to_string()) }
fn name(b: Vec<u8>) -> Res<Name> { Ok(Name::new(&text(b)?)) }

/// The three blocks of a result.
fn blocks(b: &[u8]) -> Option<[&[u8]; 3]> {
    let mut out: [&[u8]; 3] = [&[], &[], &[]];
    let mut i = 1;
    for k in 0..3 {
        let (n, j) = load::dword(b, i)?;
        let end = j.checked_add(usize::try_from(n).ok()?)?;
        out[k] = b.get(j..end)?;
        i = end;
    }
    if i == b.len() { Some(out) } else { None }
}

/// The bytes that the compiler gives for `formula`, `sig` and `py`, after the leading `1`; its message if
/// it gives `0`.
fn call(formula: &str, sig: &str, py: Option<&str>, fix_since: bool, unverified: bool, complexity: bool) -> Res<Vec<u8>> {
    let c = |s: &str| CString::new(s).map_err(|_| "a NUL character in the input".to_string());
    let (f, s, p) = (c(formula)?, c(sig)?, c(py.unwrap_or(""))?);
    let bytes = unsafe {
        efc_init();
        let r = efc_compile_c(f.as_ptr(), s.as_ptr(), p.as_ptr(), py.is_some() as u8, fix_since as u8, unverified as u8,
                              complexity as u8);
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
    text(call(formula, sig, py, fix_since, false, true)?[1..].to_vec())
}

/// Compile `formula` (MFOTL) with the signature `sig` and the Python functions `py`. Outside the
/// verified fragment, an error, unless `unverified`.
pub fn compile(formula: &str, sig: &str, py: Option<&str>, fix_since: bool, unverified: bool) -> Res<Compiled> {
    let bytes = call(formula, sig, py, fix_since, unverified, false)?;
    let [t, p, y] = blocks(&bytes).ok_or("the result of the compiler cannot be split")?;
    let t = load::tables(t).ok_or("the tables of the program cannot be read")?;
    let (prog, engine) = load::program::<Value, CRow>(p)
        .ok_or("the program cannot be read: a number of it is too large for the engine")?;
    let names = t.names.into_iter().map(name).collect::<Res<Vec<_>>>()?;
    let calls = t.calls.into_iter().map(|(n, k)| Ok((name(n)?, k))).collect::<Res<Vec<_>>>()?;
    let tests = t.tests.into_iter().map(|c| match c {
        load::Cmp::Eq => CmpOp::Eq, load::Cmp::Neq => CmpOp::Neq, load::Cmp::Lt => CmpOp::Lt,
        load::Cmp::Le => CmpOp::Le, load::Cmp::Gt => CmpOp::Gt, load::Cmp::Ge => CmpOp::Ge,
    }).collect();
    let operators = t.operators.into_iter().map(|(o, _, _)| Ok(match o {
        load::Operator::Builtin(op) => Operator::Builtin(match op {
            load::AggOp::Sum => AggOp::Sum, load::AggOp::Avg => AggOp::Avg, load::AggOp::Med => AggOp::Med,
            load::AggOp::Cnt => AggOp::Cnt, load::AggOp::Min => AggOp::Min, load::AggOp::Max => AggOp::Max,
            load::AggOp::Std => AggOp::Std,
        }),
        load::Operator::Python(n) => Operator::Python(name(n)?),
    })).collect::<Res<Vec<_>>>()?;
    // the Python block: the preamble, the functions (name, parameters, body), the table functions
    // (name, body), the events of the signature (name, number of arguments)
    type Py = (Vec<u8>, Vec<(Vec<u8>, Vec<Vec<u8>>, Vec<u8>)>, Vec<(Vec<u8>, Vec<u8>)>);
    let ((preamble, funs, tfuns), i) = <Py as Code>::read(y, 0).ok_or("the Python block cannot be read")?;
    if i != y.len() { return Err("the Python block cannot be read".into()); }
    let funs = funs.into_iter().map(|(n, ps, b)| Ok(PyFun {
        name: name(n)?, params: ps.into_iter().map(name).collect::<Res<Vec<_>>>()?, body: text(b)?,
    })).collect::<Res<Vec<_>>>()?;
    let tables = tfuns.into_iter().map(|(n, b)| Ok(PyTable { name: name(n)?, body: text(b)? })).collect::<Res<Vec<_>>>()?;
    let declared = t.declared.into_iter().map(|(n, k)| Ok((name(n)?, k))).collect::<Res<Vec<_>>>()?;
    let python = PyDecls { preamble: text(preamble)?, funs, tables };
    Ok(Compiled { prog, engine, names, calls, tests, operators, builtins: [t.tp, t.ts, t.out_tp], declared, python })
}
