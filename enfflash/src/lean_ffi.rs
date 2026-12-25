//! The compiler in Lean (`lean/compiler`, linked as a library: see `build.rs`) gives the
//! engine its program as Lean objects (`Efc.Export`, with `Efc.Core.Loaded`); this module
//! copies them into the types of the engine, one constructor to one constructor.  The
//! layouts are those of Lean 4.31: an inductive's constructors with fields are objects with
//! a tag in declaration order, its constructors without fields are boxed numbers, and the
//! `Bool`, `Float` and enumeration fields of a constructor are stored after its other
//! fields, as bytes.  Nothing is parsed.

use std::ffi::{c_char, c_void, CString};
use std::sync::Arc;
use enfflash_core::engine as core;
use enfflash_core::eval::{Arg, Atom, Clause, Filter, Relation, Term, Terms};
use enfflash_core::table::Table;
use crate::ast::*;
use crate::core_engine::{CRow, Operator};
use crate::functions::{PyDecls, PyFun, PyTable};

type O = *mut c_void;

extern "C" {
    fn efc_init();
    fn efc_compile_c(formula: *const c_char, sig: *const c_char, py: *const c_char, has_py: u8, fix_since: u8, unverified: u8) -> O;
    fn efc_dec(o: O);
    fn efc_tag(o: O) -> u32;
    fn efc_field(o: O, i: u32) -> O;
    fn efc_u8(o: O, k: u32) -> u8;
    fn efc_f64(o: O, k: u32) -> f64;
    fn efc_nat(o: O, ok: *mut i32) -> usize;
    fn efc_int(o: O, ok: *mut i32) -> i64;
    fn efc_str(o: O, len: *mut usize) -> *const u8;
}

/// What the compiler gives the engine.
pub struct Compiled {
    pub prog: core::Program<Value>,
    pub rels: Vec<Relation<Value, CRow>>,
    pub windows: Vec<(u32, u64, Option<u64>)>,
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

unsafe fn tag(o: O) -> u32 { efc_tag(o) }
unsafe fn field(o: O, i: u32) -> O { efc_field(o, i) }
unsafe fn nat(o: O) -> Res<usize> {
    let mut ok = 0;
    let n = efc_nat(o, &mut ok);
    if ok == 1 { Ok(n) } else { Err("a number is too large".into()) }
}
unsafe fn num(o: O) -> Res<u32> { u32::try_from(nat(o)?).map_err(|_| "a number is too large".to_string()) }
unsafe fn string(o: O) -> String {
    let mut len = 0;
    let p = efc_str(o, &mut len);
    String::from_utf8_lossy(std::slice::from_raw_parts(p, len)).into_owned()
}
unsafe fn list<T>(mut o: O, f: impl Fn(O) -> Res<T>) -> Res<Vec<T>> {
    let mut out = Vec::new();
    while tag(o) == 1 { out.push(f(field(o, 0))?); o = field(o, 1); }
    Ok(out)
}
unsafe fn option<T>(o: O, f: impl Fn(O) -> Res<T>) -> Res<Option<T>> {
    if tag(o) == 0 { Ok(None) } else { Ok(Some(f(field(o, 0))?)) }
}

unsafe fn value(o: O) -> Res<Value> {
    Ok(match tag(o) {
        0 => {
            let mut ok = 0;
            let i = efc_int(field(o, 0), &mut ok);
            if ok != 1 { return Err("an integer constant is too large".into()); }
            Value::Int(i)
        }
        1 => Value::Str(Arc::from(string(field(o, 0)))),
        2 => Value::Float(OrderedFloat(efc_f64(o, 0))),
        _ => Value::Bool(efc_u8(o, 0) != 0),
    })
}
unsafe fn term(o: O) -> Res<Term<Value>> {
    Ok(match tag(o) {
        0 => Term::Var(num(field(o, 0))?),
        1 => Term::Const(value(field(o, 0))?),
        _ => Term::App(num(field(o, 0))?, terms(field(o, 1))?),
    })
}
unsafe fn terms(o: O) -> Res<Box<Terms<Value>>> {
    let ts = list(o, |t| term(t))?;
    Ok(ts.into_iter().rev().fold(Box::new(Terms::Nil), |acc, t| Box::new(Terms::Cons(Box::new(t), acc))))
}
unsafe fn arg(o: O) -> Res<Arg<Value>> {
    Ok(if tag(o) == 0 { Arg::Var(num(field(o, 0))?) } else { Arg::Val(value(field(o, 0))?) })
}
unsafe fn atom(o: O) -> Res<Atom<Value>> {
    Ok(if tag(o) == 0 { Atom::Pred(num(field(o, 0))?, list(field(o, 1), |a| arg(a))?) }
       else { Atom::Eq(num(field(o, 0))?, value(field(o, 1))?) })
}
unsafe fn filter(o: O) -> Res<Filter<Value>> {
    Ok(match tag(o) {
        0 => Filter::True,
        1 => Filter::False,
        2 => Filter::Pred(num(field(o, 0))?, terms(field(o, 1))?),
        3 => Filter::And(Box::new(filter(field(o, 0))?), Box::new(filter(field(o, 1))?)),
        4 => Filter::Or(Box::new(filter(field(o, 0))?), Box::new(filter(field(o, 1))?)),
        _ => Filter::Not(Box::new(filter(field(o, 0))?)),
    })
}
unsafe fn clause(o: O) -> Res<Clause<Value>> {
    Ok(Clause { guards: list(field(o, 0), |k| list(k, |a| atom(a)))?, filter: filter(field(o, 1))? })
}
unsafe fn when(o: O) -> Res<core::When> {
    Ok(match tag(o) {
        0 => core::When::Now,
        1 => core::When::Delay(nat(field(o, 0))? as u64, nat(field(o, 1))?),
        _ => core::When::Next(nat(field(o, 0))? as u64, nat(field(o, 1))?),
    })
}
unsafe fn rule(o: O) -> Res<core::Rule<Value>> {
    Ok(core::Rule { cause: efc_u8(o, 0) != 0, event: num(field(o, 0))?, args: terms(field(o, 1))?,
                    when: when(field(o, 2))?, trigger: clause(field(o, 3))? })
}
unsafe fn section(o: O) -> Res<core::Section<Value>> {
    Ok(core::Section { fixpoint: efc_u8(o, 0) != 0, rules: list(field(o, 0), |r| rule(r))? })
}
unsafe fn nums(o: O) -> Res<Vec<u32>> { list(o, |x| num(x)) }
unsafe fn def(o: O) -> Res<core::Def<Value>> {
    Ok(match tag(o) {
        0 => core::Def::Table { p: num(field(o, 0))?, cols: nums(field(o, 1))?, add: clause(field(o, 2))?,
                                remove: option(field(o, 3), |c| clause(c))? },
        1 => core::Def::Lagged { p: num(field(o, 0))?, cols: nums(field(o, 1))?, a: nat(field(o, 2))? as u64,
                                 b: option(field(o, 3), |b| Ok(nat(b)? as u64))?, add: clause(field(o, 4))? },
        2 => core::Def::Let { p: num(field(o, 0))?, cols: nums(field(o, 1))?, body: clause(field(o, 2))? },
        _ => core::Def::Agg { p: num(field(o, 0))?, f: num(field(o, 1))?, args: terms(field(o, 2))?,
                              groups: nums(field(o, 3))?, vars: nums(field(o, 4))?, body: clause(field(o, 5))? },
    })
}
unsafe fn relation(o: O) -> Res<Relation<Value, CRow>> {
    Ok(match tag(o) {
        0 => {
            let w = nat(field(o, 0))?;
            Relation::Rows(if efc_u8(o, 0) != 0 { Table::sparse(w, usize::MAX) } else { Table::new(w) })
        }
        1 => Relation::Test(list(field(o, 0), |a| arg(a))?, clause(field(o, 1))?),
        _ => Relation::Check(num(field(o, 0))?),
    })
}
const AGG_OPS: [AggOp; 7] = [AggOp::Sum, AggOp::Avg, AggOp::Med, AggOp::Cnt, AggOp::Min, AggOp::Max, AggOp::Std];
const CMP_OPS: [CmpOp; 6] = [CmpOp::Eq, CmpOp::Neq, CmpOp::Lt, CmpOp::Le, CmpOp::Gt, CmpOp::Ge];

unsafe fn compiled(e: O) -> Res<Compiled> {
    let l = field(e, 0);
    let p = field(l, 0);
    let prog = core::Program {
        defs: list(field(p, 0), |d| def(d))?,
        sections: list(field(p, 1), |s| section(s))?,
        readers: list(field(p, 2), |rs| list(rs, |r| nat(r)))?,
        excuses: list(field(p, 3), |cs| list(cs, |c| clause(c)))?,
    };
    let rels = list(field(l, 1), |r| relation(r))?;
    let windows = list(field(l, 2), |w| {
        let rest = field(w, 1);
        Ok((num(field(w, 0))?, nat(field(rest, 0))? as u64, option(field(rest, 1), |b| Ok(nat(b)? as u64))?))
    })?;
    let names = list(field(l, 3), |n| Ok(Name::new(&string(n))))?;
    let tests = list(field(l, 5), |t| Ok(CMP_OPS[tag(t) as usize]))?;
    let operators = list(field(l, 6), |o| Ok(if tag(o) == 0 { Operator::Builtin(AGG_OPS[efc_u8(o, 0) as usize]) }
                                             else { Operator::Python(Name::new(&string(field(o, 0)))) }))?;
    let b = field(l, 7);
    let b2 = field(b, 1);
    let builtins = [tag(field(b, 0)) != 0, tag(field(b2, 0)) != 0, tag(field(b2, 1)) != 0];
    // the Python declarations: field 2 the functions (name, parameters, types, body), field 3 the
    // table functions (name, body); the types (and the events of field 4) are not needed here.
    // Field 5: the events of the signature (name, types).
    let funs = list(field(e, 2), |f| Ok(PyFun {
        name: Name::new(&string(field(f, 0))),
        params: list(field(f, 1), |n| Ok(Name::new(&string(n))))?,
        body: string(field(f, 3)),
    }))?;
    let calls = list(field(l, 4), |n| {
        let n = Name::new(&string(n));
        let f = funs.iter().find(|f| f.name == n).ok_or_else(|| format!("the function {n} has no definition"))?;
        Ok((n, f.params.len()))
    })?;
    let tables = list(field(e, 3), |f| Ok(PyTable { name: Name::new(&string(field(f, 0))), body: string(field(f, 1)) }))?;
    let python = PyDecls { preamble: string(field(e, 1)), funs, tables };
    let declared = list(field(e, 5), |d| Ok((Name::new(&string(field(d, 0))), list(field(d, 1), |_| Ok(()))?.len())))?;
    Ok(Compiled { prog, rels, windows, names, calls, tests, operators, builtins, declared, python })
}

/// Compile `formula` (MFOTL) with the signature `sig` and the Python functions `py`. Outside the
/// verified fragment, an error, unless `unverified`.
pub fn compile(formula: &str, sig: &str, py: Option<&str>, fix_since: bool, unverified: bool) -> Res<Compiled> {
    let c = |s: &str| CString::new(s).map_err(|_| "a NUL character in the input".to_string());
    let (f, s, p) = (c(formula)?, c(sig)?, c(py.unwrap_or(""))?);
    unsafe {
        efc_init();
        let r = efc_compile_c(f.as_ptr(), s.as_ptr(), p.as_ptr(), py.is_some() as u8, fix_since as u8, unverified as u8);
        if r.is_null() { return Err("the compiler failed".into()); }
        let out = if tag(r) == 0 { Err(string(field(r, 0))) } else { compiled(field(r, 0)) };
        efc_dec(r);
        out
    }
}
