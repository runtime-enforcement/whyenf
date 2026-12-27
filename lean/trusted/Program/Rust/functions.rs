/// The functions of a program: built-in ones, those written in Python, and
/// aggregation operators.

use pyo3::prelude::*;
use pyo3::types::PyList;
use crate::ast::*;
/// The Python functions by name (only looked up, never iterated).
pub type NameMap<T> = rustc_hash::FxHashMap<Name, T>;

use crate::stop::stop;

// ─── Types ───────────────────────────────────────────────────────────────────

/// A type of the signature (`lean/trusted/Program/Compiler/Blocks.lean`): `Any` for the comparisons' type variable.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ty { Int, Str, Float, Any }

impl Ty {
    pub fn of_byte(b: u8) -> Option<Ty> {
        match b { 0 => Some(Ty::Int), 1 => Some(Ty::Str), 2 => Some(Ty::Float), 3 => Some(Ty::Any), _ => None }
    }
    pub fn name(self) -> &'static str {
        match self { Ty::Int => "int", Ty::Str => "string", Ty::Float => "float", Ty::Any => "any" }
    }
}

/// The type of a value, as the messages give it.
pub fn type_name(v: &Value) -> &'static str {
    match v { Value::Int(_) => "int", Value::Float(_) => "float", Value::Str(_) => "string", Value::Bool(_) => "bool" }
}

/// A value with its type, as the messages give it: `string "a"`.
fn typed(v: &Value) -> String { format!("{} {}", type_name(v), shown(v)) }

/// A value in a message: floats with a point or an exponent (`1.0`, `1e20`).
fn shown(v: &Value) -> String {
    match v { Value::Float(OrderedFloat(f)) => format!("{:?}", f), _ => v.to_string() }
}

fn list(args: &[Value]) -> String { args.iter().map(shown).collect::<Vec<_>>().join(", ") }

/// Whether `v` is of the type `t`; `None`: an integer where a float is declared. Coming in (the log,
/// a Python result) it is read as a float; given to a built-in, its Python version computes it.
pub fn fits(v: &Value, t: Ty) -> Option<bool> {
    match (v, t) {
        (_, Ty::Any) | (Value::Int(_), Ty::Int) | (Value::Str(_), Ty::Str) | (Value::Float(_), Ty::Float) => Some(true),
        (Value::Int(_), Ty::Float) => None,
        _ => Some(false),
    }
}

/// The types of a function: its parameters', its result's, and whether it is a built-in.
#[derive(Clone)]
pub struct FunTypes { pub params: Vec<Ty>, pub ret: Ty, pub builtin: bool }

// ─── Built-in functions ──────────────────────────────────────────────────────

/// The built-ins that are evaluated in Rust (all of `Sig.builtins` but `match`, which runs in
/// Python), and `add_time_span`, which is evaluated here even when the Python file defines it.
pub const IN_RUST: &[&str] = &[
    "eq", "neq", "lt", "leq", "gt", "geq", "add", "sub", "usub", "not", "mul", "div", "pow",
    "fadd", "fsub", "ufsub", "fmul", "fdiv", "fpow", "conc", "substr", "string_of_int",
    "string_of_float", "string_of_string", "int_of_float", "float_of_int", "add_time_span",
];

fn overflow(name: &str, args: &[Value]) -> String {
    format!("integer overflow in {}({})", name, list(args))
}

/// A built-in on `args`: `None` if `name` is not one evaluated in Rust or the types do not match,
/// otherwise its value or the error.
fn builtin(name: &str, args: &[Value]) -> Option<Result<Value, String>> {
    use Value::{Int, Float, Str};
    use crate::ast::OrderedFloat as OF;
    let of = |r: Option<i64>| r.map(Int).ok_or_else(|| overflow(name, args));
    Some(match (name, args) {
        // ── Integer arithmetic ──────────────────────────────────────────────
        ("add",          [Int(x), Int(y)])       => of(x.checked_add(*y)),
        ("sub",          [Int(x), Int(y)])       => of(x.checked_sub(*y)),
        ("mul",          [Int(x), Int(y)])       => of(x.checked_mul(*y)),
        ("div",          [Int(_), Int(0)])       => Err(format!("division by zero in div({})", list(args))),
        ("div",          [Int(x), Int(y)])       => of(x.checked_div(*y)),
        ("pow",          [Int(x), Int(y)])       => match u32::try_from(*y) {
            Ok(e) => of(x.checked_pow(e)),
            Err(_) => Err(format!("pow({}): the exponent must be between 0 and {}", list(args), u32::MAX)),
        },
        ("usub",         [Int(x)])               => of(x.checked_neg()),
        ("add_time_span",[Int(x), Int(y)])       => of(x.checked_add(*y)),
        // ── Comparisons (return 0 / 1), on all values as in `Interpretation::check` ─
        ("eq",  [x, y]) => Ok(Int((x == y) as i64)),
        ("neq", [x, y]) => Ok(Int((x != y) as i64)),
        ("leq", [x, y]) => Ok(Int((x <= y) as i64)),
        ("geq", [x, y]) => Ok(Int((x >= y) as i64)),
        ("lt",  [x, y]) => Ok(Int((x <  y) as i64)),
        ("gt",  [x, y]) => Ok(Int((x >  y) as i64)),
        // ── Boolean ─────────────────────────────────────────────────────────
        ("not", [Int(x)])  => Ok(Int(if *x == 0 { 1 } else { 0 })),
        ("not", [Value::Bool(b)]) => Ok(Int(if !b { 1 } else { 0 })),
        // ── Float arithmetic ────────────────────────────────────────────────
        ("fadd",  [Float(OF(x)), Float(OF(y))]) => Ok(Float(OF(x + y))),
        ("fsub",  [Float(OF(x)), Float(OF(y))]) => Ok(Float(OF(x - y))),
        ("fmul",  [Float(OF(x)), Float(OF(y))]) => Ok(Float(OF(x * y))),
        ("fdiv",  [Float(_), Float(OF(y))]) if *y == 0.0 => Err(format!("division by zero in fdiv({})", list(args))),
        ("fdiv",  [Float(OF(x)), Float(OF(y))]) => Ok(Float(OF(x / y))),
        ("fpow",  [Float(OF(x)), Float(OF(y))]) => Ok(Float(OF(x.powf(*y)))),
        ("ufsub", [Float(OF(x))])               => Ok(Float(OF(-x))),
        // ── Type conversions ────────────────────────────────────────────────
        ("float_of_int",    [Int(x)])    => Ok(Float(OF(*x as f64))),
        // -2^63 <= x < 2^63, and not NaN
        ("int_of_float",    [Float(OF(x))]) => if *x >= -9223372036854775808.0 && *x < 9223372036854775808.0 {
            Ok(Int(*x as i64))
        } else {
            Err(format!("int_of_float({:?}): the value does not fit in 64 bits", x))
        },
        ("string_of_int",   [Int(x)])    => Ok(Str(x.to_string().into())),
        ("string_of_float", [Float(OF(x))]) => Ok(Str(x.to_string().into())),
        ("string_of_string", [Str(x)])   => Ok(Str(x.clone())),
        // ── String operations ───────────────────────────────────────────────
        ("conc",   [Str(x), Str(y)]) => Ok(Str(format!("{}{}", x, y).into())),
        ("substr", [Str(x), Int(s), Int(e)]) => {
            if *s < 0 || *e < 0 { return Some(Err(format!("substr({}): a position is negative", list(args)))); }
            let s = (*s as u64).min(x.len() as u64) as usize;
            let e = ((*e as u64).min(x.len() as u64) as usize).max(s);
            for p in [s, e] {
                if !x.is_char_boundary(p) {
                    return Some(Err(format!("substr({}): position {} is not a character boundary", list(args), p)));
                }
            }
            Ok(Str(x[s..e].into()))
        }
        _ => return None,
    })
}

fn num_error(op: AggOp, v: &Value) -> ! {
    stop(&format!("{:?} expects numbers, got {}", op, typed(v)).replace("Sum", "SUM").replace("Avg", "AVG")
        .replace("Std", "STD").replace("Min", "MIN").replace("Max", "MAX").replace("Med", "MED"))
}

pub fn agg_reduce(op: AggOp, vals: &[Value]) -> Option<Value> {
    if vals.is_empty() { return None; }
    let n = vals.len() as i64;
    if op == AggOp::Cnt { return Some(Value::Int(n)); }
    // MIN and MAX need only the order of values: an assignment `y <- t` is the minimum of one value of any type, as in
    // the OCaml tool (`AAssign`); the compiler gives MIN and MAX themselves numbers only
    if op == AggOp::Min { return vals.iter().cloned().min(); }
    if op == AggOp::Max { return vals.iter().cloned().max(); }
    let mut is_float = false;
    for v in vals {
        match v { Value::Int(_) => {}, Value::Float(_) => is_float = true, _ => num_error(op, v) }
    }
    let f = |v: &Value| match v { Value::Int(i) => *i as f64, Value::Float(OrderedFloat(f)) => *f, _ => 0.0 };
    // A float result must depend only on the values, not on the order of the rows (the theorem assumes it): the
    // floats are added in the order of `Value` (by `total_cmp`, which tells apart exactly the different bits).
    let sorted;
    let vals = if op == AggOp::Std || (is_float && matches!(op, AggOp::Sum | AggOp::Avg)) {
        let mut s = vals.to_vec();
        s.sort();
        sorted = s;
        &sorted[..]
    } else { vals };
    // exact: i128 holds the sum of fewer than 2^64 values of 64 bits
    let sum = || vals.iter().map(|v| match v { Value::Int(i) => *i as i128, _ => 0 }).sum::<i128>();
    match op {
        AggOp::Cnt => Some(Value::Int(n)),
        AggOp::Sum => if is_float { Some(Value::Float(OrderedFloat(vals.iter().map(f).sum()))) }
                      else { Some(Value::Int(i64::try_from(sum()).unwrap_or_else(|_|
                          stop("integer overflow in SUM: the sum does not fit in 64 bits")))) },
        AggOp::Avg => if is_float { Some(Value::Float(OrderedFloat(vals.iter().map(f).sum::<f64>() / n as f64))) }
                      // between the smallest and the largest value, so it fits
                      else { Some(Value::Int((sum() / n as i128) as i64)) },
        AggOp::Min => vals.iter().cloned().min(),
        AggOp::Max => vals.iter().cloned().max(),
        AggOp::Med => { let mut s = vals.to_vec(); s.sort(); Some(s[s.len() / 2].clone()) }
        AggOp::Std => {
            let mean = vals.iter().map(f).sum::<f64>() / n as f64;
            let var = vals.iter().map(|v| { let d = f(v) - mean; d * d }).sum::<f64>() / n as f64;
            Some(Value::Float(OrderedFloat(var.sqrt())))
        }
    }
}

/// A Python result as a value of the type `t`, or what is wrong with it.
/// `Err((m, true))`: of another type than `t`; `(m, false)`: no value of the tool.
fn from_py(obj: &Bound<PyAny>, t: Ty) -> Result<Value, (String, bool)> {
    use pyo3::types::{PyBool, PyFloat, PyInt, PyString};
    let kind = || obj.get_type().name().map(|n| n.to_string()).unwrap_or_else(|_| "?".into());
    let v = if obj.is_instance_of::<PyBool>() {
        // Python's bool is an int: 0 or 1 where an int is declared
        if t == Ty::Int { return Ok(Value::Int(obj.extract::<bool>().map_err(|e| (e.to_string(), false))? as i64)); }
        return Err((format!("{} {}", kind(), obj), true));
    } else if obj.is_instance_of::<PyInt>() {
        match obj.extract::<i64>() {
            Ok(i) => Value::Int(i),
            Err(_) => return Err((format!("{}, which does not fit in 64 bits", obj), false)),
        }
    } else if obj.is_instance_of::<PyFloat>() {
        Value::Float(OrderedFloat(obj.extract::<f64>().map_err(|e| (e.to_string(), false))?))
    } else if obj.is_instance_of::<PyString>() {
        Value::Str(obj.extract::<String>().map_err(|e| (e.to_string(), false))?.into())
    } else {
        return Err((format!("a value of type {}", kind()), false));
    };
    match (fits(&v, t), &v) {
        (Some(false), _) => Err((typed(&v), true)),
        // a whole number where a float is declared, as in the log: exactly, within 2^53
        (None, Value::Int(i)) if i.unsigned_abs() > 1 << 53 =>
            Err((format!("the integer {}, which is not exact as a float (beyond 2^53)", i), false)),
        (None, Value::Int(i)) => Ok(Value::Float(OrderedFloat(*i as f64))),
        _ => Ok(v),
    }
}

/// `Functions::own_state`, in Python.
const OWN_STATE: &str = r#"
import dis, re, types
_FIXED = (types.ModuleType, types.FunctionType, types.BuiltinFunctionType, type, re.Pattern,
          int, float, complex, str, bytes, bool, type(None), range, type(Ellipsis))

def _fixed(v):
    if isinstance(v, (tuple, frozenset)):
        return all(_fixed(x) for x in v)
    if isinstance(v, types.MappingProxyType):
        return all(_fixed(k) and _fixed(x) for k, x in v.items())
    return isinstance(v, _FIXED)

def _rebinds(code):
    for i in dis.get_instructions(code):
        if i.opname in ('STORE_GLOBAL', 'DELETE_GLOBAL'):
            return i.argval
    for c in code.co_consts:
        if isinstance(c, types.CodeType):
            g = _rebinds(c)
            if g is not None:
                return g
    return None

def _code(v):
    if isinstance(v, (staticmethod, classmethod)):
        v = v.__func__
    if isinstance(v, property):
        return [f.__code__ for f in (v.fget, v.fset, v.fdel) if isinstance(f, types.FunctionType)]
    return [v.__code__] if isinstance(v, types.FunctionType) else []

def own_state(m):
    for k, v in vars(m).items():
        if k.startswith('__'):
            continue
        if not _fixed(v):
            return f"the global '{k}' is a {type(v).__name__}, which can change"
    for k, v in vars(m).items():
        if isinstance(v, types.FunctionType) and v.__module__ == m.__name__:
            g = _rebinds(v.__code__)
            if g is not None:
                return f"the function '{k}' changes the global '{g}'"
        # the classes of the module: their attributes are shared by every call
        if isinstance(v, type) and v.__module__ == m.__name__:
            for a, x in vars(v).items():
                if a.startswith('__'):
                    continue
                for c in _code(x):
                    g = _rebinds(c)
                    if g is not None:
                        return f"the method '{k}.{a}' changes the global '{g}'"
                if not _code(x) and not isinstance(x, (staticmethod, classmethod, property)) and not _fixed(x):
                    return f"the attribute '{k}.{a}' is a {type(x).__name__}, which can change"
    return None
"#;

/// What the Python functions need of the compiled program: the `--func` file as it is, the
/// functions (`fun`, the built-ins' Python versions among them) and the table functions (`tfun`).
/// The tool takes the user's functions from the file by name; it uses the bodies only for the
/// built-ins.
pub struct PyDecls {
    /// The whole `--func` file (or the Python of a `.ef` program).
    pub preamble: String,
    pub funs: Vec<PyFun>,
    pub tables: Vec<PyTable>,
    /// What the messages call it: "the Python file", or the Python of a `.ef` program without `--func`.
    pub origin: String,
}

pub struct PyFun { pub name: Name, pub params: Vec<Name>, pub body: String }
/// A table function: the tool takes it from the file by its name.
pub struct PyTable { pub name: Name }

/// The Python functions of a program.
pub struct Functions {
    /// The types of the functions, and of the columns of the table functions (`lean/trusted/Program/Compiler/Blocks.lean`).
    types: NameMap<FunTypes>,
    columns: NameMap<Vec<Ty>>,
    /// The user's module (the `--func` file), if it was loaded.
    module: Option<Py<PyAny>>,
    /// Called with the arguments in order.
    scalar: NameMap<Py<PyAny>>,
    table: NameMap<Py<PyAny>>,
}

impl Functions {
    /// `calls`: the functions that the program calls; only these must be in the file.
    pub fn new(program: &PyDecls, types: NameMap<FunTypes>, columns: NameMap<Vec<Ty>>, calls: &[(Name, usize)]) -> Functions {
        // The built-ins of the compiler (`Sig.builtins`) are those evaluated here, and `match`.
        let mut theirs: Vec<&str> = types.iter().filter(|(_, t)| t.builtin).map(|(n, _)| n.as_str()).collect();
        let mut ours: Vec<&str> = IN_RUST.iter().copied().filter(|n| *n != "add_time_span").chain(["match"]).collect();
        theirs.sort(); ours.sort();
        assert!(theirs == ours, "the built-ins of the compiler {:?} are not those of the tool {:?}", theirs, ours);
        // Two modules. The user's file, run as it is: the declared functions and table functions
        // are taken from it by name, so they see its helpers, imports and globals. And the tool's:
        // the Python versions of the built-ins (`builtinToPython`), apart, so that a helper of the
        // file may have a built-in's name, and a def of a built-in in the file is not used.
        let indent = |body: &str| -> String {
            body.lines().map(|l| format!("    {}", l)).collect::<Vec<_>>().join("\n")
        };
        let builtin = |fd: &PyFun| types.get(&fd.name).map_or(false, |t| t.builtin);
        let called = |fd: &PyFun| calls.iter().any(|(n, _)| *n == fd.name);
        let users = program.funs.iter().any(|fd| !builtin(fd) && called(fd)) || !program.tables.is_empty();
        let mut scalar = NameMap::default();
        let mut table = NameMap::default();
        let mut user = None;
        Python::with_gil(|py| {
            // The tool's module.
            let mut src = String::new();
            for fd in program.funs.iter().filter(|fd| builtin(fd)) {
                let ps: Vec<String> = fd.params.iter().map(|n| n.to_string()).collect();
                src.push_str(&format!("def _ef_{}({}):\n{}\n", fd.name, ps.join(", "), indent(&fd.body)));
            }
            if !src.is_empty() {
                let tool = PyModule::from_code_bound(py, &src, "builtins_ef.py", "builtins_ef")
                    .unwrap_or_else(|e| panic!("the Python versions of the built-ins do not load: {}", e));
                for fd in program.funs.iter().filter(|fd| builtin(fd)) {
                    let f = tool.getattr(format!("_ef_{}", fd.name).as_str())
                        .unwrap_or_else(|e| panic!("no Python version of the built-in {}: {}", fd.name, e));
                    scalar.insert(fd.name, f.unbind());
                }
            }
            if !users { return; }
            // The user's module.
            let (at, file) = if program.origin == "the Python file" {
                ("loading the Python file (--func)".to_string(), "funcs.py")
            } else {
                (format!("loading {}", program.origin), "program.py")
            };
            crate::stop::at(at);
            let module = PyModule::from_code_bound(py, &program.preamble, file, "funcs")
                .unwrap_or_else(|e| crate::stop::stop(&format!("{}", e)));
            let get = |name: Name, what: &str, n: usize| -> Py<PyAny> {
                let f = match module.getattr(name.as_str()) {
                    Ok(f) if f.is_callable() => f,
                    _ => crate::stop::stop(&format!(
                        "{} defines no {} '{}' at the top level once it is loaded \
                         (a def in an if or try that did not run, or in a class?)", program.origin, what, name)),
                };
                let params = py.import_bound("inspect")
                    .and_then(|m| m.call_method1("signature", (&f,)))
                    .and_then(|s| s.getattr("parameters"))
                    .and_then(|p| p.len());
                match params {
                    Ok(k) if k == n => {}
                    Ok(k) => crate::stop::stop(&format!(
                        "the Python {} '{}' takes {} parameter(s) once the file is loaded; the policy passes {}", what, name, k, n)),
                    Err(e) => crate::stop::stop(&format!("the parameters of the Python {} '{}' cannot be read: {}", what, name, e)),
                }
                f.unbind()
            };
            for fd in program.funs.iter().filter(|fd| !builtin(fd) && called(fd)) {
                scalar.insert(fd.name, get(fd.name, "function", fd.params.len()));
            }
            for td in &program.tables {
                table.insert(td.name, get(td.name, "table function", 1));
            }
            user = Some(module.into_any().unbind());
        });
        Functions { types, columns, module: user, scalar, table }
    }

    pub fn call(&self, name: Name, args: &[Value]) -> Value {
        // A built-in on the types declared (its pattern checks them): no lookup.
        if let Some(r) = builtin(name.as_str(), args) { return r.unwrap_or_else(|e| stop(&e)); }
        let types = self.types.get(&name);
        // the result's type that is checked; `Any` where today's behaviour is kept
        let mut ret = types.map_or(Ty::Any, |t| t.ret);
        // an integer for a float in a built-in: Python's version, as before
        let mut kept = false;
        if let Some(t) = types.filter(|t| t.builtin) {
            for (v, p) in args.iter().zip(&t.params) {
                match fits(v, *p) {
                    Some(false) => stop(&format!("{} expects ({}), got ({})", name,
                        t.params.iter().map(|p| p.name()).collect::<Vec<_>>().join(", "),
                        args.iter().map(typed).collect::<Vec<_>>().join(", "))),
                    None => kept = true,
                    Some(true) => {}
                }
            }
            if kept { ret = Ty::Any; }
        }
        let Some(py_func) = self.scalar.get(&name) else {
            // every function that the program calls was taken from the file at the start, or the tool stopped
            stop(&format!("no function '{}' was loaded", name))
        };
        Python::with_gil(|py| {
            let xs = PyList::empty_bound(py);
            for val in args {
                match val {
                    Value::Int(i)         => xs.append(*i).unwrap(),
                    Value::Float(OrderedFloat(f)) => xs.append(*f).unwrap(),
                    Value::Str(s)         => xs.append(&**s).unwrap(),
                    Value::Bool(b)        => xs.append(*b).unwrap(),
                }
            }
            let result = py_func.call1(py, xs.to_tuple()).unwrap_or_else(|e| {
                let invalid = name.as_str() == "match" && py.import_bound("re")
                    .and_then(|re| re.getattr("error")).map_or(false, |c| e.is_instance_bound(py, &c));
                if invalid {
                    stop(&format!("match: invalid pattern {}: {}", shown(&args[1]), e.value_bound(py)))
                }
                stop(&format!("the Python function {} failed on ({}): {}", name, list(args), e))
            });
            from_py(result.bind(py), ret).unwrap_or_else(|(m, declared)| {
                if declared { stop(&format!("the Python function {} returned {}; the signature declares {}", name, m, ret.name())) }
                stop(&format!("the Python function {} returned {}", name, m))
            })
        })
    }

    /// Whether the Python functions keep data of their own, which a state file would not hold: a global
    /// of the user's module that is a mutable object, or a function that rebinds a global. `None` if
    /// neither is found; data hidden elsewhere (default arguments, closures, files, other modules) is not.
    pub fn own_state(&self) -> Option<String> {
        let module = self.module.as_ref()?;
        Python::with_gil(|py| {
            let check = PyModule::from_code_bound(py, OWN_STATE, "ef_own_state.py", "ef_own_state").ok()?;
            let r = check.getattr("own_state").ok()?.call1((module.bind(py),)).ok()?;
            r.extract::<Option<String>>().ok().flatten()
        })
    }

    /// The rows of the table function `name` on `rows`, each with `width` cells.
    pub fn call_table(&self, name: Name, rows: &[Vec<Value>], width: usize) -> Vec<Vec<Value>> {
        // every table function of the program was taken from the file at the start, or the tool stopped
        let Some(func) = self.table.get(&name) else { stop(&format!("no table function '{}' was loaded", name)) };
        let cols = self.columns.get(&name);
        Python::with_gil(|py| {
            let py_rows = PyList::empty_bound(py);
            for r in rows {
                let cells = PyList::empty_bound(py);
                for v in r {
                    match v {
                        Value::Int(i) => cells.append(*i).unwrap(),
                        Value::Float(OrderedFloat(f)) => cells.append(*f).unwrap(),
                        Value::Str(s) => cells.append(&**s).unwrap(),
                        Value::Bool(b) => cells.append(*b).unwrap(),
                    }
                }
                py_rows.append(cells).unwrap();
            }
            let result = func.call1(py, (py_rows,)).unwrap_or_else(|e|
                stop(&format!("the table function {} failed: {}", name, e)));
            let kind = |o: &Bound<PyAny>| o.get_type().name().map(|n| n.to_string()).unwrap_or_else(|_| "?".into());
            let result = result.bind(py);
            let Ok(outer) = result.extract::<Vec<Bound<PyAny>>>() else {
                stop(&format!("the table function {} returned a value of type {}; expected a list of rows", name, kind(result)))
            };
            outer.iter().map(|row| {
                let Ok(cells) = row.extract::<Vec<Bound<PyAny>>>() else {
                    stop(&format!("the table function {} returned a row of type {}; expected a list", name, kind(row)))
                };
                if cells.len() != width {
                    stop(&format!("the table function {} returned a row with {} columns; the policy uses {}", name, cells.len(), width))
                }
                cells.iter().enumerate().map(|(k, c)| {
                    let t = cols.and_then(|ts| ts.get(k).copied()).unwrap_or(Ty::Any);
                    from_py(c, t).unwrap_or_else(|(m, declared)| if declared {
                        stop(&format!("the table function {} returned {} in column {}; the signature declares {}", name, m, k + 1, t.name()))
                    } else {
                        stop(&format!("the table function {} returned {} in column {}", name, m, k + 1))
                    })
                }).collect()
            }).collect()
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// MIN and MAX take strings too (an assignment is the minimum of one value).
    #[test]
    fn agg_min_strings() {
        let s = |x: &str| Value::Str(x.into());
        assert_eq!(agg_reduce(AggOp::Min, &[s("ua")]), Some(s("ua")));
        assert_eq!(agg_reduce(AggOp::Min, &[s("b"), s("a")]), Some(s("a")));
        assert_eq!(agg_reduce(AggOp::Max, &[s("b"), s("a")]), Some(s("b")));
        assert_eq!(agg_reduce(AggOp::Min, &[Value::Int(3), Value::Int(-1)]), Some(Value::Int(-1)));
    }

    /// The float aggregations give the same bits for every order of the same values.
    #[test]
    fn agg_order() {
        let fl = |x: f64| Value::Float(OrderedFloat(x));
        let vals = [fl(1e16), fl(1.0), fl(-1e16), fl(0.1), fl(-0.0), fl(0.0), Value::Int(3), fl(2.5e-300)];
        let ints = [Value::Int(1 << 60), Value::Int(1), Value::Int(-(1 << 60)), Value::Int(7), Value::Int(-3)];
        let bits = |v: Option<Value>| match v { Some(Value::Float(OrderedFloat(x))) => x.to_bits(), _ => panic!("not a float") };
        for (op, vals) in [(AggOp::Sum, &vals[..]), (AggOp::Avg, &vals[..]), (AggOp::Std, &vals[..]), (AggOp::Std, &ints[..])] {
            let first = bits(agg_reduce(op, vals));
            // every rotation, and every rotation reversed
            for k in 0..vals.len() {
                let mut v = vals.to_vec();
                v.rotate_left(k);
                assert_eq!(bits(agg_reduce(op, &v)), first, "{:?}, rotation {}", op, k);
                v.reverse();
                assert_eq!(bits(agg_reduce(op, &v)), first, "{:?}, rotation {} reversed", op, k);
            }
        }
    }
}
