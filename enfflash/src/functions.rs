/// The functions of a program: built-in ones, those written in Python, and
/// aggregation operators.

use pyo3::prelude::*;
use pyo3::types::{PyDict, PyList};
use crate::ast::*;
/// The Python functions by name (only looked up, never iterated).
type NameMap<T> = rustc_hash::FxHashMap<Name, T>;

// ─── Native built-in function dispatch ──────────────────────────────────────

/// Evaluate standard-library functions in pure Rust, bypassing the Python GIL.
/// Returns None for unknown/user-defined functions so the caller can fall back
/// to Python.
fn dispatch_builtin(name: &str, args: &[Value]) -> Option<Value> {
    use Value::{Int, Float, Str};
    use crate::ast::OrderedFloat as OF;
    Some(match (name, args) {
        // ── Integer arithmetic ──────────────────────────────────────────────
        ("add",          [Int(x), Int(y)])       => Int(x.wrapping_add(*y)),
        ("sub",          [Int(x), Int(y)])       => Int(x.wrapping_sub(*y)),
        ("mul",          [Int(x), Int(y)])       => Int(x.wrapping_mul(*y)),
        ("div",          [Int(x), Int(y)])       => Int(x.wrapping_div(*y)),
        ("pow",          [Int(x), Int(y)])       => Int(x.wrapping_pow(*y as u32)),
        ("usub",         [Int(x)])               => Int(x.wrapping_neg()),
        ("add_time_span",[Int(x), Int(y)])       => Int(x.wrapping_add(*y)),
        // ── Integer comparisons (return 0 / 1) ─────────────────────────────
        ("eq",  [Int(x), Int(y)]) => Int(if x == y { 1 } else { 0 }),
        ("neq", [Int(x), Int(y)]) => Int(if x != y { 1 } else { 0 }),
        ("leq", [Int(x), Int(y)]) => Int(if x <= y { 1 } else { 0 }),
        ("geq", [Int(x), Int(y)]) => Int(if x >= y { 1 } else { 0 }),
        ("lt",  [Int(x), Int(y)]) => Int(if x <  y { 1 } else { 0 }),
        ("gt",  [Int(x), Int(y)]) => Int(if x >  y { 1 } else { 0 }),
        // ── Boolean ─────────────────────────────────────────────────────────
        ("not", [Int(x)])  => Int(if *x == 0 { 1 } else { 0 }),
        ("not", [Value::Bool(b)]) => Int(if !b { 1 } else { 0 }),
        // ── Float arithmetic ────────────────────────────────────────────────
        ("fadd",  [Float(OF(x)), Float(OF(y))]) => Float(OF(x + y)),
        ("fsub",  [Float(OF(x)), Float(OF(y))]) => Float(OF(x - y)),
        ("fmul",  [Float(OF(x)), Float(OF(y))]) => Float(OF(x * y)),
        ("fdiv",  [Float(OF(x)), Float(OF(y))]) => Float(OF(x / y)),
        ("fpow",  [Float(OF(x)), Float(OF(y))]) => Float(OF(x.powf(*y))),
        ("ufsub", [Float(OF(x))])               => Float(OF(-x)),
        // ── Type conversions ────────────────────────────────────────────────
        ("float_of_int",    [Int(x)])    => Float(OF(*x as f64)),
        ("int_of_float",    [Float(OF(x))]) => Int(*x as i64),
        ("string_of_int",   [Int(x)])    => Str(x.to_string().into()),
        ("string_of_float", [Float(OF(x))]) => Str(x.to_string().into()),
        // ── String operations ───────────────────────────────────────────────
        ("conc",   [Str(x), Str(y)]) => Str(format!("{}{}", x, y).into()),
        ("substr", [Str(x), Int(s), Int(e)]) => {
            let s = (*s as usize).min(x.len());
            let e = (*e as usize).min(x.len());
            Str(x[s..e.max(s)].into())
        }
        // Anything else (user-defined or unknown) falls back to Python.
        _ => return None,
    })
}

pub fn value_to_f64(v: &Value) -> f64 {
    match v { Value::Int(i) => *i as f64, Value::Float(OrderedFloat(f)) => *f, Value::Bool(b) => *b as i64 as f64, _ => 0.0 }
}
#[inline]
pub fn value_to_i64(v: &Value) -> i64 {
    match v { Value::Int(i) => *i, Value::Float(OrderedFloat(f)) => *f as i64, Value::Bool(b) => *b as i64, _ => 0 }
}

pub fn agg_reduce(op: AggOp, vals: &[Value]) -> Option<Value> {
    if vals.is_empty() { return None; }
    let is_float = vals.iter().any(|v| matches!(v, Value::Float(_)));
    let n = vals.len() as i64;
    match op {
        AggOp::Cnt => Some(Value::Int(n)),
        AggOp::Sum => if is_float { Some(Value::Float(OrderedFloat(vals.iter().map(value_to_f64).sum()))) }
                      else { Some(Value::Int(vals.iter().map(value_to_i64).sum())) },
        AggOp::Avg => if is_float { Some(Value::Float(OrderedFloat(vals.iter().map(value_to_f64).sum::<f64>() / n as f64))) }
                      else { Some(Value::Int(vals.iter().map(value_to_i64).sum::<i64>() / n)) },
        AggOp::Min => vals.iter().cloned().min(),
        AggOp::Max => vals.iter().cloned().max(),
        AggOp::Med => { let mut s = vals.to_vec(); s.sort(); Some(s[s.len() / 2].clone()) }
        AggOp::Std => {
            let mean = vals.iter().map(value_to_f64).sum::<f64>() / n as f64;
            let var = vals.iter().map(|v| { let d = value_to_f64(v) - mean; d * d }).sum::<f64>() / n as f64;
            Some(Value::Float(OrderedFloat(var.sqrt())))
        }
    }
}

/// Extract a [`Value`] from a Python object (int / float / bool / str).
fn py_to_value(py: Python, obj: &Py<PyAny>) -> Value {
    if let Ok(b) = obj.extract::<bool>(py) { Value::Bool(b) }
    else if let Ok(i) = obj.extract::<i64>(py) { Value::Int(i) }
    else if let Ok(f) = obj.extract::<f64>(py) { Value::Float(OrderedFloat(f)) }
    else if let Ok(s) = obj.extract::<String>(py) { Value::Str(s.into()) }
    else { Value::Bool(false) }
}

/// What the Python functions need of the compiled program: the module-level preamble of the
/// `--func` file (imports and shared globals), the functions (`fun`) and the table functions
/// (`tfun`), each with the text of its body.
pub struct PyDecls {
    pub preamble: String,
    pub funs: Vec<PyFun>,
    pub tables: Vec<PyTable>,
}

pub struct PyFun { pub name: Name, pub params: Vec<Name>, pub body: String }
pub struct PyTable { pub name: Name, pub body: String }

/// The Python functions of a program.
pub struct Functions {
    scalar: NameMap<(Vec<String>, Py<PyAny>)>,
    table: NameMap<Py<PyAny>>,
}

impl Functions {
    pub fn new(program: &PyDecls) -> Functions {
        // Compile all Python functions (scalar `fun` + table `tfun`) into a
        // SINGLE shared module, preceded by the module-level preamble (imports +
        // shared globals).  Hosting them together means they share one global
        // namespace: imports are visible to every function, stateful globals
        // (e.g. `consent = set()`) persist across calls, and functions can call
        // one another — matching how the legacy tool loads the whole --func file.
        let escape_py_kw = |name: &str| -> String {
            match name {
                "match" | "class" | "def" | "return" | "import" | "from"
                | "if" | "else" | "elif" | "for" | "while" | "with" | "as"
                | "try" | "except" | "finally" | "raise" | "pass" | "break"
                | "continue" | "and" | "or" | "not" | "is" | "in" | "lambda"
                | "global" | "nonlocal" | "del" | "yield" | "assert" | "True"
                | "False" | "None" | "async" | "await" | "type" | "case"
                    => format!("_ef_{}", name),
                _ => name.to_string(),
            }
        };
        let indent = |body: &str| -> String {
            body.lines().map(|l| format!("    {}", l)).collect::<Vec<_>>().join("\n")
        };
    let needs_module = !program.funs.is_empty() || !program.tables.is_empty();
        let (py_functions, tfun_functions): (
            NameMap<(Vec<String>, Py<PyAny>)>,
            NameMap<Py<PyAny>>,
        ) = if !needs_module {
            (NameMap::default(), NameMap::default())
        } else {
            Python::with_gil(|py| {
                // Build the single module source: preamble, then every def.
                let mut src = String::new();
                if !program.preamble.is_empty() {
                    src.push_str(&program.preamble);
                    src.push('\n');
                }
                let params = |fd: &PyFun| -> Vec<String> {
                    fd.params.iter().map(|n| n.to_string()).collect()
                };
                for fd in &program.funs {
                    src.push_str(&format!(
                        "def {}({}):\n{}\n",
                        escape_py_kw(fd.name.as_str()), params(fd).join(", "), indent(&fd.body)
                    ));
                }
                for td in &program.tables {
                    src.push_str(&format!(
                        "def _eftf_{}(rows):\n{}\n", td.name, indent(&td.body)
                    ));
                }
                let module = PyModule::from_code_bound(py, &src, "funcs.py", "funcs")
                    .unwrap_or_else(|e| panic!("Python compilation error in --func module: {}", e));
                let mut py_fns = NameMap::default();
                for fd in &program.funs {
                    let func = module.getattr(escape_py_kw(fd.name.as_str()).as_str())
                        .unwrap_or_else(|e| panic!("Cannot find Python function '{}': {}", fd.name, e));
                    py_fns.insert(fd.name, (params(fd), func.into_any().unbind()));
                }
                let mut tfun_fns = NameMap::default();
                for td in &program.tables {
                    let func = module.getattr(format!("_eftf_{}", td.name).as_str())
                        .unwrap_or_else(|e| panic!("Cannot find tfun '{}': {}", td.name, e));
                    tfun_fns.insert(td.name, func.into_any().unbind());
                }
                (py_fns, tfun_fns)
            })
        };
        Functions { scalar: py_functions, table: tfun_functions }
    }

    pub fn call(&self, name: Name, arg_vals: &[Value]) -> Value {
        // Avoids a round-trip to Python.
        if let Some(result) = dispatch_builtin(name.as_str(), arg_vals) { return result; }
        let Some((param_names, py_func)) = self.scalar.get(&name) else {
            panic!("Unknown function '{}' (not a built-in and not defined as a Python fun)", name);
        };
        Python::with_gil(|py| {
            let kwargs = PyDict::new_bound(py);
            for (pname, val) in param_names.iter().zip(arg_vals.iter()) {
                match val {
                    Value::Int(i)         => kwargs.set_item(pname, *i).unwrap(),
                    Value::Float(OrderedFloat(f)) => kwargs.set_item(pname, *f).unwrap(),
                    Value::Str(s)         => kwargs.set_item(pname, &**s).unwrap(),
                    Value::Bool(b)        => kwargs.set_item(pname, *b).unwrap(),
                }
            }
            let result = py_func.call_bound(py, (), Some(&kwargs))
                .unwrap_or_else(|e| panic!("Python error in '{}': {}", name, e));
            if let Ok(i) = result.extract::<i64>(py) {
                Value::Int(i)
            } else if let Ok(f) = result.extract::<f64>(py) {
                Value::Float(OrderedFloat(f))
            } else if let Ok(b) = result.extract::<bool>(py) {
                Value::Bool(b)
            } else if let Ok(s) = result.extract::<String>(py) {
                Value::Str(s.into())
            } else {
                panic!("Python function '{}' returned unsupported type", name);
            }
        })
    }

    pub fn call_table(&self, name: Name, rows: &[Vec<Value>]) -> Vec<Vec<Value>> {
        let func = match self.table.get(&name) { Some(f) => f, None => return Vec::new() };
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
            let result = func.call1(py, (py_rows,))
                .unwrap_or_else(|e| panic!("Python error in tfun '{}': {}", name, e));
            // Expect a list of lists.
            let outer: Vec<Py<PyAny>> = match result.extract(py) {
                Ok(v) => v,
                Err(_) => return Vec::new(),
            };
            outer.iter().map(|row_obj| {
                match row_obj.extract::<Vec<Py<PyAny>>>(py) {
                    Ok(cells) => cells.iter().map(|c| py_to_value(py, c)).collect(),
                    Err(_) => vec![py_to_value(py, row_obj)],
                }
            }).collect()
        })
    }

}
