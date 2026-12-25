//! The engine's program, read from the bytes that the compiler writes (`Efc/Encode.lean`).
//!
//! Every reader takes the bytes and a position, and gives the value and the position after it, or
//! `None` if the bytes are not what the compiler writes.

use crate::coll::{Key, Tuple};
use crate::engine::{Def, Engine, Program, Rule, Section, When};
use crate::eval::{Arg, Atom, Clause, Filter, Relation, Term, Terms};
use crate::table::Table;

/// The constants of the program, made by the values' own type.
pub trait Constant: Sized {
    fn int(i: i64) -> Self;
    fn bool(b: bool) -> Self;
    /// The float with these bits, if there is one.
    fn float(u: u64) -> Option<Self>;
    /// The string with these bytes in UTF-8, if there is one.
    fn str(b: &Vec<u8>) -> Option<Self>;
}

/// What can be read.
pub trait Code: Sized {
    fn read(b: &[u8], i: usize) -> Option<(Self, usize)>;
}

/// One byte.
pub fn byte(b: &[u8], i: usize) -> Option<(u8, usize)> {
    if i < b.len() { Some((b[i], i + 1)) } else { None }
}

/// Four bytes, the lowest first.
pub fn word(b: &[u8], i: usize) -> Option<(u32, usize)> {
    if i < b.len() && 3 < b.len() - i {
        let v = b[i] as u32 + 256 * (b[i + 1] as u32 + 256 * (b[i + 2] as u32 + 256 * (b[i + 3] as u32)));
        Some((v, i + 4))
    } else { None }
}

/// Eight bytes, the lowest first.
pub fn dword(b: &[u8], i: usize) -> Option<(u64, usize)> {
    match word(b, i) {
        None => None,
        Some((lo, j)) => match word(b, j) {
            None => None,
            Some((hi, k)) => Some((lo as u64 + 4294967296 * (hi as u64), k)),
        },
    }
}

impl Code for u8 {
    fn read(b: &[u8], i: usize) -> Option<(u8, usize)> { byte(b, i) }
}

impl Code for bool {
    fn read(b: &[u8], i: usize) -> Option<(bool, usize)> {
        match byte(b, i) {
            Some((0, j)) => Some((false, j)),
            Some((1, j)) => Some((true, j)),
            _ => None,
        }
    }
}

/// `1` and the number, or `0` if it does not fit (then the program cannot be read).
impl Code for u32 {
    fn read(b: &[u8], i: usize) -> Option<(u32, usize)> {
        match byte(b, i) {
            Some((1, j)) => word(b, j),
            _ => None,
        }
    }
}

impl Code for u64 {
    fn read(b: &[u8], i: usize) -> Option<(u64, usize)> {
        match byte(b, i) {
            Some((1, j)) => dword(b, j),
            _ => None,
        }
    }
}

/// `1` before each element, `0` at the end.
impl<T: Code> Code for Vec<T> {
    fn read(b: &[u8], i: usize) -> Option<(Vec<T>, usize)> {
        let mut v = Vec::new();
        let mut i = i;
        loop {
            match byte(b, i) {
                Some((0, j)) => return Some((v, j)),
                Some((1, j)) => match T::read(b, j) {
                    Some((x, k)) => {
                        v.push(x);
                        i = k;
                    }
                    None => return None,
                },
                _ => return None,
            }
        }
    }
}

/// `0`, or `1` and the value.
impl<T: Code> Code for Option<T> {
    fn read(b: &[u8], i: usize) -> Option<(Option<T>, usize)> {
        match byte(b, i) {
            Some((0, j)) => Some((None, j)),
            Some((1, j)) => match T::read(b, j) {
                Some((x, k)) => Some((Some(x), k)),
                None => None,
            },
            _ => None,
        }
    }
}

/// A constant, in the order of the constructors of `Val`: `0` an integer (`1` and `n`, or `2` and
/// `n` for `-1 - n`, with `n < 2^63` in eight bytes; `0` if it does not fit), `1` a string (its
/// UTF-8 bytes), `2` a float (its bits), `3` a truth value.
pub fn constant<V: Constant>(b: &[u8], i: usize) -> Option<(V, usize)> {
    match byte(b, i) {
        Some((0, j)) => match byte(b, j) {
            Some((1, k)) => match dword(b, k) {
                Some((n, m)) => if n < 9223372036854775808 { Some((V::int(n as i64), m)) } else { None },
                None => None,
            },
            Some((2, k)) => match dword(b, k) {
                Some((n, m)) => if n < 9223372036854775808 { Some((V::int(-1 - (n as i64)), m)) } else { None },
                None => None,
            },
            _ => None,
        },
        Some((1, j)) => match <Vec<u8> as Code>::read(b, j) {
            Some((s, k)) => match V::str(&s) { Some(x) => Some((x, k)), None => None },
            None => None,
        },
        Some((2, j)) => match dword(b, j) {
            Some((u, k)) => match V::float(u) { Some(x) => Some((x, k)), None => None },
            None => None,
        },
        Some((3, j)) => match <bool as Code>::read(b, j) {
            Some((x, k)) => Some((V::bool(x), k)),
            None => None,
        },
        _ => None,
    }
}

/// A term: `0` a variable, `1` a constant, `2` an application.
pub fn term<V: Constant>(b: &[u8], i: usize) -> Option<(Term<V>, usize)> {
    match byte(b, i) {
        Some((0, j)) => match <u32 as Code>::read(b, j) {
            Some((x, k)) => Some((Term::Var(x), k)),
            None => None,
        },
        Some((1, j)) => match constant(b, j) {
            Some((v, k)) => Some((Term::Const(v), k)),
            None => None,
        },
        Some((2, j)) => match <u32 as Code>::read(b, j) {
            Some((f, k)) => match terms(b, k) {
                Some((ts, m)) => Some((Term::App(f, Box::new(ts)), m)),
                None => None,
            },
            None => None,
        },
        _ => None,
    }
}

/// Terms: `1` before each, `0` at the end.
pub fn terms<V: Constant>(b: &[u8], i: usize) -> Option<(Terms<V>, usize)> {
    match byte(b, i) {
        Some((0, j)) => Some((Terms::Nil, j)),
        Some((1, j)) => match term(b, j) {
            Some((t, k)) => match terms(b, k) {
                Some((ts, m)) => Some((Terms::Cons(Box::new(t), Box::new(ts)), m)),
                None => None,
            },
            None => None,
        },
        _ => None,
    }
}

/// A number of four bytes, as a `usize` (relations of readers, excuses, widths, arities).
impl Code for usize {
    fn read(b: &[u8], i: usize) -> Option<(usize, usize)> {
        match <u32 as Code>::read(b, i) {
            Some((n, j)) => Some((n as usize, j)),
            None => None,
        }
    }
}

impl<A: Code, B: Code> Code for (A, B) {
    fn read(b: &[u8], i: usize) -> Option<((A, B), usize)> {
        match A::read(b, i) {
            Some((x, j)) => match B::read(b, j) {
                Some((y, k)) => Some(((x, y), k)),
                None => None,
            },
            None => None,
        }
    }
}

impl<A: Code, B: Code, C: Code> Code for (A, B, C) {
    fn read(b: &[u8], i: usize) -> Option<((A, B, C), usize)> {
        match A::read(b, i) {
            Some((x, j)) => match B::read(b, j) {
                Some((y, k)) => match C::read(b, k) {
                    Some((z, m)) => Some(((x, y, z), m)),
                    None => None,
                },
                None => None,
            },
            None => None,
        }
    }
}

/// `0` a variable, `1` a value.
impl<V: Constant> Code for Arg<V> {
    fn read(b: &[u8], i: usize) -> Option<(Arg<V>, usize)> {
        match byte(b, i) {
            Some((0, j)) => match <u32 as Code>::read(b, j) {
                Some((x, k)) => Some((Arg::Var(x), k)),
                None => None,
            },
            Some((1, j)) => match constant(b, j) {
                Some((v, k)) => Some((Arg::Val(v), k)),
                None => None,
            },
            _ => None,
        }
    }
}

/// `0` a relation and its arguments, `1` a variable equal to a value.
impl<V: Constant> Code for Atom<V> {
    fn read(b: &[u8], i: usize) -> Option<(Atom<V>, usize)> {
        match byte(b, i) {
            Some((0, j)) => match <u32 as Code>::read(b, j) {
                Some((p, k)) => match <Vec<Arg<V>> as Code>::read(b, k) {
                    Some((args, m)) => Some((Atom::Pred(p, args), m)),
                    None => None,
                },
                None => None,
            },
            Some((1, j)) => match <u32 as Code>::read(b, j) {
                Some((x, k)) => match constant(b, k) {
                    Some((v, m)) => Some((Atom::Eq(x, v), m)),
                    None => None,
                },
                None => None,
            },
            _ => None,
        }
    }
}

/// `0` true, `1` false, `2` a relation and its terms, `3` and, `4` or, `5` not.
pub fn filter<V: Constant>(b: &[u8], i: usize) -> Option<(Filter<V>, usize)> {
    match byte(b, i) {
        Some((0, j)) => Some((Filter::True, j)),
        Some((1, j)) => Some((Filter::False, j)),
        Some((2, j)) => match <u32 as Code>::read(b, j) {
            Some((p, k)) => match terms(b, k) {
                Some((ts, m)) => Some((Filter::Pred(p, Box::new(ts)), m)),
                None => None,
            },
            None => None,
        },
        Some((3, j)) => match filter(b, j) {
            Some((x, k)) => match filter(b, k) {
                Some((y, m)) => Some((Filter::And(Box::new(x), Box::new(y)), m)),
                None => None,
            },
            None => None,
        },
        Some((4, j)) => match filter(b, j) {
            Some((x, k)) => match filter(b, k) {
                Some((y, m)) => Some((Filter::Or(Box::new(x), Box::new(y)), m)),
                None => None,
            },
            None => None,
        },
        Some((5, j)) => match filter(b, j) {
            Some((x, k)) => Some((Filter::Not(Box::new(x)), k)),
            None => None,
        },
        _ => None,
    }
}

/// The guards, then the filter.
impl<V: Constant> Code for Clause<V> {
    fn read(b: &[u8], i: usize) -> Option<(Clause<V>, usize)> {
        match <Vec<Vec<Atom<V>>> as Code>::read(b, i) {
            Some((guards, j)) => match filter(b, j) {
                Some((filter, k)) => Some((Clause { guards, filter }, k)),
                None => None,
            },
            None => None,
        }
    }
}

/// `0` now, `1` a delay and its excuse, `2` a number of time-points and its excuse.
impl Code for When {
    fn read(b: &[u8], i: usize) -> Option<(When, usize)> {
        match byte(b, i) {
            Some((0, j)) => Some((When::Now, j)),
            Some((1, j)) => match <(u64, usize) as Code>::read(b, j) {
                Some(((n, e), k)) => Some((When::Delay(n, e), k)),
                None => None,
            },
            Some((2, j)) => match <(u64, usize) as Code>::read(b, j) {
                Some(((n, e), k)) => Some((When::Next(n, e), k)),
                None => None,
            },
            _ => None,
        }
    }
}

/// Cause or suppress, the event, its terms, when, the trigger.
impl<V: Constant> Code for Rule<V> {
    fn read(b: &[u8], i: usize) -> Option<(Rule<V>, usize)> {
        match <(bool, u32) as Code>::read(b, i) {
            Some(((cause, event), j)) => match terms(b, j) {
                Some((args, k)) => match <(When, Clause<V>) as Code>::read(b, k) {
                    Some(((when, trigger), m)) =>
                        Some((Rule { cause, event, args: Box::new(args), when, trigger }, m)),
                    None => None,
                },
                None => None,
            },
            None => None,
        }
    }
}

impl<V: Constant> Code for Section<V> {
    fn read(b: &[u8], i: usize) -> Option<(Section<V>, usize)> {
        match <(bool, Vec<Rule<V>>) as Code>::read(b, i) {
            Some(((fixpoint, rules), j)) => Some((Section { fixpoint, rules }, j)),
            None => None,
        }
    }
}

/// `0` a table, `1` a lagged table, `2` a let, `3` an aggregation; the fields in order.
impl<V: Constant> Code for Def<V> {
    fn read(b: &[u8], i: usize) -> Option<(Def<V>, usize)> {
        match byte(b, i) {
            Some((0, j)) => match <(u32, Vec<u32>) as Code>::read(b, j) {
                Some(((p, cols), k)) => match <(Clause<V>, Option<Clause<V>>) as Code>::read(b, k) {
                    Some(((add, remove), m)) => Some((Def::Table { p, cols, add, remove }, m)),
                    None => None,
                },
                None => None,
            },
            Some((1, j)) => match <(u32, Vec<u32>) as Code>::read(b, j) {
                Some(((p, cols), k)) => match <(u64, Option<u64>, Clause<V>) as Code>::read(b, k) {
                    Some(((a, bb, add), m)) => Some((Def::Lagged { p, cols, a, b: bb, add }, m)),
                    None => None,
                },
                None => None,
            },
            Some((2, j)) => match <(u32, Vec<u32>, Clause<V>) as Code>::read(b, j) {
                Some(((p, cols, body), k)) => Some((Def::Let { p, cols, body }, k)),
                None => None,
            },
            Some((3, j)) => match <(u32, u32) as Code>::read(b, j) {
                Some(((p, f), k)) => match terms(b, k) {
                    Some((args, m)) => match <(Vec<u32>, Vec<u32>, Clause<V>) as Code>::read(b, m) {
                        Some(((groups, vars, body), n)) =>
                            Some((Def::Agg { p, f, args: Box::new(args), groups, vars, body }, n)),
                        None => None,
                    },
                    None => None,
                },
                None => None,
            },
            _ => None,
        }
    }
}

/// The definitions, the sections, the readers, the excuses.
impl<V: Constant> Code for Program<V> {
    fn read(b: &[u8], i: usize) -> Option<(Program<V>, usize)> {
        match <(Vec<Def<V>>, Vec<Section<V>>) as Code>::read(b, i) {
            Some(((defs, sections), j)) => match <(Vec<Vec<usize>>, Vec<Vec<Clause<V>>>) as Code>::read(b, j) {
                Some(((readers, excuses), k)) => Some((Program { defs, sections, readers, excuses }, k)),
                None => None,
            },
            None => None,
        }
    }
}

/// A relation, with a new table if it has rows: `0` rows (the width, whether sparse), `1` a test
/// (its parameters, its clause), `2` a check (its test).
impl<V: Key + Constant, R: Tuple<V>> Code for Relation<V, R> {
    fn read(b: &[u8], i: usize) -> Option<(Relation<V, R>, usize)> {
        match byte(b, i) {
            Some((0, j)) => match <(usize, bool) as Code>::read(b, j) {
                Some(((w, sparse), k)) => {
                    let t = if sparse { Table::sparse(w, usize::MAX) } else { Table::new(w) };
                    Some((Relation::Rows(t), k))
                }
                None => None,
            },
            Some((1, j)) => match <(Vec<Arg<V>>, Clause<V>) as Code>::read(b, j) {
                Some(((args, c), k)) => Some((Relation::Test(args, c), k)),
                None => None,
            },
            Some((2, j)) => match <u32 as Code>::read(b, j) {
                Some((f, k)) => Some((Relation::Check(f), k)),
                None => None,
            },
            _ => None,
        }
    }
}

/// The comparisons of the tests, in the order of `Cmp`.
pub enum Cmp { Eq, Neq, Lt, Le, Gt, Ge }

impl Code for Cmp {
    fn read(b: &[u8], i: usize) -> Option<(Cmp, usize)> {
        match byte(b, i) {
            Some((0, j)) => Some((Cmp::Eq, j)),
            Some((1, j)) => Some((Cmp::Neq, j)),
            Some((2, j)) => Some((Cmp::Lt, j)),
            Some((3, j)) => Some((Cmp::Le, j)),
            Some((4, j)) => Some((Cmp::Gt, j)),
            Some((5, j)) => Some((Cmp::Ge, j)),
            _ => None,
        }
    }
}

/// The aggregation operators, in the order of `AggOp`.
pub enum AggOp { Sum, Avg, Med, Cnt, Min, Max, Std }

/// `0` an operator of EF, `1` a Python table function (its name).
pub enum Operator { Builtin(AggOp), Python(Vec<u8>) }

impl Code for Operator {
    fn read(b: &[u8], i: usize) -> Option<(Operator, usize)> {
        match byte(b, i) {
            Some((0, j)) => match byte(b, j) {
                Some((0, k)) => Some((Operator::Builtin(AggOp::Sum), k)),
                Some((1, k)) => Some((Operator::Builtin(AggOp::Avg), k)),
                Some((2, k)) => Some((Operator::Builtin(AggOp::Med), k)),
                Some((3, k)) => Some((Operator::Builtin(AggOp::Cnt), k)),
                Some((4, k)) => Some((Operator::Builtin(AggOp::Min), k)),
                Some((5, k)) => Some((Operator::Builtin(AggOp::Max), k)),
                Some((6, k)) => Some((Operator::Builtin(AggOp::Std), k)),
                _ => None,
            },
            Some((1, j)) => match <Vec<u8> as Code>::read(b, j) {
                Some((s, k)) => Some((Operator::Python(s), k)),
                None => None,
            },
            _ => None,
        }
    }
}

/// What the numbers of the program stand for.
pub struct Tables {
    /// The name of each relation.
    pub names: Vec<Vec<u8>>,
    /// The function of each number of function, and its number of arguments.
    pub calls: Vec<(Vec<u8>, usize)>,
    /// The comparison of each number of test.
    pub tests: Vec<Cmp>,
    /// The operator of each number of operator, and its numbers of input and output columns.
    pub operators: Vec<(Operator, usize, usize)>,
    /// Whether the program reads `tp`, `ts` and `_tp`.
    pub tp: bool,
    pub ts: bool,
    pub out_tp: bool,
    /// The events of the signature, and their numbers of arguments.
    pub declared: Vec<(Vec<u8>, usize)>,
}

/// The tables, from their whole block.
pub fn tables(b: &[u8]) -> Option<Tables> {
    match <(Vec<Vec<u8>>, Vec<(Vec<u8>, usize)>, Vec<Cmp>) as Code>::read(b, 0) {
        Some(((names, calls, tests), i)) => match <Vec<(Operator, usize, usize)> as Code>::read(b, i) {
            Some((operators, j)) => match <(bool, bool, bool) as Code>::read(b, j) {
                Some(((tp, ts, out_tp), k)) => match <Vec<(Vec<u8>, usize)> as Code>::read(b, k) {
                    Some((declared, m)) =>
                        if m == b.len() { Some(Tables { names, calls, tests, operators, tp, ts, out_tp, declared }) }
                        else { None },
                    None => None,
                },
                None => None,
            },
            None => None,
        },
        None => None,
    }
}

/// The program and the engine's initial state, from their whole block: the program, the
/// relations, the windows.
pub fn program<V: Key + Constant, R: Tuple<V>>(b: &[u8]) -> Option<(Program<V>, Engine<V, R>)> {
    match <(Program<V>, Vec<Relation<V, R>>, Vec<(u32, u64, Option<u64>)>) as Code>::read(b, 0) {
        Some(((prog, rels, windows), i)) =>
            if i == b.len() {
                let e = Engine::new(&prog, rels, &windows);
                Some((prog, e))
            } else { None },
        None => None,
    }
}
