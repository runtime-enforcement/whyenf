//! TRIAL (interface plan 4.3 (b)): the values of the tool, owned by the core so that `Constant` and `Inspect` are
//! translated. Comparison and hashing are written by hand: the derived ones need hash and order functions of the
//! standard library that Aeneas does not define.

use std::cmp::Ordering;
use std::hash::{Hash, Hasher};
use std::rc::Rc;
use crate::load::Constant;
use crate::save::{Inspect, View};

/// An integer, a truth value, the float with these bits, the string with these bytes (UTF-8). The bytes are shared
/// (`Rc`): copying a value does not copy its string.
#[derive(Clone)]
#[cfg_attr(feature = "runtime", derive(Debug))]
pub enum Value { Int(i64), Bool(bool), Float(u64), Str(Rc<Vec<u8>>) }

fn tag(v: &Value) -> u8 { match v { Value::Int(_) => 0, Value::Bool(_) => 1, Value::Float(_) => 2, Value::Str(_) => 3 } }

fn bytes(a: &[u8], b: &[u8]) -> Ordering {
    let mut i = 0;
    while i < a.len() && i < b.len() {
        if a[i] < b[i] { return Ordering::Less; }
        if a[i] > b[i] { return Ordering::Greater; }
        i += 1;
    }
    if a.len() < b.len() { Ordering::Less } else if a.len() > b.len() { Ordering::Greater } else { Ordering::Equal }
}

fn num<T: PartialOrd>(a: T, b: T) -> Ordering {
    if a < b { Ordering::Less } else if a > b { Ordering::Greater } else { Ordering::Equal }
}

impl Ord for Value {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Value::Int(a), Value::Int(b)) => num(*a, *b),
            (Value::Bool(a), Value::Bool(b)) => num(*a as u8, *b as u8),
            (Value::Float(a), Value::Float(b)) => num(*a, *b),
            (Value::Str(a), Value::Str(b)) => bytes(a, b),
            _ => num(tag(self), tag(other)),
        }
    }
}
impl PartialOrd for Value { fn partial_cmp(&self, other: &Self) -> Option<Ordering> { Some(self.cmp(other)) } }
impl PartialEq for Value { fn eq(&self, other: &Self) -> bool { matches!(self.cmp(other), Ordering::Equal) } }
impl Eq for Value {}

fn le8(x: u64) -> [u8; 8] {
    [x as u8, (x >> 8) as u8, (x >> 16) as u8, (x >> 24) as u8, (x >> 32) as u8, (x >> 40) as u8, (x >> 48) as u8,
     (x >> 56) as u8]
}

impl Hash for Value {
    fn hash<H: Hasher>(&self, s: &mut H) {
        let t = [tag(self)];
        s.write(&t);
        match self {
            Value::Int(i) => s.write(&le8(*i as u64)),
            Value::Bool(b) => s.write(&[*b as u8]),
            Value::Float(u) => s.write(&le8(*u)),
            Value::Str(v) => { s.write(&le8(v.len() as u64)); s.write(v); }
        }
    }
}

fn copy(s: &[u8]) -> Vec<u8> {
    let mut v = Vec::new();
    let mut i = 0;
    while i < s.len() { v.push(s[i]); i += 1; }
    v
}

impl Constant for Value {
    fn int(i: i64) -> Self { Value::Int(i) }
    fn bool(b: bool) -> Self { Value::Bool(b) }
    fn float(u: u64) -> Option<Self> { Some(Value::Float(u)) }
    /// TRIAL: the bytes are not checked to be UTF-8 here (the compiler writes only UTF-8).
    fn str(b: &Vec<u8>) -> Option<Self> { Some(Value::Str(Rc::new(copy(b)))) }
}

impl Inspect for Value {
    fn view(&self) -> View {
        match self {
            Value::Int(i) => View::Int(*i),
            Value::Bool(b) => View::Bool(*b),
            Value::Float(u) => View::Float(*u),
            Value::Str(v) => View::Str(copy(v)),
        }
    }
}

/// A row: the values of an event or of a fact. TRIAL (c): the rows of the statement (the driver shares its rows,
/// `CRow`, and is trusted to behave as this).
#[derive(Clone)]
#[cfg_attr(feature = "runtime", derive(Debug))]
pub struct Row(pub Vec<Value>);

impl Ord for Row {
    fn cmp(&self, other: &Self) -> Ordering {
        let (a, b) = (&self.0, &other.0);
        let mut i = 0;
        while i < a.len() && i < b.len() {
            match a[i].cmp(&b[i]) { Ordering::Equal => {}, o => return o }
            i += 1;
        }
        num(a.len(), b.len())
    }
}
impl PartialOrd for Row { fn partial_cmp(&self, other: &Self) -> Option<Ordering> { Some(self.cmp(other)) } }
impl PartialEq for Row { fn eq(&self, other: &Self) -> bool { matches!(self.cmp(other), Ordering::Equal) } }
impl Eq for Row {}

impl Hash for Row {
    fn hash<H: Hasher>(&self, s: &mut H) {
        s.write(&le8(self.0.len() as u64));
        let mut i = 0;
        while i < self.0.len() { self.0[i].hash(s); i += 1; }
    }
}

impl crate::coll::Tuple<Value> for Row {
    fn cells(&self) -> &[Value] { &self.0 }
    fn make(cells: Vec<Value>) -> Self { Row(cells) }
}
