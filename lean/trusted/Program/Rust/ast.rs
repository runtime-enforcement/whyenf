/// Values, events and time-points of the log, and the operators of the compiled program.

use std::fmt;
pub use crate::names::Name;

// ─── Value types ─────────────────────────────────────────────────────────────

/// A string of the log, as the bytes that the verified core holds (UTF-8): handing a value to the core is a counter
/// increment, and the driver and the core share one copy. Compared, ordered and hashed by its bytes (the order of `str`).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Text(std::rc::Rc<Vec<u8>>);
impl Text {
    pub fn new(s: &str) -> Self { Text(std::rc::Rc::new(s.as_bytes().to_vec())) }
    /// The core's bytes as a `Text`, sharing their memory; `None` if they are not UTF-8.
    pub fn of_bytes(b: &std::rc::Rc<Vec<u8>>) -> Option<Self> { std::str::from_utf8(b).ok().map(|_| Text(b.clone())) }
    /// The core's bytes of this string (the same memory).
    pub fn bytes(&self) -> std::rc::Rc<Vec<u8>> { self.0.clone() }
}
/// The text: always valid, since a `Text` is only made from a `&str` or from core bytes that `of_bytes` has checked.
impl std::ops::Deref for Text { type Target = str; fn deref(&self) -> &str { std::str::from_utf8(&self.0).unwrap_or("") } }
impl std::borrow::Borrow<[u8]> for Text { fn borrow(&self) -> &[u8] { &self.0 } }
impl fmt::Debug for Text { fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { fmt::Debug::fmt(&**self, f) } }
impl fmt::Display for Text { fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { fmt::Display::fmt(&**self, f) } }
impl From<&str> for Text { fn from(s: &str) -> Self { Text::new(s) } }
impl From<String> for Text { fn from(s: String) -> Self { Text(std::rc::Rc::new(s.into_bytes())) } }

#[derive(Debug, Clone, PartialOrd, Eq, Ord, Hash)]
pub enum Value {
    Int(i64),
    Float(OrderedFloat),
    // `Text` rather than `String`: values are cloned constantly, and a
    // refcount bump is far cheaper than a heap allocation and a copy.
    Str(Text),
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
            (Value::Str(a), Value::Str(b)) => std::rc::Rc::ptr_eq(&a.0, &b.0) || a == b,
            (Value::Bool(a), Value::Bool(b)) => a == b,
            _ => false,
        }
    }
}

/// Intern a string: all equal strings parsed from the log share one `Text`, so `Value` equality is usually a single
/// pointer compare, and each string is copied for the core once.
pub fn intern(s: &str) -> Text {
    use std::cell::RefCell;
    thread_local! {
        static POOL: RefCell<rustc_hash::FxHashSet<Text>> = RefCell::new(Default::default());
    }
    POOL.with(|p| {
        let mut p = p.borrow_mut();
        if let Some(a) = p.get(s.as_bytes()) {
            a.clone()
        } else {
            let a = Text::new(s);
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

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::Int(i) => write!(f, "{}", i),
            Value::Float(OrderedFloat(v)) => write!(f, "{}", v),
            // `"`, `\` and line breaks escaped, so that a string cannot end itself or its line in the text output
            Value::Str(s) => {
                f.write_str("\"")?;
                for c in s.chars() {
                    match c {
                        '"' => f.write_str("\\\"")?,
                        '\\' => f.write_str("\\\\")?,
                        '\n' => f.write_str("\\n")?,
                        '\r' => f.write_str("\\r")?,
                        c => f.write_fmt(format_args!("{}", c))?,
                    }
                }
                f.write_str("\"")
            }
            Value::Bool(b) => write!(f, "{}", b),
        }
    }
}

/// A tuple of values: a table row (in column order) or the arguments of an
/// event.  Most are short, and are stored without a heap allocation.
pub type Row = smallvec::SmallVec<[Value; 3]>;

// ─── Log ─────────────────────────────────────────────────────────────────────

/// A single event instance, e.g. `Login("alice", 42)`
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EventInstance {
    pub name: Name,
    pub args: Row,
    /// The arguments written as an integer with a leading zero or as `-0` (bit `k` for argument `k`,
    /// bit 63 for all from 63 on): such a text is not that of the number.
    pub odd: u64,
}

/// An integer written with a leading zero, or `-0`.
pub fn odd_int(w: &str) -> bool {
    let d = w.strip_prefix('-').unwrap_or(w);
    (d.len() > 1 && d.starts_with('0')) || w == "-0"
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
#[derive(Debug, Clone)]
pub struct TimePoint {
    pub timestamp: u64,
    pub events: Vec<EventInstance>,
}

// ─── Operators ───────────────────────────────────────────────────────────────

/// Aggregation operators (SQL-style column reductions).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AggOp { Sum, Avg, Med, Cnt, Min, Max, Std }


#[cfg(test)]
mod text_tests {
    use super::*;
    /// A string cannot end itself or its line in the text output; ordinary strings are printed as they are.
    #[test]
    fn text_escape() {
        let s = |x: &str| Value::Str(x.into()).to_string();
        assert_eq!(s("hello world"), "\"hello world\"");
        assert_eq!(s("u\"), C(\"v"), "\"u\\\"), C(\\\"v\"");
        assert_eq!(s("a\\b"), "\"a\\\\b\"");
        assert_eq!(s("x\ny\rz"), "\"x\\ny\\rz\"");
        assert_eq!(s("é"), "\"é\"");
    }
    /// A `Text` hands the core its own memory; its order is the order of `str`; bytes that are not UTF-8 are refused;
    /// interning shares one copy.
    #[test]
    fn text_shared() {
        let a = intern("abc");
        let b = intern("abc");
        assert!(std::rc::Rc::ptr_eq(&a.bytes(), &b.bytes()));
        assert_eq!(&*a, "abc");
        let back = Text::of_bytes(&a.bytes()).unwrap();
        assert!(std::rc::Rc::ptr_eq(&back.bytes(), &a.bytes()));
        assert!(Text::of_bytes(&std::rc::Rc::new(vec![0xff, 0xfe])).is_none());
        let ws = ["", "a", "ab", "b", "é", "z", "\u{1F600}", "aé"];
        for x in ws { for y in ws { assert_eq!(Text::from(x).cmp(&Text::from(y)), x.cmp(y)); assert_eq!(Text::from(x) == Text::from(y), x == y); } }
    }
}
