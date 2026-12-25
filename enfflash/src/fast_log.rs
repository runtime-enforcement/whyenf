//! A direct parser for time-points in the usual form.
//!
//! The generated parser (`log_parser.lalrpop`) sets up a regex-based lexer for
//! every time-point, which can take longer than enforcing the policy on it.
//! This one covers the same grammar except for unusual spellings, on which it
//! gives up (`None`), leaving them, and all error messages, to the former.

use crate::ast::*;

struct Cursor<'a> { src: &'a str, pos: usize }

impl<'a> Cursor<'a> {
    fn peek(&self) -> u8 { self.src.as_bytes().get(self.pos).copied().unwrap_or(0) }

    fn skip_space(&mut self) {
        while matches!(self.peek(), b' ' | b'\t' | b'\n' | b'\r') { self.pos += 1; }
    }

    fn eat(&mut self, c: u8) -> Option<()> {
        self.skip_space();
        (self.peek() == c).then(|| self.pos += 1)
    }

    /// A maximal run of the characters of identifiers and numbers.
    fn word(&mut self) -> &'a str {
        self.skip_space();
        let start = self.pos;
        while matches!(self.peek(), b'0'..=b'9' | b'A'..=b'Z' | b'a'..=b'z' | b'_' | b'-' | b'.') {
            self.pos += 1;
        }
        &self.src[start..self.pos]
    }

    fn string(&mut self) -> Option<&'a str> {
        self.eat(b'"')?;
        let start = self.pos;
        while !matches!(self.peek(), b'"' | b'\\' | 0) { self.pos += 1; }
        // Escapes, and NUL or the end of the input: not here.
        if self.peek() != b'"' { return None; }
        self.pos += 1;
        Some(&self.src[start..self.pos - 1])
    }

    fn value(&mut self) -> Option<Value> {
        self.skip_space();
        if self.peek() == b'"' { return self.string().map(|s| Value::Str(intern(s))); }
        match self.word() {
            "true" => Some(Value::Bool(true)),
            "false" => Some(Value::Bool(false)),
            w if is_ident(w) => Some(Value::Str(intern(w))),
            // an unusual spelling: left to the other parser, which marks it
            w if is_num(w) => if odd_int(w) { None } else { w.parse().ok().map(Value::Int) },
            w => {
                let (int, frac) = w.split_once('.')?;
                if !is_num(int) || !is_digits(frac) { return None; }
                w.parse().ok().map(|f| Value::Float(OrderedFloat(f)))
            }
        }
    }
}

fn is_digits(w: &str) -> bool { !w.is_empty() && w.bytes().all(|c| c.is_ascii_digit()) }

fn is_num(w: &str) -> bool { is_digits(w.strip_prefix('-').unwrap_or(w)) }

/// `[0-9]*[A-Za-z_][0-9A-Za-z_-]*`
fn is_ident(w: &str) -> bool {
    w.bytes().find(|c| !c.is_ascii_digit()).is_some_and(|c| c.is_ascii_alphabetic() || c == b'_')
        && !w.contains('.')
}

/// Parse `@ts event(value, …) … ;`.
pub fn parse(src: &str) -> Option<TimePoint> {
    let mut c = Cursor { src, pos: 0 };
    c.eat(b'@')?;
    let ts = c.word();
    if !is_digits(ts) { return None; }
    let timestamp = ts.parse::<i64>().ok()? as u64;
    let mut events = Vec::new();
    loop {
        c.skip_space();
        if c.peek() == b';' { break; }
        let name = c.word();
        // (`true` and `false` are keywords.)
        if !is_ident(name) || name == "true" || name == "false" { return None; }
        c.eat(b'(')?;
        let mut args = Row::new();
        loop {
            c.skip_space();
            if c.peek() == b')' { break; }
            args.push(c.value()?);
            c.skip_space();
            match c.peek() { b',' => c.pos += 1, b')' => {} _ => return None }
        }
        c.pos += 1;
        events.push(EventInstance { name: Name::new(name), args, odd: 0 });
    }
    c.pos += 1;
    c.skip_space();
    (c.pos == src.len()).then_some(TimePoint { timestamp, events })
}

#[cfg(test)]
mod tests {
    use super::parse;

    /// What is accepted is parsed as by the generated parser.
    #[test]
    fn agrees_with_generated_parser() {
        let full = crate::log_parser::SingleTimePointParser::new();
        let atoms = ["@", "@", "1", "-2", "3.5", "-0.25", "1.", ".5", "1b-3", "a-b", "x", "_y", "true", "false",
            "\"s t\"", "\"a\\\"b\"", "\"é\"", "\"", "(", "(", ")", ")", ",", ",", ";", ";", " ", "\n", "-", "--1",
            "e(1, x)", "f()", "g(\"a\",)", "12345678901", "é", "1-2", "1.5.2", "a.b", "e(true)", "007"];
        let mut rng = 1u64;
        let mut next = |n: usize| {
            rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
            (rng % n as u64) as usize
        };
        let mut accepted = 0;
        for i in 0..60_000 {
            let mut src = String::new();
            if i % 2 == 0 { src += "@1 "; }
            for _ in 0..next(9) {
                src += atoms[next(atoms.len())];
                if next(3) == 0 { src.push(' '); }
            }
            if i % 4 < 3 { src += ";\n"; }
            if let Some(tp) = parse(&src) {
                accepted += 1;
                let other = full.parse(&src).unwrap_or_else(|e| panic!("{src:?}: {e}"));
                assert_eq!((tp.timestamp, &tp.events), (other.timestamp, &other.events), "{src:?}");
            }
        }
        assert!(accepted > 3_000, "{accepted}");
    }
}
