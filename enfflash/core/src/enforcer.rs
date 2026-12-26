//! **The loop of Algorithm 1 around the engine**: the events of a log entry by their names, the
//! built-in events `tp`, `ts` and `_tp`, the proactive steps over the time units, and the commands
//! that the tool prints, one step per call. Written in the shape that Aeneas translates (loops, no
//! iterators or closures).

use crate::coll::{dup, Functions, Key, Rows, Tuple};
use crate::engine::{Engine, Note, Program};
use crate::load::{Constant, Tables};

/// An event of the log, as the driver has it: its name in UTF-8, and the row of its arguments.
pub trait Event<R> {
    fn name(&self) -> &[u8];
    fn row(&self) -> R;
}

/// What a name of the log is.
#[derive(Clone, Copy)]
pub enum Input {
    /// An event of the signature, or `tp`, `ts` (one argument) or `tick` (none): its number of
    /// arguments, and its number if the program reads it.
    Event(Option<u32>, usize),
    /// A name inside the program that is not an event of the signature, or `_tp`.
    Internal,
}

/// Why an entry or a step is refused (nothing is done).
pub enum Refusal {
    /// The event at this place of the entry has this number of arguments, the signature another.
    Arity(usize, usize, usize),
    /// The event at this place of the entry has a name that the program uses inside.
    Internal(usize),
    /// A time beyond `2^63 - 1`, or `2^63` entries or output time-points.
    Overflow,
    /// `begin` while the steps of the last entry are not all done.
    Pending,
}

/// An output of the tool: its time, whether it is proactive (`act`), and the commands, as numbers
/// of events and rows. A reactive output is a time-point of the output trace; a proactive one is
/// if `inserted` (`Engine::act` inserted one, perhaps without visible commands), else it is
/// none ("nothing to do").
pub struct Out<R> {
    pub time: u64,
    pub proactive: bool,
    pub inserted: bool,
    pub cause: Vec<(u32, R)>,
    pub suppress: Vec<(u32, R)>,
}

pub struct Enforcer<V, R> {
    pub program: Program<V>,
    pub engine: Engine<V, R>,
    pub names: Vec<Vec<u8>>,
    pub(crate) hidden: Vec<bool>,
    /// All false between steps (`commands`).
    pub(crate) seen: Vec<bool>,
    /// What each name of the log is, sorted by name.
    pub(crate) inputs: Vec<(Vec<u8>, Input)>,
    /// The numbers of `tp`, `ts` and `_tp`, if the program reads them.
    pub(crate) tp: Option<u32>,
    pub(crate) ts: Option<u32>,
    pub(crate) out_tp: Option<u32>,
    /// The largest time so far; the number of entries taken, and of output time-points.
    pub(crate) now: Option<u64>,
    pub(crate) received: i64,
    pub(crate) output: i64,
    /// The entry in progress: its events for the reaction (with `tp` and `ts`), the next time
    /// unit of a proactive step (up to `now`, excluded), and whether the reaction is to come.
    /// Nothing is in progress when `next` is `now` and `react` is false.
    pub(crate) events: Vec<(u32, R)>,
    pub(crate) next: u64,
    pub(crate) react: bool,
    /// `finish_step`: the last time unit, once computed.
    #[cfg(feature = "runtime")]
    pub(crate) last: Option<u64>,
}

const MAX: u64 = 9223372036854775807;

enum Order { Less, Equal, Greater }

fn compare(a: &[u8], b: &[u8]) -> Order {
    let mut i = 0;
    while i < a.len() && i < b.len() {
        if a[i] < b[i] { return Order::Less; }
        if a[i] > b[i] { return Order::Greater; }
        i += 1;
    }
    if a.len() < b.len() { Order::Less } else if a.len() > b.len() { Order::Greater } else { Order::Equal }
}

fn equal(a: &[u8], b: &[u8]) -> bool { match compare(a, b) { Order::Equal => true, _ => false } }

/// The place of `n` in the sorted `inputs`: found, or where it would go.
fn search(inputs: &Vec<(Vec<u8>, Input)>, n: &[u8]) -> (bool, usize) {
    let mut lo = 0;
    let mut hi = inputs.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        match compare(&inputs[mid].0, n) {
            Order::Less => lo = mid + 1,
            Order::Greater => hi = mid,
            Order::Equal => return (true, mid),
        }
    }
    (false, lo)
}

fn set(inputs: &mut Vec<(Vec<u8>, Input)>, n: &Vec<u8>, x: Input) {
    let (found, i) = search(inputs, n);
    if found { inputs[i].1 = x; }
    else if i == inputs.len() { inputs.push((text(n), x)); }
    else { inputs.insert(i, (text(n), x)); }
}

fn number(names: &Vec<Vec<u8>>, n: &[u8]) -> Option<u32> {
    let mut i = 0;
    while i < names.len() {
        if equal(&names[i], n) { return Some(i as u32); }
        i += 1;
    }
    None
}

fn text(s: &[u8]) -> Vec<u8> {
    let mut v = Vec::new();
    let mut i = 0;
    while i < s.len() { v.push(s[i]); i += 1; }
    v
}

fn starts(n: &[u8], p: &[u8]) -> bool {
    if n.len() < p.len() { return false; }
    let mut i = 0;
    while i < p.len() { if n[i] != p[i] { return false; } i += 1; }
    true
}

/// The program's own events (obligations), which the output leaves out.
pub fn hidden(n: &[u8]) -> bool { starts(n, b"Cau_") || starts(n, b"Sup_") }

fn builtin<V: Constant, R: Tuple<V>>(p: Option<u32>, i: i64, evs: &mut Vec<(u32, R)>) {
    match p {
        None => {}
        Some(p) => { let mut row = Vec::new(); row.push(V::int(i)); evs.push((p, R::make(row))); }
    }
}

/// The rows of `added` that did not happen (`input`), as events `p`.
fn causes<R: Key>(p: u32, added: &Vec<R>, input: &Rows<R>, out: &mut Vec<(u32, R)>) {
    let mut j = 0;
    while j < added.len() {
        if !input.contains(&added[j]) { out.push((p, dup(&added[j]))); }
        j += 1;
    }
}

/// The rows of `removed` that happened and were not caused.
fn suppresses<R: Key>(p: u32, removed: &Vec<R>, input: &Rows<R>, caused: &Rows<R>, out: &mut Vec<(u32, R)>) {
    let mut j = 0;
    while j < removed.len() {
        if input.contains(&removed[j]) && !caused.contains(&removed[j]) { out.push((p, dup(&removed[j]))); }
        j += 1;
    }
}

impl<V: Key + Constant, R: Tuple<V>> Enforcer<V, R> {
    /// The enforcer of `program` and the engine `e` (from `load::program`), with the tables `t`.
    /// `log`: the engine keeps notes of which rules apply, for `--label`.
    pub fn new(program: Program<V>, e: Engine<V, R>, t: &Tables, log: bool) -> Self {
        let mut engine = e;
        engine.notes = if log { Some(Vec::new()) } else { None };
        let declared = &t.declared;
        let mut names = Vec::new();
        let mut i = 0;
        while i < t.names.len() { names.push(text(&t.names[i])); i += 1; }
        let mut hid = Vec::new();
        let mut seen = Vec::new();
        let mut inputs = Vec::new();
        let mut i = 0;
        while i < names.len() {
            hid.push(hidden(&names[i]));
            seen.push(false);
            set(&mut inputs, &names[i], Input::Internal);
            i += 1;
        }
        let tp = text(b"tp");
        let ts = text(b"ts");
        let tick = text(b"tick");
        let out_tp = text(b"_tp");
        let mut j = 0;
        while j < declared.len() {
            let n = &declared[j].0;
            if !(equal(n, &tp) || equal(n, &ts) || equal(n, &tick) || equal(n, &out_tp)) {
                set(&mut inputs, n, Input::Event(number(&names, n), declared[j].1));
            }
            j += 1;
        }
        set(&mut inputs, &tp, Input::Event(number(&names, &tp), 1));
        set(&mut inputs, &ts, Input::Event(number(&names, &ts), 1));
        set(&mut inputs, &tick, Input::Event(number(&names, &tick), 0));
        set(&mut inputs, &out_tp, Input::Internal);
        let ntp = if t.tp { number(&names, &tp) } else { None };
        let nts = if t.ts { number(&names, &ts) } else { None };
        let nout = if t.out_tp { number(&names, &out_tp) } else { None };
        Enforcer { program, engine, names, hidden: hid, seen, inputs, tp: ntp, ts: nts, out_tp: nout,
                   now: None, received: 0, output: 0, events: Vec::new(), next: 0, react: false,
                   #[cfg(feature = "runtime")]
                   last: None }
    }

    /// What the name `n` of the log is; `None`: a name the policy does not know, passed on unread.
    pub fn input(&self, n: &[u8]) -> Option<Input> {
        let (found, i) = search(&self.inputs, n);
        if found { Some(self.inputs[i].1) } else { None }
    }

    /// Whether the steps of the last entry are all done.
    pub fn idle(&self) -> bool {
        match self.now { None => true, Some(t) => self.next == t && !self.react }
    }

    /// The engine's numbers and rows of the events `evs`, or why the entry is refused.
    pub fn events<E: Event<R>>(&self, evs: &Vec<E>) -> Result<Vec<(u32, R)>, Refusal> {
        let mut out = Vec::new();
        let mut i = 0;
        while i < evs.len() {
            match self.input(evs[i].name()) {
                None => {}
                Some(Input::Internal) => return Err(Refusal::Internal(i)),
                Some(Input::Event(p, k)) => {
                    let row = evs[i].row();
                    let n = row.cells().len();
                    if n != k { return Err(Refusal::Arity(i, n, k)); }
                    match p { None => {}, Some(p) => out.push((p, row)) }
                }
            }
            i += 1;
        }
        Ok(out)
    }

    /// Take the log entry at `ts` with the events `evs` (a time in the past is taken for the
    /// current one); then `step` until it gives `None`. Refused, with nothing changed, on an
    /// event of the signature with another number of arguments, on a name that the program uses
    /// inside, at the limits of `2^63`, and while the steps of the last entry are not done.
    pub fn begin<E: Event<R>>(&mut self, ts: u64, evs: &Vec<E>) -> Result<(), Refusal> {
        if !self.idle() { return Err(Refusal::Pending); }
        let mut events = match self.events(evs) { Ok(e) => e, Err(r) => return Err(r) };
        let now = match self.now { None => ts, Some(t) => if t < ts { ts } else { t } };
        if now > MAX || self.received == 9223372036854775807 { return Err(Refusal::Overflow); }
        let tick = evs.len() == 1 && equal(evs[0].name(), b"tick");
        let index = self.received;
        self.received += 1;
        self.next = match self.now { None => now, Some(t) => t };
        self.now = Some(now);
        self.react = !tick;
        if !tick {
            builtin(self.tp, index, &mut events);
            builtin(self.ts, now as i64, &mut events);
        }
        self.events = events;
        Ok(())
    }

    /// The commands of the engine's last step: the events caused that did not happen, and those
    /// suppressed that happened and were not caused, without the program's own.
    fn commands(&mut self, time: u64, proactive: bool, inserted: bool) -> Out<R> {
        let mut cause = Vec::new();
        let mut suppress = Vec::new();
        let eventful = self.engine.eventful();
        let mut i = 0;
        while i < eventful.len() {
            let p = eventful[i];
            let q = p as usize;
            if !self.seen[q] && !self.hidden[q] {
                self.seen[q] = true;
                causes(p, &self.engine.caused[q].to_vec(), &self.engine.input[q], &mut cause);
                suppresses(p, &self.engine.suppressed[q].to_vec(), &self.engine.input[q], &self.engine.caused[q], &mut suppress);
            }
            i += 1;
        }
        let mut i = 0;
        while i < eventful.len() { self.seen[eventful[i] as usize] = false; i += 1; }
        Out { time, proactive, inserted, cause, suppress }
    }

    /// `ν` at the time `t`: an inserted time-point, or one without commands if none is due.
    fn act<F: Functions<V>>(&mut self, funs: &F, t: u64) -> Result<Out<R>, Refusal> {
        if self.output == 9223372036854775807 { return Err(Refusal::Overflow); }
        let mut evs = Vec::new();
        builtin(self.out_tp, self.output, &mut evs);
        self.engine.note(Note::Step(t, true));
        if self.engine.act(&self.program, funs, t, &evs) {
            self.output += 1;
            Ok(self.commands(t, true, true))
        } else {
            Ok(Out { time: t, proactive: true, inserted: false, cause: Vec::new(), suppress: Vec::new() })
        }
    }

    /// The next step of the entry that `begin` took: a proactive step at each time unit from the
    /// last time to the entry's (excluded), then the reaction (`μ`, unless the entry is `tick()`
    /// alone); `None` when the entry is done.
    pub fn step<F: Functions<V>>(&mut self, funs: &F) -> Result<Option<Out<R>>, Refusal> {
        let now = match self.now { None => return Ok(None), Some(t) => t };
        if self.next < now {
            let t = self.next;
            match self.act(funs, t) {
                Ok(o) => { self.next = t + 1; Ok(Some(o)) }
                Err(r) => Err(r),
            }
        } else if self.react {
            if self.output == 9223372036854775807 { return Err(Refusal::Overflow); }
            let mut evs = std::mem::replace(&mut self.events, Vec::new());
            builtin(self.out_tp, self.output, &mut evs);
            self.output += 1;
            self.react = false;
            self.engine.note(Note::Step(now, false));
            self.engine.react(&self.program, funs, now, &evs);
            Ok(Some(self.commands(now, false, false)))
        } else {
            Ok(None)
        }
    }

    /// After a finite log (outside the theorem, which is about infinite logs; not translated): one
    /// proactive step at a time, at the last time and until the last deadline known then (not those
    /// of the obligations that arise from then on, which may never end); `None` at the end.
    #[cfg(feature = "runtime")]
    pub fn finish_step<F: Functions<V>>(&mut self, funs: &F) -> Result<Option<Out<R>>, Refusal> {
        if self.now.is_none() { return Ok(None); }
        // the first step at the last time (`next`), then up to the last deadline known after it
        if let Some(l) = self.last { if self.next > l { return Ok(None); } }
        let t = self.next;
        let o = self.act(funs, t)?;
        self.next = t + 1;
        if self.last.is_none() { self.last = Some(self.engine.last_deadline().unwrap_or(t)); }
        Ok(Some(o))
    }
}
