//! What the engine outputs at a time-point, and how it is printed.

use crate::ast::*;
use crate::names::Name;
use std::io::Write;

/// The enforcement decision for one time-point (`CoreEngine::process`, `CoreEngine::finish`).
#[derive(Debug, Clone)]
pub struct EnfOutput {
    pub ts:             u64,
    pub proactive:      bool,
    /// For a proactive output: whether the tool inserted this time-point (it may cause nothing there).
    pub inserted:       bool,
    /// Events to cause, without the synthetic `Cau_` / `Sup_` ones.
    pub cause:          Vec<EventInstance>,
    /// Events to suppress, likewise.
    pub suppress:       Vec<EventInstance>,
    /// Wall-clock processing time for reactive output; `None` for proactive.
    pub dur_nanos:      Option<u64>,
    /// Wall-clock microseconds elapsed since the engine was created.
    pub latency_micros: u64,
    /// With `--label`: the labels of each caused and of each suppressed event, in their order, and whether they
    /// are uncertain (those of every rule that can give it).
    pub labels: Option<(Vec<(Vec<String>, bool)>, Vec<(Vec<String>, bool)>)>,
}

fn quoted((ls, unsure): &(Vec<String>, bool)) -> String {
    let q = ls.iter().map(|l| format!("\"{}\"", l)).collect::<Vec<_>>().join(", ");
    if *unsure { format!("(any of) {}", q) } else { q }
}

impl EnfOutput {
    pub fn print(&self, json_mode: bool) {
        if json_mode { self.print_json() } else { self.print_textual() }
    }

    fn print_json(&self) {
        let ts = self.ts;
        // `--label`: `"labels": { "B(1)": [ "Main rule" ], … }`, for each action, before "latency"
        let labels = match &self.labels {
            None => String::new(),
            Some((c, s)) => {
                let js = |x: &str| serde_json::to_string(x).unwrap_or_else(|_| format!("\"{}\"", x));
                let items: Vec<String> = self.cause.iter().zip(c).chain(self.suppress.iter().zip(s))
                    .map(|(e, (ls, unsure))| {
                        let list = format!("[ {} ]", ls.iter().map(|l| js(l)).collect::<Vec<_>>().join(", "));
                        // uncertain: `{ "any of": [ … ] }`
                        format!("{}: {}", js(&e.to_string()), if *unsure { format!("{{ \"any of\": {} }}", list) } else { list })
                    })
                    .collect();
                if items.is_empty() { String::new() } else { format!(", \"labels\": {{ {} }}", items.join(", ")) }
            }
        };
        let cause_json = format!("[ {} ]",
            self.cause.iter().map(|e| e.to_json()).collect::<Vec<_>>().join(", "));
        let suppress_json = format!("[ {} ]",
            self.suppress.iter().map(|e| e.to_json()).collect::<Vec<_>>().join(", "));
        if self.proactive {
            // `"inserted": true` where nothing is caused: a time-point with causes is always inserted
            let ins = if self.inserted { ", \"inserted\": true" } else { "" };
            if !self.cause.is_empty() {
                println!("{{ \"ts\": {}, \"cause\": {}, \"proactive\": true{}, \"latency\": {} }}",
                         ts, cause_json, labels, self.latency_micros);
            } else {
                println!("{{ \"ts\": {}, \"proactive\": true{}{}, \"latency\": {} }}",
                         ts, ins, labels, self.latency_micros);
            }
        } else {
            let dur_field = self.dur_nanos
                .map_or(String::new(), |n| format!(", \"dur_nanos\": {}", n));
            let has_c = !self.cause.is_empty();
            let has_s = !self.suppress.is_empty();
            if has_c && has_s {
                println!("{{ \"ts\": {}{}, \"cause\": {}, \"suppress\": {}{}, \"latency\": {} }}",
                         ts, dur_field, cause_json, suppress_json, labels, self.latency_micros);
            } else if has_c {
                println!("{{ \"ts\": {}{}, \"cause\": {}{}, \"latency\": {} }}",
                         ts, dur_field, cause_json, labels, self.latency_micros);
            } else if has_s {
                println!("{{ \"ts\": {}{}, \"suppress\": {}{}, \"latency\": {} }}",
                         ts, dur_field, suppress_json, labels, self.latency_micros);
            } else {
                println!("{{ \"ts\": {}{}{}, \"latency\": {} }}", ts, dur_field, labels, self.latency_micros);
            }
        }
        let _ = std::io::stdout().flush();
    }

    fn print_textual(&self) {
        let ts = self.ts;
        let list = |v: &Vec<EventInstance>| v.iter().map(|e| e.to_string()).collect::<Vec<_>>().join(", ");
        // `--label`: before the block, one line per action, suppressions first, as the old engine printed them
        let lines = |kind: &str, v: &Vec<EventInstance>, ls: &Vec<(Vec<String>, bool)>| {
            for (e, l) in v.iter().zip(ls) { println!("[Enforcer:Label] {} {}: {}", kind, e, quoted(l)); }
        };
        if let Some((c, s)) = &self.labels {
            if !self.proactive { lines("Suppress", &self.suppress, s); }
            lines("Cause", &self.cause, c);
        }
        if self.proactive {
            if !self.cause.is_empty() {
                println!("[Enforcer] @{} proactively commands:\nCause:\n{}\nOK.", ts, list(&self.cause));
            } else if self.inserted {
                println!("[Enforcer] @{} inserts a time-point without events.", ts);
            } else {
                println!("[Enforcer] @{} nothing to do proactively.", ts);
            }
        } else {
            if !self.suppress.is_empty() || !self.cause.is_empty() {
                println!("[Enforcer] @{} reactively commands:", ts);
                if !self.suppress.is_empty() {
                    println!("Suppress:\n{}", list(&self.suppress));
                }
                if !self.cause.is_empty() {
                    println!("Cause:\n{}", list(&self.cause));
                }
                println!("OK.");
            } else {
                println!("[Enforcer] @{} OK.", ts);
            }
        }
    }
}

/// Synthetic `Cau_` / `Sup_` events, which are not output.
pub fn is_internal(n: Name) -> bool {
    let s = n.as_str();
    s.starts_with("Cau_") || s.starts_with("Sup_")
}
