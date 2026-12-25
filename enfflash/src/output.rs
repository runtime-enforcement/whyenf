//! What the engine outputs at a time-point, and how it is printed.

use crate::ast::*;
use crate::names::Name;
use std::io::Write;

/// The enforcement decision for one time-point (`CoreEngine::process`, `CoreEngine::finish`).
#[derive(Debug, Clone)]
pub struct EnfOutput {
    pub ts:             u64,
    pub proactive:      bool,
    /// Events to cause, without the synthetic `Cau_` / `Sup_` ones.
    pub cause:          Vec<EventInstance>,
    /// Events to suppress, likewise.
    pub suppress:       Vec<EventInstance>,
    /// Wall-clock processing time for reactive output; `None` for proactive.
    pub dur_nanos:      Option<u64>,
    /// Wall-clock microseconds elapsed since the engine was created.
    pub latency_micros: u64,
}

impl EnfOutput {
    pub fn print(&self, json_mode: bool) {
        if json_mode { self.print_json() } else { self.print_textual() }
    }

    fn print_json(&self) {
        let ts = self.ts;
        let cause_json = format!("[ {} ]",
            self.cause.iter().map(|e| e.to_json()).collect::<Vec<_>>().join(", "));
        let suppress_json = format!("[ {} ]",
            self.suppress.iter().map(|e| e.to_json()).collect::<Vec<_>>().join(", "));
        if self.proactive {
            if !self.cause.is_empty() {
                println!("{{ \"ts\": {}, \"cause\": {}, \"proactive\": true, \"latency\": {} }}",
                         ts, cause_json, self.latency_micros);
            } else {
                println!("{{ \"ts\": {}, \"proactive\": true, \"latency\": {} }}",
                         ts, self.latency_micros);
            }
        } else {
            let dur_field = self.dur_nanos
                .map_or(String::new(), |n| format!(", \"dur_nanos\": {}", n));
            let has_c = !self.cause.is_empty();
            let has_s = !self.suppress.is_empty();
            if has_c && has_s {
                println!("{{ \"ts\": {}{}, \"cause\": {}, \"suppress\": {}, \"latency\": {} }}",
                         ts, dur_field, cause_json, suppress_json, self.latency_micros);
            } else if has_c {
                println!("{{ \"ts\": {}{}, \"cause\": {}, \"latency\": {} }}",
                         ts, dur_field, cause_json, self.latency_micros);
            } else if has_s {
                println!("{{ \"ts\": {}{}, \"suppress\": {}, \"latency\": {} }}",
                         ts, dur_field, suppress_json, self.latency_micros);
            } else {
                println!("{{ \"ts\": {}{}, \"latency\": {} }}", ts, dur_field, self.latency_micros);
            }
        }
        let _ = std::io::stdout().flush();
    }

    fn print_textual(&self) {
        let ts = self.ts;
        let list = |v: &Vec<EventInstance>| v.iter().map(|e| e.to_string()).collect::<Vec<_>>().join(", ");
        if self.proactive {
            if !self.cause.is_empty() {
                println!("[Enforcer] @{} proactively commands:\nCause:\n{}\nOK.", ts, list(&self.cause));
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
