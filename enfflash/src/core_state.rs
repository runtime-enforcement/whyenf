//! `--state` for the verified engine (`--core`): the state is the input so far.
//!
//! The engine's state is never written. The file holds the text of every time-point
//! received so far (ticks included), and a resumed run replays them on a fresh engine
//! without printing, then goes on with the new input: a resumed run is a run of the
//! verified engine from its start on the whole input. Writing and reading the file and
//! the checks below are not proved.
//!
//! The file is rejected, and left as it is, if it is damaged (its checksum), written for
//! another policy or by another version of enfflash, written by the default engine, or
//! if the replay does not give the outputs that were printed (their number and a hash
//! chain over them). The file holds the whole input, so it is created with mode 0600.
//!
//! Format (text):
//! ```text
//! enfflash-core-state 1
//! version <enfflash version>
//! policy <sha256 of the policy inputs>
//! outputs <number> <hash chain>
//! input <number>
//! <byte length>\n<time-point text>\n      (once per time-point)
//! checksum <sha256 of all the lines above>
//! ```

use sha2::{Digest, Sha256};
use std::io::Write;

use crate::engine::EnfOutput;

const MAGIC: &str = "enfflash-core-state 1";

fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{:02x}", x)).collect() }

/// The digest of the inputs that determine the policy: `parts` in order, each with its length.
pub fn policy_digest(parts: &[&[u8]]) -> String {
    let mut h = Sha256::new();
    for p in parts { h.update((p.len() as u64).to_le_bytes()); h.update(p); }
    hex(&h.finalize())
}

/// The input so far, and the outputs printed so far (as a hash chain).
pub struct History {
    pub tps: Vec<String>,
    pub outputs: u64,
    pub chain: [u8; 32],
}

impl History {
    pub fn new() -> History { History { tps: Vec::new(), outputs: 0, chain: [0; 32] } }

    /// Add an output to the chain. Times measured (latency, duration) are left out.
    pub fn output(&mut self, o: &EnfOutput) {
        let ev = |v: &Vec<(crate::ast::EventInstance, Vec<String>)>|
            v.iter().map(|(e, _)| e.to_json()).collect::<Vec<_>>().join(",");
        let mut h = Sha256::new();
        h.update(self.chain);
        h.update(format!("{} {} [{}] [{}]", o.ts, o.proactive, ev(&o.cause), ev(&o.suppress)).as_bytes());
        self.chain = h.finalize().into();
        self.outputs += 1;
    }
}

/// Read the state file at `path`: `Ok(None)` if there is none.
pub fn load(path: &str, policy: &str) -> Result<Option<History>, String> {
    let bytes = match std::fs::read(path) {
        Ok(b) => b,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(format!("cannot read the state file '{}': {}", path, e)),
    };
    let damaged = |why: &str| format!("the state file '{}' is damaged ({}); it was left as it is", path, why);
    if bytes.first() == Some(&b'{') {
        return Err(format!("the state file '{}' was written by the default engine (without --core); \
                            the verified engine cannot read it. It was left as it is", path));
    }
    let text = std::str::from_utf8(&bytes).map_err(|_| damaged("not UTF-8"))?;
    if !text.starts_with(MAGIC) { return Err(damaged("not a state file of the verified engine")); }
    // The checksum line is the last one.
    let body_end = text.trim_end_matches('\n').rfind('\n').ok_or_else(|| damaged("no checksum"))? + 1;
    let (body, last) = text.split_at(body_end);
    let sum = last.trim_end().strip_prefix("checksum ").ok_or_else(|| damaged("no checksum"))?;
    if hex(&Sha256::digest(body.as_bytes())) != sum { return Err(damaged("wrong checksum")); }
    let mut rest = body;
    let mut line = || -> Result<&str, String> {
        let (l, r) = rest.split_once('\n').ok_or_else(|| damaged("truncated"))?;
        rest = r;
        Ok(l)
    };
    line()?;
    let version = line()?.strip_prefix("version ").ok_or_else(|| damaged("no version"))?.to_string();
    if version != env!("CARGO_PKG_VERSION") {
        return Err(format!("the state file '{}' was written by enfflash {}, this is {}; it was left as it is",
                           path, version, env!("CARGO_PKG_VERSION")));
    }
    let p = line()?.strip_prefix("policy ").ok_or_else(|| damaged("no policy"))?.to_string();
    if p != policy {
        return Err(format!("the state file '{}' was written for another policy; it was left as it is", path));
    }
    let outs = line()?.strip_prefix("outputs ").ok_or_else(|| damaged("no outputs"))?.to_string();
    let (n, c) = outs.split_once(' ').ok_or_else(|| damaged("bad outputs line"))?;
    let outputs: u64 = n.parse().map_err(|_| damaged("bad outputs line"))?;
    let mut chain = [0u8; 32];
    if c.len() != 64 { return Err(damaged("bad outputs line")); }
    for i in 0..32 { chain[i] = u8::from_str_radix(&c[2 * i..2 * i + 2], 16).map_err(|_| damaged("bad outputs line"))?; }
    let count: usize = line()?.strip_prefix("input ").ok_or_else(|| damaged("no input"))?
        .parse().map_err(|_| damaged("bad input line"))?;
    drop(line);
    let mut tps = Vec::with_capacity(count);
    for _ in 0..count {
        let (len, r) = rest.split_once('\n').ok_or_else(|| damaged("truncated input"))?;
        let len: usize = len.parse().map_err(|_| damaged("bad length"))?;
        if r.len() < len + 1 || !r.is_char_boundary(len) || &r[len..len + 1] != "\n" { return Err(damaged("truncated input")); }
        tps.push(r[..len].to_string());
        rest = &r[len + 1..];
    }
    if !rest.is_empty() { return Err(damaged("trailing data")); }
    Ok(Some(History { tps, outputs, chain }))
}

/// Write the state file atomically (a file `<path>.tmp`, then renamed), with mode 0600.
pub fn save(path: &str, policy: &str, h: &History) -> std::io::Result<()> {
    let mut body = String::new();
    body.push_str(MAGIC); body.push('\n');
    body.push_str(&format!("version {}\npolicy {}\noutputs {} {}\ninput {}\n",
                           env!("CARGO_PKG_VERSION"), policy, h.outputs, hex(&h.chain), h.tps.len()));
    for tp in &h.tps { body.push_str(&format!("{}\n{}\n", tp.len(), tp)); }
    let sum = hex(&Sha256::digest(body.as_bytes()));
    body.push_str(&format!("checksum {}\n", sum));
    let tmp = format!("{}.tmp", path);
    {
        use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
        let mut f = std::fs::OpenOptions::new().write(true).create(true).truncate(true).mode(0o600).open(&tmp)?;
        // An older file keeps its mode when opened: set it.
        f.set_permissions(std::fs::Permissions::from_mode(0o600))?;
        f.write_all(body.as_bytes())?;
        f.sync_all()?;
    }
    std::fs::rename(&tmp, path)
}
