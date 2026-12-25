//! `--state` for the verified engine: the state of the enforcer between two log entries.
//!
//! The file holds the state that `enfflash_core::save` writes (the rows of the tables, the windows,
//! the pending obligations, the counters), not the input: its size depends on what the policy
//! keeps, not on the length of the log. A resumed run reads it back (`enfflash_core::restore`) into
//! an enforcer made from the same program. Writing and reading the header and the checks below are
//! not proved.
//!
//! The file is refused, and left as it is, if it is damaged (its checksum), written for another
//! policy or by another version of enfflash, written by an older enfflash that kept the input
//! (format 1), or if its state cannot be one of the program. It holds the rows of the tables,
//! personal data among them, so it is created with mode 0600.
//!
//! Format: text lines, then the state's bytes, then the checksum:
//! ```text
//! enfflash-core-state 2
//! version <enfflash version>
//! policy <sha256 of the policy inputs>
//! state <byte length>
//! <the bytes of the state>
//! checksum <sha256 of everything above>
//! ```

use sha2::{Digest, Sha256};
use std::io::Write;

const MAGIC: &[u8] = b"enfflash-core-state 2\n";
const OLD: &[u8] = b"enfflash-core-state 1\n";

fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{:02x}", x)).collect() }

/// The digest of the inputs that determine the policy: `parts` in order, each with its length.
pub fn policy_digest(parts: &[&[u8]]) -> String {
    let mut h = Sha256::new();
    for p in parts { h.update((p.len() as u64).to_le_bytes()); h.update(p); }
    hex(&h.finalize())
}

/// The next line of `b` from `*i` (without its `\n`).
fn line<'a>(b: &'a [u8], i: &mut usize) -> Option<&'a str> {
    let rest = b.get(*i..)?;
    let n = rest.iter().position(|c| *c == b'\n')?;
    *i += n + 1;
    std::str::from_utf8(&rest[..n]).ok()
}

/// Read the state file at `path`: its state's bytes, or `Ok(None)` if there is none.
pub fn load(path: &str, policy: &str) -> Result<Option<Vec<u8>>, String> {
    let bytes = match std::fs::read(path) {
        Ok(b) => b,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(format!("cannot read the state file '{}': {}", path, e)),
    };
    let damaged = |why: &str| format!("the state file '{}' is damaged ({}); it was left as it is", path, why);
    if bytes.starts_with(OLD) {
        return Err(format!("the state file '{}' was written by an older enfflash, which kept the whole input; \
                            this one keeps the state of the enforcer and cannot read it. Run the log again \
                            without the file. It was left as it is", path));
    }
    if bytes.first() == Some(&b'{') {
        return Err(format!("the state file '{}' was written by the default engine (without --core); \
                            the verified engine cannot read it. It was left as it is", path));
    }
    if !bytes.starts_with(MAGIC) { return Err(damaged("not a state file of the verified engine")); }
    // The checksum line is the last one: "checksum " and 64 hex digits.
    let tail = 9 + 64 + 1;
    if bytes.len() < MAGIC.len() + tail || !bytes.ends_with(b"\n") { return Err(damaged("no checksum")); }
    let (body, last) = bytes.split_at(bytes.len() - tail);
    let sum = std::str::from_utf8(last).ok().and_then(|l| l.strip_prefix("checksum ")).map(|s| s.trim_end())
        .ok_or_else(|| damaged("no checksum"))?;
    if hex(&Sha256::digest(body)) != sum { return Err(damaged("wrong checksum")); }
    let mut i = MAGIC.len();
    let version = line(body, &mut i).and_then(|l| l.strip_prefix("version ")).ok_or_else(|| damaged("no version"))?;
    if version != env!("CARGO_PKG_VERSION") {
        return Err(format!("the state file '{}' was written by enfflash {}, this is {}; it was left as it is",
                           path, version, env!("CARGO_PKG_VERSION")));
    }
    let p = line(body, &mut i).and_then(|l| l.strip_prefix("policy ")).ok_or_else(|| damaged("no policy"))?;
    if p != policy {
        return Err(format!("the state file '{}' was written for another policy; it was left as it is", path));
    }
    let n: usize = line(body, &mut i).and_then(|l| l.strip_prefix("state ")).and_then(|n| n.parse().ok())
        .ok_or_else(|| damaged("no state"))?;
    if body.len() != i + n + 1 || body[i + n] != b'\n' { return Err(damaged("truncated state")); }
    Ok(Some(body[i..i + n].to_vec()))
}

/// Write the state file atomically (a file `<path>.tmp`, then renamed), with mode 0600.
pub fn save(path: &str, policy: &str, state: &[u8]) -> std::io::Result<()> {
    let mut body = Vec::with_capacity(state.len() + 200);
    body.extend_from_slice(MAGIC);
    body.extend_from_slice(format!("version {}\npolicy {}\nstate {}\n", env!("CARGO_PKG_VERSION"), policy, state.len()).as_bytes());
    body.extend_from_slice(state);
    body.push(b'\n');
    let sum = hex(&Sha256::digest(&body));
    body.extend_from_slice(format!("checksum {}\n", sum).as_bytes());
    let tmp = format!("{}.tmp", path);
    {
        use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
        let mut f = std::fs::OpenOptions::new().write(true).create(true).truncate(true).mode(0o600).open(&tmp)?;
        // An older file keeps its mode when opened: set it.
        f.set_permissions(std::fs::Permissions::from_mode(0o600))?;
        f.write_all(&body)?;
        f.sync_all()?;
    }
    std::fs::rename(&tmp, path)
}
