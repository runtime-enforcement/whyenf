mod ast;
mod names;
mod core_engine;
mod core_state;
mod output;
mod functions;
mod fast_log;
mod lean_ffi;
mod labels;
mod stop;

use clap::Parser as ClapParser;
use std::fs;
use std::io::{self, BufRead};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

// LALRPOP-generated parser of the log
#[allow(clippy::all, unused, dead_code)]
mod log_parser;

#[derive(ClapParser, Debug)]
#[command(name = "enfflash", about = "Runtime enforcement with a formally verified compiler and engine")]
struct Cli {
    /// The policy: an MFOTL formula, compiled with the compiler in Lean, which gives the engine its
    /// program directly. Outside the verified fragment the policy is refused (see --unverified).
    #[arg(long)]
    formula: Option<String>,

    /// Instead of --formula: an EF program (a .ef file, as `efc dump-ef` prints it), run as its own
    /// semantics says. Its Python functions are those of --func if given, otherwise the file's.
    #[arg(long)]
    program: Option<String>,

    /// The signature of --formula
    #[arg(long)]
    sig: Option<String>,

    /// The Python functions of the policy (deterministic, without side effects). A function that the
    /// policy calls must be defined there, by `def`, with the signature's number of parameters;
    /// otherwise the policy is refused.
    #[arg(long)]
    func: Option<String>,

    /// The -fix-since option of the compiler
    #[arg(long)]
    fix_since: bool,

    /// Outside the verified fragment, run the unverified program (with a warning) instead of
    /// refusing the policy. No theorem covers that program.
    #[arg(long)]
    unverified: bool,

    /// Path to the log file (reads from stdin if omitted)
    #[arg(short, long)]
    log: Option<String>,

    /// Output enforcement actions in JSON format
    #[arg(long)]
    json: bool,

    /// Print the labels of the rules that gave each action: before each block, one line per action
    /// (`[Enforcer:Label] Cause B(1): "Main rule"`), or a "labels" field in JSON. A rule's labels are its
    /// own and those of the internal events that its trigger matched; the first rule that gives an
    /// action decides. No theorem says that the labels are right; the actions are the same as without
    /// --label.
    #[arg(long)]
    label: bool,

    /// Print the program's size, then after each time-point its time, the rows of each table and
    /// the obligations pending, on stderr (output only)
    #[arg(long, default_value_t = 0)]
    verbose: u8,

    /// Save the enforcer's state at the end of the log, and resume from it on start (mode 0600). The
    /// file holds the state, not the input. Saving and reading the state are translated and proved;
    /// the header and checksum are not. A file written for another policy, signature, Python file or
    /// options is refused. With --state the end of input is not the end of the trace: pending
    /// obligations are not flushed.
    #[arg(long)]
    state: Option<String>,

    /// Print an estimate of the policy's complexity, as `efc complexity` does (an estimate, not
    /// proved), and exit without reading a log. Also outside the verified fragment.
    #[arg(long, conflicts_with_all = ["log", "state", "json"])]
    complexity: bool,

    /// Accepted for compatibility: the verified engine is the only one.
    #[arg(long)]
    core: bool,
}

#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

/// A file of the command line that cannot be read: said so, before any output.
fn unreadable(path: &str, e: &io::Error) -> ! {
    eprintln!("[enfflash] cannot read '{}': {}", path, e);
    std::process::exit(1);
}

fn main() {
    let cli = Cli::parse();
    if cli.verbose > 1 {
        eprintln!("[enfflash] --verbose {} prints what --verbose 1 prints: the verified engine \
                   does not report bindings", cli.verbose);
    }
    let read = |p: &str| fs::read_to_string(p).unwrap_or_else(|e| unreadable(p, &e));
    let py = cli.func.as_deref().map(read);
    let fail = |e: String| -> ! {
        // the compiler sees the text of the Python file, not its name
        let e = match &cli.func { Some(p) => e.replace("the Python file", &format!("the Python file '{}'", p)), None => e };
        eprintln!("[enfflash] {}", e);
        std::process::exit(1);
    };
    if let Some(path) = &cli.program {
        let with: Vec<&str> = [(cli.formula.is_some(), "--formula"), (cli.sig.is_some(), "--sig"),
                               (cli.fix_since, "--fix-since"), (cli.unverified, "--unverified"),
                               (cli.complexity, "--complexity")]
            .iter().filter(|(b, _)| *b).map(|(_, n)| *n).collect();
        if !with.is_empty() {
            fail(format!("--program cannot be given with {}: they are for a formula", with.join(", ")));
        }
        let text = read(path);
        let mut compiled = lean_ffi::load_ef(&text, py.as_deref(), cli.label)
            .unwrap_or_else(|e| fail(format!("the program '{}': {}", path, e)));
        if py.is_none() {
            // its functions come from the file: its pyinit, or else a module made of its fun and tfun bodies
            compiled.python.origin = format!("the Python of the program '{}' (its pyinit, or else its fun and tfun \
                                              bodies)", path);
        }
        let engine = core_engine::CoreEngine::from_compiled(compiled, cli.label);
        let func = py.as_deref().map(|f| format!("1{}", f)).unwrap_or_else(|| "0".to_string());
        let mut parts: Vec<&[u8]> = vec![b"program", text.as_bytes(), func.as_bytes()];
        if cli.label { parts.push(b"label"); }
        let policy = core_state::policy_digest(&parts);
        return run_core(&cli, engine, policy);
    }
    let Some(formula_path) = &cli.formula else { fail("give the policy: --formula FILE (or --program FILE.ef)".into()) };
    let formula = read(formula_path);
    let sig = cli.sig.as_deref().map(read).unwrap_or_default();
    if cli.complexity {
        let r = lean_ffi::complexity(&formula, &sig, py.as_deref(), cli.fix_since).unwrap_or_else(|e| fail(e));
        print!("{}", r);
        return;
    }
    let compiled = lean_ffi::compile(&formula, &sig, py.as_deref(), cli.fix_since, cli.unverified, cli.label)
        .unwrap_or_else(|e| fail(e));
    let engine = core_engine::CoreEngine::from_compiled(compiled, cli.label);
    let fs_ = if cli.fix_since { "1" } else { "0" };
    let func = py.as_deref().map(|f| format!("1{}", f)).unwrap_or_else(|| "0".to_string());
    // --label is part of the policy's digest: a state saved with it is resumed only with it (and the digest
    // without it is the one of before --label)
    let mut parts: Vec<&[u8]> = vec![b"formula", formula.as_bytes(), sig.as_bytes(), func.as_bytes(), fs_.as_bytes()];
    if cli.label { parts.push(b"label"); }
    let policy = core_state::policy_digest(&parts);
    run_core(&cli, engine, policy);
}

/// Run the verified engine on the log. With `--state`, first read the saved state into the fresh
/// engine (see `core_state`), and save the state at the end instead of flushing the pending
/// obligations.
fn run_core(cli: &Cli, mut engine: core_engine::CoreEngine, policy: String) {
    let parser = log_parser::SingleTimePointParser::new();
    let parse = |buf: &str| -> Result<ast::TimePoint, String> {
        match fast_log::parse(buf) { Some(tp) => Ok(tp), None => parser.parse(buf).map_err(|e| e.to_string()) }
    };
    // A log error: what was printed stays, the state file is not written, exit code 1.
    let log_error = |line: usize, reason: &str| -> ! {
        let _ = io::Write::flush(&mut io::stdout());
        eprintln!("[enfflash] log error, line {}: {}", line, reason);
        std::process::exit(1);
    };
    if cli.verbose > 0 { engine.print_program(); }
    let interrupted = Arc::new(AtomicBool::new(false));
    if let Some(path) = &cli.state {
        // The Python functions' own data would be lost after a restart (one place for this rule).
        if let Some(why) = engine.own_state() {
            eprintln!("[enfflash] --state cannot be used with this Python file: {}. That data would not be kept in \
                       the state file, and would be lost after a restart. Run without --state, or, if the data never \
                       changes, make it a tuple, a frozenset or a types.MappingProxyType", why);
            std::process::exit(2);
        }
        let saved = core_state::load(path, &policy).unwrap_or_else(|e| {
            eprintln!("[enfflash] {}", e);
            std::process::exit(2);
        });
        match saved {
            None => eprintln!("[enfflash] No state file found at {}, starting fresh", path),
            Some(bytes) => {
                if !engine.restore(&bytes) {
                    eprintln!("[enfflash] the state file '{}' holds a state that this policy cannot have; \
                               it was left as it is", path);
                    std::process::exit(2);
                }
                eprintln!("[enfflash] State loaded from {} ({} bytes)", path, bytes.len());
            }
        }
        let interrupted = Arc::clone(&interrupted);
        ctrlc::set_handler(move || {
            eprintln!("\n[enfflash] Interrupted (SIGINT)");
            interrupted.store(true, Ordering::SeqCst);
        }).expect("Error setting Ctrl-C handler");
    }
    // Restore the default SIGPIPE behaviour: a closed stdout ends the process quietly (as when the
    // replayer stops reading). Here, after the Lean and Python runtimes have started: they ignore it.
    unsafe { libc::signal(libc::SIGPIPE, libc::SIG_DFL); }
    let reader: Box<dyn BufRead> = match &cli.log {
        // a folder opens, and fails only when it is read
        Some(path) => Box::new(io::BufReader::new(match fs::File::open(path) {
            Ok(f) if f.metadata().map_or(false, |m| m.is_dir()) =>
                unreadable(path, &io::Error::from_raw_os_error(libc::EISDIR)),
            Ok(f) => f,
            Err(e) => unreadable(path, &e),
        })),
        None => Box::new(io::BufReader::new(io::stdin())),
    };
    let mut buf = String::new();
    let json = cli.json;
    // `start`: the line of the log where the time-point in `buf` begins (its first non-blank line)
    let mut start = 0;
    // For the latency markers (`> text <`, as eval/enforcement/replayer.py at the tag
    // before-cleanup writes them), since the last one: events read (`tick()` alone not counted),
    // time-points read, events caused and suppressed, and time-points inserted (proactive outputs
    // that cause events).
    let mut since = [0u64; 5];
    // Ctrl-C: the tool stops after the line it is reading, once that line is done (an entry that has been read is
    // processed, or, if it has no `;` yet, reported as not processed)
    for (n, line) in reader.lines().enumerate() {
        let line = line.unwrap_or_else(|e| log_error(n + 1, &e.to_string()));
        // A latency marker `> text <`, between two entries: not an entry. The tool answers once all
        // the steps of the entries before it are printed: `> text` and the five numbers above, then
        // the time in milliseconds since 1970, and `<`.
        let marker = line.trim();
        if buf.trim().is_empty() && marker.len() >= 2 && marker.starts_with('>') && marker.ends_with('<') {
            let ms = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_millis());
            let [e, t, c, s, i] = since;
            println!("> {} {} {} {} {} {} {} <", marker[1..marker.len() - 1].trim(), e, t, c, s, i, ms);
            let _ = io::Write::flush(&mut io::stdout());
            since = [0; 5];
            if interrupted.load(Ordering::SeqCst) { break; }
            continue;
        }
        if buf.trim().is_empty() { start = n + 1; }
        buf.push_str(&line);
        buf.push('\n');
        if line.trim_end().ends_with(';') {
            let mut tp = parse(&buf).unwrap_or_else(|e| log_error(start, &e));
            stop::at(format!("log line {}, time {}", start, tp.timestamp));
            since[0] += tp.events.iter().filter(|e| !(e.name.as_str() == "tick" && e.args.is_empty())).count() as u64;
            since[1] += 1;
            let mut reactive = None;
            engine.process_one(&mut tp, &mut |o| {
                since[2] += o.cause.len() as u64;
                since[3] += o.suppress.len() as u64;
                if o.proactive && !o.cause.is_empty() { since[4] += 1; }
                if !o.proactive { reactive = Some((o.ts, o.dur_nanos)); }
                o.print(json);
            }).unwrap_or_else(|e| log_error(start, &e));
            if cli.verbose > 0 { if let Some((ts, nanos)) = reactive { engine.print_stats(ts, nanos); } }
            buf.clear();
        }
        if interrupted.load(Ordering::SeqCst) { break; }
    }
    // A last time-point without `;` may be half-written: it is not processed.
    if !buf.trim().is_empty() {
        if interrupted.load(Ordering::SeqCst) {
            eprintln!("[enfflash] warning: interrupted in the time-point at line {}, before its `;`; it was not processed", start);
        } else {
            eprintln!("[enfflash] warning: the time-point at line {} has no `;` at the end of the log; it was ignored", start);
        }
    }
    stop::at("after the end of the log".into());
    match &cli.state {
        None => engine.finish(&mut |o| o.print(json)).unwrap_or_else(|e| {
            let _ = io::Write::flush(&mut io::stdout());
            eprintln!("[enfflash] {}", e);
            std::process::exit(1);
        }),
        Some(path) => {
            // every time-point read was done to the end (an error stops the tool before this)
            assert!(engine.idle());
            let _ = io::Write::flush(&mut io::stdout());
            let bytes = engine.save().expect("the enforcer is between two entries");
            core_state::save(path, &policy, &bytes).unwrap_or_else(|e| {
                eprintln!("[enfflash] cannot write the state file '{}': {}", path, e);
                std::process::exit(1);
            });
            eprintln!("[enfflash] State saved to {}", path);
        }
    }
}
