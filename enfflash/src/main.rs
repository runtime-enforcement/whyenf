mod ast;
mod live_agg;
mod names;
mod monotonicity;
mod table;
mod engine;
mod core_engine;
mod functions;
mod fast_log;
mod sections;
mod preprocess;
mod typecheck;
#[cfg(lean_compiler)]
mod lean_ffi;

use clap::Parser as ClapParser;
use std::fs;
use std::io::{self, BufRead};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

// LALRPOP-generated parsers
#[allow(clippy::all, unused, dead_code)]
mod log_parser;
#[allow(clippy::all, unused, dead_code)]
mod program_parser;

#[derive(ClapParser, Debug)]
#[command(name = "enfflash", about = "Blazingly fast runtime enforcement engine")]
struct Cli {
    /// Path to the enfflash program file
    #[arg(short, long, default_value = "")]
    program: String,

    /// With --core: compile this MFOTL formula with the compiler in Lean, which gives the
    /// engine its program directly (no .ef file); needs a build with EFC_LEAN set.
    #[arg(long)]
    formula: Option<String>,

    /// The signature of --formula
    #[arg(long)]
    sig: Option<String>,

    /// The Python functions of --formula
    #[arg(long)]
    func: Option<String>,

    /// With --formula: the -fix-since option of the compiler
    #[arg(long)]
    fix_since: bool,

    /// Path to the log file (reads from stdin if omitted)
    #[arg(short, long)]
    log: Option<String>,

    /// Print the labels of rules involved in each enforcement action
    #[arg(long)]
    label: bool,

    /// Output enforcement actions in JSON format
    #[arg(long)]
    json: bool,

    /// Print debug info about the engine's internal state (0=off, 1=basic, 2=full detail)
    #[arg(long, default_value_t = 0)]
    verbose: u8,

    /// Path to a state file for saving/restoring engine state across runs
    #[arg(long)]
    state: Option<String>,

    /// Ignore wave/section structure; run all rules as one global fixpoint per timepoint
    #[arg(long)]
    flat: bool,

    /// Use the formally verified engine (experimental). It refuses --state, --label, --verbose
    /// and --flat.
    #[arg(long)]
    core: bool,

    /// Print the program's estimated per-time-point complexity (from the .ef
    /// `// complexity` annotation emitted by the compiler) and exit.
    #[arg(long)]
    complexity: bool,
}

/// Per-marker statistics for the `> ... <` latency protocol (see eval replayer).
#[derive(Default)]
struct Stats {
    ev_done: u64,
    tp_done: u64,
    ev_cau:  u64,
    ev_sup:  u64,
    tp_ins:  u64,
}

#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() {
    // Restore the default SIGPIPE behaviour. Rust ignores SIGPIPE by default,
    // which turns a closed stdout (e.g. the eval replayer killing us at the end
    // of a run) into an EPIPE write error that `println!` escalates to a panic.
    // With SIG_DFL the process is simply terminated quietly, as expected of a
    // streaming CLI tool.
    unsafe { libc::signal(libc::SIGPIPE, libc::SIG_DFL); }

    let cli = Cli::parse();

    if cli.core { refuse_unsupported(&cli); }

    if let Some(formula) = &cli.formula {
        if !cli.core { eprintln!("[enfflash] --formula needs --core"); std::process::exit(2); }
        run_formula(&cli, formula);
        return;
    }

    // Read program source & preprocess Python function bodies
    let prog_src = fs::read_to_string(&cli.program)
        .unwrap_or_else(|e| panic!("Cannot read program file '{}': {}", cli.program, e));

    // `--complexity`: surface the per-time-point complexity the compiler wrote
    // into the .ef as a `// complexity …` comment, then exit.
    if cli.complexity {
        // The annotation reads `// complexity (…): <expr>`; print just <expr>.
        let annotation = prog_src.lines().find_map(|l| {
            let l = l.trim_start();
            if l.starts_with("// complexity") {
                l.split_once(": ").map(|(_, expr)| expr.trim().to_string())
            } else {
                None
            }
        });
        match annotation {
            Some(c) => println!("{}", c),
            None => eprintln!(
                "[enfflash] no complexity annotation in '{}' \
                 (recompile with a recent enfguard)", cli.program),
        }
        return;
    }

    let (preprocessed, py_bodies) = preprocess::preprocess_fun_bodies(&prog_src);

    let mut program = program_parser::ProgramParser::new()
        .parse(&preprocessed)
        .unwrap_or_else(|e| panic!("Program parse error: {}", e));

    // Restore actual Python bodies
    preprocess::restore_fun_bodies(&mut program, &py_bodies);

    if cli.verbose > 0 {
        eprintln!(
            "[enfflash] Loaded program: {} event decls, {} fun decls, {} let defs, {} tables, {} rules",
            program.event_decls.len(),
            program.fun_decls.len(),
            program.let_defs.len(),
            program.tables.len(),
            program.rules.len(),
        );
    }

    // Type check
    let check = typecheck::check_program(&program);
    if !check.is_empty() {
        for e in &check.errors {
            eprintln!("[typecheck] ERROR: {}", e);
        }
        std::process::exit(1);
    }

    // Stream the log: read until ';', parse one time-point at a time.
    let reader: Box<dyn BufRead> = match &cli.log {
        Some(path) => Box::new(io::BufReader::new(
            fs::File::open(path)
                .unwrap_or_else(|e| panic!("Cannot open log file '{}': {}", path, e))
        )),
        None => Box::new(io::BufReader::new(io::stdin())),
    };

    if cli.core {
        let engine = core_engine::CoreEngine::new(&program).unwrap_or_else(|e| {
            eprintln!("[enfflash] The verified engine does not support this program: {}", e);
            std::process::exit(3);
        });
        run_core(&cli, engine);
        return;
    }

    let mut engine = engine::Engine::new(program, cli.label, cli.json, cli.verbose > 0, cli.verbose, cli.flat);
    if cli.verbose > 0 {
        engine.print_program_summary();
    }

    // Load saved state if --state is given and file exists
    if let Some(ref state_path) = cli.state {
        engine.load_state(state_path);
    }

    // Set up SIGINT (Ctrl-C) handler for graceful state save
    let interrupted = Arc::new(AtomicBool::new(false));
    {
        let interrupted = Arc::clone(&interrupted);
        ctrlc::set_handler(move || {
            eprintln!("\n[enfflash] Interrupted (SIGINT)");
            interrupted.store(true, Ordering::SeqCst);
        }).expect("Error setting Ctrl-C handler");
    }

    let tp_parser = log_parser::SingleTimePointParser::new();
    let mut buf = String::new();
    // Accumulator for the `> ... <` measurement/latency protocol used by the
    // eval replayer (see eval/enforcement/replayer.py).  Stats accumulate over
    // the time-points processed since the previous marker, then reset.
    let mut stats = Stats::default();
    for line in reader.lines() {
        if interrupted.load(Ordering::SeqCst) {
            break;
        }
        let line = line.unwrap_or_else(|e| panic!("Read error: {}", e));
        let trimmed = line.trim();
        // Measurement marker: `> <comment> <`.  Echo back the comment followed
        // by the accumulated stats and a wall-clock timestamp (ms), then reset.
        if buf.trim().is_empty() && trimmed.starts_with('>') && trimmed.ends_with('<') {
            let inner = trimmed[1..trimmed.len() - 1].trim();
            let now_ms = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_millis())
                .unwrap_or(0);
            println!(
                "> {} {} {} {} {} {} {} <",
                inner, stats.ev_done, stats.tp_done, stats.ev_cau,
                stats.ev_sup, stats.tp_ins, now_ms
            );
            let _ = io::Write::flush(&mut io::stdout());
            stats = Stats::default();
            continue;
        }
        buf.push_str(&line);
        buf.push('\n');
        if line.trim_end().ends_with(';') {
            let tp = fast_log::parse(&buf).unwrap_or_else(|| tp_parser.parse(&buf)
                .unwrap_or_else(|e| panic!("Log parse error: {}", e)));
            stats.tp_done += 1;
            stats.ev_done += tp.events.iter()
                .filter(|e| !(e.name == names::Name::TICK && e.args.is_empty()))
                .count() as u64;
            let outputs = engine.process_one(&tp);
            for o in &outputs {
                stats.ev_cau += o.cause.len() as u64;
                stats.ev_sup += o.suppress.len() as u64;
                if o.proactive && !o.cause.is_empty() {
                    stats.tp_ins += 1;
                }
            }
            engine.print_outputs(&outputs);
            buf.clear();
        }
    }
    // Flush any remaining delayed obligations
    let outputs = engine.finish();
    engine.print_outputs(&outputs);

    // Save state on exit (normal or interrupted)
    if let Some(ref state_path) = cli.state {
        engine.save_state(state_path);
    }
}

/// Compile `formula` with the compiler in Lean, and run the verified engine on the program
/// it gives as objects.
#[cfg(lean_compiler)]
fn run_formula(cli: &Cli, formula: &str) {
    let read = |p: &str| fs::read_to_string(p).unwrap_or_else(|e| panic!("Cannot read '{}': {}", p, e));
    let sig = cli.sig.as_deref().map(read).unwrap_or_default();
    let py = cli.func.as_deref().map(read);
    let compiled = lean_ffi::compile(&read(formula), &sig, py.as_deref(), cli.fix_since).unwrap_or_else(|e| {
        eprintln!("[enfflash] {}", e);
        std::process::exit(1);
    });
    let engine = core_engine::CoreEngine::from_compiled(compiled);
    run_core(cli, engine);
}

#[cfg(not(lean_compiler))]
fn run_formula(_: &Cli, _: &str) {
    eprintln!("[enfflash] this build has no compiler: build it with EFC_LEAN=<lean-compiler directory>");
    std::process::exit(2);
}

/// The verified engine (`--core`) does not support every flag of the default engine. It refuses
/// those it does not support instead of ignoring them silently.
fn refuse_unsupported(cli: &Cli) {
    let mut unsupported = Vec::new();
    if cli.state.is_some() { unsupported.push("--state"); }
    if cli.label { unsupported.push("--label"); }
    if cli.verbose > 0 { unsupported.push("--verbose"); }
    if cli.flat { unsupported.push("--flat"); }
    if cli.complexity && cli.formula.is_some() { unsupported.push("--complexity (with --formula)"); }
    if !unsupported.is_empty() {
        eprintln!("[enfflash] the verified engine (--core) does not support {}; \
                   run without --core to use them", unsupported.join(", "));
        std::process::exit(2);
    }
}

/// Run the verified engine on the log.
fn run_core(cli: &Cli, mut engine: core_engine::CoreEngine) {
    let reader: Box<dyn BufRead> = match &cli.log {
        Some(path) => Box::new(io::BufReader::new(
            fs::File::open(path).unwrap_or_else(|e| panic!("Cannot open log file '{}': {}", path, e)))),
        None => Box::new(io::BufReader::new(io::stdin())),
    };
    let parser = log_parser::SingleTimePointParser::new();
    let mut buf = String::new();
    let print = |outputs: Vec<engine::EnfOutput>| {
        for o in outputs { o.print(cli.json, false); }
    };
    for line in reader.lines() {
        let line = line.unwrap_or_else(|e| panic!("Read error: {}", e));
        buf.push_str(&line);
        buf.push('\n');
        if line.trim_end().ends_with(';') {
            let tp = fast_log::parse(&buf).unwrap_or_else(|| parser.parse(&buf)
                .unwrap_or_else(|e| panic!("Log parse error: {}", e)));
            print(engine.process_one(&tp));
            buf.clear();
        }
    }
    print(engine.finish());
}
