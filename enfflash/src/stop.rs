//! Errors that depend on the data: the tool stops with a message and exit code 1. What was printed
//! stays (each step is printed when it is done), and the state file is not written.

use std::cell::RefCell;
use std::io::Write;

thread_local! {
    /// Where the tool is: `log line L, time T`, or another text.
    static PLACE: RefCell<String> = RefCell::new(String::new());
}

/// The place for the messages from now on.
pub fn at(place: String) { PLACE.with(|p| *p.borrow_mut() = place); }

/// Stop with `msg`.
pub fn stop(msg: &str) -> ! {
    let _ = std::io::stdout().flush();
    PLACE.with(|p| eprintln!("[enfflash] error, {}: {}", p.borrow(), msg));
    std::process::exit(1);
}
