#!/usr/bin/env python3
"""Bad log input, from the root of the repository: each log error gives `[enfflash] log error,
line N: ...` and exit code 1, keeps what was printed for the earlier time-points and does not
write the state file; a last time-point without `;` is not processed, with a warning."""
import os, subprocess, sys, tempfile
ENGINE = './enfflash/target/release/enfflash'
Q = 'examples/quickstart/'
POLICY = ['--sig', Q + 'consent.sig', '--formula', Q + 'consent.mfotl']
ok = True

def check(cond, what):
    global ok
    ok &= bool(cond)
    print('ok  ' if cond else 'FAIL', what)

def run(log, *extra):
    with tempfile.NamedTemporaryFile('wb', suffix='.log', delete=False) as f:
        f.write(log if isinstance(log, bytes) else log.encode())
    try:
        return subprocess.run([ENGINE, *POLICY, '--log', f.name, *extra], capture_output=True, text=True, timeout=120)
    finally:
        os.remove(f.name)

FIRST = '@1 consent("alice", "ads");\n'
FIRST_OUT = '[Enforcer] @1 OK.\n'

def log_error(r, line, reason, what):
    check(r.returncode == 1, f'{what}: exit code 1')
    check(r.stderr == f'[enfflash] log error, line {line}: {reason}\n' or
          (r.stderr.startswith(f'[enfflash] log error, line {line}: {reason}') and 'panicked' not in r.stderr),
          f'{what}: the message (line {line})')
    check('panicked' not in r.stderr and 'RUST_BACKTRACE' not in r.stderr, f'{what}: no panic')

# a log that is fine, with a string with escapes and blank lines
r = run('@1 consent("al\\"ice", "ads");\n\n@5 use("ads", "d1", "al\\"ice");\n  \n')
check(r.returncode == 0 and r.stderr == '' and r.stdout.count('[Enforcer] @5 OK.') == 1, 'a log that is fine, with escapes')

# 1. a negative timestamp
r = run(FIRST + '@-5 use("ads", "d1", "alice");\n')
log_error(r, 2, 'a negative timestamp', 'negative timestamp')
check(r.stdout == FIRST_OUT, 'negative timestamp: the earlier output stays')

# 2. numbers that do not fit
r = run(FIRST + '@99999999999999999999 use("ads", "d1", "alice");\n')
log_error(r, 2, 'a number that does not fit in 64 bits', 'timestamp too large')
r = run('@1 use(99999999999999999999, "d1", "alice");\n')
log_error(r, 1, 'a number that does not fit in 64 bits', 'argument too large')
r = run('@1 use(-99999999999999999999, "d1", "alice");\n')
log_error(r, 1, 'a number that does not fit in 64 bits', 'argument too small')

# 3. a parse error: the line where the time-point begins, LALRPOP's text as the reason
r = run(FIRST + '\n\n@3 consent("bob"\n  "ads");\n')
log_error(r, 4, 'Unrecognized token', 'parse error')
check(r.stdout == FIRST_OUT, 'parse error: the earlier output stays')
r = run('@1 consent("a", "b");@2 revoke("a", "b");\n')
log_error(r, 1, 'Unrecognized token', 'two time-points on one line')
r = run(FIRST.encode() + b'@2 consent("\xff", "ads");\n')
log_error(r, 2, 'stream did not contain valid UTF-8', 'not UTF-8')

# 4. a last time-point without `;`
r = run(FIRST + '@5 use("ads", "d1", "bob")')
check(r.returncode == 0, 'no `;` at the end: exit code 0')
check(r.stderr == '[enfflash] warning: the time-point at line 2 has no `;` at the end of the log; it was ignored\n',
      'no `;` at the end: the warning')
check('Suppress' not in r.stdout and '@5' not in r.stdout, 'no `;` at the end: not processed')
r = run(FIRST + '  \n\n')
check(r.returncode == 0 and r.stderr == '', 'trailing whitespace: no warning')

# --state: the file is not written after an error, and holds only answered time-points
with tempfile.TemporaryDirectory() as d:
    st = d + '/s'
    r = run(FIRST, '--state', st)
    before = open(st, 'rb').read()
    r = run('@2 consent("bob", "ads");\n@-5 consent("c", "ads");\n', '--state', st)
    check(r.returncode == 1 and open(st, 'rb').read() == before, '--state: not written after a log error')
    r = run('@2 consent("bob", "ads");\n@3 consent("c", "ads")', '--state', st)
    saved = open(st).read()
    check(r.returncode == 0 and '@2 consent("bob", "ads");' in saved and '@3' not in saved,
          '--state: the time-point without `;` is not saved')

sys.exit(0 if ok else 1)
