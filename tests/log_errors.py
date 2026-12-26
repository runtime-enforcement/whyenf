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
    # the state is that of the run without the last time-point (the same bytes)
    st2 = d + '/s2'
    run(FIRST, '--state', st2)
    run('@2 consent("bob", "ads");\n', '--state', st2)
    check(r.returncode == 0 and open(st, 'rb').read() == open(st2, 'rb').read(),
          '--state: the time-point without `;` is not saved')

# 5. events that the theorem does not cover: a declared event with another number of arguments
# (used by the policy or not), and a name that the program uses inside; an unknown name is passed on
import hashlib
with tempfile.TemporaryDirectory() as d:
    open(d + '/s.sig', 'w').write('A(x:int)+-\nB(x:int)+-\nC(x:int)+-\n')
    open(d + '/f.mfotl', 'w').write('ALWAYS (FORALL x. C(x) IMPLIES (ONCE A(x)))\n')
    open(d + '/g.mfotl', 'w').write('LET P(x) = A(x) OR B(x) IN ALWAYS (FORALL x. C(x) IMPLIES (P(x) AND NEXT A(x)))\n')
    def run_abc(log, formula='f.mfotl', *extra):
        open(d + '/l.log', 'w').write(log)
        return subprocess.run([ENGINE, '--sig', d + '/s.sig', '--formula', d + '/' + formula, '--log', d + '/l.log', *extra],
                              capture_output=True, text=True, timeout=120)
    A1 = '[Enforcer] @0 OK.\n'
    r = run_abc('@0 A(1);\n@1 C(1,2);\n')
    log_error(r, 2, 'the event C has 2 argument(s), but the signature declares 1', 'C(1,2)')
    check(r.stdout == A1, 'C(1,2): the earlier output stays')
    r = run_abc('@1 C();\n')
    log_error(r, 1, 'the event C has 0 argument(s), but the signature declares 1', 'C()')
    r = run_abc('@1 B(1,2);\n')
    log_error(r, 1, 'the event B has 2 argument(s), but the signature declares 1', 'B(1,2), B not in the policy')
    r = run_abc('@0 A(1);\n@1 Exists1(1);\n')
    log_error(r, 2, 'Exists1 is not an event of the signature, but a name that the program uses inside', 'Exists1(1)')
    check(r.stdout == A1, 'Exists1(1): the earlier output stays')
    for ev in ['P(1)', 'Sup_Exists0(1)', 'Exists0_neg(1)']:
        r = run_abc(f'@1 {ev};\n', 'g.mfotl')
        log_error(r, 1, f'{ev[:ev.index("(")]} is not an event of the signature, but a name that the program uses inside', ev)
    r = run_abc('@1 D(1, 2) Cau_A(1);\n@2 C(1);\n')
    check(r.returncode == 0 and r.stderr == '' and 'Suppress:\nC(1)' in r.stdout, 'unknown names: passed on, as before')
    r = run_abc('@1 A(1) tp(5) ts(5);\n@2 tick();\n@3 C(1);\n')
    check(r.returncode == 0 and r.stderr == '' and '@3 OK.' in r.stdout, 'tp, ts, tick: as before')
    # the built-in names: tp and ts with one argument, tick with none, _tp never; whether the program
    # reads them or not
    open(d + '/t.mfotl', 'w').write('ALWAYS (FORALL x, t. (C(x) AND ts(t)) IMPLIES t >= 5)\n')
    for f in ['f.mfotl', 't.mfotl']:
        for ev, n, k in [('ts(1,2)', 2, 1), ('ts()', 0, 1), ('tp()', 0, 1), ('tp(1,2)', 2, 1), ('tick(1)', 1, 0)]:
            r = run_abc(f'@0 A(1);\n@1 {ev};\n', f)
            log_error(r, 2, f'the event {ev[:ev.index("(")]} has {n} argument(s), but the signature declares {k}', f'{ev} ({f})')
        r = run_abc('@0 A(1);\n@1 _tp(7);\n', f)
        log_error(r, 2, '_tp is not an event of the signature, but a name that the program uses inside', f'_tp(7) ({f})')
    # a state file whose state the program cannot have (a row A(9,9) of ONCE A(x), with a good checksum)
    # is refused (exit code 2) and left as it is
    st = d + '/st'
    r = run_abc('@0 A(9);\n', 'f.mfotl', '--state', st)
    good = open(st, 'rb').read()
    check(r.returncode == 0 and good.startswith(b'enfflash-core-state 2\n'), '--state: written')
    head, rest = good.split(b'\nstate ', 1)
    n, rest = rest.split(b'\n', 1)
    state = rest[:int(n)]
    # rows are written as their number of cells, then the cells: a 1 before a cell becomes a 2
    k = state.find(b'\x01\x00\x12')                         # one cell: the integer 9 (zigzag 18)
    forged = state[:k] + b'\x02\x00\x12\x00\x12' + state[k + 3:]
    body = head + b'\nstate ' + str(len(forged)).encode() + b'\n' + forged + b'\n'
    bad = body + b'checksum ' + hashlib.sha256(body).hexdigest().encode() + b'\n'
    open(st, 'wb').write(bad)
    r = run_abc('@1 A(1);\n', 'f.mfotl', '--state', st)
    check(k >= 0 and r.returncode == 2 and 'holds a state that this policy cannot have' in r.stderr and open(st, 'rb').read() == bad,
          '--state: a saved row A(9,9) is refused, the file left as it is')

# One step at a time: B(2) is due at time 4, and the division by zero comes at time 9, in the same
# entry. The time-points of an entry are printed only once it has succeeded: those of the entry at 1
# are printed, nothing of the entry at 9 (the inserted one at 4 included).
with tempfile.TemporaryDirectory() as d:
    open(d + '/j.sig', 'w').write('A(x:int, y:int)\nB(x:int)+\nC(x:int)+\n')
    open(d + '/j.mfotl', 'w').write('ALWAYS (FORALL x, y. A(x,y) IMPLIES (EVENTUALLY[0,3] B(y)) AND C(x / y))\n')
    open(d + '/j.log', 'w').write('@1 A(6,2);\n@9 A(7,0);\n')
    r = subprocess.run([ENGINE, '--sig', d + '/j.sig', '--formula', d + '/j.mfotl', '--log', d + '/j.log'],
                       capture_output=True, text=True, timeout=120)
    check(r.returncode != 0 and '@1 reactively commands' in r.stdout and '@4' not in r.stdout
          and 'division by zero' in r.stderr,
          'a stop in a later step of an entry prints nothing of that entry (not the proactive step at 4)')

sys.exit(0 if ok else 1)
