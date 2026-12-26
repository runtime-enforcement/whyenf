#!/usr/bin/env python3
"""The latency markers (as eval/enforcement/replayer.py at the tag before-cleanup writes them): a
line `> text <` between two entries is not an entry; the tool answers it on stdout, after the
output of the entries before it, with `> text E T C S I MS <`: since the last marker, the events
read (`tick()` alone not counted), the time-points read, the events caused and suppressed, the
time-points inserted, then the time in milliseconds. And a closed stdout ends the tool quietly
(SIGPIPE), with or without Python.
Run from the repository root, after building enfflash with EFC_LEAN."""
import re, subprocess, sys, tempfile, time
ENGINE = './enfflash/target/release/enfflash'
X = 'examples/extensions/'

ok = True
def check(cond, what):
    global ok
    print('ok  ' if cond else 'FAIL', what)
    ok &= cond

with tempfile.TemporaryDirectory() as d:
    py = f'{d}/f.py'
    open(py, 'w').write('def foo(x):\n    return x + 41\n')
    cmd = [ENGINE, '--core', '--formula', X + 'functions.mfotl', '--sig', X + 'functions.sig', '--func', py]
    log = '@0 A(1,2);\n> LATENCY 0 0 <\n@1 tick();\n> LATENCY 1 1 <\n@3 A(5,6) C(1);\n> LATENCY 2 3 <\n> again <\n'
    before = int(1000 * time.time())
    r = subprocess.run(cmd, input=log, capture_output=True, text=True, timeout=300)
    after = int(1000 * time.time())
    lines = r.stdout.splitlines()
    marks = [l for l in lines if l.startswith('>')]
    nums = [l.split()[-7:-1] for l in marks]
    check(r.returncode == 0 and len(marks) == 4, 'four markers, four answers')
    check([m.rsplit(' ', 7)[0] for m in marks] == ['> LATENCY 0 0', '> LATENCY 1 1', '> LATENCY 2 3', '> again'],
          'each answer begins with the text of its marker')
    check([n[:5] for n in nums] == [['1', '1', '0', '0', '0'], ['0', '1', '0', '0', '0'], ['2', '1', '1', '0', '0'],
                                    ['0', '0', '0', '0', '0']],
          'events (tick() alone not counted), time-points, caused, suppressed, inserted since the last marker')
    check(all(before <= int(n[5]) <= after for n in nums), 'the time in milliseconds')
    # after the output of the entries before it: B(56) at @3 comes before the third answer
    check(lines.index('B(56)') < lines.index(marks[2]), 'an answer comes after the reaction to the entry before it')
    r2 = subprocess.run(cmd, input=log.replace('> LATENCY 0 0 <\n', '').replace('> LATENCY 1 1 <\n', '')
                        .replace('> LATENCY 2 3 <\n', '').replace('> again <\n', ''), capture_output=True, text=True, timeout=300)
    check([l for l in lines if not l.startswith('>')] == r2.stdout.splitlines(), 'without the markers, the same output')
    r = subprocess.run(cmd, input='@0 A(1,\n> x <\n2);\n', capture_output=True, text=True, timeout=300)
    check(r.returncode == 1 and 'log error' in r.stderr, 'a marker inside an entry is part of the entry (here: a log error)')
    # a closed stdout: the tool ends by SIGPIPE, without a panic
    big = f'{d}/big.log'
    with open(big, 'w') as f:
        for i in range(200000): f.write(f'@{i} A({i},{i+1});\n')
    for what, c in [('with Python', cmd), ('without Python', [ENGINE, '--core', '--formula', 'examples/tests/53_revoke_consent.mfotl',
                                                             '--sig', 'examples/tests/consent.sig'])]:
        p = subprocess.Popen(c + ['--log', big], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        p.stdout.readline(); p.stdout.close()
        err = p.stderr.read(); p.wait(timeout=300)
        check(p.returncode == -13 and 'panic' not in err and 'Broken pipe' not in err, f'a closed stdout ends the tool quietly ({what})')

sys.exit(0 if ok else 1)
