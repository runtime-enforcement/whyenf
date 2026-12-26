#!/usr/bin/env python3
"""Files of the command line that cannot be read: a missing file, a folder and a file that is not UTF-8, for --formula,
--sig, --func, --program and --log. The tool says `[enfflash] cannot read 'P': …` on stderr, as its only line, prints
nothing on stdout and exits with 1; it never panics. A log that is not UTF-8 is a log error at its line, as any bad
line of a log. --state: a folder or a file that is not a state file is refused with exit code 2 and left as it is,
and a missing one is a new state. Run from the repository root, after building enfflash with EFC_LEAN."""
import os, subprocess, sys, tempfile
ENGINE = './enfflash/target/release/enfflash'
ok, bad = 0, []

def check(name, good, detail=''):
    global ok
    if good: ok += 1
    else: bad.append((name, detail))

with tempfile.TemporaryDirectory() as d:
    files = {'f.mfotl': 'ALWAYS (A(1) IMPLIES B(1))\n', 's.sig': 'A(x:int)\nB(x:int)+\n', 'l.log': '@0 A(1);\n'}
    for n, t in files.items(): open(f'{d}/{n}', 'w').write(t)
    os.mkdir(f'{d}/dir')
    open(f'{d}/bad', 'wb').write(b'\xff\xfe not UTF-8\n')
    F = ['--formula', f'{d}/f.mfotl', '--sig', f'{d}/s.sig']
    opts = {'--formula': lambda p: ['--formula', p, '--sig', f'{d}/s.sig'],
            '--sig': lambda p: ['--formula', f'{d}/f.mfotl', '--sig', p],
            '--func': lambda p: F + ['--func', p],
            '--program': lambda p: ['--program', p],
            '--log': lambda p: F + ['--log', p]}
    whys = {'missing': (f'{d}/missing', 'No such file or directory'), 'a folder': (f'{d}/dir', 'Is a directory'),
            'not UTF-8': (f'{d}/bad', 'stream did not contain valid UTF-8')}
    for o, args in opts.items():
        for k, (p, why) in whys.items():
            r = subprocess.run([ENGINE] + args(p), input='', capture_output=True, text=True, timeout=300)
            if o == '--log' and k == 'not UTF-8':
                want = f'[enfflash] log error, line 1: {why}\n'
            else:
                want = f"[enfflash] cannot read '{p}': {why}"
            check(f'{o}, {k}', r.returncode == 1 and r.stdout == '' and r.stderr.startswith(want)
                  and r.stderr.count('\n') == 1 and 'panic' not in r.stderr, r.stderr[:300])
    # --state
    for k, p, why in (('a folder', f'{d}/dir', 'cannot read the state file'), ('not a state file', f'{d}/bad', 'is damaged')):
        before = open(p, 'rb').read() if os.path.isfile(p) else None
        r = subprocess.run([ENGINE] + F + ['--state', p], input='@0 A(1);\n', capture_output=True, text=True, timeout=300)
        check(f'--state, {k}', r.returncode == 2 and r.stdout == '' and why in r.stderr and 'panic' not in r.stderr
              and (before is None or open(p, 'rb').read() == before), r.stderr[:300])
    r = subprocess.run([ENGINE] + F + ['--state', f'{d}/new'], input='@0 A(1);\n', capture_output=True, text=True,
                       timeout=300)
    check('--state, missing: a new state', r.returncode == 0 and os.path.isfile(f'{d}/new'), r.stderr[:300])

print(f'{ok} passed, {len(bad)} failed')
for n, why in bad: print('FAIL', n, why)
sys.exit(1 if bad else 0)
