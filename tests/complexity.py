#!/usr/bin/env python3
"""`enfflash --complexity`, from the root of the repository: it prints what `efc complexity` prints
(an estimate, not proved), also for a policy outside the verified fragment, and reads no log."""
import os, subprocess, sys, tempfile
ENGINE = './enfflash/target/release/enfflash'
EFC = 'lean/compiler/.lake/build/bin/efc'
Q, G = 'examples/quickstart/', 'examples/paper_gdpr/minitwit_gdpr/'
I, F = 'tests/benchmarks/ic/enfguard/', 'tests/benchmarks/fun/enfflash/'
ENV = dict(os.environ, PATH='/usr/bin:' + os.environ['PATH'])
ok = True

def seven(d):
    """A policy outside the verified fragment: it reads 7 parts of the future (the tool's compiler handles at most 6)."""
    parts = ' OR '.join(f'(p() SINCE (h({i}) AND EVENTUALLY[0,{i}] h({i})))' for i in range(1, 8))
    f, s = f'{d}/seven.mfotl', f'{d}/seven.sig'
    open(f, 'w').write(f'ALWAYS (({parts}) IMPLIES q())\n'); open(s, 'w').write('p()\nh(x:int)\nq()+\n')
    return f, s
TMP = tempfile.TemporaryDirectory(); SF, SS = seven(TMP.name)

def check(cond, what):
    global ok
    ok &= bool(cond)
    print('ok  ' if cond else 'FAIL', what)

def tool(*args): return subprocess.run([ENGINE, *args], capture_output=True, text=True, timeout=600, env=ENV)

for f, sig, py, fix, what in [
        (Q + 'consent.mfotl', Q + 'consent.sig', None, False, 'consent'),
        (Q + 'access.mfotl', Q + 'access.sig', Q + 'access.py', False, 'access, with Python'),
        (F + 'formulae/consent.mfotl', F + 'signature.sig', F + 'functions.py', False, 'fun/consent, with Python'),
        (I + 'formulae/logging_behavior__exe.mfotl', I + 'signature.sig', None, False,
         'logging_behavior__exe (enfguard)'),
        (SF, SS, None, False, 'a policy that reads 7 parts of the future, outside the verified fragment'),
        (G + 'minitwit_gdpr.mfotl', G + 'minitwit_gdpr.sig', G + 'gdpr.py', True, 'minitwit_gdpr, --fix-since')]:
    e = subprocess.run([EFC, 'complexity', f, sig] + ([py] if py else []), capture_output=True, text=True, timeout=600,
                       env=dict(ENV, **({'EFC_FIX_SINCE': '1'} if fix else {})))
    r = tool('--complexity', '--formula', f, '--sig', sig, *(['--func', py] if py else []), *(['--fix-since'] if fix else []))
    check(e.returncode == 0 and r.returncode == 0 and r.stdout == e.stdout and r.stdout, f'{what}: as efc complexity')

r = tool('--complexity', '--formula', Q + 'consent.sig', '--sig', Q + 'consent.sig')
check(r.returncode == 1 and r.stdout == '' and r.stderr.startswith('[enfflash] '), 'a syntax error: a message, exit code 1')
r = tool('--complexity', '--formula', Q + 'consent.mfotl', '--sig', Q + 'consent.sig', '--log', Q + 'consent.log')
check(r.returncode != 0 and r.stdout == '' and '--log' in r.stderr, '--log with --complexity: refused')
sys.exit(0 if ok else 1)
