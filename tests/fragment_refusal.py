#!/usr/bin/env python3
"""Outside the verified fragment, `enfflash --core --formula` refuses the policy (exit code 1, nothing
on stdout, the reason on stderr); with --unverified it runs the unverified program after a warning.
Run from the repository root, after building enfflash with EFC_LEAN."""
import subprocess, sys, tempfile
ENGINE = './enfflash/target/release/enfflash'

def seven(d, foo=False):
    """A policy outside the verified fragment that the tool can run with --unverified: it reads 7 parts of the future
    (the tool's compiler handles at most 6). With `foo`, it calls the function foo."""
    parts = ' OR '.join(f'(p() SINCE (h({i}) AND EVENTUALLY[0,{i}] h({i})))' for i in range(1, 8))
    f, s = f'{d}/seven.mfotl', f'{d}/seven.sig'
    open(f, 'w').write(f'ALWAYS (FORALL x. (h(x) AND ({parts})) IMPLIES q(foo(x)))\n' if foo else f'ALWAYS (({parts}) IMPLIES q())\n')
    open(s, 'w').write('p()\nh(x:int)\nq(x:int)+\nfun foo(x:int) : int\n' if foo else 'p()\nh(x:int)\nq()+\n')
    return f, s
IN = ('examples/tests/53_revoke_consent.mfotl', 'examples/tests/consent.sig')        # in the fragment

def run(formula, sig, log, *opts):
    return subprocess.run([ENGINE, '--core', '--formula', formula, '--sig', sig, '--log', log, *opts],
                          capture_output=True, text=True, timeout=300)

ok = True
def check(cond, what):
    global ok
    print('ok  ' if cond else 'FAIL', what)
    ok &= cond

with tempfile.NamedTemporaryFile('w', suffix='.log') as log, tempfile.TemporaryDirectory() as sd:
    log.write('@0 ;\n'); log.flush()
    F, SIG = seven(sd)   # not in the fragment
    r = run(F, SIG, log.name)
    check(r.returncode == 1, 'outside the fragment: exit code 1')
    check(r.stdout == '', 'outside the fragment: nothing on stdout')
    check('not in the verified fragment' in r.stderr and 'refused' in r.stderr, 'outside the fragment: the reason on stderr')
    r = run(F, SIG, log.name, '--unverified')
    check(r.returncode == 0 and '[Enforcer]' in r.stdout, '--unverified: it runs')
    check('warning: not in the verified fragment' in r.stderr and 'no theorem covers' in r.stderr, '--unverified: the warning')
    # As written, CNT counts all values of y; y must not vanish by simplifying before the check of the variables
    r = run('examples/tests/95_simplify_agg.mfotl', 'examples/tests/simplify.sig', 'examples/tests/simplify.log')
    check(r.returncode == 1 and r.stdout == '' and 'EnfFlash cannot enforce the policy' in r.stderr, 'a variable without a guard, in a part of an aggregation that is redundant: refused')
    r = run(*IN, log.name)
    check(r.returncode == 0 and '[Enforcer]' in r.stdout and 'warning' not in r.stderr, 'in the fragment: it runs, no warning')
    # in the fragment through the compiler's second attempt (the policy without the future inside LET and past operators)
    for f, s in [('tests/benchmarks/ic/enfguard/formulae/logging_behavior__exe.mfotl', 'tests/benchmarks/ic/enfguard/signature.sig'),
                 ('tests/benchmarks/nokia/whyenf/formulae/script1.mfotl', 'tests/benchmarks/nokia/whyenf/signature.sig')]:
        r = run(f, s, log.name)
        check(r.returncode == 0 and '[Enforcer]' in r.stdout and 'warning' not in r.stderr,
              f'{f.split("/")[-1]}: in the fragment by the second attempt, it runs without --unverified and without a warning')

# A function that the program calls, or a Python aggregation that it uses, must be defined in the
# Python file, with the signature's number of parameters: otherwise the policy is refused before
# any output (exit code 1, the function and the file named), with --unverified too.
X, T = 'examples/extensions/', 'examples/tests/'
with tempfile.TemporaryDirectory() as d:
    def w(name, text):
        open(f'{d}/{name}', 'w').write(text); return f'{d}/{name}'
    log = w('a.log', '@3 A(5,6);\n')
    nofoo = w('nofoo.py', 'def C(x):\n    return 1\n')
    foo2 = w('foo2.py', 'def foo(x, y):\n    return 42\n')
    fooy = w('fooy.py', 'def foo(y):\n    return y + 41\n')
    def fun(*opts, formula=X + 'functions.mfotl', sig=X + 'functions.sig', log=log):
        return run(formula, sig, log, *opts)
    def refused(r, msg, what):
        check(r.returncode == 1 and r.stdout == '' and msg in r.stderr and 'panicked' not in r.stderr, what)
    r = fun('--func', X + 'functions.py')
    check(r.returncode == 0 and 'B(52)' in r.stdout, 'foo defined: it runs (B(52))')
    for u in [(), ('--unverified',)]:
        tag = ' --unverified' if u else ''
        refused(fun(*u), '[enfflash] the function foo is declared in the signature, but no Python file was given (--func)',
                'foo, no Python file: refused' + tag)
        refused(fun('--func', nofoo, *u),
                f"[enfflash] the function foo is declared in the signature but not defined in the Python file '{nofoo}'",
                'foo not in the Python file: refused, the file named' + tag)
        refused(fun('--func', foo2, *u),
                f"[enfflash] the function foo has 2 parameter(s) in the Python file '{foo2}', but the signature declares 1",
                'foo with 2 parameters: refused' + tag)
    r = fun('--func', fooy)
    check(r.returncode == 0 and 'B(56)' in r.stdout, 'foo with its own name for the parameter: it runs (B(56))')
    r = fun(formula=w('nouse.mfotl', 'ALWAYS (FORALL x, y. A(x,y) IMPLIES B(x))\n'))
    check(r.returncode == 0 and 'B(5)' in r.stdout, 'foo declared but not called, no Python file: it runs')
    other = w('other.py', 'def other(rows):\n    return rows\n')
    A = (T + '83_afun_result_order.mfotl', T + 'afun_order.sig', T + 'afun_order.log')
    refused(run(*A), 'the aggregation function capitalised is declared in the signature, but no Python file was given (--func)',
            'Python aggregation, no Python file: refused')
    refused(run(*A, '--func', other), f"the aggregation function capitalised is declared in the signature but not defined in the Python file '{other}'",
            'Python aggregation not in the Python file: refused')
    r = run(*A, '--func', T + 'afun_order.py')
    check(r.returncode == 0 and 'mention(' in r.stdout, 'Python aggregation defined: it runs')
    # outside the fragment, with --unverified: the unverified program is checked too
    nf, nsig = seven(d, foo=True)
    nlog = w('n.log', '@1 h(1);\n@2 h(1);\n')
    nfoo = w('nfoo.py', 'def foo(x):\n    return x + 1\n')
    r = run(nf, nsig, nlog, '--unverified', '--func', nfoo)
    check(r.returncode == 0 and 'not in the verified fragment' in r.stderr and '[Enforcer] @2' in r.stdout, 'outside the fragment, foo defined: --unverified runs it')
    r = run(nf, nsig, nlog, '--unverified', '--func', nofoo)
    check(r.returncode == 1 and r.stdout == '' and f"the function foo is declared in the signature but not defined in the Python file '{nofoo}'" in r.stderr,
          'outside the fragment, foo not in the Python file: refused with --unverified')
    # a built-in name cannot be declared again, so every built-in that a program calls has a definition
    r = run(w('b.mfotl', 'ALWAYS (FORALL x. A(x) IMPLIES B(add(x,x,x)))\n'), w('b.sig', 'fun add(x:int, y:int, z:int) : int\nA(x:int)\nB(x:int)+\n'), log)
    check(r.returncode == 1 and 'duplicate entry add' in r.stderr, 'a built-in declared again: refused')

# Integer constants: all of i64 (the engine's integers), refused beyond
with tempfile.TemporaryDirectory() as d:
    open(d + '/a.sig', 'w').write('A(x:int)+-\n')
    for c, v in [('2147483648', '2147483648'), ('-2147483649', '-2147483649'),
                 ('9223372036854775807', '9223372036854775807'), ('-9223372036854775807 - 1', '-9223372036854775808')]:
        open(d + '/f.mfotl', 'w').write(f'ALWAYS (FORALL x. A(x) IMPLIES NOT (x = {c}))\n')
        open(d + '/l.log', 'w').write(f'@1 A({v});\n@2 A(5);\n')
        r = run(d + '/f.mfotl', d + '/a.sig', d + '/l.log')
        check(r.returncode == 0 and f'Suppress:\nA({v})' in r.stdout and '@2 OK.' in r.stdout, f'the constant {c}: accepted')
    for c in ['9223372036854775808', '-9223372036854775809']:
        open(d + '/f.mfotl', 'w').write(f'ALWAYS (FORALL x. A(x) IMPLIES NOT (x = {c}))\n')
        # verified: `compileToWith` refuses it (Pol.lean, `val`), naming the literal (a leading `-` is an operator);
        # --unverified: the encoder refuses it (Encode.lean)
        r = run(d + '/f.mfotl', d + '/a.sig', d + '/l.log')
        check(r.returncode == 1 and r.stdout == '' and 'not in the verified fragment' in r.stderr
              and f'the integer {c.lstrip("-")} is beyond 64 bits' in r.stderr, f'the constant {c}: refused')
        r = run(d + '/f.mfotl', d + '/a.sig', d + '/l.log', '--unverified')
        check(r.returncode == 1 and r.stdout == '' and 'an integer constant is too large' in r.stderr,
              f'the constant {c}: refused with --unverified too (the engine cannot hold it)')
sys.exit(0 if ok else 1)
