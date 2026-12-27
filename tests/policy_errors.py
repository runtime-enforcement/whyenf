#!/usr/bin/env python3
"""A refused policy is refused with the reason: the part that is wrong (the signature, the formula's
text, the formula against the signature, whether EnfFlash finds a way to enforce it), and "not in the verified fragment" only for
a policy that EnfFlash can enforce but that is outside it. Exit code 1, nothing on stdout. Only the texts: which policies are
refused is the compiler's (tests/reference.py sweep). Run from the repository root, after building
enfflash with EFC_LEAN."""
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

ok = True
def check(cond, what):
    global ok
    print('ok  ' if cond else 'FAIL', what)
    ok &= cond

with tempfile.TemporaryDirectory() as d:
    def w(name, text):
        open(f'{d}/{name}', 'w').write(text); return f'{d}/{name}'
    sig = w('s.sig', 'A(x:int)\nB(x:int)+\nC(x:int)-\n')
    log = w('l.log', '@0 A(1);\n')
    def refused(formula, msg, what, s=sig, extra=()):
        r = subprocess.run([ENGINE, '--formula', w('f.mfotl', formula), '--sig', s, '--log', log, *extra],
                           capture_output=True, text=True, timeout=300)
        lines = r.stderr.strip().splitlines() or ['']
        # the message alone: no warning before it (--unverified warns only when it runs a program)
        check(r.returncode == 1 and r.stdout == '' and lines == ['[enfflash] ' + msg], f'{what} | {lines[-1][:110]}')
    refused('ALWAYS (FORALL x. A(x) IMPLIES B(x)', 'the formula cannot be read: syntax error at the end of the formula: expected )',
            'a missing parenthesis')
    refused('ALWAYS (FORALL x. A(x) IMPLIES B(x)))', 'the formula cannot be read: syntax error at «)»: expected the end',
            'a parenthesis too many: the token is named')
    refused('ALWAYS (FORALL x. A(x) IMPLIES B(x))', "the signature cannot be read: expected ',' or ')'", 'a signature that cannot be read',
            s=w('bad.sig', 'A(x:int\n'))
    refused('ALWAYS (FORALL x. A(x) IMPLIES D(x))', 'the formula does not fit the signature: D is not declared in the signature',
            'an event not declared')
    refused('ALWAYS (FORALL x. A(x) IMPLIES B(x, x))',
            'the formula does not fit the signature: B is applied to another number of arguments than the 1 that the signature declares',
            'another number of arguments')
    refused('ALWAYS (FORALL x. A(x) IMPLIES B("a"))', 'the formula does not fit the signature: type clash: found string, expected int',
            'another type')
    refused('ALWAYS (FORALL x. A(x) IMPLIES B(y) AND B(z))', 'the formula is not closed: the variables y, z are not bound by a quantifier',
            'free variables, named')
    no = ('EnfFlash cannot enforce the policy: it finds no way to make it hold by causing and suppressing only the events '
          'that the signature marks with + and -')
    refused('ALWAYS (FORALL x. A(x) IMPLIES NOT A(x))', no, 'EnfFlash cannot enforce it')
    refused('ALWAYS (FORALL x. A(x) IMPLIES NOT A(x))', no, 'EnfFlash cannot enforce it, with --unverified too', extra=('--unverified',))
    # EnfFlash can enforce it, outside the fragment: the fragment's reason, as before
    sf, ss = seven(d)
    r = subprocess.run([ENGINE, '--core', '--formula', sf, '--sig', ss, '--log', log], capture_output=True, text=True, timeout=300)
    check(r.returncode == 1 and 'the policy is not in the verified fragment (' in r.stderr, 'outside the fragment: said so, with the reason')

sys.exit(0 if ok else 1)
