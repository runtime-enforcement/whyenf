#!/usr/bin/env python3
"""Outside the verified fragment, `enfflash --core --formula` refuses the policy (exit code 1, nothing
on stdout, the reason on stderr); with --unverified it runs the unverified program after a warning.
Run from the repository root, after building enfflash with EFC_LEAN."""
import subprocess, sys, tempfile
ENGINE = './enfflash/target/release/enfflash'
F = 'eval/enforcement/benchmarks/ic/enfguard/formulae/logging_behavior__exe.mfotl'   # not in the fragment
SIG = 'eval/enforcement/benchmarks/ic/enfguard/signature.sig'
IN = ('examples/tests/53_revoke_consent.mfotl', 'examples/tests/consent.sig')        # in the fragment

def run(formula, sig, log, *opts):
    return subprocess.run([ENGINE, '--core', '--formula', formula, '--sig', sig, '--log', log, *opts],
                          capture_output=True, text=True, timeout=300)

ok = True
def check(cond, what):
    global ok
    print('ok  ' if cond else 'FAIL', what)
    ok &= cond

with tempfile.NamedTemporaryFile('w', suffix='.log') as log:
    log.write('@0 ;\n'); log.flush()
    r = run(F, SIG, log.name)
    check(r.returncode == 1, 'outside the fragment: exit code 1')
    check(r.stdout == '', 'outside the fragment: nothing on stdout')
    check('not in the verified fragment' in r.stderr and 'refused' in r.stderr, 'outside the fragment: the reason on stderr')
    r = run(F, SIG, log.name, '--unverified')
    check(r.returncode == 0 and '[Enforcer]' in r.stdout, '--unverified: it runs')
    check('warning: not in the verified fragment' in r.stderr and 'no theorem covers' in r.stderr, '--unverified: the warning')
    # As written, CNT counts all values of y; y must not vanish by simplifying before the check of the variables
    r = run('examples/tests/95_simplify_agg.mfotl', 'examples/tests/simplify.sig', 'examples/tests/simplify.log')
    check(r.returncode == 1 and r.stdout == '' and 'not enforceable' in r.stderr, 'a variable without a guard, in a part of an aggregation that is redundant: refused')
    r = run(*IN, log.name)
    check(r.returncode == 0 and '[Enforcer]' in r.stdout and 'warning' not in r.stderr, 'in the fragment: it runs, no warning')
sys.exit(0 if ok else 1)
