#!/usr/bin/env python3
"""Print the formulas of the repository and the benchmarks, each with its signature and
functions if they are known: `formula<TAB>sig<TAB>func` (empty fields if not)."""
import glob, json, os, subprocess
root = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
fs = subprocess.run(['find', root, os.path.expanduser('~/Git/whyenf/eval/enforcement/benchmarks'),
                     '-name', '*.mfotl', '-not', '-path', '*/_build/*', '-not', '-path', '*/.lake/*'],
                    capture_output=True, text=True).stdout.split()
tests = {}
for c in json.load(open(os.path.join(root, 'tests/config.json'))):
    E = os.path.join(root, 'examples/tests/')
    tests.setdefault(E + c['formula'], (E + c['sig'], E + c['func'] if 'func' in c else ''))
for f in sorted(set(fs)):
    d = os.path.dirname(f)
    if f in tests: sig, fn = tests[f]
    elif os.path.basename(d) == 'formulae' and os.path.exists(os.path.join(d, '..', 'signature.sig')):
        p = os.path.normpath(os.path.join(d, '..'))
        sig = p + '/signature.sig'
        fn = p + '/functions.py' if os.path.exists(p + '/functions.py') else ''
    else:
        same = f[:-6] + '.sig'
        sigs = ([same] if os.path.exists(same) else []) + sorted(glob.glob(d + '/*.sig'))
        sig, fn = '', ''
        # the first signature with which the OCaml compiler types the formula
        for c in sigs:
            r = subprocess.run([os.path.join(root, '_build/default/bin/enfflash.exe'), '-sig', c, '-formula', f],
                               env=dict(os.environ, ENFFLASH_DUMP='typed'), capture_output=True, text=True)
            if r.returncode == 0 and r.stdout.startswith('('):
                sig = c
                break
        if not sig and sigs: sig = sigs[0]
    print(f'{f}\t{sig}\t{fn}')
