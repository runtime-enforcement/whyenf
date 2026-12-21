#!/usr/bin/env python3
"""Compare the verified engine given its program as objects by the compiler in Lean
(--core --formula, a build with EFC_LEAN) with the default engine on the .ef that the
OCaml compiler writes, on the tests of config.json."""
import json, os, subprocess, tempfile
ENGINE = './enfflash/target/release/enfflash'; E = 'examples/tests/'
def run(args, log):
    r = subprocess.run([ENGINE, *args, '--log', log, '--json'], capture_output=True, text=True, timeout=60)
    ev = lambda xs: sorted(json.dumps(x, sort_keys=True) for x in xs or [])
    return r, [(o['ts'], o.get('proactive', False), ev(o.get('cause')), ev(o.get('suppress'))) for o in
               (json.loads(l) for l in r.stdout.splitlines() if l.startswith('{'))]
n, bad, skipped = 0, [], 0
with tempfile.TemporaryDirectory() as d:
    for c in json.load(open('tests/config.json')):
        if 'state' in c or not c.get('success', True): continue
        opts = c.get('options', [])
        if any(o not in ('-fix-since',) for o in opts): skipped += 1; continue
        ef = d+'/p.ef'
        if os.path.exists(ef): os.remove(ef)
        cmd = ['./_build/default/bin/enfflash.exe', '-sig', E+c['sig'], '-formula', E+c['formula'], '-no-run', '-output', ef]
        func = ['-func', E+c['func']] if 'func' in c else []
        subprocess.run(cmd+func+opts, capture_output=True)
        if not os.path.exists(ef): continue
        objs = ['--core', '--formula', E+c['formula'], '--sig', E+c['sig']] + (['--func', E+c['func']] if func else []) \
            + (['--fix-since'] if '-fix-since' in opts else [])
        (r, a), (s, b) = run(['--program', ef], E+c['log']), run(objs, E+c['log'])
        if s.returncode or a != b:
            bad.append(c['label']); print('###', c['label'], s.stderr[-300:], [x for x in zip(a, b) if x[0] != x[1]][:2])
        else: n += 1
print(n, 'agree;', len(bad), 'differ:', bad, ';', skipped, 'skipped (options)')
