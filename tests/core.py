#!/usr/bin/env python3
"""Compare the verified engine (--core) with the default one on the tests of config.json."""
import collections, json, os, subprocess, tempfile
ENGINE = './enfflash/target/release/enfflash'; E = 'examples/tests/'
def run(ef, log, *opts):
    r = subprocess.run([ENGINE, '--program', ef, '--log', log, '--json', *opts], capture_output=True, text=True, timeout=60)
    ev = lambda xs: sorted(json.dumps(x, sort_keys=True) for x in xs or [])
    return r, [(o['ts'], o.get('proactive', False), ev(o.get('cause')), ev(o.get('suppress'))) for o in
               (json.loads(l) for l in r.stdout.splitlines() if l.startswith('{'))]
n, bad, unsupported = 0, [], collections.Counter()
with tempfile.TemporaryDirectory() as d:
    for c in json.load(open('tests/config.json')):
        if 'state' in c or not c.get('success', True): continue
        ef = d+'/p.ef'
        if os.path.exists(ef): os.remove(ef)
        cmd = ['./_build/default/bin/enfflash.exe', '-sig', E+c['sig'], '-formula', E+c['formula'], '-no-run', '-output', ef]
        subprocess.run(cmd+(['-func', E+c['func']] if 'func' in c else [])+c.get('options', []), capture_output=True)
        if not os.path.exists(ef): continue
        (r, a), (s, b) = run(ef, E+c['log']), run(ef, E+c['log'], '--core')
        if s.returncode == 3: unsupported[s.stderr.strip().split('program: ')[-1]] += 1; print(c['label'], s.stderr.strip().split('program: ')[-1])
        elif s.returncode or a != b:
            bad.append(c['label']); print('###', c['label'], s.stderr[-300:], [x for x in zip(a, b) if x[0] != x[1]][:2])
        else: n += 1
print(n, 'agree;', len(bad), 'differ:', bad, ';', sum(unsupported.values()), 'unsupported')
