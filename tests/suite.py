#!/usr/bin/env python3
"""Run the tests of config.json from the root of the repository."""
import difflib, json, os, shutil, subprocess, sys, tempfile
ok, bad, E = 0, [], 'examples/tests/'
with tempfile.TemporaryDirectory() as d:
    for c in json.load(open('tests/config.json')):
        cmd = ['./_build/default/bin/enfflash.exe', '-sig', E+c['sig'], '-formula', E+c['formula'], '-log', E+c['log']]
        if 'func' in c: cmd += ['-func', E+c['func']]
        if c.get('label_option'): cmd += ['-label']
        if 'state' in c:
            shutil.copy(E+c['state'], d+'/state'); cmd += ['-state', d+'/state']
        r = subprocess.run(cmd+c.get('options', []), capture_output=True, text=True, timeout=60)
        exp = open(E+c['output']).read().strip()
        if r.stdout.strip() == exp and (r.returncode == 0) == c.get('success', True): ok += 1
        else:
            bad.append(c['label'])
            if '-v' in sys.argv:
                print('###', c['label'], *list(difflib.unified_diff(exp.split('\n'), r.stdout.strip().split('\n'), lineterm='', n=1))[:15], r.stderr[:300], sep='\n')
print(f'{ok} passed, failed: {bad}')
sys.exit(bool(bad))
