#!/usr/bin/env python3
"""Run the tests of config.json from the root of the repository."""
import difflib, json, os, re, shutil, subprocess, sys, tempfile
ok, bad, E = 0, [], 'examples/tests/'

def norm(out):
    # The events of a time-point are a set: their order does not matter.
    lines = out.strip().split('\n')
    return [', '.join(sorted(re.split(r'(?<=\)), ', l))) if i and lines[i-1].rstrip(':') in ('Cause', 'Suppress') else l
            for i, l in enumerate(lines)]

with tempfile.TemporaryDirectory() as d:
    for c in json.load(open('tests/config.json')):
        cmd = ['./_build/default/bin/enfflash.exe', '-sig', E+c['sig'], '-formula', E+c['formula'], '-log', E+c['log']]
        if 'func' in c: cmd += ['-func', E+c['func']]
        if c.get('label_option'): cmd += ['-label']
        if 'state' in c:
            shutil.copy(E+c['state'], d+'/state'); cmd += ['-state', d+'/state']
        r = subprocess.run(cmd+c.get('options', []), capture_output=True, text=True, timeout=60)
        exp = open(E+c['output']).read().strip()
        if norm(r.stdout) == norm(exp) and (r.returncode == 0) == c.get('success', True): ok += 1
        else:
            bad.append(c['label'])
            if '-v' in sys.argv:
                print('###', c['label'], *list(difflib.unified_diff(exp.split('\n'), r.stdout.strip().split('\n'), lineterm='', n=1))[:15], r.stderr[:300], sep='\n')
print(f'{ok} passed, failed: {bad}')
sys.exit(bool(bad))
