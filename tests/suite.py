#!/usr/bin/env python3
"""Run the tests of config.json with the verified tool, from the root of the repository.

- A test that must fail (`"success": false`) passes if the policy is refused: exit code 1, nothing on
  stdout, a message `[enfflash] ...` on stderr. A crash (another exit code, a panic) is no refusal.
- `--label` went with the old engine: for a test with `label_option`, the `[Enforcer:Label]` lines
  of the stored output are left out of the comparison.
- A test with a `state` file of the old engine passes if the tool rejects it (exit code 2, nothing on
  stdout) and leaves it as it is: the verified engine cannot read the old engine's states.
`-v` shows the differences."""
import difflib, json, re, shutil, subprocess, sys, tempfile
ENGINE = './enfflash/target/release/enfflash'
ok, bad, E = 0, [], 'examples/tests/'

def norm(out, label):
    # The events of a time-point are a set: their order does not matter.
    lines = [l for l in out.strip().split('\n') if not (label and l.startswith('[Enforcer:Label]'))]
    return [', '.join(sorted(re.split(r'(?<=\)), ', l))) if i and lines[i-1].rstrip(':') in ('Cause', 'Suppress') else l
            for i, l in enumerate(lines)]

def refused(r, code):
    return r.returncode == code and r.stdout == '' and r.stderr.startswith('[enfflash] ') and 'panicked' not in r.stderr

with tempfile.TemporaryDirectory() as d:
    for c in json.load(open('tests/config.json')):
        cmd = [ENGINE, '--formula', E + c['formula'], '--sig', E + c['sig'], '--log', E + c['log']]
        if 'func' in c: cmd += ['--func', E + c['func']]
        if '-fix-since' in c.get('options', []): cmd += ['--fix-since']
        if 'state' in c:
            shutil.copy(E + c['state'], d + '/state'); cmd += ['--state', d + '/state']
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=300)
        if 'state' in c:
            good = refused(r, 2) and open(d + '/state', 'rb').read() == open(E + c['state'], 'rb').read()
        elif not c.get('success', True):
            good = refused(r, 1)
        else:
            exp = open(E + c['output']).read().strip()
            good = r.returncode == 0 and norm(r.stdout, c.get('label_option')) == norm(exp, c.get('label_option'))
        if good: ok += 1
        else:
            bad.append(c['label'])
            if '-v' in sys.argv:
                exp = open(E + c['output']).read().strip() if 'output' in c else ''
                print('###', c['label'], r.returncode,
                      *list(difflib.unified_diff(exp.split('\n'), r.stdout.strip().split('\n'), lineterm='', n=1))[:15],
                      r.stderr[-300:], sep='\n')
print(f'{ok} passed, failed: {bad}')
sys.exit(bool(bad))
