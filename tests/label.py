"""`--label`, from the root of the repository (56_cause_label is in suite.py).

- A deferred effect (NEXT) keeps the label of the rule that made it, in the inserted time-point that carries it out;
  the output is otherwise the stored one.
- An action without a label: `[Enforcer:Label] Cause B(1): `, as the old engine printed it.
- JSON: a "labels" field only with --label, only on lines with actions, one entry per action; without it, the lines
  are those of the run without --label.
- --label is part of the state's digest: a state saved with it is not resumed without it, and is with it.
- Deferred effects of two labelled rules for the same row: an excused one does not give its labels to a later one;
  two with different delays each keep their own; of two due at once, the excused one does not decide. The old tool
  (tag before-cleanup) gives the same labels on these three.
- After a resume between the making of a deferred effect and its carrying out, the action gets the labels of every
  rule that can defer it, marked: `(any of) "r2", "r1"`, and `{ "any of": [ … ] }` in JSON.
`-v` shows the outputs."""
import json, os, re, subprocess, sys, tempfile
ENGINE = './enfflash/target/release/enfflash'
E = 'examples/tests/'
ok, bad = 0, []

def run(args):
    return subprocess.run([ENGINE] + args, capture_output=True, text=True, timeout=300)

def check(name, good, detail=''):
    global ok
    if good: ok += 1; print('ok  ', name)
    else: bad.append(name); print('FAIL', name, '|', detail[:300] if '-v' in sys.argv else detail[:120])

def unlabelled(out):
    return '\n'.join(l for l in out.split('\n') if not l.startswith('[Enforcer:Label] '))

def nolatency(out):
    return re.sub(r'"(latency|dur_nanos)": [0-9]+', '', out)

with tempfile.TemporaryDirectory() as d:
    # NEXT: the label goes with the obligation
    f = d + '/next.mfotl'
    open(f, 'w').write('ALWAYS ({"Next one"}{(EXISTS x. C(x)) IMPLIES:R (NEXT B(50))})')
    r = run(['--label', '--formula', f, '--sig', E + 'simple.sig', '--log', E + 'temporal.log'])
    causes = r.stdout.count('Cause:\nB(50)')
    lines = r.stdout.count('[Enforcer:Label] Cause B(50): "Next one"\n')
    check('NEXT: each caused B(50) has the label', r.returncode == 0 and causes > 0 and lines == causes,
          f'{causes} causes, {lines} label lines')
    check('NEXT: otherwise the stored output', unlabelled(r.stdout).strip() == open(E + '31_next_cau.out').read().strip())

    # no label
    r = run(['--label', '--formula', E + '31_next_cau.mfotl', '--sig', E + 'simple.sig', '--log', E + 'temporal.log'])
    check('an action without a label', r.returncode == 0 and '[Enforcer:Label] Cause B(50): \n' in r.stdout, r.stdout)

    # JSON
    a = run(['--json', '--formula', f, '--sig', E + 'simple.sig', '--log', E + 'temporal.log'])
    b = run(['--json', '--label', '--formula', f, '--sig', E + 'simple.sig', '--log', E + 'temporal.log'])
    good = a.returncode == 0 and b.returncode == 0 and '"labels"' not in a.stdout
    stripped = []
    for l in b.stdout.strip().split('\n'):
        o = json.loads(l)
        n = len(o.get('cause', [])) + len(o.get('suppress', []))
        if ('labels' in o) != (n > 0) or ('labels' in o and len(o['labels']) != n): good = False
        if 'labels' in o and o['labels'] != {'B(50)': ['Next one']}: good = False
        stripped.append(re.sub(r', "labels": \{[^}]*\}', '', l))
    check('JSON: a "labels" field on the lines with actions only',
          good and nolatency('\n'.join(stripped)) == nolatency(a.stdout.strip()), b.stdout[:300])

    # --state
    lines = open(E + 'temporal.log').read().strip().split('\n')
    h = len(lines) // 2
    open(d + '/1.log', 'w').write('\n'.join(lines[:h]) + '\n')
    open(d + '/2.log', 'w').write('\n'.join(lines[h:]) + '\n')
    base = ['--formula', f, '--sig', E + 'simple.sig', '--state', d + '/st']
    r1 = run(['--label'] + base + ['--log', d + '/1.log'])
    saved = open(d + '/st', 'rb').read() if os.path.exists(d + '/st') else b''
    r2 = run(base + ['--log', d + '/2.log'])
    same = os.path.exists(d + '/st') and open(d + '/st', 'rb').read() == saved
    check('a state saved with --label is not resumed without it',
          r1.returncode == 0 and saved and r2.returncode == 2 and r2.stdout == '' and same, r2.stderr)
    r3 = run(['--label'] + base + ['--log', d + '/2.log'])
    check('and is resumed with it', r3.returncode == 0 and 'Label' in r1.stdout + r3.stdout, r3.stderr)

    # deferred effects of two rules
    open(d + '/s.sig', 'w').write('A(x:int)\nD(x:int)\nB(x:int)+\n')
    two = 'ALWAYS ({"r1"}{FORALL x. A(x) IMPLIES EVENTUALLY[%s] B(x)}) AND ALWAYS ({"r2"}{FORALL x. D(x) IMPLIES EVENTUALLY[%s] B(x)})'
    cases = [('an excused effect does not label a later one', ('0,5', '0,5'), '@0 A(1);\n@2 B(1);\n@3 D(1);\n@12 A(7);\n',
              [(8, 'B(1): "r2"'), (17, 'B(7): "r1"')]),
             ('two delays of the same row', ('2,3', '5,6'), '@0 A(1) D(1);\n@12 A(7);\n',
              [(3, 'B(1): "r1"'), (6, 'B(1): "r2"'), (15, 'B(7): "r1"')]),
             ('of two due at once, the excused one does not decide', ('0,5', '3,5'), '@0 A(1) D(1);\n@1 B(1);\n@12 A(7);\n',
              [(5, 'B(1): "r2"'), (17, 'B(7): "r1"')])]
    for name, (w1, w2), log, exp in cases:
        open(d + '/c.mfotl', 'w').write(two % (w1, w2)); open(d + '/c.log', 'w').write(log)
        r = run(['--label', '--formula', d + '/c.mfotl', '--sig', d + '/s.sig', '--log', d + '/c.log'])
        got = re.findall(r'\[Enforcer:Label\] Cause (.*)\n\[Enforcer\] @(\d+)', r.stdout)
        check(name, r.returncode == 0 and [(int(t), l) for l, t in got] == exp, str(got))
    # a resume in between
    open(d + '/c.mfotl', 'w').write(two % ('2,3', '5,6'))
    open(d + '/1.log', 'w').write('@0 A(1) D(1);\n'); open(d + '/2.log', 'w').write('@12 A(7);\n')
    st = ['--label', '--formula', d + '/c.mfotl', '--sig', d + '/s.sig', '--state', d + '/st2']
    run(st + ['--log', d + '/1.log'])
    r = run(st + ['--log', d + '/2.log'])
    got = re.findall(r'\[Enforcer:Label\] Cause (.*)\n\[Enforcer\] @(\d+)', r.stdout)
    check('after a resume: every rule that can defer it, marked',
          r.returncode == 0 and [(int(t), l) for l, t in got] == [(3, 'B(1): (any of) "r2", "r1"'), (6, 'B(1): (any of) "r2", "r1"')],
          str(got))  # B(7), due at 15, is not flushed: with --state the end of the log is not the end
    os.remove(d + '/st2'); run(st + ['--log', d + '/1.log'])
    r = run(['--json'] + st + ['--log', d + '/2.log'])
    first = [json.loads(l) for l in r.stdout.split('\n') if '"labels"' in l][:1]
    check('and in JSON', first and first[0]['labels'] == {'B(1)': {'any of': ['r2', 'r1']}}, r.stdout[:300])

print(f'{ok} passed, {len(bad)} failed')
sys.exit(1 if bad else 0)
