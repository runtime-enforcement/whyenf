"""Policies that the tool refused before the second attempt learned to pull quantifiers out (`pull`), to leave out
constants and quantifiers without use (`simple`), and before the compiler's names were kept apart from the policy's
(an event called `Held0`, a variable `x_1` beside an aggregation), before a LET could stay in the body of a LET
(let-in-let), before an event could be caused and suppressed by rules with different arguments (cause-and-suppress), and
before a quantifier that must be made true could get the value 0, "" or 0.0 of its type (choose): each now runs without
--unverified, on an empty log. Run from the root of the repository, after building enfflash."""
import json, subprocess, sys, tempfile, os
ENGINE = './enfflash/target/release/enfflash'
HERE = os.path.dirname(os.path.abspath(__file__))
SIG = 'a(x:int)\nh(x:int)\nr(x:int, y:int)\nb(x:int)+\ng(x:int, y:int)+\nc(x:int)-\ns(x:int, y:int)-\nk(x:int)+-\np()\nq()+\nz()-\n'
CASES = [
    ('inner FORALL, NEXT', 'ALWAYS (FORALL x. (a(x) IMPLIES (FORALL y. (r(x,y) IMPLIES NEXT g(x,y)))))', SIG),
    ('inner FORALL, deadline', 'ALWAYS (FORALL x. (a(x) IMPLIES (FORALL y. (r(x,y) IMPLIES EVENTUALLY[2,2] b(y)))))', SIG),
    ('an event called Held0', 'ALWAYS (FORALL x. (Held0(x) IMPLIES EVENTUALLY[0,5] b(x)))', 'Held0(x:int)\nb(x:int)+\n'),
]
for f in ('13-simple-cases.jsonl', 'convert-agg-cases.jsonl', '14-let-in-let-cases.jsonl', 'cause-and-suppress-cases.jsonl',
          '17-choose-cases.jsonl'):
    for r in map(json.loads, open(os.path.join(HERE, 'second_attempt', f))):
        CASES.append((f"{r['name']}: {r['note']}", r['formula'], r['sig']))

ok = True
with tempfile.TemporaryDirectory() as d:
    for name, formula, sig in CASES:
        open(f'{d}/p.mfotl', 'w').write(formula + '\n'); open(f'{d}/p.sig', 'w').write(sig)
        p = subprocess.run([ENGINE, '--formula', f'{d}/p.mfotl', '--sig', f'{d}/p.sig'], input='', capture_output=True,
                           text=True, timeout=60)
        good = p.returncode == 0 and 'not in the verified fragment' not in p.stderr
        ok &= good
        print('ok  ' if good else 'FAIL', name, '' if good else '| ' + (p.stderr.strip().splitlines() or [''])[-1][:200])
sys.exit(0 if ok else 1)
