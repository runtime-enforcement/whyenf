#!/usr/bin/env python3
"""The table-guard warnings: for each policy of the sweep (tests/reference/sweep.jsonl), the tables that the tool
names in `WARNING: table T used as guard (body: B)` on stderr, against those of the old tool
(tests/reference/table_guards.jsonl, written by the OCaml compiler at the tag before-cleanup), as sets of names.
A policy that is not in the verified fragment runs with --unverified; a refused policy makes no program, so it has
no warning. Not compared: a policy that the old tool did not compile (`old_failed`: it refuses it, or it failed;
with `count`, only the number of tables is compared), and the policies of NOT_RUN, which the tool does not run here.
Any other policy that the tool does not run fails the test.
The bodies are compared too: the same text, the same up to the names of the variables, or other. The known
differences are listed in KNOWN, each with its reason. Run from the repository root, after building
enfflash with EFC_LEAN. `-v` shows every difference."""
import json, re, subprocess, sys
ENGINE = './enfflash/target/release/enfflash'
W = re.compile(r'^WARNING: table (\S+) used as guard \(body: (.*)\)$')
# policy (and ' -fix-since') -> (tables the old tool names and the tool does not, the reverse, why)
KNOWN = {
    'tests/benchmarks/ic/enfguard/formulae/logging_behavior__exe.mfotl': (
        ['Once2', 'Once5', 'Since3', 'Since6'],
        ['Once134', 'Once137', 'Once150', 'Once153', 'Since135', 'Since138', 'Since151', 'Since154'],
        'the compiler\'s second attempt numbers its tables after the first attempt\'s; the four bodies are the old '
        'ones up to the numbering, twice (134-138 and 150-154)'),
}
# policies that the tool does not run here, and why; one of them that runs is compared
NOT_RUN = {
    'examples/tests/52_grubbs.mfotl': 'its Python file needs a numpy that loads',
    'tests/benchmarks/cluster/lifeboat/formulae/dbscan.mfotl': 'its Python file needs a numpy that loads',
    'tests/benchmarks/cluster/lifeboat/formulae/grubbs.mfotl': 'its Python file needs a numpy that loads',
}

def anon(body):
    """The body with its variables numbered in the order they occur."""
    seen = {}
    return re.sub(r'([A-Za-z_][\w.]*):(int|string|float)\b',
                  lambda m: f'v{seen.setdefault(m.group(1), len(seen))}:{m.group(2)}', body)

rows = [json.loads(l) for l in open('tests/reference/sweep.jsonl')]
old = {(o['formula'], o['fix_since']): o for o in map(json.loads, open('tests/reference/table_guards.jsonl'))}
ok, bad, same, renamed, other, noref, notrun, refused = 0, [], 0, 0, [], 0, 0, 0
for r in rows:
    key = r['formula'] + (' -fix-since' if r['fix_since'] else '')
    args = [ENGINE, '--formula', r['formula'], '--sig', r['sig']] + (['--func', r['func']] if r['func'] else []) + \
        (['--fix-since'] if r['fix_since'] else []) + (['--unverified'] if r['verdict'] == 'no' else [])
    p = subprocess.run(args, input='', capture_output=True, text=True, timeout=600)
    got = {m.group(1): m.group(2) for m in map(W.match, p.stderr.split('\n')) if m}
    lines = [l for l in p.stderr.split('\n') if l.startswith('WARNING: table')]
    o = old[(r['formula'], r['fix_since'])]
    want = {t['name']: t['body'] for t in o['tables']}
    if len(lines) != len(got): bad.append((key, f'a table is named twice: {lines}')); continue
    if r['verdict'] == 'rejected':
        if got or p.returncode == 0:
            bad.append((key, f'a policy of the sweep that is refused runs or warns: {sorted(got)}'))
        else: refused += 1
        continue
    if p.returncode != 0:
        if key in NOT_RUN: notrun += 1
        else: bad.append((key, f'the tool does not run it: {p.stderr.strip()[-200:]}'))
        continue
    if 'count' in o:
        if len(got) == o['count']: ok += 1
        else: bad.append((key, f'{len(got)} tables instead of {o["count"]}'))
        continue
    if 'old_failed' in o: noref += 1; continue
    missing, extra = sorted(set(want) - set(got)), sorted(set(got) - set(want))
    if (missing or extra) and KNOWN.get(key, (None, None))[:2] != (missing, extra):
        bad.append((key, f'the old tool names {missing} and not this one; this one names {extra} and not the old one'))
        continue
    ok += 1
    for n in set(want) & set(got):
        if want[n] == got[n]: same += 1
        elif anon(want[n]) == anon(got[n]): renamed += 1
        else: other.append((key, n, want[n], got[n]))
print(f'{ok} of {len(rows) - noref - notrun - refused} policies name the tables of the old tool (one by their number '
      f'only; {len(KNOWN)} known differences); not compared: {refused} refused, {noref} that the old tool did not '
      f'compile, {notrun} of NOT_RUN; '
      f'bodies: {same} the same, {renamed} the same up to variable names, {len(other)} other')
if '-v' in sys.argv:
    for k, n, a, b in other: print(f'  {k} {n}:\n    old: {a}\n    new: {b}')
for k, why in bad: print('FAIL', k, why)
sys.exit(1 if bad else 0)
