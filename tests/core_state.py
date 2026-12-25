#!/usr/bin/env python3
"""--state of the verified engine (--core --formula): a run split in two, the second part resumed
from the state file, prints what the uninterrupted run prints; bad state files are rejected and
left as they are. Run from the repository root, after building enfflash with EFC_LEAN."""
import json, os, shutil, stat, subprocess, sys, tempfile
ENGINE = './enfflash/target/release/enfflash'; E = 'examples/tests/'

def tps(log):
    """The time-points of a log, as text."""
    out, buf = [], ''
    for line in open(log).read().splitlines(keepends=True):
        buf += line
        if line.rstrip().endswith(';'): out.append(buf); buf = ''
    return out

def run(c, logtext, state, d):
    p = d + '/part.log'
    open(p, 'w').write(logtext)
    cmd = [ENGINE, '--core', '--formula', E + c['formula'], '--sig', E + c['sig'], '--log', p, '--state', state]
    if 'func' in c: cmd += ['--func', E + c['func']]
    if '-fix-since' in c.get('options', []): cmd.append('--fix-since')
    return subprocess.run(cmd, capture_output=True, text=True, timeout=120)

def splits(ts):
    n = len(ts)
    ks = {0, 1, n // 3, n // 2, n - 1, n}
    for i, t in enumerate(ts):
        if 'tick()' in t: ks |= {i, i + 1}; break
    return sorted(k for k in ks if 0 <= k <= n)

ok, bad = 0, []
with tempfile.TemporaryDirectory() as d:
    tests = [c for c in json.load(open('tests/config.json'))
             if 'state' not in c and c.get('success', True) and set(c.get('options', [])) <= {'-fix-since'}]
    for c in tests:
        ts = tps(E + c['log'])
        st = d + '/s'
        if os.path.exists(st): os.remove(st)
        whole = run(c, ''.join(ts), st, d)
        if whole.returncode: continue          # not in the fragment, or no compiler for it
        for k in splits(ts):
            os.remove(st)
            a = run(c, ''.join(ts[:k]), st, d)
            b = run(c, ''.join(ts[k:]), st, d)
            if a.returncode or b.returncode or a.stdout + b.stdout != whole.stdout:
                bad.append((c['label'], k)); print('###', c['label'], 'split at', k, a.stderr[-200:], b.stderr[-200:])
            else: ok += 1
    print(ok, 'splits agree;', len(bad), 'differ:', bad)

    # Bad state files are rejected (exit code 2) and left as they are.
    c = next(c for c in tests if c['label'].startswith('53_'))
    ts = tps(E + c['log']); st = d + '/s'
    if os.path.exists(st): os.remove(st)
    assert run(c, ''.join(ts[:2]), st, d).returncode == 0
    assert stat.S_IMODE(os.stat(st).st_mode) == 0o600, 'state file not 0600'
    good = open(st, 'rb').read()
    def rejected(content, why, policy=c):
        open(st, 'wb').write(content)
        r = run(policy, ''.join(ts[2:]), st, d)
        same = open(st, 'rb').read() == content
        print(('ok  ' if r.returncode == 2 and same else 'FAIL'), why, '|', r.stderr.strip().splitlines()[-1] if r.stderr.strip() else '')
        return r.returncode == 2 and same
    flipped = bytearray(good); flipped[len(good) // 2] ^= 1
    other = dict(c, options=[] if '-fix-since' in c.get('options', []) else ['-fix-since'])   # another policy digest
    results = [
        rejected(open(E + '54_consent_preloaded.state', 'rb').read(), 'written by the default engine'),
        rejected(bytes(flipped), 'damaged'),
        rejected(good[:len(good) // 2], 'truncated'),
        rejected(good, 'another policy', other),
    ]
    os.remove(st)
    r = run(c, ''.join(ts), st, d)
    results.append(r.returncode == 0 and 'starting fresh' in r.stderr)
    print('ok  ' if results[-1] else 'FAIL', 'missing file: fresh start')
sys.exit(0 if not bad and all(results) else 1)
