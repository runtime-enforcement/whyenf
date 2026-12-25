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

ok, four, bad = 0, 0, []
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
        # four parts, each resumed from the state the one before saved
        n = len(ts); cuts = [0, n // 4, n // 2, 3 * n // 4, n]
        os.remove(st)
        outs = [run(c, ''.join(ts[cuts[i]:cuts[i + 1]]), st, d) for i in range(4)]
        if any(o.returncode for o in outs) or ''.join(o.stdout for o in outs) != whole.stdout:
            bad.append((c['label'], 'four parts')); print('###', c['label'], 'four parts')
        else: four += 1
    print(ok, 'splits agree;', four, 'runs in four parts agree;', len(bad), 'differ:', bad)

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
    # a file of format 1 (the input so far, which older versions wrote)
    results.append(rejected(b'enfflash-core-state 1\nversion x\n', 'written by an older enfflash'))
    # a state with a good checksum that the program cannot have: its rows are one cell too short
    import hashlib
    head, rest = good.split(b'\nstate ', 1); head += b'\n'
    n, rest = rest.split(b'\n', 1)
    state = rest[:int(n)]
    def forged(state):
        body = head + b'state ' + str(len(state)).encode() + b'\n' + state + b'\n'
        return body + b'checksum ' + hashlib.sha256(body).hexdigest().encode() + b'\n'
    assert forged(state) == good
    results.append(rejected(forged(state[:-1]), 'a state cut short'))
    results.append(rejected(forged(state + b'\x00'), 'a state with bytes after it'))
    results.append(rejected(forged(b'\x07' + state[1:]), 'a state with a bad tag'))
    os.remove(st)
    r = run(c, ''.join(ts), st, d)
    results.append(r.returncode == 0 and 'starting fresh' in r.stderr)
    print('ok  ' if results[-1] else 'FAIL', 'missing file: fresh start')

    # Python files that keep data of their own are refused with --state, and run without it.
    def py(formula, sig, func, log, extra=(), env=None, cwd=None):
        cmd = [os.path.abspath(ENGINE), '--formula', formula, '--sig', sig, '--func', func, '--log', log, *extra]
        return subprocess.run(cmd, capture_output=True, text=True, timeout=300, env=env, cwd=cwd)
    F = 'eval/enforcement/benchmarks/fun/enfflash/'
    flog = d + '/fun.log'
    open(flog, 'w').write('@0 ;\n')
    r = py(F + 'formulae/gdpr.mfotl', F + 'signature.sig', F + 'functions.py', flog, ['--state', d + '/f'])
    ok = r.returncode == 2 and "the global 'owners' is a dict" in r.stderr and not os.path.exists(d + '/f')
    print('ok  ' if ok else 'FAIL', 'fun/functions.py refused |', r.stderr.strip().splitlines()[-1][:120]); results.append(ok)
    r = py(F + 'formulae/gdpr.mfotl', F + 'signature.sig', F + 'functions.py', flog)
    print('ok  ' if r.returncode == 0 else 'FAIL', 'fun/functions.py runs without --state'); results.append(r.returncode == 0)
    # llm/moderation.py keeps a memo and a client: refused with --state, and runs without it (with a
    # stand-in for openai, no API call is made).
    L = os.path.abspath('examples/llm') + '/'
    stub = d + '/stub'; os.makedirs(stub, exist_ok=True)
    open(stub + '/openai.py', 'w').write('class OpenAI:\n    def __init__(self, **k): pass\n')
    open(stub + '/key.secret', 'w').write('none\n')
    open(stub + '/m.sig', 'w').write('message(u:string, x:string)-\nfun dangerous(x:string) : int\n')
    open(stub + '/m.mfotl', 'w').write('ALWAYS NOT (EXISTS u, x. message(u, x) AND dangerous(x) = 1)\n')
    env = dict(os.environ, PYTHONPATH=stub)
    r = py(stub + '/m.mfotl', stub + '/m.sig', L + 'moderation.py', flog, ['--state', d + '/m'], env, stub)
    ok = r.returncode == 2 and "the global 'memo' is a dict" in r.stderr and not os.path.exists(d + '/m')
    print('ok  ' if ok else 'FAIL', 'llm/moderation.py refused |', r.stderr.strip().splitlines()[-1][:120]); results.append(ok)
    r = py(stub + '/m.mfotl', stub + '/m.sig', L + 'moderation.py', flog, (), env, stub)
    print('ok  ' if r.returncode == 0 else 'FAIL', 'llm/moderation.py runs without --state'); results.append(r.returncode == 0)
    # small files: a cache, a counter, and fixed data
    def own(src, want):
        open(stub + '/own.py', 'w').write(src)
        r = py(stub + '/m.mfotl', stub + '/m.sig', stub + '/own.py', flog, ['--state', d + '/o'])
        if os.path.exists(d + '/o'): os.remove(d + '/o')
        ok = (r.returncode == 0) if want is None else (r.returncode == 2 and want in r.stderr)
        print('ok  ' if ok else 'FAIL', 'own data:', want or 'none, accepted', '|', (r.stderr.strip().splitlines() or [''])[-1][:100]); results.append(ok)
    own('memo = {}\ndef dangerous(x):\n    if x not in memo:\n        memo[x] = 0\n    return memo[x]\n', "the global 'memo' is a dict")
    own('n = 0\ndef dangerous(x):\n    global n\n    n = n + 1\n    return 0\n', "the function 'dangerous' changes the global 'n'")
    own('class C:\n    seen = []\ndef dangerous(x):\n    C.seen.append(x)\n    return 0\n', "the attribute 'C.seen' is a list")
    own('import re\nPAT = re.compile("rm -rf")\ndef dangerous(x):\n    return int(PAT.search(x) is not None)\n', None)
    own('K = 40\ndef helper(x):\n    return len(x) + K\ndef dangerous(x):\n    return int(helper(x) > 1000)\n', None)
    own('import types\nBAD = ("rm", frozenset({"x"}))\nM = types.MappingProxyType({"a": 1})\ndef dangerous(x):\n    return int(x in BAD or x in M)\n', None)
    # minitwit_gdpr's gdpr.py keeps nothing: accepted, and a split run prints what the whole run prints
    G = 'examples/paper_gdpr/minitwit_gdpr/'
    mts = tps('tests/reference/minitwit_gdpr.log')[:300]
    def mt(text, extra):
        open(d + '/mt.log', 'w').write(text)
        return py(G + 'minitwit_gdpr.mfotl', G + 'minitwit_gdpr.sig', G + 'gdpr.py', d + '/mt.log', ['--fix-since', *extra])
    whole = mt(''.join(mts), ['--state', d + '/g0'])
    a = mt(''.join(mts[:150]), ['--state', d + '/g']); b = mt(''.join(mts[150:]), ['--state', d + '/g'])
    ok = whole.returncode == a.returncode == b.returncode == 0 and a.stdout + b.stdout == whole.stdout and whole.stdout
    print('ok  ' if ok else 'FAIL', 'minitwit_gdpr/gdpr.py accepted, split at 150 of 300'); results.append(bool(ok))
sys.exit(0 if not bad and all(results) else 1)
