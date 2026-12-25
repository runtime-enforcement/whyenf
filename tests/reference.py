#!/usr/bin/env python3
"""Reference outputs of the old tools (the OCaml compiler and the old Rust engine), kept in
tests/reference/, to test the verified tool after the old tools are gone.

  tests/reference.py check [PART...]      compare the verified tool with the stored references
  tests/reference.py save  [PART...]      write the references with the old tools (needs both old programs)

PARTS (default: tests random large sweep; bench is slow):
  tests    the policies of tests/config.json that the old tools accept
  random   random policies and logs (tests/fuzz/check.py, seeds 0 to 299) that the old compiler accepts
  large    examples/paper_gdpr/minitwit_gdpr (-fix-since) on a random log
  sweep    for each policy of the repository: is it in the verified fragment?
  bench    a hash of the outputs for each policy of eval/enforcement/benchmarks

Environment (paths from the root of the repository):
  ENGINE        the verified tool, with its options   (enfflash/target/release/enfflash --core)
  EFC           the compiler in Lean                  (lean-compiler/.lake/build/bin/efc)
  OLD_COMPILER  the OCaml compiler, for `save`        (_build/default/bin/enfflash.exe)
  OLD_ENGINE    the old engine, for `save`            (enfflash/target/release/enfflash)
  BENCH         the benchmarks with their logs        (eval/enforcement/benchmarks); the logs of ic and
                nokia are not in the repository: a benchmark without its log is skipped
  LOCK          a command put before each run, for example 'flock FILE'

An output is, for each line of the tool, [timestamp, inserted by the tool?, caused, suppressed], with the
events of a time-point sorted: their order has no meaning."""
import collections, glob, hashlib, json, os, random, re, shlex, subprocess, sys, tempfile
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); os.chdir(ROOT)
R = 'tests/reference/'; E = 'examples/tests/'; G = 'examples/paper_gdpr/minitwit_gdpr/'
get = lambda k, d: os.environ.get(k, d)
ENGINE = shlex.split(get('ENGINE', 'enfflash/target/release/enfflash --core'))
EFC = get('EFC', 'lean-compiler/.lake/build/bin/efc')
OLDC, OLDE = get('OLD_COMPILER', '_build/default/bin/enfflash.exe'), get('OLD_ENGINE', 'enfflash/target/release/enfflash')
BENCH = get('BENCH', 'eval/enforcement/benchmarks'); LOCK = shlex.split(get('LOCK', ''))
LIMIT = {'ic': 150000, 'nokia': 150000, 'agg': 4000}   # lines of the log used
TIMEOUT = int(get('TIMEOUT', '600'))
ENV = dict(os.environ, PATH='/usr/bin:' + os.environ['PATH'])   # the Python that the tools embed

def outputs(lines):
    ev = lambda xs: sorted(json.dumps(x, sort_keys=True) for x in xs or [])
    for l in lines:
        if l[:1] == '{':
            o = json.loads(l)
            yield [o['ts'], o.get('proactive', False), ev(o.get('cause')), ev(o.get('suppress'))]

def run(cmd, log):
    """The lines of the output, and an error or None."""
    with tempfile.TemporaryFile('w+') as out:
        try: r = subprocess.run(LOCK + cmd + ['--log', log, '--json'], stdout=out, stderr=subprocess.PIPE, text=True, timeout=TIMEOUT, env=ENV)
        except subprocess.TimeoutExpired: return [], f'no result after {TIMEOUT} s'
        out.seek(0); lines = out.read().splitlines()
    err = r.stderr.strip()
    if r.returncode: return lines, f'exit code {r.returncode}: {err[-200:]}'
    if 'not in the verified fragment' in err: return lines, 'UNVERIFIED: ' + err[:200]
    return lines, None

def new(f, sig, func, log, fix=False):
    return run(ENGINE + ['--formula', f, '--sig', sig] + (['--func', func] if func else []) + (['--fix-since'] if fix else []), log)

def old(f, sig, func, log, d, fix=False):
    """The output of the old tools; None if the old compiler rejects the policy."""
    ef = d + '/p.ef'
    if os.path.exists(ef): os.remove(ef)
    subprocess.run([OLDC, '-sig', sig, '-formula', f, '-no-run', '-output', ef] + (['-func', func] if func else []) +
                   (['-fix-since'] if fix else []), capture_output=True, env=ENV, timeout=TIMEOUT)
    if not os.path.exists(ef): return None
    lines, err = run([OLDE, '--program', ef], log)
    if err: raise SystemExit(f'the old tools fail on {f}: {err}')
    return lines

def digest(lines):
    h, n, c = hashlib.sha256(), 0, 0
    for o in outputs(lines): h.update(json.dumps(o).encode()); n += 1; c += bool(o[2] or o[3])
    return dict(sha256=h.hexdigest(), outputs=n, with_commands=c)

def read(name): return [json.loads(l) for l in open(R + name)]
def write(name, rows):
    with open(R + name, 'w') as f: f.writelines(json.dumps(r) + '\n' for r in rows)
    print(f'{name}: {len(rows)} written')
def report(part, n, bad):
    print(f'{part}: {n - len(bad)} of {n} as stored' + ''.join(f'\n  {k}: {w}' for k, w in bad), flush=True)
    return not bad
def compare(lines, err, want):
    if err: return err
    got = list(outputs(lines))
    if got == want: return None
    i = next((i for i, (a, b) in enumerate(zip(got, want)) if a != b), min(len(got), len(want)))
    return f'output {i} differs: {json.dumps(got[i:i+1])[:300]} instead of {json.dumps(want[i:i+1])[:300]} ({len(got)} and {len(want)} outputs)'

# --- tests
def cases():
    for c in json.load(open('tests/config.json')):
        if 'state' in c or not c.get('success', True) or any(o != '-fix-since' for o in c.get('options', [])): continue
        yield c['label'], E + c['formula'], E + c['sig'], E + c['func'] if 'func' in c else None, E + c['log'], '-fix-since' in c.get('options', [])
def save_tests():
    rows = []
    with tempfile.TemporaryDirectory() as d:
        for label, f, sig, func, log, fix in cases():
            o = old(f, sig, func, log, d, fix)
            if o is not None: rows.append(dict(label=label, formula=f, sig=sig, func=func, log=log, fix_since=fix, output=list(outputs(o))))
    write('tests.jsonl', rows)
def check_tests():
    rows, bad = read('tests.jsonl'), []
    for r in rows:
        w = compare(*new(r['formula'], r['sig'], r['func'], r['log'], r['fix_since']), r['output'])
        if w: bad.append((r['label'], w))
    return report('tests', len(rows), bad)

# --- random
def put(d, name, text):
    with open(d + '/' + name, 'w') as f: f.write(text)
    return d + '/' + name
def save_random():
    sys.path.insert(0, 'tests/fuzz'); import check as fuzz
    rows = []
    with tempfile.TemporaryDirectory() as d:
        for seed in range(300):
            rules, log = fuzz.gen(seed); fuzz.wr(d + '/log', log)
            f = 'ALWAYS (' + ' AND '.join(map(fuzz.show, rules)) + ')\n'
            o = old(put(d, 'f', f), put(d, 's', fuzz.SIG), None, d + '/log', d)
            if o is not None: rows.append(dict(seed=seed, formula=f, sig=fuzz.SIG, log=open(d + '/log').read(), output=list(outputs(o))))
    write('random.jsonl', rows)
def check_random():
    rows, bad = read('random.jsonl'), []
    with tempfile.TemporaryDirectory() as d:
        for r in rows:
            w = compare(*new(put(d, 'f', r['formula']), put(d, 's', r['sig']), None, put(d, 'log', r['log'])), r['output'])
            if w: bad.append((f'seed {r["seed"]}', w))
    return report('random', len(rows), bad)

# --- large
def large_log():
    """Random events of the signature, over few values, so that they meet."""
    rnd, sig, out, t = random.Random(1), [], [], 0
    for name, args in re.findall(r'^\s*(\w+)\s*\(([^)]*)\)', open(G + 'minitwit_gdpr.sig').read(), re.M):
        sig.append((name, [a.split(':')[1].strip() for a in args.split(',') if ':' in a]))
    val = {'int': lambda: str(rnd.randint(0, 3)), 'float': lambda: str(rnd.randint(0, 3)) + '.5'}
    for _ in range(400):
        t += rnd.choice([0, 0, 1, 1, 2, 5, 40])
        evs = {f'{n}({", ".join(val.get(a, lambda: chr(34) + rnd.choice("abc") + chr(34))() for a in args)})'
               for n, args in rnd.choices(sig, k=rnd.randint(1, 4))}
        out.append(f'@{t} ' + ' '.join(sorted(evs)) + ';\n')
    return ''.join(out)
def save_large():
    open(R + 'minitwit_gdpr.log', 'w').write(large_log())
    with tempfile.TemporaryDirectory() as d:
        write('large.jsonl', [dict(policy='minitwit_gdpr', **digest(old(G + 'minitwit_gdpr.mfotl', G + 'minitwit_gdpr.sig', G + 'gdpr.py', R + 'minitwit_gdpr.log', d, True)))])
def check_large():
    r = read('large.jsonl')[0]
    lines, err = new(G + 'minitwit_gdpr.mfotl', G + 'minitwit_gdpr.sig', G + 'gdpr.py', R + 'minitwit_gdpr.log', True)
    got = dict(policy='minitwit_gdpr', **digest(lines))
    return report('large', 1, [('minitwit_gdpr', err or f'{got} instead of {r}')] if err or got != r else [])

# --- sweep
def verdict(f, sig, func, fix):
    r = subprocess.run(LOCK + [EFC, 'in-fragment', f, sig] + ([func] if func else []), capture_output=True, text=True, timeout=TIMEOUT,
                       stdin=subprocess.DEVNULL, env=dict(ENV, EFC_FIX_SINCE='1') if fix else {k: v for k, v in ENV.items() if k != 'EFC_FIX_SINCE'})
    l = ((r.stdout + r.stderr).strip().splitlines() or [''])[0]
    m = re.match(r'verified fragment: (yes|no)(?: \((.*)\))?', l)
    return (m[1], m[2] or '') if m else ('rejected', l[:200])
def save_sweep():
    """The policies and their signatures: the output of lean-compiler/test/pairs.py, which needs the old compiler."""
    pairs = subprocess.run([sys.executable, 'lean-compiler/test/pairs.py'], capture_output=True, text=True, env=ENV).stdout
    rows = []
    for l in pairs.splitlines():
        f, sig, func = l.split('\t')
        if not f.startswith(ROOT + '/') or not sig: continue
        f, sig, func = [os.path.relpath(x, ROOT) if x else '' for x in (f, sig, func)]
        if subprocess.run(['git', 'ls-files', '--error-unmatch', f], capture_output=True).returncode: continue
        fix = f == G + 'minitwit_gdpr.mfotl'
        if fix: sig, func = G + 'minitwit_gdpr.sig', G + 'gdpr.py'
        v, why = verdict(f, sig, func, fix)
        ef = R + 'tmp.ef'
        subprocess.run([OLDC, '-sig', sig, '-formula', f, '-no-run', '-output', ef] + (['-func', func] if func else []) +
                       (['-fix-since'] if fix else []), capture_output=True, env=ENV, timeout=TIMEOUT)
        accepted = os.path.exists(ef)
        if accepted: os.remove(ef)
        elif 'lifeboat' in f: accepted = 'not testable here (sklearn missing)'  # their functions.py needs it
        rows.append(dict(formula=f, sig=sig, func=func, fix_since=fix, verdict=v, reason=why, old_compiler_accepts=accepted))
    write('sweep.jsonl', rows); print('  ', dict(collections.Counter(r['verdict'] for r in rows)))
def check_sweep():
    rows, bad, now = read('sweep.jsonl'), [], collections.Counter()
    for r in rows:
        if not os.path.exists(r['formula']): bad.append((r['formula'], 'the file is gone')); continue
        v, why = verdict(r['formula'], r['sig'], r['func'], r['fix_since']); now[v] += 1
        if v != r['verdict']: bad.append((r['formula'], f'{v} ({why}) instead of {r["verdict"]} ({r["reason"]})'))
    print('  ', dict(now)); return report('sweep', len(rows), bad)

# --- bench
def bench_log(b, d):
    """The log in the engine's format, its first LIMIT lines; None if the log is missing."""
    logs = sorted(glob.glob(f'{BENCH}/{b}/enfflash/logs/*'))
    if not logs: return None
    p = f'{d}/{b}.log'
    if not os.path.exists(p):
        with open(logs[0]) as f, open(p, 'w') as o:
            for i, l in enumerate(f):
                if i >= LIMIT.get(b, 10**9): break
                o.write(l.split('|', 1)[1])
    return p
def sha(p):
    with open(p, 'rb') as f: return hashlib.file_digest(f, 'sha256').hexdigest()
def bench_policies(only=None):
    for f in sorted(glob.glob('eval/enforcement/benchmarks/*/enfflash/formulae/*.mfotl')):
        p = os.path.dirname(os.path.dirname(f)); b = f.split('/')[3]
        yield b, f'{b}/{os.path.basename(f)[:-6]}', f, p + '/signature.sig', p + '/functions.py' if os.path.exists(p + '/functions.py') else None
# Benchmarks for which the verified tool's output is stored, and why.
BY_VERIFIED = {'fun/sharing': 'The old tools give 4366 outputs, 3 with commands, which is wrong: they notify for '
    'requests by any person. No policy event registers an owner, so owner(data, dataid) is always "None", and no '
    'request of the log is by "None": nothing has to be done.'}
# Benchmarks outside the verified fragment: the tool must say so (refuse them, or run them with a warning).
OUTSIDE = {'ic/logging_behavior__exe'}
def save_bench():
    rows = []
    with tempfile.TemporaryDirectory() as d:
        for b, name, f, sig, func in bench_policies():
            log = bench_log(b, d)
            if not log: print('no log for', name); continue
            try: o, by = old(f, sig, func, log, d), 'old tools'
            except SystemExit as e: print(name, e, flush=True); continue
            if o is None: print(name, 'is rejected by the old compiler', flush=True); continue
            if name in BY_VERIFIED:
                (o, err), by = new(f, sig, func, log), 'verified tool'
                if err: raise SystemExit(f'the verified tool fails on {f}: {err}')
            rows.append(dict(policy=name, formula=f, sig=sig, func=func, log_lines=LIMIT.get(b), log_sha256=sha(log), by=by,
                             note=BY_VERIFIED.get(name, ''), verdict='no' if name in OUTSIDE else 'yes', **digest(o)))
            print(name, rows[-1]['outputs'], rows[-1]['with_commands'], flush=True)
    write('bench.jsonl', rows)
def check_bench():
    rows, bad, n = read('bench.jsonl'), [], 0
    with tempfile.TemporaryDirectory() as d:
        for r in rows:
            log = bench_log(r['policy'].split('/')[0], d)
            if not log or sha(log) != r['log_sha256']: print('  skipped, no log or another log:', r['policy']); continue
            n += 1; lines, err = new(r['formula'], r['sig'], r['func'], log); got = digest(lines)
            if r['verdict'] == 'no':
                if 'not in the verified fragment' not in (err or ''): bad.append((r['policy'], f'should be outside the verified fragment: {err}'))
                continue
            if err or any(got[k] != r[k] for k in got): bad.append((r['policy'], err or f'{got["outputs"], got["with_commands"]} outputs and with commands, instead of {r["outputs"], r["with_commands"]}'))
    return report('bench', n, bad)

if __name__ == '__main__':
    mode, parts = (sys.argv[1:] + [''])[0], sys.argv[2:] or ['tests', 'random', 'large', 'sweep']
    if mode not in ('save', 'check') or any(p not in ('tests', 'random', 'large', 'sweep', 'bench') for p in parts): sys.exit(__doc__)
    os.makedirs(R, exist_ok=True)
    ok = [globals()[f'{mode}_{p}']() for p in parts]
    sys.exit(mode == 'check' and not all(ok))
