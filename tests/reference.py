#!/usr/bin/env python3
"""Reference outputs of the old tools (the OCaml compiler and the old Rust engine), kept in
tests/reference/, to test the verified tool after the old tools are gone.

  tests/reference.py check [PART...]      compare the verified tool with the stored references

The references were written with the old tools at the tag `before-cleanup` (`save` there).

PARTS (default: tests random large sweep; bench is slow):
  tests    the policies of tests/config.json that the old tools accept
  random   random policies and logs (tests/fuzz/check.py at before-cleanup, seeds 0 to 299) that the old compiler accepts
  large    examples/paper_gdpr/minitwit_gdpr (-fix-since) on a random log
  sweep    for each policy of the repository: does the tool run it without --unverified (yes), refuse it as outside
           the verified fragment and run it with --unverified (no), or refuse it (rejected)? (`verdict`)
  bench    a hash of the outputs for each policy of tests/benchmarks (the benchmarks of the paper's Table 1)

Environment (paths from the root of the repository):
  ENGINE        the verified tool, with its options   (enfflash/target/release/enfflash --core)
  EFC           the compiler in Lean                  (lean/compiler/.lake/build/bin/efc)
  BENCH         the benchmarks with their logs        (tests/benchmarks); the logs of ic and nokia are in
                the repository only compressed: tests/benchmarks/large_logs.sh recreates them. A benchmark
                without its log is skipped
  LOCK          a command put before each run, for example 'flock FILE'

An output is, for each line of the tool, [timestamp, inserted by the tool?, caused, suppressed], with the
events of a time-point sorted: their order has no meaning."""
import collections, glob, hashlib, json, os, random, re, shlex, subprocess, sys, tempfile
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); os.chdir(ROOT)
R = 'tests/reference/'; E = 'examples/tests/'; G = 'examples/paper_gdpr/minitwit_gdpr/'
get = lambda k, d: os.environ.get(k, d)
ENGINE = shlex.split(get('ENGINE', 'enfflash/target/release/enfflash --core'))
EFC = get('EFC', 'lean/compiler/.lake/build/bin/efc')
BENCH = get('BENCH', 'tests/benchmarks'); LOCK = shlex.split(get('LOCK', ''))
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
def check_large():
    r = read('large.jsonl')[0]
    lines, err = new(G + 'minitwit_gdpr.mfotl', G + 'minitwit_gdpr.sig', G + 'gdpr.py', R + 'minitwit_gdpr.log', True)
    got = dict(policy='minitwit_gdpr', **digest(lines))
    return report('large', 1, [('minitwit_gdpr', err or f'{got} instead of {r}')] if err or got != r else [])

# --- sweep
def verdict(f, sig, func, fix):
    """What the tool does with the policy, on an empty log (not `efc in-fragment`: the tool's compiler may try twice).
    yes: it runs; no: refused as outside the verified fragment, and --unverified runs it; rejected: refused otherwise
    (also when the fragment's refusal hides a policy that --unverified refuses too); no-python: the Python file is
    missing; python-fails: the Python file does not load here (not compared)."""
    if func and not os.path.exists(func): return 'no-python', func
    def tool(*opts):
        return subprocess.run(LOCK + ENGINE + ['--formula', f, '--sig', sig] + (['--func', func] if func else []) +
                              (['--fix-since'] if fix else []) + list(opts), input='', capture_output=True, text=True,
                              timeout=TIMEOUT, env=ENV)
    last = lambda r: (r.stderr.strip().splitlines() or [''])[-1][:200]
    r = tool()
    if r.returncode == 0: return 'yes', ''
    if 'loading the Python file' in r.stderr: return 'python-fails', last(r)
    m = re.search(r'not in the verified fragment \((.*)\); refused', r.stderr)
    if not m: return 'rejected', last(r)
    u = tool('--unverified')
    return ('no', m[1]) if u.returncode == 0 else ('rejected', last(u))
def check_sweep():
    rows, bad, now, skipped = read('sweep.jsonl'), [], collections.Counter(), []
    for r in rows:
        if not os.path.exists(r['formula']): bad.append((r['formula'], 'the file is gone')); continue
        v, why = verdict(r['formula'], r['sig'], r['func'], r['fix_since']); now[v] += 1
        if v == 'python-fails': skipped.append(r['formula']); continue
        if v != r['verdict']: bad.append((r['formula'], f'{v} ({why}) instead of {r["verdict"]} ({r["reason"]})'))
    print('  ', dict(now))
    for f in skipped: print('   not compared, its Python file does not load here:', f)
    return report('sweep', len(rows) - len(skipped), bad)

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
# Benchmarks for which the verified tool's output is stored, and why.
BY_VERIFIED = {'fun/sharing': 'The old tools give 4366 outputs, 3 with commands, which is wrong: they notify for '
    'requests by any person. No policy event registers an owner, so owner(data, dataid) is always "None", and no '
    'request of the log is by "None": nothing has to be done.'}
# Benchmarks outside the verified fragment: the tool must say so (refuse them, or run them with a warning).
# (ic/logging_behavior__exe was, until its enfflash copy became the past-only version.)
OUTSIDE = set()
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
    if mode != 'check' or any(p not in ('tests', 'random', 'large', 'sweep', 'bench') for p in parts): sys.exit(__doc__)
    os.makedirs(R, exist_ok=True)
    ok = [globals()[f'{mode}_{p}']() for p in parts]
    sys.exit(mode == 'check' and not all(ok))
