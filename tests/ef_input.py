"""The .ef input (`--program`), from the root of the repository.

1. For each test of config.json that runs (not refused, no state file): the program that `efc dump-ef` prints for its
   formula, run with --program on its log (and its --func), gives exactly the output of --formula, and the GDPR
   example in JSON too.
2. Files that are refused say why, with the line where it can be told: a syntax error, a Python body ended by a line
   `}`, a loader refusal, a built-in with another body; and --program with an option for formulas.
   A function that the signature declares strict is written `sfun`, and the loader takes it as stable, as the
   built-ins usub, not and the comparisons: 5_cause_stable and 15_cause_sfun, whose fixpoint section ends only
   because of them, run as .ef too. Refused: an `sfun` without arguments, and 15_cause_sfun with `fun g` for
   `sfun g` (its fixpoint section might not end).
   The printer: a float is written exactly (it reads back as the same float); a string with a quote and a label with
   `>` are refused by `efc dump-ef`, since the reader has no escapes; `pyinit` is indented, so a line `}` alone in
   the Python file does not end it, and an unindented `pyinit` (written before) is read as it is.
   Names that the reader does not take (`x'`, `x!`, `_`, `true`): a variable or a let is renamed in the text, the
   same everywhere and to a new name; a policy with such an event is refused by `efc dump-ef`.
3. The examples at tag before-cleanup that the reader reads and the loader accepts run without an error.
`-v` shows the differences."""
import json, os, re, subprocess, sys, tempfile
ENGINE = './enfflash/target/release/enfflash'
EFC = './lean/compiler/.lake/build/bin/efc'
E = 'examples/tests/'
ok, bad = 0, []

def run(args, inp=None):
    return subprocess.run([ENGINE] + args, capture_output=True, text=True, timeout=300, input=inp)

def untimed(out):
    """JSON lines without their timings."""
    return re.sub(r', "(dur_nanos|latency)": [0-9]+', '', out)

def check(name, good, detail=''):
    global ok
    if good: ok += 1
    else: bad.append((name, detail))

def refused(r, part):
    return r.returncode == 1 and r.stdout == '' and r.stderr.startswith('[enfflash] ') and part in r.stderr \
        and 'panicked' not in r.stderr

with tempfile.TemporaryDirectory() as d:
    # 1. the same output as the formula
    for c in json.load(open('tests/config.json')):
        if not c.get('success', True) or 'state' in c: continue
        f = [E + c['formula'], E + c['sig']] + ([E + c['func']] if 'func' in c else [])
        fs = '-fix-since' in c.get('options', [])
        dump = subprocess.run([EFC, 'dump-ef'] + f, capture_output=True, text=True, timeout=300,
                              env=dict(os.environ, EFC_STRICT='1', **({'EFC_FIX_SINCE': '1'} if fs else {})))
        if dump.returncode != 0: continue  # not in the verified fragment: no program to compare
        ef = d + '/p.ef'; open(ef, 'w').write(dump.stdout)
        func = ['--func', E + c['func']] if 'func' in c else []
        a = run(['--formula', E + c['formula'], '--sig', E + c['sig'], '--log', E + c['log']] + func +
                (['--fix-since'] if fs else []))
        b = run(['--program', ef, '--log', E + c['log']] + func)
        if c['formula'] == '15_cause_sfun.mfotl':
            # the same program with g declared `fun`: g may make new values, so the fixpoint section might not end
            assert '\nsfun g(' in dump.stdout
            open(d + '/nf.ef', 'w').write(dump.stdout.replace('\nsfun g(', '\nfun g('))
            r = run(['--program', d + '/nf.ef', '--log', E + c['log']] + func)
            check('15_cause_sfun with `fun g` (refused)', refused(r, 'a fixpoint section might not end'), r.stderr[:300])
        check(c['formula'], a.returncode == 0 and (a.stdout, a.returncode) == (b.stdout, b.returncode),
              b.stderr[:300] or 'outputs differ')
    G = 'examples/paper_gdpr/minitwit_gdpr/'
    dump = subprocess.run([EFC, 'dump-ef', G + 'minitwit_gdpr.mfotl', G + 'minitwit_gdpr.sig', G + 'gdpr.py'],
                          capture_output=True, text=True, timeout=600, env=dict(os.environ, EFC_STRICT='1', EFC_FIX_SINCE='1'))
    open(d + '/g.ef', 'w').write(dump.stdout)
    log = 'tests/reference/minitwit_gdpr.log'
    if True:
        a = run(['--formula', G + 'minitwit_gdpr.mfotl', '--sig', G + 'minitwit_gdpr.sig', '--func', G + 'gdpr.py',
                 '--fix-since', '--json', '--log', log])
        b = run(['--program', d + '/g.ef', '--func', G + 'gdpr.py', '--json', '--log', log])
        check('gdpr --json', a.returncode == 0 and untimed(a.stdout) == untimed(b.stdout), b.stderr[:300])

    # 2. refusals
    cases = [
        ('event A(int);\nsection fixpoint;\nrule +B(x) := trigger { A(x) ;\n', 'line 3'),
        ('event A(int);\nevent B(int);\nsection once;\nrule +B(x) := trigger { A(x) } validate { !A(x) };\n',
         'validate needs a delay'),
        ('event A(int);\nevent B(int);\nrule +B(x) := trigger { A(x) };\n', 'line 3: a rule before the first section'),
        ('pyinit {\nD = {\n}\n}\nevent A(int);\n', 'line 4: a line `}` alone ends the Python body above'),
        ('event A(int);\nsection fixpoint;\nrule +C(x) := trigger { A(x) };\n', 'a relation is not declared'),
        ('fun not(x:int) : int {\n    return 1\n}\nevent A(int);\n',
         'not is a built-in function, which the tool runs as it is'),
        ('sfun not(x:int) : int {\n    return 1\n}\nevent A(int);\n',
         'not is a built-in function, which the tool runs as it is'),
        ('sfun f() : int {\n    return 1\n}\nevent A(int);\n', 'a function declared with sfun has no arguments'),
    ]
    # numbers of arguments, checked on the file: a rule's event, a function in a filter, a rule's argument, an aggregation
    cases += [
        ('event A(int);\nevent B(int, int);\nsection once;\nrule +B(x) := trigger { A(x) };\n',
         'a rule for B has 1 argument; B is declared with 2 arguments'),
        ('event A(int);\nevent B(int);\nfun f(x:int) : int {\n    return x\n}\nsection once;\n'
         'rule +B(x) := trigger { A(x) if f(x, x) == 1 };\n', 'the function f is applied to 2 arguments; it is declared with 1 argument'),
        ('event A(int);\nevent B(int);\nfun f(x:int, y:int) : int {\n    return x\n}\nsection once;\n'
         'rule +B(f(x)) := trigger { A(x) };\n', 'the function f is applied to 1 argument; it is declared with 2 arguments'),
        ('event A(int);\nevent B(int, int);\nfun f(x:int, y:int) : int {\n    return x\n}\n'
         'agg let S(x:int, n:int) := SUM(f(x)) group_by [x] over {\n  A(x)\n};\nsection once;\n'
         'rule +B(x, n) := trigger { S(x, n) };\n', 'the function f is applied to 1 argument; it is declared with 2 arguments'),
    ]
    # a wrong number of arguments is refused also where it has no effect: an unread let or filter let, a branch that
    # drops out; and in a filter let that a rule reads (which the tool once ran without an error, and wrongly)
    cases += [(text, 'the function f is applied to 2 arguments; it is declared with 1 argument') for text in [
        'event A(int);\nevent B(int);\nfun f(x:int) : int {\n    return x\n}\nlet D(x:int) := {\n  A(x)\n    if f(x, x) == 1\n}\nsection once;\nrule +B(x) := trigger { A(x) };\n',
        'event A(int);\nevent B(int);\nfun f(x:int) : int {\n    return x\n}\nfilter let F(x:int) := {\n  A(x)\n    if f(x, x) == 1\n}\nsection once;\nrule +B(x) := trigger { A(x) };\n',
        'event A(int);\nevent B(int);\nfun f(x:int) : int {\n    return x\n}\nsection once;\nrule +B(x) := trigger { A(x) if false & f(x, x) == 1 };\n',
        'event A(int);\nevent B(int);\nfun f(x:int) : int {\n    return x\n}\nsection once;\nrule +B(x) := trigger { A(x) if true | f(x, x) == 1 };\n',
        'event A(int);\nevent B(int);\nfun f(x:int) : int {\n    return x\n}\nfilter let F(x:int) := {\n  A(x)\n    if f(x, x) == 1\n}\nsection once;\nrule +B(x) := trigger { A(x) if F(x) };\n']]
    for i, (text, part) in enumerate(cases):
        p = f'{d}/r{i}.ef'; open(p, 'w').write(text)
        r = run(['--program', p], inp='')
        check(f'refusal {i}', refused(r, part) and f"the program '{p}'" in r.stderr, r.stderr[:300])
    # the same file with the function applied to its number of arguments loads and runs
    p = d + '/arity_ok.ef'; open(p, 'w').write('event A(int);\nevent B(int);\nfun f(x:int) : int {\n    return x\n}\nsection once;\nrule +B(x) := trigger { A(x) if f(x) == 1 };\n')
    r = run(['--program', p], inp='@1 A(1);\n')
    check('a function applied to its number of arguments', r.returncode == 0 and 'B(1)' in r.stdout, r.stdout[:300] + r.stderr[:300])
    p = d + '/r0.ef'
    for opt in (['--formula', p], ['--sig', p], ['--fix-since'], ['--unverified'], ['--complexity']):
        r = run(['--program', p] + opt, inp='')
        check(f'--program with {opt[0]}', refused(r, 'cannot be given with ' + opt[0]), r.stderr[:300])
    r = run([], inp='')
    check('no policy', refused(r, '--formula FILE (or --program FILE.ef)'), r.stderr[:300])

    # labels (--label): found apart from the reader, matched with its rules, or the file is refused
    L = 'event A(int);\nevent B(int);\n'
    lab = [('labels with a quote and `rule` in them, and a rule without one',
            L + 'section once;\n@<say "rule"> rule +B(x) := trigger { A(x) if x == 5 };\n'
                'section once;\nrule -B(x) := trigger { A(x) & B(x) if x == 9 };\n@name.2 rule +B(y) := trigger { A(y) };\n',
            ['B(5): "say "rule""', 'B(6): "name.2"']),
           ('a label on a let, and none on the rule',
            L + 'section once;\n@<the let> let Q(x:int) := { A(x) }\nrule +B(x) := trigger { Q(x) };\n', [None])]
    for name, text, want in lab:
        p = d + '/lab.ef'; open(p, 'w').write(text)
        # the text as it is, unescaped, as for --formula and the old tool
        r = run(['--program', p, '--label'], inp='@1 A(5) A(6);\n')
        got = re.findall(r'\[Enforcer:Label\] Cause (.*)', r.stdout)
        exp = want if want != [None] else ['B(5): ', 'B(6): ']
        check(name, r.returncode == 0 and got == exp, r.stdout[:300] + r.stderr[:300])
    # The scan is refused only with --label, and only if its rules do not match the reader's. No file is known that
    # the reader accepts and the scan cannot match: a label at the start of each line of the dumps of the first 40
    # tests (6306 files, 230 accepted) gave none. So that refusal has no test.
    # Without --func, a Python error names the program, not --func
    p = d + '/area.ef'
    open(p, 'w').write('event A(int);\nevent B(int);\nfun area(x:int) : int {\n}\nsection once;\n'
                       'rule +B(x) := trigger { A(x) if area(x) == 1 };\n')
    r = run(['--program', p], inp='@1 A(1);\n')
    check('a Python error without --func names the program', r.returncode == 1 and
          f"loading the Python of the program '{p}' (its pyinit, or else its fun and tfun bodies): IndentationError" in r.stderr
          and '--func' not in r.stderr and 'program.py' in r.stderr, r.stderr[:300])
    # a label with `>`: the printer writes `@<a>b>`, which the reader takes as `@<a>` and the text `b>`
    p = d + '/lab.ef'
    open(p, 'w').write(L + 'section once;\n@<a>b> rule +B(x) := trigger { A(x) };\n')
    r = run(['--program', p, '--label'], inp='@1 A(5);\n')
    check('a label with `>` is refused, not shifted', r.returncode == 1 and r.stdout == '', r.stdout[:300] + r.stderr[:300])

    # `_` in a guard is a variable (EF.lean): the two valuations of A(x, _) count twice, so CNT is 2 and B(2) is
    # caused; reading `_` as the compiler's wildcard would give CNT 1 and C(1) instead (by hand, Hector's case)
    p = d + '/wild.ef'
    open(p, 'w').write('event A(int, int);\nevent B(int);\nevent C(int);\n'
                       'agg let Cnt(c:int, x:int) := CNT(x) group_by [x] over {\n  A(x, _)\n};\nsection fixpoint;\n'
                       'rule +B(c) := trigger { Cnt(c, x) if c == 2 };\nrule +C(c) := trigger { Cnt(c, x) if c == 1 };\n')
    r = run(['--program', p], inp='@0 A(1, 1) A(1, 2);\n')
    check('`_` is a variable: B(2), no C', r.returncode == 0 and r.stdout ==
          '[Enforcer] @0 reactively commands:\nCause:\nB(2)\nOK.\n[Enforcer] @0 nothing to do proactively.\n', r.stdout + r.stderr)

    # the printer
    def dump(formula, sig, py=None):
        for n, t in (('pf.mfotl', formula), ('pf.sig', sig)): open(d + '/' + n, 'w').write(t)
        return subprocess.run([EFC, 'dump-ef', d + '/pf.mfotl', d + '/pf.sig'] + ([py] if py else []),
                              capture_output=True, text=True, timeout=300)
    r = dump('ALWAYS (FORALL x. Fl(x) AND x = 0.30000000000000004 IMPLIES B(1))', 'Fl(x:float)\nB(x:int)+\n')
    open(d + '/pf.ef', 'w').write(r.stdout)
    b = run(['--program', d + '/pf.ef'], inp='@1 Fl(0.30000000000000004);\n@2 Fl(0.3);\n')
    check('a float is written exactly', r.returncode == 0 and '0.30000000000000004' in r.stdout and
          b.stdout.count('Cause:') == 1 and '@1 reactively commands:\nCause:\nB(1)' in b.stdout, r.stderr + b.stdout + b.stderr)
    r = dump('ALWAYS (FORALL x. St(x) AND x = "a\\"b" IMPLIES B(1))', 'St(x:string)\nB(x:int)+\n')
    check('a string with a quote: not written', r.returncode == 1 and r.stdout == '' and
          'cannot be written in a .ef file (it has a quote' in r.stderr, r.stdout[:200] + r.stderr)
    r = dump('ALWAYS ({"a>b"}{FORALL x. St(x) IMPLIES B(1)})', 'St(x:string)\nB(x:int)+\n')
    check('a label with `>`: not written', r.returncode == 1 and r.stdout == '' and
          'cannot be written in a .ef file (it has a `>`' in r.stderr, r.stdout[:200] + r.stderr)
    open(d + '/pf.py', 'w').write('D = {\n    1: 2\n}\n\ndef succ(x):\n    return D.get(x, x + 1)\n')
    r = dump('ALWAYS (FORALL x. A(x) IMPLIES B(succ(x)))', 'A(x:int)\nB(x:int)+\nfun succ(x: int) : int\n', d + '/pf.py')
    open(d + '/pf.ef', 'w').write(r.stdout)
    want = run(['--formula', d + '/pf.mfotl', '--sig', d + '/pf.sig', '--func', d + '/pf.py'], inp='@1 A(1);\n@2 A(5);\n')
    b = run(['--program', d + '/pf.ef'], inp='@1 A(1);\n@2 A(5);\n')
    check('pyinit indented: a line `}` alone in the Python file', r.returncode == 0 and '\n    }\n' in r.stdout and
          want.returncode == 0 and b.stdout == want.stdout and 'B(2)' in b.stdout, b.stdout[:300] + b.stderr[:300])
    i = r.stdout.index('pyinit {\n') + 9; j = r.stdout.index('\n}\n', i)
    old = '\n'.join(l[4:] if l.startswith('    ') else l for l in r.stdout[i:j].split('\n')).replace('\n}\n', '\n} \n')
    open(d + '/pf.ef', 'w').write(r.stdout[:i] + old + r.stdout[j:])
    b = run(['--program', d + '/pf.ef'], inp='@1 A(1);\n@2 A(5);\n')
    check('pyinit not indented (written before): read as it is', b.stdout == want.stdout, b.stdout[:300] + b.stderr[:300])

    # names: a variable or a let with a name that the reader does not take, or takes for something else (`_`, `true`),
    # gets another one in the text; an event keeps its name or is refused
    AB = 'A(x:int)\nB(x:int)+\nE(x:int, y:int)\n'
    def same(name, formula, sig=AB, log='@1 A(1) E(1, 2);\n@2 A(2) E(1, 1) E(2, 1);\n', cond=lambda t: True):
        r = dump(formula, sig)
        open(d + '/pf.ef', 'w').write(r.stdout)
        want = run(['--formula', d + '/pf.mfotl', '--sig', d + '/pf.sig'], inp=log)
        b = run(['--program', d + '/pf.ef'], inp=log)
        check('names: ' + name, r.returncode == 0 and want.returncode == 0 and 'Cause:' in want.stdout and
              want.stdout == b.stdout and cond(r.stdout), r.stderr[:300] + b.stderr[:300] + b.stdout[:300])
    for v in ("x'", "x''", 'x!', '1x', '_', 'true', 'false', 'if', 'or', 'let', 'rule', 'int'):
        same(f'variable {v}', f'ALWAYS (FORALL {v}. (((ONCE A({v})) AND A({v})) IMPLIES B({v})))')
    for v in ("e'", 'e!', 'true'):
        same(f'let {v}', f'LET {v}(x) = (ONCE A(x)) IN ALWAYS (FORALL x. (({v}(x) AND A(x)) IMPLIES B(x)))')
    same('group and result of an aggregation',
         "ALWAYS (FORALL n', g!. ((n' <- CNT(true; g!; (ONCE E(g!, true))) AND A(g!)) IMPLIES B(n')))")
    same("x' and x! are two variables", "ALWAYS (FORALL x', x!. ((E(x', x!) AND (ONCE A(x'))) IMPLIES B(x!)))",
         cond=lambda t: 'x_.1' in t and 'x_.2' in t)
    # the compiler numbers the second `x_` itself: x_.1 is taken
    same("x' where x_.1 is taken",
         "ALWAYS (FORALL x_. (A(x_) IMPLIES B(x_))) AND ALWAYS (FORALL x_, x'. ((E(x_, x') AND (ONCE A(x_))) IMPLIES B(x')))",
         cond=lambda t: 'x_.1' in t and 'x_.2' in t)
    same('a dot in an unused event', 'ALWAYS (FORALL x. (A(x) IMPLIES B(x)))', AB + 'a.b(x:int)\n', cond=lambda t: 'event a.b(int);' in t)
    for e, f in (("B'", "ALWAYS (FORALL x. (A(x) IMPLIES B'(x)))"), ('C!', 'ALWAYS (FORALL x. (A(x) IMPLIES C!(x)))'),
                 ('if', 'ALWAYS (FORALL x. (A(x) IMPLIES if(x)))'), ('a-b', 'ALWAYS (FORALL x. (A(x) IMPLIES B(x)))')):
        r = dump(f, AB + e + '(x:int)+\n')
        check(f'names: event {e}: not written', r.returncode == 1 and r.stdout == '' and
              f'the event {e} cannot be written in a .ef file' in r.stderr, r.stdout[:200] + r.stderr)
    r = dump('ALWAYS (FORALL x. (A(x) IMPLIES B(x)))', AB + 'a#b(x:int)\n')
    check('names: # in an event: the signature is refused', r.returncode == 1 and r.stdout == '', r.stdout[:200] + r.stderr)

    # 3. old examples
    old = {'examples/case_study/edg-gdpr/policy.ef': None, 'examples/paper_gdpr/paper.ef': None}
    for f in old:
        text = subprocess.run(['git', 'show', 'before-cleanup:' + f], capture_output=True, text=True).stdout
        p = d + '/old.ef'; open(p, 'w').write(text)
        r = run(['--program', p], inp='@0 tick()\n')
        check(f, r.returncode == 0 and 'panicked' not in r.stderr, r.stderr[:300])

print(f'{ok} passed, {len(bad)} failed')
for n, why in bad:
    print('FAIL', n, '|', why if '-v' in sys.argv else why.split('\n')[0])
sys.exit(1 if bad else 0)
