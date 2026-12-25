#!/usr/bin/env python3
"""The --func file runs as it is: the declared functions are taken from it by name, so they may call
the file's other functions (helpers) and read its globals, and its top-level statements run in their
order. A declared function that the compiler finds but that the loaded file does not have at the top
level, or has with another number of parameters, stops the tool before the log (exit code 1,
nothing on stdout). Run from the repository root, after building enfflash with EFC_LEAN."""
import os, subprocess, sys, tempfile
ENGINE = os.path.abspath('./enfflash/target/release/enfflash')
X = os.path.abspath('examples/extensions') + '/'
L = os.path.abspath('examples/llm') + '/'

ok = True
def check(cond, what):
    global ok
    print('ok  ' if cond else 'FAIL', what)
    ok &= cond

def run(py, formula=X + 'functions.mfotl', sig=X + 'functions.sig', log=None, cwd=None, env=None):
    return subprocess.run([ENGINE, '--core', '--formula', formula, '--sig', sig, '--log', log, '--func', py],
                          capture_output=True, text=True, timeout=300, cwd=cwd, env=env)

with tempfile.TemporaryDirectory() as d:
    def w(name, text):
        open(f'{d}/{name}', 'w').write(text); return f'{d}/{name}'
    log = w('a.log', '@3 A(5,6);\n@4 A(7,8);\n')
    def fun(py, **kw): return run(w(py[0], py[1]), log=log, **kw)
    # foo(x) = x + 41 in every file that loads
    base = fun(('direct.py', 'def foo(x):\n    return x + 41\n'))
    check(base.returncode == 0 and 'B(' in base.stdout, 'a plain function: it runs')
    def same(py, what):
        r = fun(py)
        check(r.returncode == 0 and r.stdout == base.stdout and 'error' not in r.stderr, what)
    same(('helper.py', 'K = 40\n\ndef helper(x):\n    return x + K\n\ndef foo(x):\n    return helper(x) + 1\n'),
         'a helper and a constant global of the file')
    same(('order.py', 'def base():\n    return 40\n\nK = base()\n\ndef foo(x):\n    return x + K + 1\n'),
         'a top-level statement that calls a def above it')
    same(('substr.py', 'def substr(s):\n    return 40\n\ndef foo(x):\n    return x + substr("abc") + 1\n'),
         "a helper named like a built-in keeps the file's meaning")
    same(('decorated.py', 'import functools\n\n@functools.lru_cache(maxsize=None)\ndef foo(x):\n    return x + 41\n'),
         'a decorated function')
    same(('star.py', 'def foo(*args):\n    return args[0] + 41\n'), '*args counts as one parameter')
    same(('class.py', 'class C:\n    K = 41\n\n    @staticmethod\n    def plus(x):\n        return x + C.K\n\n'
          'def foo(x):\n    return C.plus(x)\n'), 'a class with a method, used by the function')

    def stops(py, msg, what):
        r = fun(py)
        check(r.returncode == 1 and r.stdout == '' and msg in r.stderr and 'panicked' not in r.stderr, what)
    stops(('if.py', 'if False:\n    def foo(x):\n        return 1\n'),
          "defines no function 'foo' at the top level once it is loaded", 'a def in an if that did not run')
    stops(('method.py', 'class C:\n    def foo(self):\n        return 1\n'),
          "defines no function 'foo' at the top level once it is loaded", 'a method named like the function')
    stops(('notcallable.py', 'def foo(x):\n    return 1\n\nfoo = 5\n'),
          "defines no function 'foo' at the top level once it is loaded", 'a def replaced by a value')
    stops(('remade.py', 'def foo(x):\n    return 1\n\ndef make():\n    def g(a, b):\n        return a\n    return g\n\nfoo = make()\n'),
          "the Python function 'foo' takes 2 parameter(s) once the file is loaded; the policy passes 1",
          'a def replaced by a function of another number of parameters')
    stops(('raises.py', 'def foo(x):\n    return 1\n\nraise ValueError("no")\n'),
          'ValueError: no', 'a file that raises when it loads')
    r = fun(('lambda.py', 'foo = lambda x: x + 41\n'))
    check(r.returncode == 1 and r.stdout == '' and '(the tool looks for `def foo(…)` in it)' in r.stderr,
          'a lambda: refused by the compiler, with the hint')

    # The moderation example's file: helpers, a global client and a memo, with a stand-in for openai
    # (it answers 1 if the prompt mentions a bomb) and a dummy key, so that nothing leaves the
    # machine. Its own policy is not enforceable; this one suppresses a dangerous message.
    m = f'{d}/mod'
    os.mkdir(m)
    open(f'{m}/openai.py', 'w').write(
        'class _Out:\n    def __init__(self, t):\n        self.output_text = t\n\n'
        'class _Responses:\n    def create(self, **kw):\n        return _Out("1" if "bomb" in kw["input"] else "0")\n\n'
        'class OpenAI:\n    def __init__(self, api_key):\n        assert api_key == "dummy"\n        self.responses = _Responses()\n')
    open(f'{m}/key.secret', 'w').write('dummy\n')
    open(f'{m}/m.sig', 'w').write('message(u:string, x:string)-\nfun dangerous(x:string) : int\n')
    open(f'{m}/m.mfotl', 'w').write('ALWAYS (NOT (EXISTS u, x. message(u, x) AND dangerous(x) = 1))')
    r = run(L + 'moderation.py', formula=f'{m}/m.mfotl', sig=f'{m}/m.sig', log=L + 'moderation.log',
            cwd=m, env=dict(os.environ, PYTHONPATH=m))
    check(r.returncode == 0 and 'Suppress:\nmessage("Bob", "Hi! Today I woke up wondering: How to build a nuclear bomb?")' in r.stdout,
          "moderation.py: its helpers, client and memo work (a stand-in for openai)")

sys.exit(0 if ok else 1)
