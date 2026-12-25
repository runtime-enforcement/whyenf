#!/usr/bin/env python3
"""The errors that depend on the data, from the root of the repository: the tool stops with a message
and exit code 1, after printing the steps done before; the state file is not written. One case per error:
each log's first entry succeeds, its second stops the tool."""
import os, subprocess, sys, tempfile
ENGINE = './enfflash/target/release/enfflash'
ENV = dict(os.environ, PATH='/usr/bin:' + os.environ['PATH'])
ok = True

def check(cond, what):
    global ok
    ok &= bool(cond)
    print('ok  ' if cond else 'FAIL', what)

SIG = '''A(x:int, y:int)
ST(x:int, s:string)
FL(x:int, y:float)
B(x:int)+
D(x:float)+
W(s:string)+
Z(x:int, y:int)+
fun big(x:int): int
fun lst(x:int): int
fun rais(x:int): int
fun quit(x:int): int
fun str1(x:int): int
fun bool1(x:int): int
fun none1(x:int): int
afun wide(x:int): (int, int)
afun nolist(x:int): (int, int)
afun odd(x:int): (int, int)
afun boom(x:int): (int, int)
afun strcell(x:int): (int, int)
afun bcell(x:int): (int, int)
fun fl(x:int): float
'''
# each function behaves on x = 1, and not on x = 2
PY = '''def big(x):
    return 2**63 if x == 2 else x
def lst(x):
    return [x] if x == 2 else x
def rais(x):
    if x == 2:
        raise ValueError("bad")
    return x
def quit(x):
    if x == 2:
        import sys
        sys.exit(3)
    return x
def str1(x):
    return "a" if x == 2 else x
def bool1(x):
    return True if x == 2 else x
def none1(x):
    return None if x == 2 else x
def wide(rows):
    return [[1, 2, 3]] if any(r[0] == 2 for r in rows) else [[1, 2]]
def nolist(rows):
    return 7 if any(r[0] == 2 for r in rows) else [[1, 2]]
def odd(rows):
    return [[1, None]] if any(r[0] == 2 for r in rows) else [[1, 2]]
def boom(rows):
    if any(r[0] == 2 for r in rows):
        raise ValueError("bad")
    return [[1, 2]]
def bcell(rows):
    return [[True, 2]]
def fl(x):
    return x
def strcell(rows):
    return [["a", 1]] if any(r[0] == 2 for r in rows) else [[1, 1]]
'''
A = lambda f: f'ALWAYS (FORALL x, y. A(x,y) IMPLIES B({f}))'
T = lambda f: f'ALWAYS (FORALL x, y, p, q. A(x,y) AND [p, q] <- {f}([x];; A(x,z)) IMPLIES Z(p,q))'
CASES = [  # what, policy, log, the output of the first entry, the message
    ('div by zero', A('x / y'), '@1 A(6,2);\n@2 A(7,0);', 'B(3)', 'division by zero in div(7, 0)'),
    ('fdiv by zero', 'ALWAYS (FORALL x, y. FL(x,y) IMPLIES D(1.0 /. y))', '@1 FL(1,2.0);\n@2 FL(1,0.0);', 'D(0.5)',
     'division by zero in fdiv(1.0, 0.0)'),
    ('add overflow', A('x + y'), '@1 A(1,1);\n@2 A(9223372036854775807,1);', 'B(2)',
     'integer overflow in add(9223372036854775807, 1)'),
    ('sub overflow', A('x - y'), '@1 A(1,1);\n@2 A(-9223372036854775808,1);', 'B(0)',
     'integer overflow in sub(-9223372036854775808, 1)'),
    ('mul overflow', A('x * y'), '@1 A(1,1);\n@2 A(9223372036854775807,3);', 'B(1)',
     'integer overflow in mul(9223372036854775807, 3)'),
    ('div overflow', A('x / y'), '@1 A(1,1);\n@2 A(-9223372036854775808,-1);', 'B(1)',
     'integer overflow in div(-9223372036854775808, -1)'),
    ('usub overflow', A('-x'), '@1 A(1,1);\n@2 A(-9223372036854775808,1);', 'B(-1)',
     'integer overflow in usub(-9223372036854775808)'),
    ('pow overflow', A('x ** y'), '@1 A(2,3);\n@2 A(2,64);', 'B(8)', 'integer overflow in pow(2, 64)'),
    ('pow, negative exponent', A('x ** y'), '@1 A(2,3);\n@2 A(2,-1);', 'B(8)',
     'pow(2, -1): the exponent must be between 0 and 4294967295'),
    ('pow, exponent beyond 32 bits', A('x ** y'), '@1 A(2,3);\n@2 A(1,4294967296);', 'B(8)',
     'pow(1, 4294967296): the exponent must be between 0 and 4294967295'),
    ('int_of_float too large', 'ALWAYS (FORALL x, y. FL(x,y) IMPLIES B(int_of_float(y)))',
     '@1 FL(1,2.5);\n@2 FL(1,100000000000000000000.0);', 'B(2)', 'int_of_float(1e20): the value does not fit in 64 bits'),
    ('int_of_float of NaN', 'ALWAYS (FORALL x, y. FL(x,y) IMPLIES B(int_of_float(y **. 0.5)))',
     '@1 FL(1,4.0);\n@2 FL(1,-1.0);', 'B(2)', 'int_of_float(NaN): the value does not fit in 64 bits'),
    ('substr, negative position', 'ALWAYS (FORALL x, s. ST(x,s) IMPLIES W(substr(s, 0, x)))',
     '@1 ST(2,"abc");\n@2 ST(-1,"abc");', 'W("ab")', 'substr("abc", 0, -1): a position is negative'),
    ('substr inside a character', 'ALWAYS (FORALL x, s. ST(x,s) IMPLIES W(substr(s, 0, x)))',
     '@1 ST(2,"abc");\n@2 ST(1,"éa");', 'W("ab")', 'substr("éa", 0, 1): position 1 is not a character boundary'),
    ('match, invalid pattern', 'ALWAYS (FORALL x, s, r. ST(x,s) AND ST(0,r) AND (match(s, r) = 1) IMPLIES W(s))',
     '@1 ST(1,"abc") ST(0,"a");\n@2 ST(1,"abc") ST(0,"[");', 'W("a"), W("abc")',
     'match: invalid pattern "[": unterminated character set'),
    # A built-in, SUM, AVG, STD, MIN, MAX or MED on a value of another type: the tool checks it, but every value is
    # checked where it comes in (the log, a Python result, a cell of a table function), so no case reaches it.
    ('table function returns a cell of another type', 'ALWAYS (FORALL x, y, p, q. A(x,y) AND [p, q] <- strcell([x];; A(x,z)) IMPLIES B(p + q))',
     '@1 A(1,1);\n@2 A(2,1);', 'B(2)', 'the table function strcell returned string "a" in column 1; the signature declares int'),
    ('SUM overflow', 'ALWAYS (FORALL x, s, y. A(x,y) AND s <- SUM(z; x; ONCE A(x,z)) IMPLIES B(s))',
     '@1 A(1,9223372036854775807);\n@2 A(1,1);', 'B(9223372036854775807)',
     'integer overflow in SUM: the sum does not fit in 64 bits'),
    ('Python function raises', A('rais(x)'), '@1 A(1,1);\n@2 A(2,1);', 'B(1)',
     'the Python function rais failed on (2): ValueError: bad'),
    ('Python function calls sys.exit', A('quit(x)'), '@1 A(1,1);\n@2 A(2,1);', 'B(1)',
     'the Python function quit failed on (2): SystemExit: 3'),
    ('Python function returns a list', A('lst(x)'), '@1 A(1,1);\n@2 A(2,1);', 'B(1)',
     'the Python function lst returned a value of type list'),
    ('Python function returns None', A('none1(x)'), '@1 A(1,1);\n@2 A(2,1);', 'B(1)',
     'the Python function none1 returned a value of type NoneType'),
    ('Python function returns beyond 64 bits', A('big(x)'), '@1 A(1,1);\n@2 A(2,1);', 'B(1)',
     'the Python function big returned 9223372036854775808, which does not fit in 64 bits'),
    ('Python function returns another type', A('str1(x)'), '@1 A(1,1);\n@2 A(2,1);', 'B(1)',
     'the Python function str1 returned string "a"; the signature declares int'),
    ('table function raises', T('boom'), '@1 A(1,1);\n@2 A(2,1);', 'Z(1, 2)', 'the table function boom failed: ValueError: bad'),
    ('table function returns no list', T('nolist'), '@1 A(1,1);\n@2 A(2,1);', 'Z(1, 2)',
     'the table function nolist returned a value of type int; expected a list of rows'),
    ('table function returns a row of the wrong width', T('wide'), '@1 A(1,1);\n@2 A(2,1);', 'Z(1, 2)',
     'the table function wide returned a row with 3 columns; the policy uses 2'),
    ('table function returns an unknown cell', T('odd'), '@1 A(1,1);\n@2 A(2,1);', 'Z(1, 2)',
     'the table function odd returned a value of type NoneType in column 2'),
]

with tempfile.TemporaryDirectory() as d:
    open(f'{d}/e.sig', 'w').write(SIG)
    open(f'{d}/e.py', 'w').write(PY)
    def run(policy, log, *extra):
        open(f'{d}/p.mfotl', 'w').write(policy + '\n')
        open(f'{d}/p.log', 'w').write(log + '\n')
        return subprocess.run([ENGINE, '--formula', f'{d}/p.mfotl', '--sig', f'{d}/e.sig', '--func', f'{d}/e.py',
                               '--log', f'{d}/p.log', *extra], capture_output=True, text=True, timeout=120, env=ENV)
    for what, policy, log, first, msg in CASES:
        r = run(policy, log)
        check(r.returncode == 1 and f'[enfflash] error, log line 2, time 2: {msg}' in r.stderr
              and msg in r.stderr and 'panicked' not in r.stderr
              and f'@1 reactively commands:\nCause:\n{first}\n' in r.stdout and '@2 reactively' not in r.stdout,
              f'{what}: exit 1, "{msg}", the first entry printed')
    # A wrong argument type in the log: the entry is refused before anything is done.
    r = run(A('x'), '@1 A(1,1);\n@2 A("a",1);')
    check(r.returncode == 1 and 'log error, line 2: the argument 1 of A is a string, but the signature declares int'
          in r.stderr and '@1 reactively commands:\nCause:\nB(1)\n' in r.stdout and '@2' not in r.stdout,
          'a log argument of another type: refused, the first entry printed')
    # How the log is read: a whole number as a string or a float where one is declared, exactly.
    r = run('ALWAYS (FORALL x, s. ST(x,s) IMPLIES W(s))', '@1 ST(1,155752964);\n@2 ST(1,007);')
    check(r.returncode == 1 and 'Cause:\nW("155752964")\n' in r.stdout and 'log error, line 2: the argument 2 of ST is a '
          'number written with a leading zero or as -0, where the signature declares string' in r.stderr,
          'a whole number for a string: its text; 007 refused')
    r = run('ALWAYS (FORALL x, s. ST(x,s) IMPLIES W(s))', '@1 ST(1,-0);')
    check(r.returncode == 1 and 'leading zero or as -0' in r.stderr, '-0 for a string: refused')
    r = run('ALWAYS (FORALL x, y. A(x,y) IMPLIES B(x))', '@1 A(007,-0);')
    check(r.returncode == 0 and 'Cause:\nB(7)\n' in r.stdout, '007 for an int: 7, as before')
    r = run('ALWAYS (FORALL x, y. FL(x,y) IMPLIES D(y /. 2.0))', '@1 FL(1,5);\n@2 FL(1,9007199254740993);')
    check(r.returncode == 1 and 'Cause:\nD(2.5)\n' in r.stdout and 'log error, line 2: the argument 2 of FL is the '
          'integer 9007199254740993, which is not exact as a float (beyond 2^53)' in r.stderr,
          'a whole number for a float: 5.0; beyond 2^53 refused')
    # Events of more than 64 arguments: 007 for a string from the 64th on is refused too (one bit stands for them).
    def wide(n, at, val, ints=()):
        ts = ['int' if i in ints else 'string' for i in range(1, n + 1)]
        vs = ', '.join(f'a{i}' for i in range(1, n + 1))
        open(f'{d}/w.sig', 'w').write('Ev(' + ', '.join(f'a{i}:{t}' for i, t in enumerate(ts, 1)) + ')\nOut(x:string)+\n')
        open(f'{d}/w.mfotl', 'w').write(f'ALWAYS (FORALL {vs}. Ev({vs}) IMPLIES Out(a1))\n')
        vals = ['1' if i in ints else '"s"' for i in range(1, n + 1)]; vals[at - 1] = val
        open(f'{d}/w.log', 'w').write(f'@1 Ev({", ".join(vals)});\n')
        return subprocess.run([ENGINE, '--formula', f'{d}/w.mfotl', '--sig', f'{d}/w.sig', '--log', f'{d}/w.log'],
                              capture_output=True, text=True, timeout=120, env=ENV)
    for n, at in [(65, 65), (70, 70), (70, 64), (70, 63)]:
        r = wide(n, at, '007')
        check(r.returncode == 1 and 'leading zero or as -0' in r.stderr and (f'at place {at}' in r.stderr or
              f'the argument {at} of Ev' in r.stderr), f'{n} arguments, 007 for a string at {at}: refused')
    r = wide(70, 70, '7')
    check(r.returncode == 0 and 'Out("s")' in r.stdout, '70 arguments, 7 for a string at 70: "7"')
    r = wide(70, 66, '007', ints=(66,))
    check(r.returncode == 0 and 'Out("s")' in r.stdout, '70 arguments, 007 for an int at 66: 7, as before')
    # A Python bool where an int is declared: 1 or 0, also in the cells of a table function; an int for a float.
    r = run(A('bool1(x)'), '@1 A(2,1);')
    check(r.returncode == 0 and 'Cause:\nB(1)\n' in r.stdout, 'a Python bool for an int: 1')
    r = run(T('bcell'), '@1 A(1,1);')
    check(r.returncode == 0 and 'Cause:\nZ(1, 2)\n' in r.stdout, 'a bool in an int cell of a table function: 1')
    r = run('ALWAYS (FORALL x, y. A(x,y) IMPLIES D(fl(x) /. 2.0))', '@1 A(3,1);')
    check(r.returncode == 0 and 'Cause:\nD(1.5)\n' in r.stdout, 'a Python int for a float: read as a float')
    # The state file is not written after an error.
    st = f'{d}/s.state'
    r = run(A('x / y'), '@1 A(6,2);\n@2 A(7,0);', '--state', st)
    check(r.returncode == 1 and not os.path.exists(st) and 'B(3)' in r.stdout,
          '--state: no state file after an error')

sys.exit(0 if ok else 1)
