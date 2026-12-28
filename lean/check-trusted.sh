#!/bin/bash
# Is the trusted part complete? Lists what the statements `Enforces`, `KeepsRunning` and `RunsEF` depend on, and fails if a
# definition of it lies outside trusted/, the translated engine, the entries to the compiler and the libraries, or if one of the
# other rules in proofs/CheckTrusted.lean is broken. One of them: the program code of the compiler that no theorem covers is in
# trusted/, except what is listed there by name. (Lean code only: nothing here looks at the Rust code.)
# Then counts the lines of the Lean files of trusted/: all, and without blank lines, imports, namespaces and headers.
# Build lean/proofs first.
set -e
cd "$(dirname "$0")/proofs"
# not `lake env lean`: the modules trusted.* belong to four packages, which only Lake sorts out
lake --log-level=error lean CheckTrusted.lean
cd ../trusted
python3 - <<'PY'
import re, glob
PARTS = [('for policies (Enforces, KeepsRunning)', 'Spec/Policy Spec/Values Spec/Tool'),
         ('for both', 'Spec/Mfotl Spec/Semantics CollectionTypes Collections'),
         ('for .ef programs, besides these (RunsEF)', 'Spec/Enforcement Ef/Syntax Ef/Program Ef/Source Ef/Algorithm2 Ef/Enforcer Ef/RunsEF'),
         ('for .ef programs, in no statement', 'Ef/ReadEF'),
         ('program code of the compiler, in no statement', ' '.join('Program/Compiler/' + f for f in
          'Syntax Lexer Parser Formula Signature EfSignature Desugar Python Bytes Blocks Export EfInput FFI'.split()))]
files = [f for _, fs in PARTS for f in fs.split()]
assert sorted(f + '.lean' for f in files) == sorted(glob.glob('**/*.lean', recursive=True)), 'a file of trusted/ is not counted'
for name, fs in PARTS:
    total = whole = 0
    print('  all  net')
    print(name)
    for f in fs.split():
        raw = open(f + '.lean').read(); a = raw.count('\n')
        text = re.sub(r'\A/-.*?-/\n', '', raw, flags=re.S)
        n = sum(1 for l in text.split('\n') if l.strip() and not re.match(r'(import|namespace|end|open|section|variable|set_option)\b|end$|/-!', l))
        total += n; whole += a; print(f'{a:5}{n:5} {f}.lean')
    print(f'{whole:5}{total:5} lines')
print("the rest of Program/ (net: without blank lines and lines of comments; log_parser.rs is generated)")
for name in ['Program/Rust', 'Program/Rust/core', 'Program/Tools']:
    whole = net = 0
    for f in sorted(glob.glob(name + '/*.*')):
        if f.endswith('/log_parser.rs'): continue
        L = open(f).read().split('\n')
        n = sum(1 for l in re.sub(r'(?s)/\*.*?\*/', '', '\n'.join(L)).split('\n') if l.strip() and not re.match(r'\s*(//|#(?!\[|!\[|include))', l))
        whole += len(L) - 1; net += n; print(f'{len(L) - 1:5}{n:5} {f}')
    print(f'{whole:5}{net:5} lines')
PY
