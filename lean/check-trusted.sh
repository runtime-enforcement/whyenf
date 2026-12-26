#!/bin/bash
# Is the trusted part complete? Lists what the statements `Enforces` and `RunsEF` depend on, and fails if a definition
# of it lies outside trusted/, the translated engine, `Efc.Compiles`, `Efc.EfLoad.Loads` and the libraries (see
# proofs/CheckTrusted.lean). The same, by itself, for the draft of a new text in trusted/Spec/.
# Then counts the lines of trusted/, without blank lines, imports, namespaces and headers.
# Build lean/proofs first.
set -e
cd "$(dirname "$0")/proofs"
# not `lake env lean`: the modules trusted.* belong to four packages, which only Lake sorts out
lake --log-level=error lean CheckTrusted.lean
cd ../trusted
python3 - <<'PY'
import re, glob
PARTS = [('for policies (Enforces)', 'Traces MFOTL Syntax Policy Enforces Program Engine CollectionTypes Collections'),
         ('for .ef programs, besides these (RunsEF)', 'Source EF Algorithm1 RunsEF'),
         ('for .ef programs, in no statement', 'ReadEF'),
         ('draft of a new text for policies', 'Spec/Policy Spec/Values Spec/Tool')]
files = [f for _, fs in PARTS for f in fs.split()]
assert sorted(f + '.lean' for f in files) == sorted(glob.glob('**/*.lean', recursive=True)), 'a file of trusted/ is not counted'
for name, fs in PARTS:
    total = 0
    print(name)
    for f in fs.split():
        text = re.sub(r'\A/-.*?-/\n', '', open(f + '.lean').read(), flags=re.S)
        n = sum(1 for l in text.split('\n') if l.strip() and not re.match(r'(import|namespace|end|open|section|variable|set_option)\b|end$|/-!', l))
        total += n; print(f'{n:5} {f}.lean')
    print(f'{total:5} lines')
PY
