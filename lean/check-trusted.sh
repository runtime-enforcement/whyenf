#!/bin/bash
# Is the trusted part complete? Lists what the statement `Enforces` depends on, and fails if a definition
# of it lies outside trusted/, the translated engine, `Efc.Compiles` and the libraries (see proofs/CheckTrusted.lean).
# Then counts the lines of trusted/, without blank lines, imports, namespaces and headers.
# Build lean/proofs first.
set -e
cd "$(dirname "$0")/proofs"
# not `lake env lean`: the modules trusted.* belong to four packages, which only Lake sorts out
lake --log-level=error lean CheckTrusted.lean
cd ../trusted
python3 - <<'PY'
import re
F = 'Traces MFOTL Algorithm1 Syntax Policy Enforces Program Engine CollectionTypes Collections'.split()
total = 0
for f in F:
    text = re.sub(r'\A/-.*?-/\n', '', open(f + '.lean').read(), flags=re.S)
    n = sum(1 for l in text.split('\n') if l.strip() and not re.match(r'(import|namespace|end|open|section|variable|set_option)\b|end$|/-!', l))
    total += n; print(f'{n:5} {f}.lean')
print(f'{total:5} lines')
PY
