#!/bin/bash
# Makes the equations of ../Example/Computed.lean again, when the compiler has changed what it does for the example:
#   1. Run this file (some minutes); it overwrites Computed.lean. If a call has no name or is new, gen.py needs a change.
#   2. Look at the difference (git diff), and put changed results also into `tables` in ../Example/Main.lean and Facts.lean.
#   3. Run lean/check-example.sh: it builds the proof and compares all equations with the real functions.
set -e
cd "$(dirname "$0")/../../.."
export EXAMPLE_CALLS=$(mktemp)
trap 'rm -f "$EXAMPLE_CALLS"' EXIT
lake --log-level=error lean Proof/New/ExampleGen/Dump.lean
python3 Proof/New/ExampleGen/gen.py "$EXAMPLE_CALLS" Proof/New/Example/Computed.lean
