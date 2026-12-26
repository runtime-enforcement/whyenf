#!/bin/bash
# Does the compiler compute what the example of proofs/Proof/New/Example/ assumes? Runs its functions and fails if one of the
# equations is wrong (see proofs/CheckExample.lean). It builds what it needs; build lean/engine first (Mathlib, Aeneas).
set -e
cd "$(dirname "$0")/proofs"
# not `lake env lean`: see check-trusted.sh
lake --log-level=error lean CheckExample.lean
