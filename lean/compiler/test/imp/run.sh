#!/bin/sh
# Suppressing `f → g`: `f` must be made true and `g` false. Before the fix, the compilers
# accepted observable.mfotl (`B` observable) with the only rule `+A() if !B()`; on
# `@0 B(); @2 B() C();` the output then violates the formula.
set -e
d=$(dirname "$0"); efc=${EFC:-$d/../../.lake/build/bin/efc}
if "$efc" dump-ef "$d/observable.mfotl" "$d/observable.sig" >/dev/null 2>&1; then
  echo "FAIL: observable.mfotl must be refused"; exit 1; fi
"$efc" dump-ef "$d/both.mfotl" "$d/both.sig" > "${TMPDIR:-/tmp}/imp.ef"
grep -q "^rule +A()" "${TMPDIR:-/tmp}/imp.ef" && grep -q "^rule -B()" "${TMPDIR:-/tmp}/imp.ef"
echo "imp: ok"
