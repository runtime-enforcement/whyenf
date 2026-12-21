#!/bin/sh
# Suppressing `g U_I h` with 0 ∈ I: both `g` and `h` must be made false now.
# Before the fix, the compilers accepted observable.mfotl and suppressed only `h` at the
# current time-point; on `@0 A(1); @1 D(1);` the output then violates the formula.
set -e
d=$(dirname "$0"); efc=${EFC:-$d/../../.lake/build/bin/efc}
if "$efc" dump-ef "$d/observable.mfotl" "$d/observable.sig" >/dev/null 2>&1; then
  echo "FAIL: observable.mfotl must be refused"; exit 1; fi
"$efc" dump-ef "$d/both.mfotl" "$d/both.sig" > "${TMPDIR:-/tmp}/both.ef"
grep -q "^rule -B(x)" "${TMPDIR:-/tmp}/both.ef" && grep -q "^rule -D(x)" "${TMPDIR:-/tmp}/both.ef"
echo "until: ok"
