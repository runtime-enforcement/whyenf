#!/bin/bash
# core.sh: compare the program of the engine that the Lean loader (efc dump-core) builds from
# the compiled program with the one the Rust driver builds from the .ef text
# (ENFFLASH_DUMP_CORE), on all the formulas with a signature, and the one the Rust driver
# receives as objects from the compiler linked into it (--formula; build enfflash with
# EFC_LEAN set). Floats are not compared.
cd "$(dirname "$0")/../.."
T=${TMPDIR:-/tmp}/efc-core; rm -rf $T; mkdir -p $T
same=0; diff=0; both=0; onlyl=0; onlyr=0
while IFS=$'\t' read -r f sig fn; do
  [ -z "$sig" ] && continue
  la=(); [ -n "$fn" ] && la=("$fn")
  timeout 60 ./lean-compiler/.lake/build/bin/efc dump-ef $f $sig "${la[@]}" > $T/p.ef 2>/dev/null; ec=$?
  timeout 60 ./lean-compiler/.lake/build/bin/efc dump-core $f $sig "${la[@]}" > $T/l.txt 2>$T/l.err; lc=$?
  if [ $ec -ne 0 ]; then both=$((both+1)); continue; fi
  ENFFLASH_DUMP_CORE=1 timeout 60 ./enfflash/target/release/enfflash --core -p $T/p.ef -l /dev/null > $T/r.txt 2>$T/r.err < /dev/null; rc=$?
  if [ $lc -ne 0 ] && [ $rc -ne 0 ]; then both=$((both+1))
  elif [ $lc -ne 0 ]; then onlyr=$((onlyr+1)); echo "RUST ONLY $f: $(head -c 200 $T/l.err)"
  elif [ $rc -ne 0 ]; then onlyl=$((onlyl+1)); echo "LEAN ONLY $f: $(head -c 200 $T/r.err)"
  elif ! { fa=(); [ -n "$fn" ] && fa=(--func "$fn"); ENFFLASH_DUMP_CORE=1 timeout 60 ./enfflash/target/release/enfflash --core --formula $f --sig $sig "${fa[@]}" 2>/dev/null < /dev/null | cmp -s - $T/l.txt; }; then
    diff=$((diff+1)); echo "FFI DIFF $f"
  elif cmp -s $T/l.txt $T/r.txt; then same=$((same+1))
  else diff=$((diff+1)); echo "DIFF $f"; [ -n "$KEEP" ] && { cp $T/l.txt "$KEEP/$(basename $f).lean"; cp $T/r.txt "$KEEP/$(basename $f).rust"; }; fi
done < <(python3 lean-compiler/test/pairs.py)
echo "core: same=$same diff=$diff bothfail=$both leanonly=$onlyl rustonly=$onlyr"
