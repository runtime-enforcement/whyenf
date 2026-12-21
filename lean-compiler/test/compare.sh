#!/bin/bash
# compare.sh STAGE: compare the dumps of a stage by the OCaml and the Lean compilers, on
# all the formulas of the repository and of the benchmarks.
stage=$1
cd "$(dirname "$0")/../.."
same=0; diff=0; both=0; onlyo=0; onlyl=0
for f in $(find . ~/Git/whyenf/eval/enforcement/benchmarks -name "*.mfotl" -not -path "*/_build/*" -not -path "*/.lake/*" 2>/dev/null | sort -u); do
  o=$(ENFFLASH_DUMP=$stage timeout 20 ./_build/default/bin/enfflash.exe -formula $f 2>/dev/null); oc=$?
  l=$(timeout 20 ./lean-compiler/.lake/build/bin/efc dump-$stage $f 2>/dev/null); lc=$?
  if [ $oc -ne 0 ] || ! [[ "$o" == \(* ]]; then
    if [ $lc -ne 0 ]; then both=$((both+1)); else onlyl=$((onlyl+1)); echo "LEAN ONLY $f"; fi
  elif [ $lc -ne 0 ]; then onlyo=$((onlyo+1)); echo "OCAML ONLY $f"
  elif [ "$o" == "$l" ]; then same=$((same+1))
  else diff=$((diff+1)); echo "DIFF $f"; fi
done
echo "$stage: same=$same diff=$diff bothfail=$both ocamlonly=$onlyo leanonly=$onlyl"
