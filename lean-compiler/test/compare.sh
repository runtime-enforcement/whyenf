#!/bin/bash
# compare.sh STAGE: compare the dumps of a stage by the OCaml and the Lean compilers, on
# all the formulas of the repository and of the benchmarks (with their signatures).
stage=$1
cd "$(dirname "$0")/../.."
same=0; diff=0; both=0; onlyo=0; onlyl=0; nosig=0
while IFS=$'\t' read -r f sig fn; do
  sa=(); case $stage in sformula|formula|convert) sig=;; esac; [ -n "$sig" ] && sa=(-sig "$sig")
  fa=(); la=(); [ "$stage" == ef ] && [ -n "$fn" ] && fa=(-func "$fn") && la=("$fn")
  o=$(ENFFLASH_DUMP=$stage timeout 20 ./_build/default/bin/enfflash.exe $OCAML_FLAGS "${sa[@]}" -formula $f "${fa[@]}" 2>/dev/null < /dev/null); oc=$?
  l=$(timeout 20 ./lean-compiler/.lake/build/bin/efc dump-$stage $f $sig "${la[@]}" 2>/dev/null); lc=$?
  if [ $oc -ne 0 ] || ! [[ "$o" == \(* || "$o" == //* ]]; then
    if [ $lc -ne 0 ]; then both=$((both+1)); else onlyl=$((onlyl+1)); echo "LEAN ONLY $f"; fi
  elif [ $lc -ne 0 ]; then onlyo=$((onlyo+1)); echo "OCAML ONLY $f"
  elif [ "$o" == "$l" ]; then same=$((same+1))
  else diff=$((diff+1)); echo "DIFF $f"; [ -n "$KEEP" ] && { echo "$o" > "$KEEP/$(basename $f).ocaml"; echo "$l" > "$KEEP/$(basename $f).lean"; }; fi
done < <(python3 lean-compiler/test/pairs.py)
echo "$stage: same=$same diff=$diff bothfail=$both ocamlonly=$onlyo leanonly=$onlyl"
