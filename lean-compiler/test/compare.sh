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
# the miniTwitter GDPR policies with -fix-since (EFC_FIX_SINCE), reported apart
gs=0; gd=0
for dir in examples/paper_gdpr/minitwit_gdpr ~/Git/proactive-enforcement-library/miniTwitter_gdpr/policies \
    ~/Git/Lex/example/GDPR; do
  f=$dir/minitwit_gdpr.mfotl; [ -f $f ] || continue
  sa=(); case $stage in sformula|formula|convert) ;; *) sa=(-sig $dir/minitwit_gdpr.sig);; esac
  fa=(); la=(); [ "$stage" == ef ] && fa=(-func $dir/gdpr.py) && la=($dir/gdpr.py)
  o=$(ENFFLASH_DUMP=$stage timeout 300 ./_build/default/bin/enfflash.exe -fix-since "${sa[@]}" -formula $f "${fa[@]}" 2>/dev/null < /dev/null)
  l=$(EFC_FIX_SINCE=1 timeout 300 ./lean-compiler/.lake/build/bin/efc dump-$stage $f "${sa[@]:1}" "${la[@]}" 2>/dev/null < /dev/null)
  if [ -n "$o" ] && [ "$o" == "$l" ]; then gs=$((gs+1)); else gd=$((gd+1)); echo "GDPR DIFF $f"; fi
done
echo "$stage gdpr (-fix-since): same=$gs diff=$gd"
