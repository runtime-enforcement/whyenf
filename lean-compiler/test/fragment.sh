#!/bin/bash
# fragment.sh: how many compiled programs (with events or rules) are in the verified fragment
# (`efc in-fragment`), on all the formulas of the repository and of the benchmarks, then, apart,
# the miniTwitter GDPR policies, compiled with -fix-since (EFC_FIX_SINCE): for those, also
# whether the OCaml and the Lean compilers give the same program. Reasons for "no" go to
# $TMPDIR/efc-fragment/no.txt.
cd "$(dirname "$0")/../.."
T=${TMPDIR:-/tmp}/efc-fragment; rm -rf $T; mkdir -p $T/pystub/numpy $T/pystub/scipy $T/pystub/sklearn
# function files that import these only for some functions
export PYTHONPATH=$T/pystub
EFC=./lean-compiler/.lake/build/bin/efc; ML=./_build/default/bin/enfflash.exe
y=0; n=0
while IFS=$'\t' read -r f sig fn; do
  [ -z "$sig" ] && continue
  la=(); [ -n "$fn" ] && la=("$fn")
  timeout 120 $EFC dump-ef $f $sig "${la[@]}" > $T/p.ef 2>/dev/null < /dev/null || continue
  grep -q "^event\|^rule" $T/p.ef || continue
  r=$(timeout 120 $EFC in-fragment $f $sig "${la[@]}" 2>&1 < /dev/null | head -1)
  case "$r" in *": yes"*) y=$((y+1));; *) n=$((n+1)); echo "$f $r" >> $T/no.txt;; esac
done < <(python3 lean-compiler/test/pairs.py)
echo "fragment: yes=$y no=$n"
# the GDPR policies (-fix-since), reported apart
g=0; gd=0; gy=0
for dir in examples/paper_gdpr/minitwit_gdpr ~/Git/proactive-enforcement-library/miniTwitter_gdpr/policies \
    ~/Git/Lex/example/GDPR; do
  f=$dir/minitwit_gdpr.mfotl; sig=$dir/minitwit_gdpr.sig; py=$dir/gdpr.py
  [ -f $f ] || continue
  g=$((g+1))
  EFC_FIX_SINCE=1 timeout 300 $EFC dump-ef $f $sig $py > $T/l.ef 2>/dev/null < /dev/null
  timeout 300 $ML -fix-since -no-run -output $T/o.ef -formula $f -sig $sig -func $py > /dev/null 2>&1 < /dev/null || rm -f $T/o.ef
  if [ -s $T/l.ef ] && cmp -s $T/l.ef $T/o.ef; then s=same; else gd=$((gd+1)); s=DIFF; fi
  r=$(EFC_FIX_SINCE=1 timeout 300 $EFC in-fragment $f $sig $py 2>&1 < /dev/null | head -1)
  case "$r" in *": yes"*) gy=$((gy+1));; esac
  echo "gdpr $f: $s | $r"
done
echo "gdpr (-fix-since): total=$g diff=$gd yes=$gy"
