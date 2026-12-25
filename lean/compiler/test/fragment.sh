#!/bin/bash
# fragment.sh: how many compiled programs (with events or rules) are in the verified fragment
# (`efc in-fragment`), on the policies of the repository with their signatures, as stored in
# tests/reference/sweep.jsonl (written at the tag before-cleanup by lean/compiler/test/pairs.py,
# which needed the OCaml compiler). Reasons for "no" go to $TMPDIR/efc-fragment/no.txt.
# tests/reference.py check sweep compares each verdict with the stored one.
cd "$(dirname "$0")/../../.."
T=${TMPDIR:-/tmp}/efc-fragment; rm -rf $T; mkdir -p $T/pystub/numpy $T/pystub/scipy $T/pystub/sklearn
# function files that import these only for some functions
export PYTHONPATH=$T/pystub
EFC=./lean/compiler/.lake/build/bin/efc
y=0; n=0
while IFS=$'\t' read -r f sig fn fix; do
  [ -z "$sig" ] && continue
  la=(); [ "$fn" != - ] && la=("$fn")
  env=(); [ "$fix" = True ] && env=(EFC_FIX_SINCE=1)
  env "${env[@]}" timeout 400 $EFC dump-ef $f $sig "${la[@]}" > $T/p.ef 2>/dev/null < /dev/null || continue
  grep -q "^event\|^rule" $T/p.ef || continue
  r=$(env "${env[@]}" timeout 400 $EFC in-fragment $f $sig "${la[@]}" 2>&1 < /dev/null | head -1)
  case "$r" in *": yes"*) y=$((y+1));; *) n=$((n+1)); echo "$f $r" >> $T/no.txt;; esac
done < <(python3 -c 'import json
for l in open("tests/reference/sweep.jsonl"):
    j = json.loads(l); print(j["formula"], j["sig"], j["func"] or "-", j["fix_since"], sep="\t")')
echo "fragment: yes=$y no=$n"
