#!/bin/bash
# graphs.sh: compare the outputs of -complexity, -edg-dot and -edg-dir of the OCaml and the
# Lean compilers on all the formulas with a signature (the .dot files up to the order of
# the SCC clusters, see normdot.py). Run without linuxbrew on PATH (pyml), with the stub
# Python packages on PYTHONPATH if the system numpy and scipy do not match.
cd "$(dirname "$0")/../.."
T=${TMPDIR:-/tmp}/efc-graphs; rm -rf $T; mkdir -p $T/bin
# Graphviz would draw every graph: put commands that do nothing first on PATH
for c in dot sfdp; do printf '#!/bin/sh\nexit 0\n' > $T/bin/$c; chmod +x $T/bin/$c; done
export PATH=$T/bin:$PATH
N=lean-compiler/test/normdot.py
declare -A same diff fail
while IFS=$'\t' read -r f sig fn; do
  [ -z "$sig" ] && continue
  fa=(); la=(); [ -n "$fn" ] && fa=(-func "$fn") && la=("$fn")
  # -complexity
  o=$(timeout 60 ./_build/default/bin/enfflash.exe $OCAML_FLAGS -sig $sig -formula $f "${fa[@]}" -complexity 2>/dev/null < /dev/null); oc=$?
  l=$(timeout 60 ./lean-compiler/.lake/build/bin/efc complexity $f $sig "${la[@]}" 2>/dev/null); lc=$?
  k=complexity
  if [ $oc -ne 0 ] || [ $lc -ne 0 ]; then [ $oc -ne $lc ] && echo "$k EXIT $oc/$lc $f"; fail[$k]=$((fail[$k]+1))
  elif [ "$o" == "$l" ]; then same[$k]=$((same[$k]+1)); else diff[$k]=$((diff[$k]+1)); echo "$k DIFF $f"; fi
  # -edg-dot
  k=edg-dot
  oe=$(timeout 60 ./_build/default/bin/enfflash.exe $OCAML_FLAGS -sig $sig -formula $f -edg-dot $T/o.dot 2>&1 >/dev/null < /dev/null); oc=$?
  le=$(timeout 60 ./lean-compiler/.lake/build/bin/efc edg-dot $f $sig $T/l.dot 2>&1 >/dev/null); lc=$?
  if [ $oc -ne 0 ] || [ $lc -ne 0 ]; then [ $oc -ne $lc ] && echo "$k EXIT $oc/$lc $f"; fail[$k]=$((fail[$k]+1))
  elif [ "$(python3 $N $T/o.dot)" == "$(python3 $N $T/l.dot)" ] && [ "${oe//l.dot/o.dot}" == "${le//l.dot/o.dot}" ]; then same[$k]=$((same[$k]+1))
  else diff[$k]=$((diff[$k]+1)); echo "$k DIFF $f"; fi
  # -edg-dir
  k=edg-dir; rm -rf $T/od $T/ld
  timeout 120 ./_build/default/bin/enfflash.exe $OCAML_FLAGS -sig $sig -formula $f "${fa[@]}" -edg-dir $T/od >/dev/null 2>&1 < /dev/null; oc=$?
  timeout 120 ./lean-compiler/.lake/build/bin/efc edg-dir $f $sig $T/ld "${la[@]}" >/dev/null 2>&1; lc=$?
  if [ $oc -ne 0 ] || [ $lc -ne 0 ]; then [ $oc -ne $lc ] && echo "$k EXIT $oc/$lc $f"; fail[$k]=$((fail[$k]+1))
  else
    ok=1
    [ "$(cd $T/od && ls | grep -v svg)" == "$(cd $T/ld && ls | grep -v svg)" ] || { ok=0; echo "  files: $(cd $T/od && ls | tr '\n' ' ') / $(cd $T/ld && ls | tr '\n' ' ')"; }
    for x in $(cd $T/od && ls | grep -v svg); do
      [ -f $T/ld/$x ] || continue
      if [[ $x == *.dot ]]; then a=$(python3 $N $T/od/$x); b=$(python3 $N $T/ld/$x); else a=$(cat $T/od/$x); b=$(cat $T/ld/$x); fi
      [ "$a" == "$b" ] || { ok=0; echo "  $x differs"; [ -n "$KEEP" ] && { cp $T/od/$x "$KEEP/$(basename $f).$x.ocaml"; cp $T/ld/$x "$KEEP/$(basename $f).$x.lean"; }; }
    done
    if [ $ok == 1 ]; then same[$k]=$((same[$k]+1)); else diff[$k]=$((diff[$k]+1)); echo "$k DIFF $f"; fi
  fi
done < <(python3 lean-compiler/test/pairs.py)
for k in complexity edg-dot edg-dir; do echo "$k: same=${same[$k]:-0} diff=${diff[$k]:-0} bothfail=${fail[$k]:-0}"; done
