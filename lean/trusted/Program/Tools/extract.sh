#!/bin/bash
# Translate enfflash/core to Lean.  Needs charon and aeneas (nightly-2026.10.11) in
# the PATH, and the Rust toolchain that charon was built with.
set -e
tools=$(cd "$(dirname "$0")" && pwd)
cd "$tools/../../../engine"
out=$PWD/EnfflashCore/Extracted
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
(cd ../../enfflash/core && charon cargo --preset=aeneas --opaque 'enfflash_core::coll' --dest-file "$tmp/core.llbc" -- --offline) 2>&1 | grep -v miri || true
aeneas -backend lean "$tmp/core.llbc" -dest "$tmp" -subdir EnfflashCore/Extracted -split-files -use-lean-modules false -no-progress-bar > "$tmp/log" 2>&1 || true
if grep -qi "error\|warn" "$tmp/log"; then cat "$tmp/log"; exit 1; fi
# `value::Value` has a constructor `Bool`: inside the names `value.Value.…` a bare `Bool` would be read as it. In the
# generated files, every bare `Bool` is the type, except the constructor's own name.
find "$tmp" -name '*.lean' -exec perl -pi -e 's/(?<![\w.])Bool(?![\w.])/_root_.Bool/g; s/^\| _root_\.Bool :/| Bool :/' {} +
# `Value` and `Funs` are the definitions that a person reads, in ../trusted/Spec/Values.lean: compared, and put in the place
# of the translated ones.
python3 "$tools/values_subst.py" "$(dirname "$(find "$tmp" -name Types.lean)")"
mkdir -p "$out"
# The templates list what the hand-written *External.lean must define.
find "$tmp" -name '*.lean' -exec cp {} "$out/" \;
