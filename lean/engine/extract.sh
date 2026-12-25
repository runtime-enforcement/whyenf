#!/bin/bash
# Translate enfflash/core to Lean.  Needs charon and aeneas (nightly-2026.10.11) in
# the PATH, and the Rust toolchain that charon was built with.
set -e
cd "$(dirname "$0")"
out=$PWD/EnfflashCore/Extracted
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
(cd ../../enfflash/core && charon cargo --preset=aeneas --opaque 'enfflash_core::coll' --dest-file "$tmp/core.llbc" -- --offline) 2>&1 | grep -v miri || true
aeneas -backend lean "$tmp/core.llbc" -dest "$tmp" -subdir EnfflashCore/Extracted -split-files -use-lean-modules false -no-progress-bar > "$tmp/log" 2>&1 || true
if grep -qi "error\|warn" "$tmp/log"; then cat "$tmp/log"; exit 1; fi
mkdir -p "$out"
# The templates list what the hand-written *External.lean must define.
find "$tmp" -name '*.lean' -exec cp {} "$out/" \;
