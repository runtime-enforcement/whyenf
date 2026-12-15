#!/usr/bin/env bash
# Build the replication image and run the evaluation scripts in it.
#
# Usage: eval/paper/docker/run.sh build            build the image (~1 h, mostly z3)
#        eval/paper/docker/run.sh [COMMAND...]     run COMMAND in a fresh container
#
# COMMAND (default: tables) is one of
#   tables                     regenerate the four tables and figures from the stored results
#   table1.sh ... table4.sh    a table script of eval/paper, with its options
#   rerun.sh --tools ...       rerun every measurement of some tools
#   bash                       a shell in the container
#
# Tables, figures and raw results land in eval/paper/output/ on the host
# (OUT=dir to change).  When COMMAND measures (--tools), the host's CPUs are
# first pinned to the `performance` governor (sudo cpupower; restored on exit),
# as the measurements require; GOVERNOR_CHECK=0 skips this (e.g. on a VM).
#
# Examples: eval/paper/docker/run.sh build
#           eval/paper/docker/run.sh tables
#           eval/paper/docker/run.sh table1.sh --tools enfflash --benchmarks gdpr
#           eval/paper/docker/run.sh rerun.sh --tools all
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../../.." && pwd)"
IMAGE="${IMAGE:-enfflash-eval}"
OUT="${OUT:-$ROOT/eval/paper/output}"

if [[ "${1:-}" == build ]]; then
    # EnfGuard and MonPoly are submodules; the image is built from the checkout.
    if [[ ! -f "$ROOT/eval/vendor/enfguard/dune-project" || ! -f "$ROOT/eval/vendor/monpoly/dune-project" ]]; then
        git -C "$ROOT" submodule update --init
    fi
    exec docker build -f "$HERE/Dockerfile" -t "$IMAGE" "$ROOT"
fi
[[ $# -eq 0 ]] && set -- tables
if [[ "$1" == -h || "$1" == --help ]]; then sed -n '2,21p' "$0"; exit 0; fi
docker image inspect "$IMAGE" >/dev/null 2>&1 || {
    echo "Image $IMAGE not found: run '$0 build' first." >&2; exit 1; }

# The governor is a property of the host: pin it here, for the whole run.  The
# container then skips its own check (it cannot change the governor, and
# cpufreq is not always visible in it).
governor=()
if [[ " $* " == *" --tools "* ]]; then
    source "$ROOT/eval/paper/common.sh"
    pin_performance
    governor=(-e GOVERNOR_CHECK=0)
elif [[ -n "${GOVERNOR_CHECK:-}" ]]; then
    governor=(-e GOVERNOR_CHECK="$GOVERNOR_CHECK")
fi

mkdir -p "$OUT"
tty=(); [[ -t 0 && -t 1 ]] && tty=(-it)
# --init reaps the web servers the drivers start; the drivers keep one
# connection per simulated user open, hence the file limit.
docker run --rm "${tty[@]}" --init --ulimit nofile=1048576:1048576 \
    -e HOST_UID="$(id -u)" -e HOST_GID="$(id -g)" "${governor[@]}" \
    -v "$OUT:/artifact/eval/paper/output" \
    "$IMAGE" "$@"
