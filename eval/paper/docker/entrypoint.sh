#!/usr/bin/env bash
# Entry point of the replication image.  Runs the given command in /artifact:
#
#   tables                regenerate the four tables and figures from the stored
#                         results (no measurements)
#   tableN.sh ARGS...     a script of eval/paper (table1.sh .. table4.sh, rerun.sh)
#   anything else         run as is (e.g. bash)
#
# Tables and figures are written to $PAPER (/artifact/eval/paper/output, mounted
# from the host by run.sh); the raw results of the run are copied to $PAPER/raw,
# since the container is discarded on exit.
set -uo pipefail
cd /artifact
[[ $# -eq 0 ]] && set -- bash
cmd="$1"

case "$1" in
    tables)
        shift
        rc=0
        for n in 1 2 3 4; do
            echo "── table $n"
            eval/paper/table$n.sh "$@" || rc=1
        done ;;
    bash|sh)
        "$@"; rc=$? ;;
    *)
        if [[ "$1" != */* && -x "eval/paper/$1" ]]; then set -- "eval/paper/$1" "${@:2}"; fi
        "$@"; rc=$? ;;
esac

if [[ "$cmd" != bash && "$cmd" != sh && -d "$PAPER" ]]; then
    mkdir -p "$PAPER/raw"
    rsync -a --prune-empty-dirs \
        --include='*/' --include='eval/enforcement/outputs/***' \
        --include='eval/vendor/pel/*/benchmark/privacy_testsuite/output/***' \
        --include='eval/agent_banking/results/***' --include='eval/paper/logs/***' \
        --exclude='*' ./ "$PAPER/raw/"
fi
# Hand the outputs to the host user (the container runs as root).
if [[ -n "${HOST_UID:-}" && -d "$PAPER" ]]; then
    chown -R "$HOST_UID:${HOST_GID:-$HOST_UID}" "$PAPER"
fi
exit $rc
