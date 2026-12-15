#!/usr/bin/env bash
#
# run_benchmark.sh — Prepare databases then run the full performance benchmark.
#
# Usage:
#   ./benchmark/privacy_testsuite/run_benchmark.sh <policy> <enfguard_exe> [cache]
#
# <policy> is mfotl, dogwood or cedar; [cache] is on (default) or off, to run
# the ablation without the enforcers' result cache.
#
# Example:
#   ./benchmark/privacy_testsuite/run_benchmark.sh gdpr ~/WhyEnf/whymon/bin/lifeboat.exe
#
set -euo pipefail
cd "$(dirname "$0")/../.."   # → event_platform/

POLICY="${1:?Usage: $0 <policy> <enfguard_exe>}"
EXE="${2:?Usage: $0 <policy> <enfguard_exe>}"
CACHE="${3:-on}"
# Write results next to this script (benchmark/privacy_testsuite/output), not in
# the project root — the cd above is to event_platform/, so a bare "output"
# would land there instead.
OUTPUT_DIR="benchmark/privacy_testsuite/output"

# Pin the CPU governor to `performance` for the duration of the run so the clock
# does not scale down between configs (a `powersave` machine idles at ~1.2 GHz vs
# ~4.9 GHz under load, which otherwise inflates the first/short measurement
# windows ~2x and makes latency non-monotonic in n).  Restore the original
# governor on exit (success, error, or Ctrl-C).
ORIG_GOVERNOR=""
restore_governor() {
    if [[ -n "${ORIG_GOVERNOR}" ]]; then
        echo "Restoring CPU governor → ${ORIG_GOVERNOR}"
        sudo cpupower frequency-set -g "${ORIG_GOVERNOR}" >/dev/null 2>&1 || true
    fi
}
if [[ "${GOVERNOR_CHECK:-1}" == 0 ]]; then
    echo "WARNING: GOVERNOR_CHECK=0, the CPU governor is not checked."
elif [[ -n "$(cat /sys/devices/system/cpu/cpu*/cpufreq/scaling_governor 2>/dev/null)" ]] \
     && ! grep -qv '^performance$' /sys/devices/system/cpu/cpu*/cpufreq/scaling_governor 2>/dev/null; then
    echo "CPU governor already performance"
elif command -v cpupower >/dev/null 2>&1; then
    ORIG_GOVERNOR="$(cat /sys/devices/system/cpu/cpu0/cpufreq/scaling_governor 2>/dev/null || true)"
    if [[ -n "${ORIG_GOVERNOR}" ]] && sudo cpupower frequency-set -g performance >/dev/null 2>&1; then
        echo "CPU governor pinned to performance (was: ${ORIG_GOVERNOR})"
        trap restore_governor EXIT
    else
        echo "ERROR: could not set the CPU governor to performance; refusing to run."
        exit 1
    fi
else
    echo "ERROR: cpupower not found, cannot set the CPU governor to performance; refusing to run."
    exit 1
fi

# Use the project virtualenv interpreter if present, so both this benchmark and
# the Django subprocess it spawns (which uses sys.executable) have Django and the
# other dependencies available.  Falls back to whatever python3 is on PATH.
if [[ -n "${PY:-}" ]]; then
    :   # interpreter given by the caller
elif [[ -x ".venv/bin/python3" ]]; then
    PY=".venv/bin/python3"
else
    PY="python3"
fi
echo "Using interpreter: ${PY} ($(${PY} -c 'import sys; print(sys.version.split()[0])'))"

echo "══════════════════════════════════════════════════════════"
echo "  Step 1 – Preparing database snapshots"
echo "══════════════════════════════════════════════════════════"
if [[ "${SKIP_PREPARE:-0}" == 1 ]]; then
    echo "(skipped: SKIP_PREPARE=1, reusing the snapshots in db_snapshots_ep/)"
else
    "${PY}" benchmark/privacy_testsuite/prepare_databases_ep.py
fi

echo ""
echo "══════════════════════════════════════════════════════════"
echo "  Step 2 – Running benchmark  (policy=${POLICY})"
echo "══════════════════════════════════════════════════════════"
"${PY}" benchmark/privacy_testsuite/privacy_test.py event_platform \
    -f "${OUTPUT_DIR}" \
    -p "${POLICY}" \
    -e "${EXE}" \
    -cache "${CACHE}"

echo ""
echo "══════════════════════════════════════════════════════════"
echo "  Done — results in ${OUTPUT_DIR}/"
echo "══════════════════════════════════════════════════════════"
