#!/usr/bin/env bash
# Copy proactive-enforcement-library (PEL), which the evaluation needs, into
# eval/vendor/pel, so that the repository is self-contained.  Maintainer
# script: the copy is already in the repository, run it only to refresh it.
#
#   eval/vendor/pel  instrlib, miniTwitter_gdpr (GDPRSocial, Table 2),
#                    event_platform (EventManager, Table 3): working tree of
#                    $PEL_SRC (default ~/Git/proactive-enforcement-library),
#                    without the generated files (logs, snapshots, venvs, state)
#
# The copy records its origin in eval/vendor/pel/VENDORED.  The other tools
# (eval/vendor/enfguard, eval/vendor/monpoly) are git submodules.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
VENDOR="$ROOT/eval/vendor"
PEL_SRC="${PEL_SRC:-$HOME/Git/proactive-enforcement-library}"

origin() {  # origin <src> <dst>: write <dst>/VENDORED
    local src="$1" dst="$2"
    {
        echo "source:  $(git -C "$src" remote get-url origin 2>/dev/null || echo "$src")"
        echo "branch:  $(git -C "$src" rev-parse --abbrev-ref HEAD)"
        echo "commit:  $(git -C "$src" rev-parse HEAD)"
        echo "date:    $(date -u +%F)"
        if [[ -n "$(git -C "$src" status --porcelain --untracked-files=no)" ]]; then
            echo "note:    copied from a working tree with uncommitted changes"
        fi
    } > "$dst/VENDORED"
}

# PEL: the paper's results were produced from the working tree (with
# uncommitted changes), so copy that, minus generated and unrelated files.
rm -rf "$VENDOR/pel"; mkdir -p "$VENDOR/pel"
rsync -a \
    --exclude='.venv/' --exclude='__pycache__/' --exclude='*.pyc' --exclude='.svn/' \
    --exclude='*~' --exclude='#*#' --exclude='.vscode/' --exclude='.claude/' --exclude='target/' \
    --exclude='*.so' --exclude='*.egg-info/' \
    --exclude='/miniTwitter_gdpr/enfguard' --exclude='/miniTwitter_gdpr/log' --exclude='/miniTwitter_gdpr/enfflash.state*' \
    --exclude='/miniTwitter_gdpr/db.sqlite3*' --exclude='/miniTwitter_gdpr/exports/' \
    --exclude='/miniTwitter_gdpr/test' --exclude='/miniTwitter_gdpr/Test' \
    --exclude='/miniTwitter_gdpr/quick_*' \
    --exclude='/miniTwitter_gdpr/benchmark/privacy_testsuite/logs/' \
    --exclude='/miniTwitter_gdpr/benchmark/privacy_testsuite/db_snapshots_save/' \
    --exclude='/miniTwitter_gdpr/benchmark/privacy_testsuite/db.sqlite3' \
    --exclude='/miniTwitter_gdpr/benchmark/privacy_testsuite/baseline/minitwitter_bl/db.sqlite3*' \
    --exclude='/miniTwitter_gdpr/benchmark/privacy_testsuite/baseline/minitwitter_bl/enfflash.state*' \
    --exclude='/miniTwitter_gdpr/benchmark/privacy_testsuite/baseline/minitwitter_bl/exports/' \
    --exclude='/event_platform/log' --exclude='/event_platform/enfflash.state*' \
    --exclude='/event_platform/src/instance/' \
    --exclude='/event_platform/benchmark/privacy_testsuite/logs/' \
    --exclude='/event_platform/benchmark/privacy_testsuite/db.sqlite3' \
    --exclude='/event_platform/benchmark/privacy_testsuite/baseline/event_platform_nuactiongui/' \
    --exclude='/event_platform/benchmark/privacy_testsuite/baseline/*/src/instance/' \
    --exclude='/event_platform/benchmark/privacy_testsuite/baseline/*/src/enfflash.state*' \
    --include='/miniTwitter_gdpr/benchmark/privacy_testsuite/db_snapshots/' \
    --include='/miniTwitter_gdpr/benchmark/privacy_testsuite/db_snapshots/_template.sqlite3' \
    --exclude='/miniTwitter_gdpr/benchmark/privacy_testsuite/db_snapshots/*' \
    --include='/event_platform/benchmark/privacy_testsuite/db_snapshots_ep/' \
    --exclude='/event_platform/benchmark/privacy_testsuite/db_snapshots_ep/*' \
    --include='/README.md' --include='/instrlib/***' \
    --include='/miniTwitter_gdpr/***' --include='/event_platform/***' \
    --exclude='*' \
    "$PEL_SRC/" "$VENDOR/pel/"
origin "$PEL_SRC" "$VENDOR/pel"
echo "pel: $(du -sh "$VENDOR/pel" | cut -f1)"

# The copies are committed whole: disable their own .gitignore files (which
# would hide, e.g., PEL's stored results in output/); this repository's
# .gitignore ignores their build products.
find "$VENDOR/pel" -name .gitignore -execdir mv .gitignore gitignore.vendored \;
