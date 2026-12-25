#!/usr/bin/env bash
# Build EnfFlash and install what it needs: Rust (rustup), Lean (elan), Z3, and a
# Python with its development files.  Safe to run again: steps that are already done
# are skipped.
#
# Usage: ./install.sh
set -euo pipefail
cd "$(dirname "$0")"

step() { printf '\n\033[1m==> %s\033[0m\n' "$*"; }
die()  { printf '\033[31merror:\033[0m %s\n' "$*" >&2; exit 1; }

[[ -f lean/compiler/lakefile.toml ]] || die "lean/compiler is missing: this copy of the repository is incomplete"

# ── Rust ──────────────────────────────────────────────────────────────────
step "Rust"
# rustup and elan put their programs in CARGO_HOME and ELAN_HOME (default: ~/.cargo, ~/.elan).
CARGO_ENV="${CARGO_HOME:-$HOME/.cargo}/env"
[[ -f "$CARGO_ENV" ]] && source "$CARGO_ENV"
if ! command -v cargo >/dev/null; then
    echo "Installing Rust with rustup (https://rustup.rs) ..."
    curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal
    source "$CARGO_ENV"
fi
cargo --version

# ── Python ────────────────────────────────────────────────────────────────
# The engine embeds Python for user-defined functions.  PyO3 0.22 supports
# Python up to 3.13, and needs its headers and shared library.  The choice is
# recorded in enfflash/.cargo/config.toml, for later runs of make; if that file
# exists, it is used as is.  PYO3_PYTHON=<path> selects a Python explicitly.
step "Python"
find_python() {  # prints the path and the library directory of a usable Python
    local p
    for p in ${PYO3_PYTHON:-python3 python3.13 python3.12 python3.11 python3.10 python3.9 python3.8}; do
        "$p" - 2>/dev/null <<'PY' && return 0
import os, sys, sysconfig
v = sysconfig.get_config_var
libdir = v("LIBDIR") or ""
shared = v("PYTHONFRAMEWORK") or (
    v("Py_ENABLE_SHARED") and os.path.exists(os.path.join(libdir, v("LDLIBRARY") or "-")))
headers = os.path.exists(os.path.join(sysconfig.get_path("include"), "Python.h"))
if not ((3, 8) <= sys.version_info[:2] <= (3, 13) and shared and headers):
    sys.exit(1)
print(sys.executable)
print(libdir)
PY
    done
    return 1
}
if [[ -f enfflash/.cargo/config.toml ]]; then
    echo "using enfflash/.cargo/config.toml"
else
    if ! found="$(find_python)"; then
        [[ -z "${PYO3_PYTHON:-}" ]] || die "$PYO3_PYTHON is not a Python 3.8-3.13 with headers and shared library"
        if command -v apt-get >/dev/null; then
            sudo apt-get update && sudo apt-get install -y python3-dev
        elif command -v brew >/dev/null; then
            brew install python@3.13
        fi
        found="$(find_python)" || die "please install Python 3.8-3.13 with its development files, or set PYO3_PYTHON=<path>"
    fi
    python="$(sed -n 1p <<<"$found")" libdir="$(sed -n 2p <<<"$found")"
    mkdir -p enfflash/.cargo
    cat > enfflash/.cargo/config.toml <<EOF
# Written by install.sh: the Python embedded in the engine.
[env]
PYO3_PYTHON = "$python"

[build]
rustflags = ["-C", "link-arg=-Wl,-rpath,$libdir"]
EOF
    echo "$("$python" --version), $python"
fi

# ── Lean ──────────────────────────────────────────────────────────────────
# The compiler is written in Lean; elan installs the version in lean/compiler/lean-toolchain.
step "Lean"
ELAN_ENV="${ELAN_HOME:-$HOME/.elan}/env"
[[ -f "$ELAN_ENV" ]] && source "$ELAN_ENV"
if ! command -v lake >/dev/null; then
    echo "Installing Lean with elan (https://github.com/leanprover/elan) ..."
    curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
    source "$ELAN_ENV"
fi
(cd lean/compiler && lake --version)

# ── Z3 ────────────────────────────────────────────────────────────────────
# The compiler checks the policy's rules with the z3 executable.
step "Z3"
if ! command -v z3 >/dev/null; then
    if command -v apt-get >/dev/null; then
        sudo apt-get update && sudo apt-get install -y z3
    elif command -v brew >/dev/null; then
        brew install z3
    else
        die "please install Z3 (https://github.com/Z3Prover/z3) and run this script again"
    fi
fi
z3 --version

# ── Build ─────────────────────────────────────────────────────────────────
step "Building EnfFlash"
make

step "Done"
cat <<EOF
EnfFlash is built: enfflash/target/release/enfflash

Try it:
  ./enfflash/target/release/enfflash --sig examples/quickstart/consent.sig \\
                                     --formula examples/quickstart/consent.mfotl \\
                                     --log examples/quickstart/consent.log
EOF
