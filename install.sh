#!/usr/bin/env bash
# Build EnfFlash and install what it needs: Rust (rustup), OCaml (opam), and the
# OCaml libraries.  Safe to run again: steps that are already done are skipped.
#
# Usage: ./install.sh
#
# Builds in an opam switch of its own, "enfflash" (OCaml 4.13.1), with the library
# versions used for the paper.  OPAM_SWITCH=<name> builds in that existing switch
# instead, with any library versions that enfflash.opam allows.
set -euo pipefail
cd "$(dirname "$0")"

step() { printf '\n\033[1m==> %s\033[0m\n' "$*"; }
die()  { printf '\033[31merror:\033[0m %s\n' "$*" >&2; exit 1; }

[[ -f enfflash.opam ]] || die "enfflash.opam is missing: this copy of the repository is incomplete"

# The library versions used for the paper (also in eval/paper/docker/Dockerfile).
PINNED=(dune.3.20.2 base.v0.15.1 core.v0.15.1 core_kernel.v0.15.0 core_unix.v0.15.2
        ppx_jane.v0.15.0 ppx_let.v0.15.0 menhir.20250912 zarith.1.12
        zarith_stubs_js.v0.15.0 calendar.3.0.0 pyml.20250807 z3.4.15.2)

# ── Rust ──────────────────────────────────────────────────────────────────
step "Rust"
[[ -f "$HOME/.cargo/env" ]] && source "$HOME/.cargo/env"
if ! command -v cargo >/dev/null; then
    echo "Installing Rust with rustup (https://rustup.rs) ..."
    curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal
    source "$HOME/.cargo/env"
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

# ── opam ──────────────────────────────────────────────────────────────────
step "opam"
if ! command -v opam >/dev/null; then
    if command -v apt-get >/dev/null; then
        sudo apt-get update && sudo apt-get install -y opam
    elif command -v brew >/dev/null; then
        brew install opam
    else
        die "please install opam (https://opam.ocaml.org/doc/Install.html) and run this script again"
    fi
fi
if ! opam switch list >/dev/null 2>&1; then
    opam init -y --bare
fi
opam --version

# ── OCaml switch ──────────────────────────────────────────────────────────
step "OCaml"
SWITCH="${OPAM_SWITCH:-enfflash}"
if ! opam switch list --short 2>/dev/null | grep -qx "$SWITCH"; then
    [[ -z "${OPAM_SWITCH:-}" ]] || die "there is no opam switch $SWITCH"
    echo "Creating the opam switch $SWITCH (OCaml 4.13.1); this takes a few minutes ..."
    opam switch create "$SWITCH" 4.13.1 -y
fi
eval "$(opam env --switch="$SWITCH" --set-switch)"
echo "switch $SWITCH, $(ocaml -version)"

# ── OCaml libraries ───────────────────────────────────────────────────────
step "OCaml libraries (the first time, building z3 takes a while)"
# opam also installs the system packages they need (e.g. GMP), asking for sudo.
if [[ -z "${OPAM_SWITCH:-}" ]]; then
    opam install -y "${PINNED[@]}"
fi
opam install . --deps-only -y
missing=()
for lib in base core core_kernel core_unix.command_unix ppx_jane ppx_let menhirLib \
           zarith calendar pyml z3; do
    ocamlfind query "$lib" >/dev/null 2>&1 || missing+=("$lib")
done
[[ ${#missing[@]} -eq 0 ]] || die "OCaml libraries missing from the opam switch $SWITCH: ${missing[*]}"

# ── Build ─────────────────────────────────────────────────────────────────
step "Building EnfFlash"
make

step "Done"
cat <<EOF
EnfFlash is built: bin/enfflash.exe

Try it:
  ./bin/enfflash.exe -sig examples/quickstart/consent.sig \\
                     -formula examples/quickstart/consent.mfotl \\
                     -log examples/quickstart/consent.log

In a new shell, run  eval \$(opam env --switch=$SWITCH)  before rebuilding with  make.
EOF
