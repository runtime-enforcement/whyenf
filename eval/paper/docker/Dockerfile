# Replication image for the paper's evaluation (eval/paper/table{1,2,3,4}.sh).
#
# Build from the repository root (the build context is the whole repository):
#
#     docker build -f eval/paper/docker/Dockerfile -t enfflash-eval .
#
# or use eval/paper/docker/run.sh, which also runs the scripts.  See
# eval/paper/docker/README.md.
FROM ubuntu:24.04

ENV DEBIAN_FRONTEND=noninteractive LANG=C.UTF-8 LC_ALL=C.UTF-8

# System packages: build tools, OCaml (opam), Python 3.12, LaTeX for the
# figures (matplotlib with usetex, Libertine + newtxmath as in the paper),
# psmisc (fuser, used by the EventManager driver), sqlite3.
RUN apt-get update && apt-get install -y --no-install-recommends \
        build-essential ca-certificates curl git rsync unzip m4 pkg-config \
        opam libgmp-dev libffi-dev libssl-dev zlib1g-dev \
        python3.12 python3.12-dev python3.12-venv python3-pip libpython3.12-dev \
        psmisc procps sqlite3 \
        texlive-latex-base texlive-latex-recommended texlive-latex-extra \
        texlive-fonts-recommended texlive-fonts-extra texlive-plain-generic \
        cm-super dvipng ghostscript \
    && rm -rf /var/lib/apt/lists/*

# ── OCaml 4.13.1 with the libraries of EnfFlash, EnfGuard and MonPoly ─────────
# (versions of the switch used for the paper; z3 takes a while to build).
ENV OPAMROOT=/opt/opam OPAMYES=1 OPAMCONFIRMLEVEL=unsafe-yes
RUN opam init --bare --disable-sandboxing -n \
    && opam switch create default ocaml-base-compiler.4.13.1 \
    && opam install -j "$(nproc)" \
        dune.3.20.2 base.v0.15.1 core.v0.15.1 core_kernel.v0.15.0 core_unix.v0.15.2 \
        ppx_let.v0.15.0 menhir.20250912 zarith.1.12 zarith_stubs_js.v0.15.0 \
        calendar.3.0.0 pyml.20250807 z3.4.15.2 dune-build-info \
    && opam clean -a -c -s --logs
ENV PATH=/opt/opam/default/bin:$PATH \
    CAML_LD_LIBRARY_PATH=/opt/opam/default/lib/stublibs:/opt/opam/default/lib/ocaml/stublibs:/opt/opam/default/lib/ocaml \
    OCAML_TOPLEVEL_PATH=/opt/opam/default/lib/toplevel \
    LD_LIBRARY_PATH=/opt/opam/default/lib/z3:/opt/opam/default/lib/stublibs

# ── Rust (EnfFlash's engine, Dogwood) ─────────────────────────────────────────
ENV RUSTUP_HOME=/opt/rustup CARGO_HOME=/opt/cargo PATH=/opt/cargo/bin:$PATH
RUN curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs \
        | sh -s -- -y --profile minimal --default-toolchain 1.94.0 --no-modify-path

# ── Python ────────────────────────────────────────────────────────────────────
# The scripts call /usr/bin/python3.12 directly, as on the machine used for the paper.
COPY eval/paper/docker/requirements /tmp/requirements
RUN python3.12 -m pip install --no-cache-dir --break-system-packages -r /tmp/requirements/system.txt

WORKDIR /artifact

# ── Build the tools (sources first, so that changing data keeps this layer) ───
COPY dune dune-project enfflash.opam ./
COPY bin bin
COPY src src
COPY MFOTL MFOTL
COPY enfflash enfflash
COPY eval/vendor eval/vendor
COPY eval/enforcement/dogwood eval/enforcement/dogwood
COPY eval/paper/common.sh eval/paper/build_tools.sh eval/paper/
RUN eval/paper/build_tools.sh --force-links

# Virtual environments of GDPRSocial (Table 2) and of the banking agent (Table 4).
RUN python3.12 -m venv eval/vendor/pel/miniTwitter_gdpr/.venv \
    && eval/vendor/pel/miniTwitter_gdpr/.venv/bin/pip install --no-cache-dir \
        -r /tmp/requirements/minitwitter.txt \
    && python3.12 -m venv eval/agent_banking/.venv \
    && eval/agent_banking/.venv/bin/pip install --no-cache-dir -r /tmp/requirements/agentdojo.txt

# ── Everything else: scripts, benchmarks, logs and the paper's stored results ─
COPY . .
# The two large Table 1 logs: recreated from their committed parts if missing.
RUN eval/paper/build_tools.sh --force-links >/dev/null \
    && eval/paper/large_logs.sh restore

ENV PAPER=/artifact/eval/paper/output
ENTRYPOINT ["/artifact/eval/paper/docker/entrypoint.sh"]
CMD ["bash"]
