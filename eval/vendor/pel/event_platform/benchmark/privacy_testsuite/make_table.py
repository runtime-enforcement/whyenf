#!/usr/bin/env python3
"""Build the per-view LaTeX latency table for the EventManager experiment
(``tab:app2`` in ~/Overleaf/Enfflash/main.tex): Enfflash (E) vs. Dogwood (D)
vs. Cedar (C).

The benchmark (`privacy_test.py event_platform -p <policy>`) writes
``output/event_platform_<policy>_<date>/report.csv`` with columns
``sc,u,n,c,t`` — one row per measured request, ``t`` in seconds, ``u`` users
and ``n`` events.  For each tool we take its latest run with the result cache
on (runs made with ``-cache off`` are named ``…_<policy>_nocache_<date>``),
pivot it to one line per view (``sc``) and one column group per ``u``, and
emit the mean latency in ms (``X s`` from one second on), in bold for the
fastest tool.

Run from `benchmark/privacy_testsuite/`:

    python3 make_table.py                          # stdout
    python3 make_table.py -o ~/Overleaf/Enfflash/tab_app2.tex
    python3 make_table.py --run cedar=output/event_platform_cedar_…   # pin a run
"""

import argparse
import glob
import os
from typing import Dict, List, Optional

import pandas as pd

# Views in table order, with their row labels (keys: the driver's ``sc``).
VIEWS: Dict[str, str] = {
    "view_events":    "View events",
    "view_profile":   "View profile",
    "create_event":   "Create event",
    "join_event":     "Join event",
    "accept_request": "Accept request",
    "grant_consent":  "Grant consent",
    "revoke_consent": "Revoke consent",
    "analyze_event":  "Analyze event",
}

# Tools (column order): policy name used by the benchmark, column letter.
TOOLS: List[tuple] = [("mfotl", "E"), ("dogwood", "D"), ("cedar", "C")]


def latest_run(output_dir: str, policy: str, cache: bool = True) -> Optional[str]:
    """Most recent ``event_platform_<policy>[_nocache]_<date>`` run folder, or None."""
    suffix = "" if cache else "_nocache"
    runs = sorted(glob.glob(os.path.join(output_dir, f"event_platform_{policy}{suffix}_2*")))
    return runs[-1] if runs else None


def load(folder: str) -> pd.DataFrame:
    df = pd.read_csv(os.path.join(folder, "report.csv"))
    df["t_ms"] = pd.to_numeric(df["t"], errors="coerce") * 1000.0
    return df


def load_tool(output_dir: str, policy: str, cache: bool = True) -> Optional[pd.DataFrame]:
    """The results of a tool: for each n, those of its latest run that measured n
    (so that a run restricted to some n, e.g. EP_USERS=10000, adds a column)."""
    suffix = "" if cache else "_nocache"
    runs = sorted(glob.glob(os.path.join(output_dir, f"event_platform_{policy}{suffix}_2*")))
    parts, seen = [], set()
    for folder in reversed(runs):
        df = load(folder)
        new = df[~df["u"].isin(seen)]
        if len(new):
            print(f"[make_table] {policy}: n={sorted(int(u) for u in new['u'].unique())} from {folder}")
            parts.append(new)
        seen |= set(df["u"])
    return pd.concat(parts) if parts else None


def fmt(ms: float) -> str:
    return f"{ms:.2f}" if ms < 1000 else f"{int(ms / 1000)} s"


def build(runs: Dict[str, pd.DataFrame]) -> str:
    tools = [(p, letter) for p, letter in TOOLS if p in runs]
    means = {p: runs[p].groupby(["sc", "u"])["t_ms"].mean() for p, _ in tools}
    us = sorted(set().union(*(set(runs[p]["u"].unique()) for p, _ in tools)))
    scs = [s for s in VIEWS if any(s in set(runs[p]["sc"]) for p, _ in tools)]

    k = len(tools)
    lines: List[str] = []
    lines.append(r"\begin{tabular}{l" + "".join("|" + "r" * k for _ in us) + "}")
    lines.append(r"\toprule")
    heads = [r"\multicolumn{%d}{c%s}{$n=%d$}" % (k, "|" if i < len(us) - 1 else "", u)
             for i, u in enumerate(us)]
    lines.append("View & " + " & ".join(heads) + r" \\")
    subs = []
    for i, _ in enumerate(us):
        for j, (_, letter) in enumerate(tools):
            bar = "|" if j == k - 1 and i < len(us) - 1 else ""
            subs.append(r"\multicolumn{1}{c%s}{%s}" % (bar, letter))
    lines.append(" & " + " & ".join(subs) + r" \\")
    lines.append(r"\midrule")
    for sc in scs:
        cells = []
        for u in us:
            vals = {p: means[p].get((sc, u)) for p, _ in tools}
            present = [v for v in vals.values() if v is not None]
            best = min(present) if len(present) > 1 else None
            for p, _ in tools:
                v = vals[p]
                if v is None:
                    # Not measured: the request exceeds the driver's timeout
                    # (REQ_TIMEOUT, 300 s).
                    cells.append("t.o.")
                elif best is not None and v == best:
                    cells.append(r"\textbf{%s}" % fmt(v))
                else:
                    cells.append(fmt(v))
        lines.append(VIEWS[sc] + " & " + " & ".join(cells) + r" \\")
    lines.append(r"\bottomrule")
    lines.append(r"\end{tabular}")
    return "\n".join(lines)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("-d", "--output-dir", default="output",
                    help="where to look for run folders (default: output)")
    ap.add_argument("--run", action="append", default=[], metavar="POLICY=FOLDER",
                    help="use this run folder for a tool instead of its latest run")
    ap.add_argument("--nocache", action="store_true",
                    help="use the runs made with the result cache off")
    ap.add_argument("-o", "--output", help="write LaTeX here instead of stdout")
    args = ap.parse_args()

    pinned = dict(r.split("=", 1) for r in args.run)
    runs: Dict[str, pd.DataFrame] = {}
    for policy, _ in TOOLS:
        if policy in pinned:
            df = load(os.path.expanduser(pinned[policy]))
        else:
            df = load_tool(args.output_dir, policy, cache=not args.nocache)
        if df is None:
            print(f"[make_table] no run for {policy}; its column is omitted")
            continue
        runs[policy] = df
    if not runs:
        ap.error(f"no event_platform_* runs found under {args.output_dir!r}")

    latex = build(runs)
    if args.output:
        out = os.path.expanduser(args.output)
        with open(out, "w") as f:
            f.write(latex + "\n")
        print(f"[make_table] wrote {out}")
    else:
        print(latex)


if __name__ == "__main__":
    main()
