#!/usr/bin/env python3
"""Build the per-entrypoint LaTeX latency table for the GDPR-compliant social
network experiment (``tab:app1`` in ~/Overleaf/Enfflash/*.tex).

The benchmark (`privacy_test.py`) writes ``output/minitwitter_<ts>/report.csv``
with columns ``sc,u,n,c,t`` — one row per measured request, ``t`` in seconds.
We pivot it to *one line per entrypoint* (``sc``) and *one column per* ``n``,
emitting ``mean (max)`` latency in milliseconds, mirroring the cell format used
by ``eval/enforcement/all_tables.py``.

Run from `benchmark/privacy_testsuite/`:

    python3 make_table.py                       # latest run -> stdout
    python3 make_table.py -o ~/Overleaf/Enfflash/tab_app1.tex
    python3 make_table.py -i output/minitwitter_2026-04-23\\ 19:10:38.343727
"""

import argparse
import glob
import math
import os
from typing import Dict, List, Optional

import pandas as pd

# Entrypoint order and the human-readable label shown in the LaTeX row head.
# Keys are the ``sc`` values produced by the minitwitter driver.
ENTRYPOINTS: Dict[str, str] = {
    "timeline":        "View timeline",
    "post_tweet":      "Post message",
    "give_consent":    "Grant consent",
    "revoke_consent":  "Revoke consent",
    "privacy_notices": "View privacy notices",
    "right_to_info":   "Request personal data",
}


def col_head(n: int) -> str:
    """Column header for a value of ``n``: ``$n=10^k$`` when n is a power of 10."""
    k = math.log10(n)
    if k == int(k):
        return r"\multicolumn{2}{c}{$n=10^{%d}$}" % int(k)
    return r"\multicolumn{2}{c}{$n=%d$}" % n


def latest_run(output_dir: str, policy: str) -> Optional[str]:
    """Most recent ``minitwitter_<policy>_<date>`` run folder under *output_dir*, or None."""
    runs = sorted(glob.glob(os.path.join(output_dir, f"minitwitter_{policy}_2*")))
    return runs[-1] if runs else None


def load(folder: str) -> pd.DataFrame:
    df = pd.read_csv(os.path.join(folder, "report.csv"))
    df["t_ms"] = pd.to_numeric(df["t"], errors="coerce") * 1000.0
    return df


def build(df: pd.DataFrame, df_baseline: pd.DataFrame) -> str:
    ns: List[int] = sorted(df["n"].unique().tolist())
    g = df.groupby(["sc", "n"])["t_ms"].agg(["mean", "max"])
    g_baseline = df_baseline.groupby(["sc", "n"])["t_ms"].agg(["mean"])

    # Entrypoints in our preferred order first, then any unexpected extras.
    scs = [s for s in ENTRYPOINTS if s in df["sc"].unique()]
    scs += [s for s in sorted(df["sc"].unique()) if s not in ENTRYPOINTS]

    lines: List[str] = []
    lines.append(r"\begin{tabular}{l" + "r" * (2 * len(ns)) + "}")
    lines.append(r"\toprule")
    header = "View & " + " & ".join(col_head(n) for n in ns) + r" \\"
    lines.append(header)
    lines.append(r"\midrule")

    for sc in scs:
        label = ENTRYPOINTS.get(sc, sc.replace("_", r"\_"))
        cells: List[str] = []
        for n in ns:
            if (sc, n) in g.index:
                row = g.loc[(sc, n)]
                if (sc, n) in g_baseline.index:
                    row_baseline = g_baseline.loc[(sc, n)]
                    diff = row["mean"] - row_baseline["mean"]
                    diff_str = f"{diff:.0f}" if diff < 0 else f"+{diff:.0f}"
                    cells.append(r"%.2f & %s" % (row["mean"], diff_str))
                else:
                    cells.append(r"%.2f &" % row["mean"])
            else:
                cells.append("--")
        lines.append(label + " & " + " & ".join(cells) + r" \\")

    lines.append(r"\bottomrule")
    lines.append(r"\end{tabular}")
    return "\n".join(lines)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("-i", "--input", help="run folder (default: latest run of --policy)")
    ap.add_argument("-b", "--baseline", help="baseline folder (default: latest run of --baseline-policy)")
    ap.add_argument("-p", "--policy", default="minitwit_gdpr", help="enforced policy (default: minitwit_gdpr)")
    ap.add_argument("--baseline-policy", default="baseline", help="baseline policy (default: baseline)")
    ap.add_argument("-d", "--output-dir", default="output",
                    help="where to look for run folders (default: output)")
    ap.add_argument("-o", "--output", help="write LaTeX here instead of stdout")
    args = ap.parse_args()

    input_folder = args.input or latest_run(args.output_dir, args.policy)
    if input_folder is None:
        ap.error(f"no minitwitter_{args.policy}_* run found under {args.output_dir!r}")
    input_folder = os.path.expanduser(input_folder)

    baseline_folder = args.baseline or latest_run(args.output_dir, args.baseline_policy)
    if baseline_folder is None:
        ap.error(f"no minitwitter_{args.baseline_policy}_* run found under {args.output_dir!r}")
    baseline_folder = os.path.expanduser(baseline_folder)

    latex = build(load(input_folder), load(baseline_folder))
    if args.output:
        out = os.path.expanduser(args.output)
        with open(out, "w") as f:
            f.write(latex + "\n")
        print(f"[make_table] wrote {out} (from {input_folder})")
    else:
        print(latex)


if __name__ == "__main__":
    main()
