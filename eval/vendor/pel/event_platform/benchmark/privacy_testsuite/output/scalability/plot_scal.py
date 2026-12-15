"""Plot latency per check vs. history length as small multiples by n.

usage: plot_scal.py [scal.csv] [out-prefix] [cache: on|off]
"""
import sys
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import pandas as pd

src = sys.argv[1] if len(sys.argv) > 1 else "scal/scal.csv"
out = sys.argv[2] if len(sys.argv) > 2 else "scal/latency_vs_history"
cache = sys.argv[3] if len(sys.argv) > 3 else "off"
df = pd.read_csv(src)
if "cache" in df.columns:
    df = df[df["cache"] == cache]

SURFACE, INK, INK2, GRID = "#fcfcfb", "#0b0b0b", "#52514e", "#e4e3df"
SERIES = {"mfotl": ("Enfflash", "#2a78d6"), "dogwood": ("Dogwood", "#eb6834")}
ns = sorted(df["n"].unique())

plt.rcParams.update({"font.size": 9, "axes.edgecolor": GRID, "axes.labelcolor": INK2,
                     "xtick.color": INK2, "ytick.color": INK2})
fig, axes = plt.subplots(1, len(ns), figsize=(2.7 * len(ns), 2.9), sharey=True, facecolor=SURFACE)
if len(ns) == 1:
    axes = [axes]
ymax = df.groupby(["engine", "n"])["ms_per_check"].apply(
    lambda s: s.rolling(5, center=True, min_periods=1).median().max()).max() * 1.15
for ax, n in zip(axes, ns):
    ax.set_facecolor(SURFACE)
    ends = {}
    for eng, (label, color) in SERIES.items():
        d = df[(df["n"] == n) & (df["engine"] == eng)].sort_values("history")
        if d.empty:
            continue
        # rolling median over 5 windows smooths scheduler noise
        y = d["ms_per_check"].rolling(5, center=True, min_periods=1).median()
        ax.plot(d["history"] / 1000, y, color=color, lw=2, solid_capstyle="round", label=label)
        ends[eng] = (d["history"].iloc[-1] / 1000, y.iloc[-1])
    # end labels: the higher line's above it, the lower line's below it
    top = max(ends, key=lambda e: ends[e][1])
    for eng, (x, v) in ends.items():
        above = eng == top
        ax.annotate(f"{v:.2f} ms", (x, v), xytext=(-2, 6 if above else -6),
                    textcoords="offset points", ha="right", va="bottom" if above else "top",
                    color=INK, fontsize=8)
    ax.set_title(f"n = {n:,}", color=INK, fontsize=9, loc="left")
    ax.grid(axis="y", color=GRID, lw=0.8)
    ax.set_axisbelow(True)
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    ax.set_ylim(0, ymax)
    ax.set_xlabel("events in history (×1000)")
axes[0].set_ylabel("latency per check (ms)")
axes[0].legend(frameon=False, loc="upper left", labelcolor=INK)
fig.tight_layout()
fig.savefig(out + ".png", dpi=200, facecolor=SURFACE)
fig.savefig(out + ".pdf", facecolor=SURFACE)
print("wrote", out + ".png/.pdf")
