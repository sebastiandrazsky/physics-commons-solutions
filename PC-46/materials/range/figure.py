"""Draws region.svg and region.png from results.json.     python3 figure.py"""
import json, numpy as np, matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
from scipy.interpolate import PchipInterpolator
from matplotlib.lines import Line2D; from matplotlib.patches import Patch
D = json.load(open("results.json")); C = lambda e: np.asarray(e)/(1+np.asarray(e)/2)**2; INK, SOFT = "#222222", "#666666"
plt.rcParams.update({"font.size": 10, "font.family": "DejaVu Sans", "svg.fonttype": "path", "axes.spines.right": False, "axes.edgecolor": SOFT, "text.color": INK})
fig, axs = plt.subplots(1, 2, figsize=(10, 5.6), sharey=True)
for ax, b, col, title in ((axs[0], "-", "#f47230", r"Branch $X_0<0$: circulation has one sign"), (axs[1], "+", "#257de0", r"Branch $X_0>0$: circulation reversed in a surface shell")):
    P = sorted((q["e"], q["j_p"]) for q in D["boundary"] if q["branch"] == b and q["e"] <= .5); x, y = np.array(P).T; f = PchipInterpolator(np.log(x), np.log(y)); X = np.geomspace(x[0], x[-1], 300); Y = np.exp(f(np.log(X)))
    ax.fill_between(C(X), .02, Y, color=col, alpha=.15, lw=0); ax.plot(C(X), Y, color=col, lw=2, zorder=3); ax.scatter(C(x), y, s=34, marker="D", facecolor="white", edgecolor=col, lw=1.4, zorder=4)
    S = [q for q in D["scan"] if q["branch"] == b and q["solver_residual_norm"] < 1e-6 and abs(q["p_min_scaled"]) > 1e-3]
    for pos, m, s in ((True, "o", 5), (False, "x", 11)):
        q = [(C(s_["e"]), s_["j"]) for s_ in S if (s_["p_min_scaled"] > 0) == pos]; ax.scatter(*np.array(q).T, s=s, marker=m, color=SOFT, alpha=.75, lw=0 if pos else .8, zorder=2)
    q = [(s_["M_over_R"], s_["j"]) for s_ in D["checked"] if s_["branch"] == b and s_["norm"] == "geo" and s_["p_centre"] > 0]; ax.scatter(*np.array(q).T, s=42, marker="o", facecolor=col, edgecolor="white", lw=.8, zorder=5)
    X = np.geomspace(3e-4, .5, 120); ax.plot(C(X), (120*X)**-.5, color=INK, lw=1.1, ls=(0, (5, 3)), zorder=1); ax.axvline(D["static_sequence"]["M_over_R_max"], color=INK, lw=1.1, ls=":")
    ax.set_yscale("log"); ax.set_xlim(-.006, .385); ax.set_ylim(.0165, 5); ax.minorticks_off()
    ax.set_xticks([0, .05, .1, .15, .2, .25, .3, .35]); ax.set_yticks([.02, .05, .1, .2, .5, 1, 2, 5]); ax.set_yticklabels(["0.02", "0.05", "0.1", "0.2", "0.5", "1", "2", "5"])
    ax.set_xlabel(r"compactness $M/R$   ($GM/Rc^2$, dimensionless)"); ax.set_title(title, fontsize=10.5, pad=34)
    t = ax.twiny(); t.set_xlim(ax.get_xlim()); E = [0, .05, .1, .2, .3, .4, .5]; t.set_xticks(C(E)); t.set_xticklabels([f"{e:g}" for e in E], fontsize=8.5); t.minorticks_off(); t.set_xlabel(r"parameter $e$, $M/R=e/(1+e/2)^2$", fontsize=9, color=SOFT)
    box = dict(fc="white", ec="none", alpha=.85, pad=2); ax.text(.2, 1.9, "pressure negative at the centre", ha="center", va="center", fontsize=9.5, bbox=box); ax.text(.135, .071, "pressure positive in the whole body", ha="center", va="center", fontsize=9.5, bbox=box)
    ax.axvspan(.3203, D["static_sequence"]["M_over_R_max"], color="#000000", alpha=.06, lw=0, zorder=0); ax.text(.342, 1.9, "no claim", rotation=90, ha="center", va="center", fontsize=9, color=SOFT)
axs[0].set_ylabel(r"rotation parameter $a/M$   ($cJ/GM^2$, dimensionless)")
h = [Line2D([], [], marker="o", ls="", ms=6.5, color=SOFT, mec="white", label="star tested by a separate program"), Line2D([], [], marker="D", ls="", ms=5.5, mfc="white", mec=SOFT, label="computed boundary point: central pressure zero"),
     Patch(fc=SOFT, alpha=.25, label="region with p > 0, interpolated between boundary points"), Line2D([], [], marker="o", ls="", ms=2.6, color=SOFT, label="scan point with p > 0, no separate test"),
     Line2D([], [], marker="x", ls="", ms=4, color=SOFT, label="scan point with p < 0, no separate test"), Line2D([], [], color=INK, lw=1.1, ls=(0, (5, 3)), label=r"leading law for small $e$, $a/M=(120\,e)^{-1/2}$"),
     Line2D([], [], color=INK, lw=1.1, ls=":", label="largest M/R of the static stars, 0.364")]
fig.legend(handles=h, loc="lower center", ncol=2, frameon=False, fontsize=9, handletextpad=.6, columnspacing=2.5); fig.tight_layout(rect=(0, .175, 1, 1), w_pad=2)
fig.savefig("region.svg", metadata={"Date": None, "Creator": None}); fig.savefig("region.png", dpi=170)
