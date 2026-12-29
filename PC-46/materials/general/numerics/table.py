"""table.json -> table.md"""
import json
T = json.load(open("table.json")); g = lambda x: f"{x:.1e}"; N = {"ts2": "TS2", "q0": "Q0", "q015": "Q15"}
last = {}
for t in T: last[t["file"].split("_")[0]] = t
o = ["# Bodies with a prescribed exterior that is not Kerr: test results", "", "Floating point (113-bit residuals), no error bounds, nothing here is proved. Every number is produced by `check.py`, which does not use the solver.", "",
"**Bodies** (finest resolution). $q=-M_2/M^3$; Kerr with the same spin has $q=j^2$.", "",
"| body | exterior (family (1): see README) | $M/R$ | $J/M^2$ | $q$ | Kerr's $q$ | $-MM_2/J^2$ | $p/\\varepsilon_s$ at $r=0.01$ | min $\\hat p$ | slip on $S$ | leading law |", "|"+"---|"*11]
E = {"ts2": "Tomimatsu-Sato $\\delta=2$", "q0": "family (1), $M_2=0$", "q015": "family (1), more oblate than Kerr"}
for k, t in last.items():
    o.append(f"| {N[k]} | {E[k]} | {t['MR']:.4f} | {t['j']:.2f} | {t['q']:.4f} | {t['j']**2:.4f} | {t['q_over_j2']:.4f} | {t['pc']:.6f} | {t['phat_min']:.4f} | {t['slip'][0]:.3f} to {t['slip'][1]:.3f} | {t['slip_leading']:.3f} |")
o += ["", "$\\hat p=p/(\\varepsilon_se(1-r^2))$ on 264 points with $r\\le0.995$; minimum of $(\\varepsilon+p)u_t^2/\\varepsilon_s$ from the Einstein tensor, r between 0.3 and 0.95: PTT (positive, so $u$ is timelike); slip is $\\partial_r(s/\\varpi^2)/\\mu$ on the surface.", "", "**Resolution ladder.** FLUID: largest component of $P^2+(\\varepsilon+p)P$ divided by $\\varepsilon_s^2$, $P^a{}_b=G^a{}_b/8\\pi-p\\delta^a_b$; it is zero exactly for a perfect-fluid tensor and is linear in a small deviation. LAW: $|\\varepsilon-p-\\varepsilon_s|/\\varepsilon_s$, with $p,\\varepsilon$ from the Einstein tensor alone. Jump 0, jump 1: largest jump of the metric and of its first derivatives across the surface.", "",
"| body | resolution | FLUID | same, $r\\le0.95$ | LAW | $\\vert p\\vert/\\varepsilon_s$ on $S$ | jump 0 | jump 1 | $p/\\varepsilon_s$ at $r=0.01$ |", "|"+"---|"*9]
for t in sorted(T, key=lambda t: (list(N).index(t["file"].split("_")[0]), int(t["res"].split()[0]))):
    o.append(f"| {N[t['file'].split('_')[0]]} | ({t['res'].replace(' ', ', ')}) | {g(t['fluid'])} | {g(t['fluid_in'])} | {g(t['law'])} | {g(t['p_surface'])} | {g(t['jump0'])} | {g(max(t['jump1'], t['twist']))} | {t['pc']:.12f} |")
o += ["", "**Controls** (finest resolution; jump 0 / jump 1). They must be far larger than the row above, and they are.", "", "| body | right exterior | Kerr, same $M,J$ | $\\Delta q$ | $q$ changed by $\\Delta q$ | $L_1$ changed by $10^{-4}$: FLUID, $r\\le0.95$ |", "|"+"---|"*6]
for k, t in last.items(): o.append(f"| {N[k]} | {g(t['jump0'])} / {g(t['jump1'])} | {g(t['kerr'][0])} / {g(t['kerr'][1])} | {t['dq']:.2e} | {g(t['dq_jump'][0])} / {g(t['dq_jump'][1])} | {g(t['fluid_control'])} |")
o += ["", "**Moments from the surface data of the body alone** (least squares; starting values wrong by 1 % in $M$, 3 % in $J$, $0.05j^2$ in $q$), and the best Kerr metric with free $M,J$.", "", "| body | $M/e-1$ | error of $J/M^2$ | error of $q$ | largest mismatch | best Kerr: $M/e$, $J/M^2$ | mismatch of best Kerr |", "|"+"---|"*7]
for k, t in last.items(): o.append(f"| {N[k]} | {g(t['fit'][0])} | {g(t['fit'][1])} | {g(t['fit'][2])} | {g(t['fit'][3])} | {t['fit_kerr'][0]:.6f}, {t['fit_kerr'][1]:.5f} | {g(t['fit_kerr'][2])} |")
open("table.md", "w").write("\n".join(o).replace("PTT", ", ".join(f"{t['Ptt_min']:.4f}" for t in last.values()))+"\n")
