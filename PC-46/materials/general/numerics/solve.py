"""Bodies with a given exterior: solve_base.py (the solver for exact Kerr exteriors, law p = al (eps-eps_s), here al = 1) with two
replacements: the exterior functions U, omega/rho^2 come from series.py, and the starting slip is X_0^2 = 2 (kappa j^2 - q).
Continuation in M = e at fixed scaled exterior.  Numerical evidence only, no error bounds.
python3 solve.py NAME beta gamma delta sign(X_0) e_1,e_2,... ladder     e.g.  python3 solve.py ts2 0 -0.6 0.16 - 0.001,0.003,0.01,0.02 0123"""
import os, sys, time
for k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"): os.environ.setdefault(k, "1")
import numpy as np, mpmath as mp, solve_base as S
from series import Exterior
Q = S.Q; KAP = 25/Q(7)-50/Q("5.76345919689454979")**2; mp.mp.dps = 45
LADDER = [(10, 2, 3), (14, 4, 5), (18, 6, 7), (22, 8, 9), (26, 10, 11)]
class Prob(S.Prob):
    ext = None
    def kerr(self, rho, z): return self.ext(self.e, rho, z)
    def guess(self, sign):
        v = super().guess(0); C, lp = self.split(v); d = self.d; X0 = sign*np.sqrt(2*(KAP*self.j**2-self.ext.q))
        C[2] += np.linalg.lstsq((d.w[:, None]*d.B[0]).astype(float), (d.w*self.mu*X0*(d.y-1)/2).astype(float), rcond=None)[0].astype(Q)
        return v
_d = {}
def disc(r):
    if r[:2] not in _d: _d[r[:2]] = S.Disc(*r[:2], extra=(r[0]//2+6, 4))
    return _d[r[:2]]
def run(e, res, old=None, older=None):
    P = Prob(mp.nstr(mp.sqrt(mp.mpf(e)), 36, strip_zeros=False), 1, disc(res), res[2], S=Q("0.6")*abs(Prob.ext.jj)); P.j = Prob.ext.jj; P.a = P.j*P.e
    v = P.guess(SG) if old is None else S.embed(old[0], old[1].d, old[2][2], P.d, res[2])
    if older is not None: w = S.embed(older[0], older[1].d, older[2][2], P.d, res[2]); v = v+(v-w)*Q((float(e)-old[3])/(old[3]-older[3]))
    with np.errstate(all="ignore"): v = P.solve(v, tol=1e-24, maxit=40, verbose=False, newj=12)
    C, lp = P.split(v); y = np.array([Q("1e-8")]); c = np.array([Q("0.5")]); B = P.d.jets(np.sqrt(y), c); J = [[B[i]@C[f] for i in range(6)] for f in range(5)]
    P.pc = float((P.matter(y, c, P.fields(J, y), lp)["p"]/P.epss)[0]); return v, P, res, float(e)
def save(sol, e, fn, par):
    v, P, r, _ = sol
    with open(fn, "w") as fh:
        fh.write(f"{mp.nstr(mp.sqrt(mp.mpf(e)), 36, strip_zeros=False)} {np.format_float_positional(P.j, precision=34)} {r[0]} {r[1]} {r[2]} {np.format_float_positional(P.laws.S, precision=34)} {' '.join(par)}\n")
        fh.write("\n".join(np.format_float_scientific(x, precision=33) for x in v)+"\n")
if __name__ == "__main__":
    nm, *par = sys.argv[1:5]; SG = -1 if sys.argv[5] == "-" else 1; es = sys.argv[6].split(","); lev = [LADDER[int(l)] for l in sys.argv[7]]
    Prob.ext = Exterior(*par); print(f"{nm}: j = {float(Prob.ext.jj)}, q = -M M_2/J^2 * j^2 = {float(Prob.ext.q)}, series tail {Prob.ext.tail(es[-1]):.0e}", flush=True); a = b = None
    for e in es+[None]*(len(lev)-1):
        t0 = time.time(); e = e or es[-1]; r = lev[0] if a is None or a[3] != float(e) else lev[lev.index(a[2])+1]
        c = run(e, r, a, b if a is not None and a[3] != float(e) and b is not None and b[2] == a[2] else None); P = c[1]; ok = P.hist[-1] < max(1e-15, 1.01e-7*P.resnorm)
        print(f"  e={e} {r} |residual| {P.resnorm:.2e} last step {P.hist[-1]:.1e} ({len(P.hist)} steps) cond {P.cond:.0e} p_c/eps_s {P.pc:.12f}  {time.time()-t0:.0f} s{'' if ok else '  NOT CONVERGED'}", flush=True)
        if not ok: sys.exit(1)
        a, b = c, a
        if float(e) == float(es[-1]): save(c, e, f"raw/{nm}_{'_'.join(map(str, r))}.txt", par)
