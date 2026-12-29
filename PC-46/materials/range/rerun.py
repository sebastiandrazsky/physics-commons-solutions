"""Compute one star from scratch and write a star file.     python3 rerun.py e j sign out.txt [Nr J NL]
   example:  python3 rerun.py 0.25 0.28 + my_star.txt          (sign is the sign of X_0; default resolution 26 10 11)

Path: leading-order flow at e = 0.001 with the given j, then continuation in e at fixed j (linear prediction, Gauss-Newton
correction, growing resolution), then the final resolutions (18,6,7), (22,8,9), (26,10,11).  If a stored star with the same
e, j and sign exists in stars/, the two files are compared.  Needs 64-bit ARM Linux (113-bit long double)."""
import os, sys, time, glob, json, subprocess
os.environ.setdefault("OMP_NUM_THREADS", "1"); os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np, mpmath as mp, solve as S
Q = S.Q; HERE = os.path.dirname(os.path.abspath(__file__)); _d = {}
def disc(Nr, J):
    if (Nr, J) not in _d: _d[Nr, J] = S.Disc(Nr, J)
    return _d[Nr, J]
def mu_string(e, sg):                        # mu = sign * sqrt(e) to 36 digits
    mp.mp.dps = 45; return ("-" if sg < 0 else "")+mp.nstr(mp.sqrt(mp.mpf(str(e))), 36, strip_zeros=False)
class Sol:
    def __init__(s, v, P, res, e): s.v, s.P, s.res, s.e = v, P, res, float(e)
def solve_at(e, j, sg, res, start, before=None, ok=1e-2):
    """solution at (e, j); start: a solution nearby; before: an earlier one, for linear extrapolation in e"""
    d = disc(*res[:2]); P = S.Prob(mu_string(e, sg), str(j), d, res[2], S=Q("0.6")*abs(Q(str(j)))); mv = lambda s: S.embed(s.v, s.P.d, s.res[2], d, res[2])
    if start is None: v = P.guess(1)
    else:
        v = mv(start)
        if before is not None: v = v+(v-mv(before))*Q((float(e)-start.e)/(start.e-before.e))
    try:
        with np.errstate(all="ignore"): v = P.solve(v, tol=1e-24, maxit=40, verbose=False, newj=12)
    except Exception: return None
    return Sol(v, P, res, e) if np.all(np.isfinite(v)) and P.hist[-1] < 1e-15 and P.resnorm < ok else None
def save(sol, j, sg, fn):
    r = sol.res
    with open(fn, "w") as fh:
        fh.write(f"{mu_string(repr(sol.e), sg)} {j} {r[0]} {r[1]} {r[2]} {np.format_float_positional(sol.P.laws.S, precision=34)}\n")
        fh.write("\n".join(np.format_float_scientific(x, precision=33) for x in sol.v)+"\n")
def compare(a, b):
    from check_star import Star, scal, interior
    A, B = Star(a), Star(b); R, T = [q.ravel().astype(Q) for q in np.meshgrid(np.linspace(.01, 1, 34), np.linspace(.01, np.pi/2, 13), indexing="ij")]; x, y = scal(A, R, T), scal(B, R, T)
    print("comparison with", os.path.basename(b)); print("  tau %.3e  sig2 %.3e (differences)" % (A.tau-B.tau, A.sig2-B.sig2))
    print("  largest difference on 442 points: p/eps_s %.1e, -g_tt %.1e, lapse %.1e, speed %.1e" % tuple(float(np.abs(x[k]-y[k]).max()) for k in ("p", "F", "N", "v")))
def main(e, j, sign, out, final=(26, 10, 11)):
    sg = -1 if sign in ("-", "-1", "m") else 1; E = float(e); t0 = time.time()
    LEV = [(12, 3, 4), (14, 4, 5), (16, 5, 6), (18, 6, 7), (20, 7, 8), (22, 8, 9)]; lev = 0; step = 0.001; before = None
    s = solve_at("0.001" if E > 0.001 else e, j, sg, LEV[0], None)
    if s is None: sys.exit("no convergence at the start")
    while True:
        while s.P.resnorm > 1e-10 and lev < len(LEV)-1:
            t = solve_at(repr(s.e), j, sg, LEV[lev+1], s)
            if t is None: break
            lev += 1; s = t
        print("e %.6g  resolution %s  residual norm %.1e  %.0f s" % (s.e, LEV[lev], s.P.resnorm, time.time()-t0), flush=True)
        if s.e >= E-1e-12: break
        n = None
        while n is None:
            en = round(min(s.e+step, E), 6); n = solve_at(repr(en) if en < E else e, j, sg, LEV[lev], s, before)
            if n is None:
                step /= 2
                if step < 0.005*s.e: sys.exit("continuation stops at e = %g" % s.e)
        before, s = s, n
        if len(n.P.hist) < 16: step = min(step*1.6, 0.025)
    for res in [r for r in [(18, 6, 7), (22, 8, 9), (26, 10, 11)] if sum(r) < sum(final)]+[tuple(final)]:
        s = solve_at(e, j, sg, res, s, ok=1)
        if s is None: sys.exit(f"no convergence at resolution {res}")
        print("final  resolution %s  residual norm %.1e  condition number %.1e  %.0f s" % (res, s.P.resnorm, s.P.cond, time.time()-t0), flush=True)
    raw = out+".raw"; save(s, j, sg, raw); subprocess.run([sys.executable, os.path.join(HERE, "export.py"), raw, out], check=True); os.remove(raw); print("written:", out)
    for b in glob.glob(os.path.join(HERE, "stars", "star_e%s_j%s_%s_*.txt" % (e, j, "p" if sg > 0 else "m"))): compare(out, b)
if __name__ == "__main__":
    if len(sys.argv) < 5: sys.exit(__doc__)
    main(*sys.argv[1:5], *([tuple(map(int, sys.argv[5:8]))] if len(sys.argv) > 7 else []))
