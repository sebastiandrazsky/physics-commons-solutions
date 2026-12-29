"""Tests of star files; nothing is imported from the solver or from series.py.  TEST quality: floating point, no error bounds.
Inside: einstein4.py (4d Einstein tensor of the stored metric by exact jets; p, eps and the perfect-fluid form read off from G alone).
Outside: closed.py (closed forms).  Surface r = 1: Weyl coordinates rho = varpi R and z with dz/dtheta = -d rho/dr, z = 0 at the
equator (this is forced by continuity of the first derivatives), then jumps of F, omega/varpi^2, m and of their radial derivatives.
python3 check.py [star files]   -> logs/check.txt on stdout, table.json"""
import sys, glob, json, numpy as np
import einstein4 as E4
from einstein4 import Star, J, Q, PI, nodes
from closed import make, einstein_metric
f = float
def surface(s, n=24):
    """data of the star on S: rho, z and the inner values and radial derivatives of F, omega/varpi^2, ln m"""
    th = np.linspace(0.02, np.pi/2-0.01, n).astype(Q); O = 0*th
    def jets(T):
        sn, cs, o = np.sin(T), np.cos(T), 0*T; X, Z = J([sn, o+1, o, o, o, o]), J([cs, o, o+1, o, o, o]); return sn, cs, X, Z, s.base(X, Z)
    sn, cs, X, Z, (F, om, R, m, S, t) = jets(th); r = (X*R).c; v = r[0]; rn = sn*r[1]+cs*r[2]; rt = cs*r[1]-sn*r[2]
    rtt = cs*cs*r[3]-2*sn*cs*r[4]+sn*sn*r[5]-sn*r[1]-cs*r[2]; rnt = cs*(r[1]+sn*r[3]+cs*r[4])-sn*(sn*r[4]+r[2]+cs*r[5])
    g, w = nodes(40); h = PI/2-th; z = O
    for a, b in zip(g, w): q = jets(th+a*h); y = (q[2]*q[4][2]).c; z = z+b*h*(q[0]*y[1]+q[1]*y[2])
    W1, W2 = rt-1j*rn, rtt-1j*rnt; conf = rn**2+rt**2; dconf = -2*(W2/W1).imag-2
    dr = lambda a: sn*a.c[1]+cs*a.c[2]; fs = s.f2(X, Z)
    return dict(rho=v, z=z, rn=rn, rt=rt, conf=conf, dconf=dconf, s2=sn*sn, F=F.c[0], om=om.c[0], m=m.c[0], dF=dr(F), dom=dr(om), dlm=dr(m)/m.c[0], slip=dr(S)/(sn*sn),
                twist=max(f(np.abs(a.c[0]).max()) for a in fs))
def jumps(d, ext):
    O = 0*d["rho"]; F, om, G = ext.jets(J([d["rho"], O+1, O, O, O, O]), J([d["z"], O, O+1, O, O, O])); dr = lambda a: d["rn"]*a.c[1]+d["rt"]*a.c[2]
    a = [d["F"]-F.c[0], (d["om"]-om.c[0])/d["s2"], d["m"]-G.c[0]/F.c[0]*d["conf"]]
    b = [d["dF"]-dr(F), (d["dom"]-dr(om))/d["s2"], d["dlm"]-(dr(G)/G.c[0]-dr(F)/F.c[0]+d["dconf"])]
    return a, b
def size(ab): return tuple(max(f(np.abs(x).max()) for x in a) for a in ab)
def fit(d, M, b, g, dl, kerr=False):
    """least squares for mass, spin, quadrupole (Kerr: mass, spin) from the surface data alone; wrong starting values"""
    def ex(x): return make(x[0], 0, -x[1], 0) if kerr else make(x[0], b, b-x[1], x[2]-(b-x[1])**2+b*(b-x[1]))
    vec = lambda x: np.concatenate(sum(jumps(d, ex(x)), [])); j, q = b-g, dl+g*g-b*g
    x = np.array([M*Q("1.01"), j*Q("0.97")]+([] if kerr else [q+Q("0.05")*j*j]), dtype=Q); h = Q("1e-9")
    for it in range(12):
        r = vec(x); A = np.stack([(vec(x+h*e)-vec(x-h*e))/(2*h) for e in np.eye(len(x)).astype(Q)], 1); sc = np.sqrt((A*A).sum(0)); A = A/sc
        dx = -np.linalg.solve((A.T@A).astype(float), (A.T@r).astype(float))/sc; x = x+dx
        if it > 5 and np.abs(dx).max() < 1e-20: break
    return x, f(np.abs(vec(x)).max())
def main(fn):
    s = Star(fn); par = [Q(x) for l in open(fn) if l.startswith("exterior") for x in l.split()[1:]]; b, g, dl = par; e = s.M; j, q = b-g, dl+g*g-b*g; o = {}
    rng = np.random.default_rng(5); r = np.concatenate([np.repeat([0.03, 0.2, 0.4, 0.55, 0.7, 0.8, 0.9, 0.95], 6), np.full(16, 0.99), np.full(24, 1.0)]).astype(Q)
    x = np.concatenate([rng.uniform(0, 1, 64), np.linspace(0, 0.9995, 24)]).astype(Q); vp, z = r*np.sqrt(1-x*x), r*x; inn = r < 0.96
    fl, p, eps = E4.interior(s, vp, z); law = np.abs(eps-s.es-p)/s.es
    R, X = [a.ravel() for a in np.meshgrid(np.linspace(0.01, 0.995, 24).astype(Q), np.linspace(0, 0.9995, 11).astype(Q), indexing="ij")]; _, pg, eg = E4.interior(s, R*np.sqrt(1-X*X), R*X)
    ph = pg/s.es/e/(1-R*R); jj = s.g*0; assert jj == 0 and abs(s.j-j) < 1e-30
    o.update(file=fn.split("/")[-1], e=f(e), MR=f(e/(1+e/2)**2), j=f(j), q=f(q), q_over_j2=f(q/j**2), res=" ".join(s.res),
             fluid=f(fl.max()), fluid_in=f(fl[inn].max()), law=f(law.max()), law_in=f(law[inn].max()), p_surface=f(np.abs(p[r == 1]/s.es).max()), pc=f((pg/s.es)[0]), phat_min=f(ph.min()), pmax=f((pg/s.es).max()), dec=bool((eg >= np.abs(pg)).all()))
    i = inn & (r > 0.3); gg = s.metric(vp[i], z[i]); M = E4.G_mixed(gg)/(8*PI)/s.es; pp = p[i]/s.es; g0 = np.array([[gg[a][c].c[0] for c in range(4)] for a in range(4)])
    Ptt = np.einsum("an,an->n", g0[0], M[:, 0])-pp*g0[0, 0]          # (eps+p) u_t^2 / eps_s, must be positive (u timelike)
    o.update(Ptt_min=f(Ptt.min()), umer2=f((M[2, 2]-pp).max()))      # (eps+p) u_varpi^2 / (m eps_s): meridional flow seen in G alone
    d = surface(s); ext = make(e, *par); J0 = size(jumps(d, ext)); X = d["slip"]/np.sqrt(e); X0 = np.sqrt(2*((25/Q(7)-50/Q("5.76345919689454979")**2)*j*j-q))
    o.update(slip=[f(X.min()), f(X.max())], slip_leading=f(X0*np.sign(X[0]))); o.update(jump0=J0[0], jump1=J0[1], twist=d["twist"])
    dq = Q("1e-3")*(q if q != 0 else j*j); K = size(jumps(d, make(e, 0, -j, 0))); C = size(jumps(d, make(e, b, g, dl+dq))); o.update(kerr=K, dq=f(dq), dq_jump=C)
    RR = np.sqrt(d["rho"]**2+d["z"]**2); o.update(Rmin_over_M=f(RR.min()/e), Fmin=f(d["F"].min()))
    # exterior: Einstein tensor of the closed form on and outside S
    k = np.array([1, 1.5, 4], dtype=Q); Rh, Zh = np.outer(k, d["rho"]).ravel(), np.outer(k, d["z"]).ravel(); O = 0*Rh; A, B = J([Rh, O+1, O, O, O, O]), J([Zh, O, O+1, O, O, O])
    M = E4.G_mixed(einstein_metric(A, B, *ext.jets(A, B))); M[1] *= Rh; M[:, 1] /= Rh; o["vacuum"] = f(np.abs(M).max()/(8*PI*s.es))
    n = 1; old = s.L[n]; s.L[n] = old*(1+Q("1e-4")); i = np.arange(0, 48, 4); o["fluid_control"] = f(E4.interior(s, vp[i], z[i])[0].max()); s.L[n] = old
    xf, rf = fit(d, e, b, g, dl); o["fit"] = [f(xf[0]/e-1), f(xf[1]-j), f(xf[2]-q), rf]
    xk, rk = fit(d, e, 0, -j, 0, True); o["fit_kerr"] = [f(xk[0]/e), f(xk[1]), rk]
    print(json.dumps(o), flush=True); return o
if __name__ == "__main__":
    fs = sys.argv[1:] or sorted(glob.glob("stars/*.txt")); T = [main(x) for x in fs]
    if not sys.argv[1:]: json.dump(T, open("table.json", "w"), indent=1)
