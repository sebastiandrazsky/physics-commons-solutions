"""einstein4.py -- separate test of a star file.  Nothing is imported from the solver or from check4d.py.
Input: the metric functions in the star file.  Method: exact second-order jets (automatic differentiation, no finite
differences) in (varpi, z), full 4d Christoffel symbols and Einstein tensor in the coordinates (t, phi, varpi, z), gauge
K^A = K^A_z dz with K^A_z = int_0^varpi f^A.  The matter is read off from G^a_b ALONE:
   p and eps from tr G and tr G^2 ;  FLUID = |P^2 + (eps+p) P| / eps_s^2, P = G/(8 pi) - p   (0 iff G is a perfect fluid tensor)
   LAW = |eps - eps_s - p/al| / eps_s ;  al_fit, epss_fit : straight line through the pairs (p, eps)
Junction: first and second fundamental forms of r = 1 against a surface in Kerr (Boyer-Lindquist form), found point by point.
Controls: one law coefficient, a, M and al changed by 1e-4.      python3 einstein4.py star.txt [...]"""
import sys, numpy as np
Q = np.longdouble; assert np.finfo(Q).eps < 1e-33; PI = Q("3.14159265358979323846264338327950288419716939937510582")
class J:
    __slots__ = ("c",)
    def __init__(s, c): s.c = c                       # v, x, z, xx, xz, zz
    def __add__(a, b):
        if isinstance(b, J): return J([p+q for p, q in zip(a.c, b.c)])
        return J([a.c[0]+b]+a.c[1:])
    __radd__ = __add__
    def __neg__(a): return J([-p for p in a.c])
    def __sub__(a, b): return a+(-b)
    def __rsub__(a, b): return (-a)+b
    def __mul__(a, b):
        if not isinstance(b, J): return J([p*b for p in a.c])
        f, fx, fz, fxx, fxz, fzz = a.c; g, gx, gz, gxx, gxz, gzz = b.c
        return J([f*g, fx*g+f*gx, fz*g+f*gz, fxx*g+2*fx*gx+f*gxx, fxz*g+fx*gz+fz*gx+f*gxz, fzz*g+2*fz*gz+f*gzz])
    __rmul__ = __mul__
    def fn(a, h, h1, h2):
        f, fx, fz, fxx, fxz, fzz = a.c; return J([h, h1*fx, h1*fz, h2*fx*fx+h1*fxx, h2*fx*fz+h1*fxz, h2*fz*fz+h1*fzz])
    def exp(a): e = np.exp(a.c[0]); return a.fn(e, e, e)
    def sqrt(a): r = np.sqrt(a.c[0]); return a.fn(r, 1/(2*r), -1/(4*r**3))
    def inv(a): r = 1/a.c[0]; return a.fn(r, -r*r, 2*r**3)
def nodes(n):
    x = np.cos(np.pi*(np.arange(n)+0.75)/(n+0.5)).astype(Q)
    for _ in range(8):
        a, b = np.ones_like(x), x
        for k in range(2, n+1): a, b = b, ((2*k-1)*x*b-(k-1)*a)/Q(k)
        d = n*(x*b-a)/(x*x-1); x = x-b/d
    return (x+1)/2, 1/((1-x*x)*d*d)
class Star:
    def __init__(s, fn):
        s.f = {}; s.L = {}; s.B = {}
        for l in open(fn):
            w = l.split()
            if not w or w[0][0] == "#": continue
            if w[0] in ("L", "B"): getattr(s, w[0])[int(w[1])] = Q(w[2])
            elif w[0] in ("u", "alpha", "chi", "b", "kap"): s.f.setdefault(w[0], {})[int(w[1]), int(w[2])] = Q(w[3])
            elif w[0] == "al": n, _, d = w[1].partition("/"); s.al = Q(n)/Q(d or "1")
            elif w[0] in ("mu", "j", "tau", "sig2"): setattr(s, w[0], Q(w[1]))
            elif w[0] == "resolution": s.res = w[1:]
        s.e = s.mu**2; s.M = s.e; s.a = s.j*s.e; s.g = 1/s.al-1
        s.es = 3*s.e/(4*PI)*(1-(16+s.g)*s.e/5+s.e**2*s.sig2); s.c0 = np.sqrt(3*s.e/(4*PI))*s.e; s.T0 = np.exp(-2*s.e)*(1+s.e**3*s.tau)
        s.n1, s.n2 = nodes(26), nodes(14)
    def poly(s, k, y, t):
        d = s.f[k]; P = max(p for p, q in d); QQ = max(q for p, q in d); o = None
        for q in range(QQ, -1, -1):
            r = None
            for p in range(P, -1, -1):
                c = d.get((p, q), Q(0)); r = (J([c+0*v if i == 0 else 0*v for i, v in enumerate(y.c)]) if r is None else r*y+c)
            o = r if o is None else o*t+r
        return o
    def base(s, x, z):
        e = s.e; t = x*x; y = t+z*z; one = 1-y
        U = e/2*(y-3)-e*e*(Q(9)/20+3*s.g/40)*(one*one)+e**3*s.poly("u", y, t); b = (3*y-y*y)*(Q(1)/4)
        F = (2*U).exp(); om = e*e*t*s.poly("alpha", y, t); R = 1+e*e*(b+s.poly("b", y, t)); m = (2*e*e*(b+s.poly("kap", y, t))-2*U).exp()
        return F, om, R, m, t*s.poly("chi", y, t), t
    def f2(s, x, z):
        """f^t and f^phi = 16 pi (m/rho) G^AB W_B"""
        F, om, R, m, S, t = s.base(x, z); Wt = None
        for g, w in zip(*s.n2):
            r = None
            for n in range(max(s.B), 0, -1): r = (r*(S*g) if r is not None else S*0)+s.B[n]
            v = (s.es*(s.T0+2*s.e**2*(r*(S*g)))).sqrt()*(-w); Wt = v if Wt is None else Wt+v
        r = None
        for n in range(max(s.L), 0, -1): r = (r*S if r is not None else S*0)+s.L[n]/Q(n+1)
        chi = S*t.inv(); wt = s.c0*chi*Wt; wp = s.c0**2*chi*chi*r           # W_t = t wt, W_phi = t^2 wp
        c = 16*PI*m*R.inv()*x; Ri = R.inv(); Ri2 = Ri*Ri; ot = om*t.inv()
        return c*((-F.inv()+F*om*ot*Ri2)*wt+F*om*Ri2*wp), c*(F*ot*Ri2*wt+F*Ri2*wp)
    def metric(s, vp, z):
        n = len(vp); O, I = np.zeros(n, dtype=Q), np.ones(n, dtype=Q); X = J([vp, I, O, O, O, O]); Z = J([z, O, I, O, O, O])
        F, om, R, m, S, t = s.base(X, Z); g_, w_ = s.n1; N = len(g_); vv = np.tile(vp, N); gg = np.repeat(g_, n); zz = np.tile(z, N); O2 = 0*vv
        fs = s.f2(J([gg*vv, gg, O2, O2, O2, O2]), J([zz, O2, O2+1, O2, O2, O2]))
        K = [X*J([(w_[:, None]*c.reshape(N, n)).sum(0) for c in f.c]) for f in fs]
        rho2 = t*R*R; Gtt = -F; Gtp = F*om; Gpp = rho2*F.inv()-F*om*om; g = [[None]*4 for _ in range(4)]; zero = X*0
        g[0][0], g[0][1], g[1][1], g[2][2] = Gtt, Gtp, Gpp, m; g[0][2] = g[1][2] = g[2][3] = zero
        g[0][3] = Gtt*K[0]+Gtp*K[1]; g[1][3] = Gtp*K[0]+Gpp*K[1]; g[3][3] = m+K[0]*g[0][3]+K[1]*g[1][3]
        for a in range(4):
            for b in range(a): g[a][b] = g[b][a]
        return g
def G_mixed(g):
    n = len(g[0][0].c[0]); A = np.array([[g[a][b].c for b in range(4)] for a in range(4)])        # [a,b,jet,n]
    g0 = A[:, :, 0]; d = np.zeros((4, 4, 4, n), dtype=Q); d[2], d[3] = A[:, :, 1], A[:, :, 2]      # d[c,a,b]
    dd = np.zeros((4, 4, 4, 4, n), dtype=Q); dd[2, 2], dd[2, 3], dd[3, 2], dd[3, 3] = A[:, :, 3], A[:, :, 4], A[:, :, 4], A[:, :, 5]
    # inverse by adjugate (4x4 cofactors)
    def det3(m): return m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])-m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])+m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0])
    cof = np.zeros_like(g0)
    for a in range(4):
        for b in range(4): cof[a, b] = (-1)**(a+b)*det3([[g0[i, k] for k in range(4) if k != b] for i in range(4) if i != a])
    gi = cof/np.sum(g0[0]*cof[0], axis=0)
    E = np.einsum; lo = (E("cabn->abcn", d)+E("bacn->abcn", d)-d)/2; Ga = E("adn,dbcn->abcn", gi, lo)
    # Riemann with all indices down: R_abcd = (g_ad,bc + g_bc,ad - g_ac,bd - g_bd,ac)/2 + G_ead G^e_bc - G_eac G^e_bd
    Rm = (E("bcadn->abcdn", dd)+E("adbcn->abcdn", dd)-E("bdacn->abcdn", dd)-E("acbdn->abcdn", dd))/2+E("eadn,ebcn->abcdn", lo, Ga)-E("eacn,ebdn->abcdn", lo, Ga)
    Ric = E("acn,abcdn->bdn", gi, Rm); mix = E("abn,bcn->acn", gi, Ric); R = E("aan->n", mix)
    for a in range(4): mix[a, a] = mix[a, a]-R/2
    return mix
def interior(s, vp, z):
    M = G_mixed(s.metric(vp, z))/(8*PI); M[1] = M[1]*vp; M[:, 1] = M[:, 1]/vp
    T = np.einsum("aan->n", M); T2 = np.einsum("abn,ban->n", M, M); p = T/4+np.sqrt(48*T2-12*T*T)/24; eps = 3*p-T
    P = M.copy()
    for a in range(4): P[a, a] = P[a, a]-p
    fl = np.abs(np.einsum("abn,bcn->acn", P, P)+(eps+p)*P).max(axis=(0, 1))/s.es**2
    return fl, p, eps
def line(p, eps):
    pm, em = p.mean(), eps.mean(); k = np.sum((p-pm)*(eps-em))/np.sum((p-pm)**2); return 1/k, em-k*pm
def kerrG(s, r, x, M, a):
    S = r*r+a*a*x*x; w = 1-x*x; D = r*r-2*M*r+a*a
    return np.array([-(1-2*M*r/S), -2*M*a*r*w/S, (r*r+a*a+2*M*a*a*r*w/S)*w]), S, D
def junction(s, M, a):
    """max jumps: first form, second form (Killing block / varpi powers removed by sin), geodesic curvature"""
    th = np.linspace(0.05, 1.5, 24).astype(Q); h = Q("2e-3"); st = [(1, Q(5)/6), (2, -Q(5)/21), (3, Q(5)/84), (4, -Q(5)/504), (5, Q(1)/1260)]
    def bl(T):
        F, om, R, m, S, t = s.base(*pol(T)); F0 = F.c[0]; rho2 = t.c[0]*R.c[0]**2; r = 1+0*T+M; x = np.cos(T)
        for _ in range(60):
            def res(r, x): G, S_, D_ = kerrG(s, r, x, M, a); return np.array([G[0]+F0, D_*(1-x*x)-rho2])
            k = Q("1e-14"); e0 = res(r, x); jr = (res(r+k, x)-res(r-k, x))/(2*k); jx = (res(r, x+k)-res(r, x-k))/(2*k); D = jr[0]*jx[1]-jr[1]*jx[0]
            dr, dx = (e0[0]*jx[1]-e0[1]*jx[0])/D, (jr[0]*e0[1]-jr[1]*e0[0])/D; r, x = r-dr, x-dx
        return r, np.arccos(x)
    def pol(T):
        O = 0*T; return J([np.sin(T), O+1, O, O, O, O]), J([np.cos(T), O, O+1, O, O, O])
    r0, t0 = bl(th); P = {i: (bl(th+i*h), bl(th-i*h)) for i in range(1, 6)}
    d = [sum(c*(P[i][0][k]-P[i][1][k]) for i, c in st)/h for k in (0, 1)]
    st2 = [(1, Q(5)/3), (2, -Q(5)/21), (3, Q(5)/126), (4, -Q(5)/1008), (5, Q(1)/3150)]
    d2 = [(-Q(5269)/1800*(r0, t0)[k]+sum(c*(P[i][0][k]+P[i][1][k]) for i, c in st2))/h**2 for k in (0, 1)]
    X, Z = pol(th); F, om, R, m, S, t = s.base(X, Z); sn, cs = np.sin(th), np.cos(th); G = [-F, F*om, t*R*R*F.inv()-F*om*om]
    GK, Sg, D = kerrG(s, r0, np.cos(t0), M, a); w = np.array([1+0*sn, sn, sn*sn])
    j1 = max(np.abs((G[i].c[0]-GK[i])/w[i]).max() for i in range(3)); m0 = m.c[0]
    j1 = max(j1, np.abs(m0-Sg*(d[0]**2/D+d[1]**2)).max())
    nr, nt = d[1]*np.sqrt(D)/np.sqrt(m0), -d[0]/np.sqrt(D)/np.sqrt(m0)     # unit normal: rotate the tangent (r'/sqrt D, th') by 90 degrees, divide by its length sqrt(m)
    k = Q("1e-3"); dG = lambda f: sum(c*(f(i*k)-f(-i*k)) for i, c in st)/k
    dn = dG(lambda q: kerrG(s, r0+q*nr, np.cos(t0+q*nt), M, a)[0]); din = np.array([(g.c[1]*sn+g.c[2]*cs)/np.sqrt(m0) for g in G]); j2 = np.abs((din-dn)/w).max()
    # geodesic curvature of the profile curve in h = Sigma (dr^2/D + dth^2) and in m (dr^2 + r^2 dth^2)
    lam = lambda r, T: np.log(r*r+a*a*np.cos(T)**2)/2; dl = dG(lambda q: lam(r0+q*nr, t0+q*nt))
    a1, a2 = d[0]/np.sqrt(D), d[1]; b1 = d2[0]/np.sqrt(D)-d[0]**2*(r0-M)/D**Q("1.5"); b2 = d2[1]; L2 = a1*a1+a2*a2
    kK = (b1*a2-b2*a1)/L2**Q("1.5")/np.sqrt(Sg)               # flat curvature / conformal factor, sign fixed below
    kI = (1+(m.c[1]*sn+m.c[2]*cs)/(2*m0))/np.sqrt(m0); j3 = np.abs(kI-(-kK+dl)).max()
    f_ = s.f2(X, Z); tw = max(np.abs(f_[0].c[0]).max(), np.abs(f_[1].c[0]).max())
    return float(j1), float(max(j2, j3)), float(tw), float(r0.min()/M)
def main(fn):
    s = Star(fn); rng = np.random.default_rng(11); f = float
    r = np.concatenate([np.repeat(np.array([0.03, 0.2, 0.4, 0.55, 0.7, 0.8, 0.9, 0.95]), 6), np.full(16, 0.99), np.full(24, 1.0)]).astype(Q)
    x = np.concatenate([rng.uniform(0, 1, 64), np.linspace(0, 0.9995, 24)]).astype(Q); vp, z = r*np.sqrt(1-x*x), r*x; inn = r < 0.96
    fl, p, eps = interior(s, vp, z); law = np.abs(eps-s.es-p/s.al)/s.es; af, ef = line(p, eps)
    print(f"== {fn.split('/')[-1]} al={f(s.al):.6f} e={f(s.e):.6g} M/R={f(s.e/(1+s.e/2)**2):.5f} a/M={f(s.j)} resolution {' '.join(s.res)}")
    print(f"FLUID max {f(fl.max()):.2e} (r<=0.95: {f(fl[inn].max()):.2e})  LAW max {f(law.max()):.2e} (r<=0.95: {f(law[inn].max()):.2e});  p/eps_s in [{f((p/s.es).min()):.3e}, {f((p/s.es).max()):.5f}], eps/eps_s in [{f((eps/s.es).min()):.6f}, {f((eps/s.es).max()):.6f}]")
    print(f"line through (p,eps) from the metric alone: al_fit/al-1 = {f(af/s.al-1):.2e}, eps_s fit/eps_s-1 = {f(ef/s.es-1):.2e}")
    i = np.arange(0, 48, 4); n = max(s.L); k = 1; old = s.L[k]; s.L[k] = old*(1+Q("1e-4")); fc, pc, ec = interior(s, vp[i], z[i]); s.L[k] = old
    al2 = s.al*(1+Q("1e-4")); print(f"CONTROL L_1 changed by 1e-4 (r<=0.95): FLUID {f(fc.max()):.2e} (unchanged at the same points {f(fl[i].max()):.2e}), LAW {f((np.abs(ec-s.es-pc/s.al)/s.es).max()):.2e};  al changed by 1e-4: LAW {f((np.abs(eps-s.es-p/al2)/s.es).max()):.2e}")
    a1 = junction(s, s.M, s.a); a2 = junction(s, s.M, s.a*(1+Q("1e-4"))); a3 = junction(s, s.M*(1+Q("1e-4")), s.a)
    print(f"JUNCTION first form {a1[0]:.2e}, second form {a1[1]:.2e}, twist {a1[2]:.1e}; min r_BL/M {a1[3]:.3f};  CONTROL a(1+1e-4): {a2[0]:.2e} {a2[1]:.2e};  M(1+1e-4): {a3[0]:.2e} {a3[1]:.2e}", flush=True)
if __name__ == "__main__":
    for fn in sys.argv[1:]: main(fn)
