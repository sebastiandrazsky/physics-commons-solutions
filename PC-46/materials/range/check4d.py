"""Separate check of a star file: builds the 4-metric in Cartesian coordinates (T,x,y,z), differentiates it by finite
differences, computes Christoffel symbols, Ricci and Einstein tensors, and compares with the fluid and with exact Kerr
(Boyer-Lindquist form).  Does not import the solver.  Its 24 sample points have r <= 0.999, so it does not see the
largest residual, which is on the surface; see check_star.py.      python3 check4d.py star.txt"""
import sys, numpy as np
Q = np.longdouble; C = np.clongdouble; PI = Q("3.14159265358979323846264338327950288419716939937510582")
def gauss(n):
    x = np.cos(np.pi*(np.arange(n)+0.75)/(n+0.5)).astype(Q)
    for _ in range(9):
        a, b = np.ones_like(x), x
        for k in range(2, n+1): a, b = b, ((2*k-1)*x*b-(k-1)*a)/Q(k)
        D = n*(x*b-a)/(x*x-1); x = x-b/D
    a, b = np.ones_like(x), x
    for k in range(2, n+1): a, b = b, ((2*k-1)*x*b-(k-1)*a)/Q(k)
    D = n*(x*b-a)/(x*x-1); return (x+1)/2, 1/((1-x*x)*D*D)
G32, G16 = gauss(24), gauss(14)        # radial / law quadrature nodes (the integrands are entire)

class Star:
    def __init__(s, fn):
        s.P = {k: {} for k in ("u", "alpha", "chi", "b", "kap")}; s.L = {}; s.B = {}; s.sig2 = Q(0)
        for l in open(fn):
            if l[0] == "#" or not l.strip(): continue
            w = l.split()
            if w[0] == "mu": s.mu = Q(w[1])
            elif w[0] == "j": s.j = Q(w[1])
            elif w[0] == "tau": s.tau = Q(w[1])
            elif w[0] == "sig2": s.sig2 = Q(w[1])       # 0 if absent
            elif w[0] == "resolution": s.res = tuple(int(x) for x in w[1:])
            elif w[0] in "LB": getattr(s, w[0])[int(w[1])] = Q(w[2])
            else: s.P[w[0]][int(w[1]), int(w[2])] = Q(w[3])
        e = s.e = s.mu**2; s.M, s.a = e, s.j*e
        s.epss = 3*e/(4*PI)*(1-16*e/5+e*e*s.sig2); s.c0 = np.sqrt(3*e/(4*PI))*e; s.T0 = np.exp(-2*e)*(1+e**3*s.tau)
        s.H = {}
        for k, d in s.P.items():
            np_, nq = max(p for p, q in d)+1, max(q for p, q in d)+1; A = np.zeros((nq, np_), dtype=Q)
            for (p, q), c in d.items(): A[q, p] = c
            s.H[k] = A
        s.laurent()
    def poly(s, k, y, t):
        out = np.zeros_like(y)
        for row in s.H[k][::-1]:
            z = np.zeros_like(y)
            for c in row[::-1]: z = z*y+c
            out = out*t+z
        return out
    def fl(s, vp, z):
        e = s.e; t = vp*vp; y = t+z*z
        U = e*(y-3)/2+e*e*(18*y-9*y*y-9)/20+e**3*s.poly("u", y, t); om = e*e*t*s.poly("alpha", y, t); b1 = (3*y-y*y)/4
        rho = vp*(1+e*e*(b1+s.poly("b", y, t))); k = e*e*(b1+s.poly("kap", y, t)); return U, om, rho, k, t*s.poly("chi", y, t)
    def lawL(s, x): return sum(c*x**n for n, c in s.L.items())
    def lawB(s, x): return sum(c*x**n for n, c in s.B.items())
    def wt(s, x): return -np.sqrt(s.epss*(s.T0+2*s.e**2*s.lawB(x)))
    def ww(s, x):                                   # w_t, w_phi, W_t, W_phi at s = x
        Wt = np.zeros_like(x)
        for g, w in zip(*G16): Wt = Wt+w*s.wt(g*x)
        return s.wt(x), s.c0*s.lawL(x), s.c0*x*Wt, s.c0**2*sum(c*x**(n+1)/Q(n+1) for n, c in s.L.items())
    def Ginv(s, F, om, rho): return -1/F+F*om**2/rho**2, F*om/rho**2, F/rho**2
    def f(s, vp, z):
        U, om, rho, k, x = s.fl(vp, z); F = np.exp(2*U); m = np.exp(2*k)/F; a, b, c = s.Ginv(F, om, rho); _, _, Wt, Wp = s.ww(x)
        return 16*PI*m/rho*(a*Wt+b*Wp), 16*PI*m/rho*(b*Wt+c*Wp)
    def Kth(s, vp, z, gauge):
        """K = Kth d theta;  gauge 'in': -int_0^r f r' dr' (smooth at the centre), 'out': +int_r^1 f r' dr' (C^1 fit at S)"""
        r = np.sqrt(vp*vp+z*z); sn, cs = vp/r, z/r; o = [np.zeros_like(r), np.zeros_like(r)]
        for g, w in zip(*G32):
            if gauge == "in": rr = g*r; W = -w*r*rr
            else: rr = r+g*(1-r); W = w*(1-r)*rr
            a, b = s.f(rr*sn, rr*cs); o[0] = o[0]+W*a; o[1] = o[1]+W*b
        return o
    def bump(s, r):                                 # C^infty cut-off: 1 for r<.35, 0 for r>.75, and derivative
        x = np.clip((r-Q("0.35"))/Q("0.4"), Q("1e-3"), 1-Q("1e-3")); A = np.exp(-1/(1-x)); B = np.exp(-1/x)
        dA = -A/(1-x)**2; dB = B/x**2; h = A/(A+B); dh = (dA*(A+B)-A*(dA+dB))/(A+B)**2/Q("0.4")
        lo, hi = r <= Q("0.3504"), r >= Q("0.7496"); h = np.where(lo, 1, np.where(hi, 0, h)); return h, np.where(lo | hi, 0, dh)
    def Kglob(s, vp, z):
        """one gauge for the whole ball: K_th = int_r^1 f r' dr' - eta Phi(th), K_r = -eta' int Phi"""
        r = np.sqrt(vp*vp+z*z); th = np.arctan2(vp, z); eta, deta = s.bump(r)
        def Phi(T):
            o = [np.zeros_like(T), np.zeros_like(T)]
            for g, w in zip(*G32):
                a, b = s.f(g*np.sin(T), g*np.cos(T)); o[0] = o[0]+w*g*a; o[1] = o[1]+w*g*b
            return o
        P = Phi(th); K = s.Kth(vp, z, "out"); Psi = [np.zeros_like(r), np.zeros_like(r)]
        if np.any(deta != 0):
            for g, w in zip(*G32):
                T = PI/2+g*(th-PI/2); q = Phi(T); Psi = [Psi[i]+w*(th-PI/2)*q[i] for i in (0, 1)]
        return [K[i]-eta*P[i] for i in (0, 1)], [-deta*Psi[i] for i in (0, 1)]
    def forms(s, X):
        x, y, z = X; vp = np.sqrt(x*x+y*y); n = x.shape; O = np.zeros(n, dtype=Q); one = np.ones(n, dtype=Q)
        dvp = np.array([O, x/vp, y/vp, O]); dz = np.array([O, O, O, one]); dph = np.array([O, -y/vp**2, x/vp**2, O]); dt = np.array([one, O, O, O])
        r2 = vp*vp+z*z; dth = (z*dvp-vp*dz)/r2; dr = (vp*dvp+z*dz)/np.sqrt(r2); return vp, z, dt, dph, dvp, dz, dth, dr
    def metric(s, X, gauge="in"):
        vp, z, dt, dph, dvp, dz, dth, dr = s.forms(X); U, om, rho, k, _ = s.fl(vp, z); F = np.exp(2*U); m = np.exp(2*k)/F
        if gauge == "glob": Kt, Kr = s.Kglob(vp, z)
        else: Kt, Kr = s.Kth(vp, z, gauge), [0, 0]
        ET = dt+Kt[0]*dth+Kr[0]*dr; EP = dph+Kt[1]*dth+Kr[1]*dr; o = lambda a, b: np.einsum("i...,j...->ij...", a, b)
        return -F*o(ET, ET)+F*om*(o(ET, EP)+o(EP, ET))+(rho**2/F-F*om**2)*o(EP, EP)+m*(o(dvp, dvp)+o(dz, dz)), (ET, EP)
    # ------------------------------------------------ exterior
    def laurent(s):
        """f_W = sum A_n zeta^n + B_n zeta^-n from rho and d_r rho on r = 1 (sine coefficients by exact discrete quadrature)"""
        nq = max(A.shape[0]+A.shape[1] for A in s.H.values())+4; N = 2*nq+2; th = (np.arange(N)+Q(1)/2)*PI/N
        sn, cs = np.sin(th), np.cos(th); h = Q("1e-3"); st = FD1
        rho = s.fl(sn, cs)[2]; rho1 = sum(c*(s.fl((1+i*h)*sn, (1+i*h)*cs)[2]-s.fl((1-i*h)*sn, (1-i*h)*cs)[2]) for i, c in st)/h
        s.ns = np.arange(1, 2*(s.H["b"].shape[0])+2, 2); a = np.array([2*np.sum(rho*np.sin(n*th))/N for n in s.ns]); b = np.array([2*np.sum(rho1*np.sin(n*th))/N/Q(n) for n in s.ns])
        s.An, s.Bn = (a+b)/2, (b-a)/2
    def fW(s, vp, z):
        ze = z+C(1j)*vp; f = sum(A*ze**int(n)+B*ze**int(-n) for n, A, B in zip(s.ns, s.An, s.Bn))
        d = sum(n*A*ze**int(n-1)-n*B*ze**int(-n-1) for n, A, B in zip(s.ns, s.An, s.Bn)); return f, d
    def BL(s, vp, z):
        """r_BL and theta_BL with their gradients in (varpi, z)"""
        f, d = s.fW(vp, z); R, Z = f.imag, f.real; M, a = s.M, s.a; c2 = M*M-a*a
        S = R*R+Z*Z+c2; X = np.sqrt((S+np.sqrt(S*S-4*c2*Z*Z))/2); ct = Z/X; D = X*X-c2; st = R/np.sqrt(D)
        # R = sqrt(D) sin th, Z = X cos th;   d f = f' d zeta: dZ + i dR = f'(dz + i dvarpi)
        Jm = np.array([[X*st/np.sqrt(D), np.sqrt(D)*ct], [ct, -X*st]]); det = Jm[0, 0]*Jm[1, 1]-Jm[0, 1]*Jm[1, 0]
        inv = np.array([[Jm[1, 1], -Jm[0, 1]], [-Jm[1, 0], Jm[0, 0]]])/det
        gR, gZ = np.array([d.real, d.imag]), np.array([-d.imag, d.real])      # (d_varpi, d_z) of R and of Z
        gr = inv[0, 0]*gR+inv[0, 1]*gZ; gt = inv[1, 0]*gR+inv[1, 1]*gZ; return X+M, ct, st, D, gr, gt
    def kerr(s, X):
        vp, z, dt, dph, dvp, dz, _, _ = s.forms(X); r, ct, st, D, gr, gt = s.BL(vp, z); M, a = s.M, s.a; Sg = r*r+a*a*ct*ct
        o = lambda a, b: np.einsum("i...,j...->ij...", a, b); dr = gr[0]*dvp+gr[1]*dz; dh = gt[0]*dvp+gt[1]*dz
        gtt = -(1-2*M*r/Sg); gtp = -2*M*a*r*st*st/Sg; gpp = (r*r+a*a+2*M*a*a*r*st*st/Sg)*st*st
        return gtt*o(dt, dt)+gtp*(o(dt, dph)+o(dph, dt))+gpp*o(dph, dph)+Sg*(o(dr, dr)/D+o(dh, dh))

# ---------------------------------------------------- tensor calculus by finite differences (10th order)
FD1 = [(i, Q(n)/Q(d)) for i, n, d in [(1, 5, 6), (2, -5, 21), (3, 5, 84), (4, -5, 504), (5, 1, 1260)]]
FD2 = [(0, Q(-5269)/Q(1800))]+[(i, Q(n)/Q(d)) for i, n, d in [(1, 5, 3), (2, -5, 21), (3, 5, 126), (4, -5, 1008), (5, 1, 3150)]]
def derivs(g, X, h, second=True):
    g0 = g(X); I = np.eye(3).astype(Q); d1 = np.zeros((4,)+g0.shape, dtype=Q); d2 = np.zeros((4, 4)+g0.shape, dtype=Q)
    def line(v):
        P = {i: (g(X+i*h*v[:, None]), g(X-i*h*v[:, None])) for i in range(1, 6)}
        a = sum(c*(P[i][0]-P[i][1]) for i, c in FD1)/h
        b = (FD2[0][1]*g0+sum(c*(P[i][0]+P[i][1]) for i, c in FD2[1:]))/h**2; return a, b
    for i in range(3): d1[i+1], d2[i+1, i+1] = line(I[i])
    if second:
        for i in range(3):
            for k in range(i):
                _, b = line(I[i]+I[k]); d2[i+1, k+1] = d2[k+1, i+1] = (b-d2[i+1, i+1]-d2[k+1, k+1])/2
    return g0, d1, d2
def inverse(g):
    A = np.moveaxis(g, -1, 0); n = A.shape[0]; M = np.concatenate([A.copy(), np.broadcast_to(np.eye(4).astype(Q), (n, 4, 4)).copy()], axis=2)
    for c in range(4):
        M[:, c] = M[:, c]/M[:, c, c][:, None]
        for r in range(4):
            if r != c: M[:, r] = M[:, r]-M[:, r, c][:, None]*M[:, c]
    return np.moveaxis(M[:, :, 4:], 0, -1)
E_ = lambda sub, *a: np.einsum(sub, *a)
def christoffel(g0, d1):
    gi = inverse(g0); low = (np.moveaxis(d1, 0, 2)+np.moveaxis(d1, 0, 1)-d1)/2      # low[a,b,c] = Gamma_{a bc}
    return gi, low, E_("adn,dbcn->abcn", gi, low)
def einstein(g0, d1, d2):
    gi, low, Gam = christoffel(g0, d1); dgi = -E_("abn,ebcn,cdn->eadn", gi, d1, gi)
    # d2[e,f,a,b]; dlow[e,a,b,c] = (d_e d_c g_ab + d_e d_b g_ac - d_e d_a g_bc)/2
    dlow = (np.einsum("ecabn->eabcn", d2)+np.einsum("ebacn->eabcn", d2)-np.einsum("eabcn->eabcn", d2))/2
    dGam = E_("eadn,dbcn->eabcn", dgi, low)+E_("adn,edbcn->eabcn", gi, dlow)
    Ric = E_("aabcn->bcn", dGam)-E_("caban->bcn", dGam)+E_("aadn,dbcn->bcn", Gam, Gam)-E_("acdn,dban->bcn", Gam, Gam)
    R = E_("abn,abn->n", gi, Ric); return gi, Ric, Ric-g0*R/2

def fluid(S, X, gauge):
    """covector w_a, p, eps from the star file (d psi by finite differences)"""
    vp, z, dt, dph, dvp, dz, _, _ = S.forms(X); U, om, rho, k, x = S.fl(vp, z); h = Q("5e-4")
    ps = lambda a, b: S.c0*S.fl(a, b)[4]
    pv = sum(c*(ps(vp+i*h, z)-ps(vp-i*h, z)) for i, c in FD1)/h; pz = sum(c*(ps(vp, z+i*h)-ps(vp, z-i*h)) for i, c in FD1)/h
    g, (ET, EP) = S.metric(X, gauge); wt, wp, _, _ = S.ww(x)
    w = wt*ET+wp*EP+(pz/rho)*dvp-(pv/rho)*dz; w2 = E_("abn,an,bn->n", inverse(g), w, w); return w, -(w2+S.epss)/2, -(w2-S.epss)/2

def main(fn, npts=24):
    S = Star(fn); e = S.e; f = float; rng = np.random.default_rng(5); out = {}
    print(f"== {fn}  mu={f(S.mu)} j={f(S.j)} resolution={S.res}")
    # interior points: random plus some near axis, centre, surface
    r = rng.random(npts)**(1/3)*0.999; th = np.arccos(rng.uniform(-1, 1, npts)); ph = rng.uniform(0.3, 1.2, npts)
    r[:6] = [0.02, 0.05, 0.2, 0.9, 0.998, 0.998]; th[:6] = [1, 0.3, 0.02, 0.01, 1.57, 0.02]
    X = np.array([r*np.sin(th)*np.cos(ph), r*np.sin(th)*np.sin(ph), r*np.cos(th)]).astype(Q); h = Q("5e-4"); sc = 8*PI*S.epss
    for gauge, Y in (("in", X), ("glob", X[:, [2, 6, 7, 8, 9]])):
        hh = h if gauge == "in" else h/4   # the cut-off has large high derivatives
        g0, d1, d2 = derivs(lambda x: S.metric(x, gauge)[0], Y, hh); gi, Ric, G = einstein(g0, d1, d2)
        w, p, eps = fluid(S, Y, gauge); n = np.sqrt(2*p+S.epss); u = w/n
        T = (eps+p)*E_("an,bn->abn", u, u)+p*g0; D = np.abs(G-8*PI*T)/sc
        print(f"Einstein residual max|G_ab-8 pi T_ab|/(8 pi eps_s), gauge {gauge}: max {f(D.max()):.2e}  mean {f(D.mean()):.2e}   (largest |G_ab| {f(np.abs(G/sc).max()):.3f})")
        out["ein_"+gauge] = f(D.max())
        up = E_("abn,bn->an", gi, u); out["unorm"] = f(np.abs(E_("abn,an,bn->n", g0, up, up)+1).max())
        if gauge == "in":
            # matter read off from the Einstein tensor alone
            Gm = E_("acn,cbn->abn", gi, G).astype(float); pe = []; 
            for q in range(Gm.shape[2]):
                ev, V = np.linalg.eig(Gm[:, :, q]); i = np.argmin(ev.real); o = np.delete(ev.real, i)
                pe.append((abs(-ev[i].real-f(8*PI*eps[q]))/f(sc), np.abs(o-f(8*PI*p[q])).max()/f(sc)))
            print("eigenvalues of G^a_b (double precision): |eps_G - eps|/eps_s max %.1e, |p_G - p|/eps_s max %.1e"%tuple(np.max(pe, axis=0)))
            print(f"velocity norm |u.u+1| max {out['unorm']:.1e};  signature det<0 all: {bool(np.all(np.linalg.det(np.moveaxis(g0,-1,0).astype(float))<0))}")
    # exterior
    r = np.array([1.001, 1.05, 1.3, 2, 5]); th = np.array([0.1, 1.5, 0.8, 1.1, 0.4]); Y = np.array([r*np.sin(th)*.8, r*np.sin(th)*.6, r*np.cos(th)]).astype(Q)
    g0, d1, d2 = derivs(S.kerr, Y, h); gi, Ric, G = einstein(g0, d1, d2); out["vac"] = f(np.abs(Ric).max()/sc)
    print(f"exterior Kerr pull-back: max|R_ab|/(8 pi eps_s) {out['vac']:.1e}")
    # junction
    c = np.concatenate([np.linspace(0, 0.98, 15), [0.999, 0.99999]]).astype(Q); s = np.sqrt(1-c*c); Y = np.array([s*Q("0.8"), s*Q("0.6"), c])
    gi0, di, _ = derivs(lambda x: S.metric(x, "out")[0], Y, h, False); ge0, de, _ = derivs(S.kerr, Y, h, False)
    ok = s > 0.01; j0 = np.abs(gi0-ge0).max(axis=(0, 1)); j1 = np.abs(di-de).max(axis=(0, 1, 2)); 
    out["j0"], out["j1"] = f(j0[ok].max()), f(j1[ok].max()); si = np.abs(di).max()
    print(f"junction: max jump of g_ab {out['j0']:.2e},  of d_c g_ab {out['j1']:.2e}   (size of d_c g_ab there {f(si):.2e}; e = {f(e):.4g})")
    # axis
    z = np.linspace(0, 1, 41).astype(Q); O = np.zeros_like(z); y = z*z; b1 = (3*y-y*y)/4
    q0 = 1+e*e*(b1+S.poly("b", y, O)); kk = e*e*(b1+S.poly("kap", y, O)); fl = np.abs(q0*np.exp(-kk)-1); out["flat"] = f(fl.max())
    print(f"elementary flatness on the axis: max |circumference/(2 pi radius) - 1| {out['flat']:.2e}")
    # pressure on a grid, on S
    R, Th = np.meshgrid(np.concatenate([[1e-3], np.linspace(0.02, 0.999, 60)]), np.linspace(1e-3, np.pi/2, 40), indexing="ij"); R, Th = R.ravel(), Th.ravel()
    Y = np.array([R*np.sin(Th), 0*R, R*np.cos(Th)]).astype(Q); g, _ = S.metric(Y[:, :1], "in")
    w, p, eps = pfast(S, Y); pn = p/S.epss/e
    i = np.argmin(pn/(1-R*R)); print(f"pressure: min p/(eps_s e (1-r^2)) = {f((pn/(1-R*R)).min()):.6f} at r={R[i]:.3f} theta={Th[i]:.2f};  centre p/(eps_s e) = {f(pn[0]):.12f};  max {f(pn.max()):.6f}")
    out["pmin"] = f((pn/(1-R*R)).min()); print(f"energy density: min eps/eps_s = {f(eps.min()/S.epss):.9f}, max {f(eps.max()/S.epss):.9f};  n^2/eps_s min {f((2*p/S.epss+1).min()):.6f}")
    Ys = np.array([s, 0*s, c]); w, p, eps = pfast(S, Ys); out["pS"] = f(np.abs(p/S.epss/e).max()); print(f"surface: max |p|/(eps_s e) {out['pS']:.1e}")
    # Komar
    gx, gw = gauss(40); R = np.repeat(gx, 40); cc = np.tile(gx, 40); W = (gw[:, None]*gw[None, :]).ravel()*2*R*R*2*PI      # both hemispheres
    vp, z = R*np.sqrt(1-cc*cc), R*cc; U, om, rho, k, x = S.fl(vp, z); F = np.exp(2*U); m = np.exp(2*k)/F; a_, b_, c_ = S.Ginv(F, om, rho); wt, wp, _, _ = S.ww(x)
    ps = lambda a, b: S.c0*S.fl(a, b)[4]; pv = sum(cf*(ps(vp+i*h, z)-ps(vp-i*h, z)) for i, cf in FD1)/h; pz = sum(cf*(ps(vp, z+i*h)-ps(vp, z-i*h)) for i, cf in FD1)/h
    Kt = S.Kth(vp, z, "in")[0]; Kw = Kt*(z*(pz/rho)+vp*(pv/rho))/(R*R)/m                                                   # K^t_i w^i
    wut = a_*wt+b_*wp-Kw; dV = rho*m/vp*W
    Mk = -np.sum((2*wut*wt+S.epss)*dV); Jk = np.sum(wut*wp*dV); out["M"], out["J"] = f(Mk/e-1), f(Jk/(S.j*e*e)-1)
    print(f"Komar volume integrals over the fluid: M/e - 1 = {out['M']:.2e},  J/(j e^2) - 1 = {out['J']:.2e}")
    for nm, g, rad, cx in (("interior metric, r=1", lambda x: S.metric(x, "out")[0], 1, 40), ("Kerr side, r=1", S.kerr, 1, 40), ("Kerr side, r=3", S.kerr, 3, 40)):
        gx, gw = gauss(24); cc = gx; ss = np.sqrt(1-cc*cc); N = np.array([ss*Q("0.8"), ss*Q("0.6"), cc]); Y = rad*N
        g0, d1, _ = derivs(g, Y, h, False); gi, low, Gam = christoffel(g0, d1); sq = np.sqrt(-det4(g0))
        # xi = d_t, phi = x d_y - y d_x
        xi = np.zeros((4, 24), dtype=Q); xi[0] = 1; fi = np.zeros((4, 24), dtype=Q); fi[1] = -Y[1]; fi[2] = Y[0]
        dfi = np.zeros((4, 4, 24), dtype=Q); dfi[2, 1] = -1; dfi[1, 2] = 1                    # d_c phi^b
        cov = lambda v, dv: E_("acn,cbn->abn", gi, dv+E_("bcdn,dn->cbn", Gam, v)); A1 = cov(xi, 0*dfi); A2 = cov(fi, dfi)
        Nn = np.concatenate([np.zeros((1, 24), dtype=Q), N]); fac = 2*gw*2*PI*rad**2*sq
        m_ = np.sum(E_("an,abn->bn", Nn, A1)[0]*fac)/(4*PI); j_ = -np.sum(E_("an,abn->bn", Nn, A2)[0]*fac)/(8*PI)
        print(f"Komar surface integrals, {nm}: M/e - 1 = {f(m_/e-1):.2e},  J/(j e^2) - 1 = {f(j_/(S.j*e*e)-1):.2e}")
    print("RESULT", S.res, " ".join(f"{k}={v:.2e}" for k, v in out.items()), flush=True); return out
def det4(g):
    A = np.moveaxis(g, -1, 0).copy(); d = np.ones(A.shape[0], dtype=Q)
    for c in range(4):
        d = d*A[:, c, c]
        for r in range(c+1, 4): A[:, r] = A[:, r]-(A[:, r, c]/A[:, c, c])[:, None]*A[:, c]
    return d
def pfast(S, Y):
    """p from the scalar formula (2.5) without the 4d inverse"""
    vp = np.sqrt(Y[0]**2+Y[1]**2); vp = np.maximum(vp, Q("1e-6")); z = Y[2]; U, om, rho, k, x = S.fl(vp, z); F = np.exp(2*U); m = np.exp(2*k)/F; h = Q("5e-4")
    ps = lambda a, b: S.c0*S.fl(a, b)[4]
    pv = sum(c*(ps(vp+i*h, z)-ps(vp-i*h, z)) for i, c in FD1)/h; pz = sum(c*(ps(vp, z+i*h)-ps(vp, z-i*h)) for i, c in FD1)/h
    a, b, c = S.Ginv(F, om, rho); wt, wp, _, _ = S.ww(x); w2 = a*wt**2+2*b*wt*wp+c*wp**2+(pv**2+pz**2)/(m*rho**2); return None, -(w2+S.epss)/2, -(w2-S.epss)/2
if __name__ == "__main__":
    for fn in sys.argv[1:]: main(fn)
