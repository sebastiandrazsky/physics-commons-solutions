"""Check of a stored star file.      python3 check_star.py stars/star_....txt ...        (option --json: one JSON line per star)

Input: the star file only.  The metric and the fluid are rebuilt from the formulas in the header of that file.  The solver
is not imported.  All derivatives are exact derivatives of the stored polynomials (second-order jets), in 113-bit arithmetic,
so the program needs a system whose numpy.longdouble is IEEE quadruple precision (64-bit ARM Linux).

What is tested
 1. Einstein equations inside: largest component of G_ab - 8 pi T_ab divided by 8 pi eps_s, in the basis (d_t, d_phi/varpi,
    d_varpi, d_z).  Sample: 60 angles on the surface r = 1 (limit from inside) and 24 angles on each of 14 spheres r < 1.
    The star is symmetric under z -> -z by construction, so angles from 0.01 to pi/2 are enough.
 2. The fluid read off from the metric alone: p and eps follow from the traces of G and G^2.  Then (G - 8 pi p)(G + 8 pi eps)
    must vanish and eps - p must be the same number eps_s everywhere.
 3. Junction: the first and second fundamental form of the surface S are compared with those of a surface in the Kerr
    metric (Boyer-Lindquist form) with the same M and a.  That surface is found from two invariants, g_tt and the
    determinant of the metric on the orbits of the two symmetries.
 4. Controls that must fail: the junction with a or M changed by 1e-4, the Einstein equations with the law coefficient
    L 1 changed by 1e-4 (compared on the same points with 0.6 <= r <= 0.95).
 5. M and a fitted to the surface data, and M and J as Komar integrals over the fluid.
 6. Pressure, energy density, speed and lapse on a grid; M/R with R = equatorial circumference/(2 pi); the smallest
    radius at which the stream function has the reversed sign.
Passing these tests is floating point evidence.  It does not prove that an exact solution exists nearby.
"""
import sys, json, numpy as np
Q = np.longdouble; PI = Q("3.14159265358979323846264338327950288419716939937510582")
assert np.finfo(Q).nmant > 100, "needs a 113-bit long double (64-bit ARM Linux)"
def leg(n):
    x = np.polynomial.legendre.leggauss(n)[0].astype(Q)
    for _ in range(5):
        p0, p1 = np.ones(n, Q), x.copy()
        for k in range(1, n): p0, p1 = p1, ((2*k+1)*x*p1-k*p0)/Q(k+1)
        dp = n*(p0-x*p1)/(1-x*x); x = x-p1/dp
    return (1+x)/2, 1/((1-x*x)*dp*dp)
class J:                                    # value, d1, d2, d11, d12, d22
    def __init__(s, *c): s.c = c
    def __add__(s, o): return J(*[a+b for a, b in zip(s.c, o.c)]) if isinstance(o, J) else J(s.c[0]+o, *s.c[1:])
    __radd__ = __add__
    def __neg__(s): return J(*[-a for a in s.c])
    def __sub__(s, o): return s+(-o)
    def __rsub__(s, o): return (-s)+o
    def __mul__(s, o):
        if not isinstance(o, J): return J(*[a*o for a in s.c])
        a, b = s.c, o.c
        return J(a[0]*b[0], a[1]*b[0]+a[0]*b[1], a[2]*b[0]+a[0]*b[2], a[3]*b[0]+2*a[1]*b[1]+a[0]*b[3], a[4]*b[0]+a[1]*b[2]+a[2]*b[1]+a[0]*b[4], a[5]*b[0]+2*a[2]*b[2]+a[0]*b[5])
    __rmul__ = __mul__
    def fn(s, h, h1, h2):
        a = s.c; return J(h, h1*a[1], h1*a[2], h1*a[3]+h2*a[1]**2, h1*a[4]+h2*a[1]*a[2], h1*a[5]+h2*a[2]**2)
    def inv(s): v = 1/s.c[0]; return s.fn(v, -v*v, 2*v**3)
    def exp(s): v = np.exp(s.c[0]); return s.fn(v, v, v)
    def sqrt(s): v = np.sqrt(s.c[0]); return s.fn(v, 1/(2*v), -1/(4*v**3))
    def __truediv__(s, o): return s*o.inv() if isinstance(o, J) else s*(1/Q(o))
def cst(x): o = np.zeros_like(x); return J(x, o, o, o, o, o)
def var(x, i): o = np.zeros_like(x); e = np.ones_like(x); return J(x, e if i == 1 else o, e if i == 2 else o, o, o, o)
GX, GW = leg(44); LX, LW = leg(24)
class Star:
    def __init__(s, fn, mod=None):
        P = {}; s.Lc = {}; s.Bc = {}; s.sig2 = Q(0)
        for l in open(fn):
            w = l.split()
            if not w or w[0][0] == "#": continue
            if mod and " ".join(w[:-1]) == mod[0]: w[-1] = str(Q(w[-1])*(1+Q(mod[1])))
            if w[0] in ("mu", "j", "tau", "sig2"): setattr(s, w[0], Q(w[1]))
            elif w[0] == "L": s.Lc[int(w[1])] = Q(w[2])
            elif w[0] == "B": s.Bc[int(w[1])] = Q(w[2])
            elif w[0] != "resolution": P.setdefault(w[0], []).append((int(w[1]), int(w[2]), Q(w[3])))
        s.P = {}
        for k, d in P.items():
            A = np.zeros((max(a for a, _, _ in d)+1, max(b for _, b, _ in d)+1), Q)
            for a, b, c in d: A[a, b] += c
            s.P[k] = A
        e = s.e = s.mu**2; s.M = e; s.a = s.j*e; s.eps = 3*e/(4*PI)*(1-16*e/5+e*e*s.sig2)
        s.c0 = np.sqrt(3*e/(4*PI))*e; s.T0 = np.exp(-2*e)*(1+e**3*s.tau)
    def poly(s, k, y, t):                    # sum c y^p t^q as a jet, via partial derivatives in y and t
        A = s.P[k]; n, m = A.shape; Y, T = y.c[0].ravel(), t.c[0].ravel()
        yp = [np.ones_like(Y)]; tp = [np.ones_like(T)]
        for i in range(n-1): yp.append(yp[-1]*Y)
        for i in range(m-1): tp.append(tp[-1]*T)
        def D(a, b):
            out = np.zeros_like(Y)
            for q in range(b, m):
                col = np.zeros_like(Y)
                for p in range(a, n):
                    if A[p, q] != 0: col = col+A[p, q]*(p*(p-1) if a == 2 else p if a == 1 else 1)*yp[p-a]
                out = out+col*(q*(q-1) if b == 2 else q if b == 1 else 1)*tp[q-b]
            return out.reshape(y.c[0].shape)
        h, hy, ht, hyy, hyt, htt = D(0, 0), D(1, 0), D(0, 1), D(2, 0), D(1, 1), D(0, 2); a, b = y.c, t.c
        return J(h, hy*a[1]+ht*b[1], hy*a[2]+ht*b[2], hy*a[3]+ht*b[3]+hyy*a[1]**2+2*hyt*a[1]*b[1]+htt*b[1]**2,
                 hy*a[4]+ht*b[4]+hyy*a[1]*a[2]+hyt*(a[1]*b[2]+a[2]*b[1])+htt*b[1]*b[2], hy*a[5]+ht*b[5]+hyy*a[2]**2+2*hyt*a[2]*b[2]+htt*b[2]**2)
    def fields(s, x, z):
        e = s.e; t = x*x; y = t+z*z; g = (3*y-y*y)*Q("0.25")
        U = e*(y-3)*Q("0.5")+e*e*(18*y-9*y*y-9)/20+e**3*s.poly("u", y, t); om = e*e*t*s.poly("alpha", y, t)
        be = e*e*(g+s.poly("b", y, t)); k = e*e*(g+s.poly("kap", y, t)); sg = t*s.poly("chi", y, t)
        F = (2*U).exp(); return dict(F=F, om=om, be=be, rho=x*(1+be), k=k, m=(2*k).exp()/F, s=sg)
    def law(s, x):                           # L,L',L''; w_t and derivatives; int_0^x w_t, int_0^x L
        f = lambda C, d: sum(c*(1 if d == 0 else n if d == 1 else n*(n-1))*x**(n-d) for n, c in C.items() if n >= d)
        r0 = s.T0+2*s.e**2*f(s.Bc, 0); r1 = 2*s.e**2*f(s.Bc, 1); q = np.sqrt(s.eps)
        wt = -q*np.sqrt(r0); wt1 = -q*r1/(2*np.sqrt(r0)); L0, L1 = f(s.Lc, 0), f(s.Lc, 1)
        I = np.zeros_like(x)
        for g, w in zip(LX, LW):
            h = np.zeros_like(x)
            for n in range(max(s.Bc), 0, -1): h = (h+s.Bc.get(n, 0))*(g*x)       # B(g x) by Horner's rule
            I = I-w*x*q*np.sqrt(s.T0+2*s.e**2*h)
        return wt, wt1, s.c0*L0, s.c0*L1, I, s.c0*sum(c*x**(n+1)/Q(n+1) for n, c in s.Lc.items())
    def fA(s, d):                            # f^A = 16 pi (m/rho) G^AB W_B
        wt, wt1, wp, wp1, It, Ip = s.law(d["s"].c[0]); c = s.c0
        Wt = d["s"].fn(c*It, c*wt, c*wt1); Wp = d["s"].fn(c*Ip, c*wp, c*wp1); F, om, r = d["F"], d["om"], d["rho"]
        pre = 16*PI*d["m"]/r; r2 = (r*r).inv(); Gtt = F*om*om*r2-F.inv(); Gtp = F*om*r2; Gpp = F*r2
        return pre*(Gtt*Wt+Gtp*Wp), pre*(Gtp*Wt+Gpp*Wp)
    def Kz(s, x, z):                         # jets of K^A_z at (x, z)
        g = GX[:, None]; X = J(*[g*c[None] for c in x.c]); Z = J(*[np.broadcast_to(c[None], (len(GX),)+c.shape) for c in z.c])
        f = s.fA(s.fields(X, Z)); return [x*J(*[np.tensordot(GW, c, 1) for c in q.c]) for q in f]
    def metric(s, x0, z0):
        x, z = var(x0, 1), var(z0, 2); d = s.fields(x, z); F, om, r, m = d["F"], d["om"], d["rho"], d["m"]; Kt, Kp = s.Kz(x, z)
        gtt, gtp, gpp = -F, F*om, r*r/F-F*om*om; zt, zp = gtt*Kt+gtp*Kp, gtp*Kt+gpp*Kp; O = cst(np.zeros_like(x0))
        g = [[gtt, gtp, O, zt], [gtp, gpp, O, zp], [O, O, m, O], [zt, zp, O, m+Kt*zt+Kp*zp]]
        s1 = d["s"]; wt, _, wp, _, _, _ = s.law(s1.c[0]); c = s.c0; r0 = r.c[0]
        w = np.array([wt, wp, c*s1.c[2]/r0, wt*Kt.c[0]+wp*Kp.c[0]-c*s1.c[1]/r0]); return g, w, d
def inv4(g):
    n = g.shape[-1]; M = np.concatenate([g, np.repeat(np.eye(4, dtype=Q)[:, :, None], n, 2)], 1)
    for c in (2, 3, 1, 0):
        M[c] = M[c]/M[c, c]
        for r in range(4):
            if r != c: M[r] = M[r]-M[r, c]*M[c]
    return M[:, 4:]
def ricci(g):
    n = g[0][0].c[0].shape[0]; g0 = np.array([[g[a][b].c[0] for b in range(4)] for a in range(4)]); d = np.zeros((4, 4, 4, n), Q); dd = np.zeros((4, 4, 4, 4, n), Q)
    for a in range(4):
        for b in range(4):
            c = g[a][b].c; d[2, a, b], d[3, a, b] = c[1], c[2]; dd[2, 2, a, b], dd[2, 3, a, b], dd[3, 2, a, b], dd[3, 3, a, b] = c[3], c[4], c[4], c[5]
    gi = inv4(g0); E = np.einsum; low = (E("bacn->abcn", d)+E("cabn->abcn", d)-d)/2       # Gamma_{a,bc}
    GG = E("efn,ebcn->fbcn", gi, low); X = E("fbcn,fadn->abcdn", GG, low)
    Rm = (E("bcadn->abcdn", dd)+E("adbcn->abcdn", dd)-E("acbdn->abcdn", dd)-E("bdacn->abcdn", dd))/2+X-E("abdcn->abcdn", X)
    return g0, gi, d, E("acn,abcdn->bdn", gi, Rm)
def frame(x):                                 # rescale phi index by 1/varpi: Cartesian components at phi = 0
    f = np.ones((4, len(x)), Q); f[1] = 1/x; return f
def interior(S, x0, z0):
    g, w, d = S.metric(x0, z0); g0, gi, dg, R = ricci(g); E = np.einsum; sc = 8*PI*S.eps; fr = frame(x0)
    G = R-g0*E("abn,abn->n", gi, R)/2; w2 = E("abn,an,bn->n", gi, w, w); p = (-w2-S.eps)/2; ep = p+S.eps
    T = E("an,bn->abn", w, w)+p*g0; D = np.abs(G-8*PI*T)*fr[:, None]*fr[None]/sc; Gs = np.abs(G)*fr[:, None]*fr[None]/sc
    Gm = E("acn,cbn->abn", gi, G); t1 = E("aan->n", Gm); t2 = E("abn,ban->n", Gm, Gm); P = (6*t1+np.sqrt(48*t2-12*t1*t1))/24; En = 3*P-t1
    I = np.eye(4, dtype=Q)[:, :, None]; A = Gm-P*I; mp_ = E("abn,bcn->acn", A, Gm+En*I)*(1/fr)[:, None]*fr[None]
    V = E("abn,bn->an", A, np.array([np.ones_like(x0), 0*x0, 0*x0, 0*x0])); nv = E("abn,an,bn->n", g0, V, V)/E("an,an->n", V*(1/fr), V*(1/fr))
    up = E("abn,bn->an", gi, w)/np.sqrt(-w2); return dict(D=D.max((0, 1)), Gs=Gs.max(), p=p/S.eps, eps=ep/S.eps, n2=-w2/S.eps, pG=P/sc, eG=En/sc, law=(En-P)/sc-1,
        minpol=np.abs(mp_).max((0, 1))/sc**2, uG=nv, unorm=E("abn,an,bn->n", g0, up, up)+1, ut=w[0], ricci=R, det=np.linalg.det(np.moveaxis(g0, -1, 0).astype(float)))
def scal(S, R, th):                           # scalars from the reduced formulas (values only)
    x, z = R*np.sin(th), R*np.cos(th); d = S.fields(var(x, 1), var(z, 2)); F, om, r, m, s = (d[k].c[0] for k in ("F", "om", "rho", "m", "s"))
    wt, _, wp, _, _, _ = S.law(s); mer = S.c0**2*(d["s"].c[1]**2+d["s"].c[2]**2)/(r*r*m); n2 = wt*wt/F-F*(om*wt+wp)**2/(r*r)-mer
    gpp = r*r/F-F*om*om; Om = -F*om/gpp; N = r/np.sqrt(gpp); ga = -(wt+Om*wp)/(N*np.sqrt(n2)); return dict(p=(n2/S.eps-1)/2, n2=n2/S.eps, F=F, gpp=gpp, m=m, N=N, v=np.sqrt(1-1/ga**2), wt=wt, s=s, rx=d["rho"].c[1], ga=ga)
# ---- junction
def kerr_orb(r, C, M, a):                     # jets r, C = cos^2; returns F, om-part, gpp, Delta, Sigma
    Sg = r*r+a*a*C; De = r*r-2*M*r+a*a; S2 = 1-C; q = 2*M*r/Sg; return 1-q, -a*q*S2, (r*r+a*a+a*a*q*S2)*S2, De, Sg
def junction(S, th, M, a):
    t = var(th, 1); sn = t.fn(np.sin(th), np.cos(th), -np.sin(th)); cs = t.fn(np.cos(th), -np.sin(th), -np.cos(th)); d = S.fields(sn, cs)     # along S
    rr = var(np.ones_like(th), 2); D = S.fields(rr*sn, rr*cs); mm = D["m"]                                                                  # with r-derivatives
    F, om, rho = D["F"], D["om"], D["rho"]; hin = [-1*F, F*om, rho*rho/F-F*om*om]; sm = 1/np.sqrt(mm.c[0]); Kin = [h.c[2]*sm/2 for h in hin]; KTin = (1+mm.c[2]/mm.c[0]/2)*sm
    F1, r1 = d["F"], d["rho"]*d["rho"]; r = cst(1+M+0*th); C = cs*cs
    for _ in range(40):
        f, _, _, De, Sg = kerr_orb(r, C, M, a); e1, e2 = F1-f, r1-De*(1-C); r0, C0, s0, D0 = r.c[0], C.c[0], Sg.c[0], De.c[0]
        a11 = -2*M/s0+4*M*r0*r0/s0**2; a12 = 2*M*r0*a*a/s0**2; a21 = 2*(r0-M)*(1-C0); a22 = -D0; dt = a11*a22-a12*a21
        dr = (e1*a22-e2*a12)*(1/dt); dC = (e2*a11-e1*a21)*(1/dt); r = r+dr; C = C+dC
    conv = max(np.abs(c).max() for c in e1.c[:2]+e2.c[:2])
    # curve (r(th), v(th)), cos v = +sqrt(C)
    c = C.sqrt(); v0 = np.arccos(c.c[0]); sv = np.sqrt(1-C.c[0]); v1 = -c.c[1]/sv; v2 = -(c.c[3]+c.c[0]*v1*v1)/sv; r0, rp, rpp = r.c[0], r.c[1], r.c[3]
    R, V = var(r0, 1), var(v0, 2); CV = V.fn(np.cos(v0), -np.sin(v0), -np.cos(v0)); f, gt, gp, De, Sg = kerr_orb(R, CV*CV, M, a); A, B = Sg/De, Sg           # 2-metric A dr^2 + B dv^2
    sp = np.sqrt(A.c[0]*rp**2+B.c[0]*v1**2); nr, nv = np.sqrt(B.c[0]/A.c[0])*v1/sp, -np.sqrt(A.c[0]/B.c[0])*rp/sp                                  # outward unit normal
    hK = [-1*f, gt, gp]; Kk = [(h.c[1]*nr+h.c[2]*nv)/2 for h in hK]
    a_, b_ = A.c, B.c; ar = rpp+(a_[1]*rp*rp+2*a_[2]*rp*v1-b_[1]*v1*v1)/(2*a_[0]); av = v2+(b_[2]*v1*v1+2*b_[1]*rp*v1-a_[2]*rp*rp)/(2*b_[0])
    KTk = -(a_[0]*nr*ar+b_[0]*nv*av)/sp**2; s_ = np.sin(th); sc = [1, 1/s_, 1/s_**2]
    jh = [(x.c[0]-y.c[0])*w for x, y, w in zip(hin, hK, sc)]+[np.sqrt(mm.c[0])-sp]; jK = [(x-y)*w for x, y, w in zip(Kin, Kk, sc)]+[KTin-KTk]
    fA = S.fA(D); return np.array(jh), np.array(jK), r0/M, v0, conv, max(np.abs(q.c[0]).max() for q in fA), max(np.abs(x*w).max() for x, w in zip(Kin, sc))
def fit(S, th, s0="1.02"):                               # M and a from the surface data alone, Gauss-Newton
    M, a = S.M*Q(s0), S.a*Q("0.9"); f = lambda M, a: np.concatenate([q[:].ravel() for q in junction(S, th, M, a)[:2]])
    for _ in range(9):
        b = f(M, a); h = Q("1e-9"); A = np.array([(f(M*(1+h), a)-b)/(M*h), (f(M, a*(1+h))-b)/(a*h)]); N = A@A.T; y = -A@b; dt = N[0, 0]*N[1, 1]-N[0, 1]**2
        M, a = M+(N[1, 1]*y[0]-N[0, 1]*y[1])/dt, a+(N[0, 0]*y[1]-N[0, 1]*y[0])/dt
    return M/S.M-1, a/S.a-1
def komar(S, n=36):
    x, w = leg(n); r = np.repeat(x, n); c = np.tile(x, n); W = np.outer(w, w).ravel(); X, Z = r*np.sqrt(1-c*c), r*c; g, wv, d = S.metric(X, Z); g0 = np.array([[q.c[0] for q in l] for l in g])
    wu = np.einsum("abn,bn->an", inv4(g0), wv); p = (-np.einsum("an,an->n", wu, wv)-S.eps)/2; dV = 4*PI*W*r*r*d["rho"].c[0]*d["m"].c[0]/X
    return -np.sum((2*wu[0]*wv[0]+S.eps)*dV), np.sum(wu[0]*wv[1]*dV)           # T^t_b = w^t w_b + p delta, so 2 T^t_t - T = 2 w^t w_t + eps_s

R_IN = ["0.99999", "0.9999", "0.999", "0.997", "0.99", "0.98", "0.95", "0.9", "0.8", "0.6", "0.4", "0.2", "0.05", "0.01"]
def check(fn):
    S = Star(fn); f = float; mx = lambda q: f(np.abs(q).max()); lin = lambda a, b, n: np.linspace(a, b, n).astype(Q)
    o = dict(file=fn.split("/")[-1], e=f(S.e), j=f(S.j), branch="+" if S.mu > 0 else "-")
    # 1, 2: Einstein equations.  First 60 points on S, then the inner spheres
    ts = lin(.01, np.pi/2, 60); tb = lin(.01, np.pi/2, 24); rb = np.array([Q(x) for x in R_IN])
    r = np.concatenate([np.ones(60, Q), np.repeat(rb, 24)]); th = np.concatenate([ts, np.tile(tb, len(rb))])
    I = interior(S, r*np.sin(th), r*np.cos(th)); D = I["D"]; k = int(np.argmax(D))
    o.update(einstein_residual=mx(D), residual_at=[f(r[k]), round(f(th[k]), 3)], einstein_residual_r_le_095=mx(D[r < Q("0.951")]),
             einstein_residual_r_le_08=mx(D[r < Q("0.801")]), fluid_form_from_metric=mx(I["minpol"]), law_from_metric=mx(I["law"]),
             p_and_eps_from_metric=max(mx(I["pG"]-I["p"]), mx(I["eG"]-I["eps"])), four_velocity_timelike_future=bool((I["n2"] > 0).all() and (I["uG"] < 0).all() and (I["ut"] < 0).all()),
             lorentzian=bool((I["det"] < 0).all()))
    cs = (r < Q("0.951")) & (r > Q("0.59")); B = interior(Star(fn, ("L 1", "1e-4")), (r*np.sin(th))[cs], (r*np.cos(th))[cs])["D"]     # 0.6 <= r <= 0.95
    # 3, 4, 5: junction with Kerr
    tj = np.concatenate([lin(.03, 1.5, 30), [Q("1.55")]]); jh, jK, rBL, _, conv, _, size = junction(S, tj, S.M, S.a); h = 1+Q("1e-4")
    o.update(jump_first_form=mx(jh), jump_second_form=mx(jK), second_form_size=f(size), rBL_min_over_M=f(rBL.min()),
             control_a_second_form=mx(junction(S, tj, S.M, S.a*h)[1]), control_M_second_form=mx(junction(S, tj, S.M*h, S.a)[1]),
             control_L1_residual=mx(B), same_points_without_change=mx(D[cs]))
    o["fit_M_a_relative_error"] = [f(x) for x in fit(S, lin(.2, 1.4, 9), "1.02" if S.e > Q("0.005") else "1.002")]
    m, jj = komar(S); o["komar_M_J_relative_error"] = [f(m/S.M-1), f(jj/(S.M*S.a)-1)]
    # 6: scalars on a grid
    R, T = [q.ravel().astype(Q) for q in np.meshgrid(np.concatenate([[1e-4], np.linspace(.0025, .9975, 400), [.999, .9999]]), np.linspace(1e-4, np.pi/2, 41), indexing="ij")]
    d = scal(S, R, T); ph = d["p"]/(1-R*R)/S.e; c = int(np.argmax(d["v"])); neg = d["s"]*np.sign(S.j) < -1e-12*np.abs(d["s"]).max()
    eq = np.sqrt(scal(S, np.ones(1, Q), np.array([PI/2]))["gpp"][0]); z = lin(-1, 1, 81); q = S.fields(var(0*z, 1), var(z, 2))
    o.update(M_over_R=f(S.M/eq), p_centre=f(d["p"][0]), p_max=f(d["p"].max()), p_min_scaled=f(ph.min()), eps_min=f(d["p"].min()+1), n2_min=f(d["n2"].min()),
             p_on_surface=mx(scal(S, np.ones_like(tj), tj)["p"]), v_max=f(d["v"].max()), v_max_at_r=round(f(R[c]), 4), minus_gtt_min=f(d["F"].min()), lapse_min=f(d["N"].min()),
             axis_defect=mx((1+q["be"].c[0])*np.exp(-q["k"].c[0])-1), reversed_shell_down_to_r=f(R[neg].min()) if neg.any() else None)
    return o
TEXT = """%(file)s
  e = %(e).6g, a/M = %(j).6g, branch %(branch)s, M/R = %(M_over_R).6f
  Einstein residual /(8 pi eps_s)     largest %(einstein_residual).1e at r = %(r0).5g, theta = %(t0).3f;  r <= 0.95: %(einstein_residual_r_le_095).1e;  r <= 0.8: %(einstein_residual_r_le_08).1e
  fluid from the metric alone         (G-8 pi p)(G+8 pi eps): %(fluid_form_from_metric).1e;  eps-p = eps_s up to %(law_from_metric).1e;  p, eps against the file %(p_and_eps_from_metric).1e
  four-velocity timelike and future   %(four_velocity_timelike_future)s;  Lorentzian signature %(lorentzian)s
  jump of the fundamental forms       first %(jump_first_form).1e, second %(jump_second_form).1e  (size of the second %(second_form_size).2f)
  control, a changed by 1e-4          second form %(control_a_second_form).1e
  control, M changed by 1e-4          second form %(control_M_second_form).1e
  control, L 1 changed by 1e-4        residual for 0.6 <= r <= 0.95: %(control_L1_residual).1e instead of %(same_points_without_change).1e
  M and a fitted to the surface       relative errors %(fM).1e, %(fa).1e;   Komar integrals of M and J: %(kM).1e, %(kJ).1e
  pressure / eps_s                    centre %(p_centre).6f, largest %(p_max).6f, on the surface %(p_on_surface).1e, smallest p/(eps_s e (1-r^2)) %(p_min_scaled).4f
  largest speed                       %(v_max).4f at r = %(v_max_at_r)g;  smallest eps/eps_s %(eps_min).6f
  smallest -g_tt %(minus_gtt_min).4f, lapse %(lapse_min).4f, r_BL/M on the surface %(rBL_min_over_M).3f;  axis defect %(axis_defect).1e
  stream function                     %(shell)s"""
if __name__ == "__main__":
    js = "--json" in sys.argv
    for fn in [a for a in sys.argv[1:] if a != "--json"]:
        o = check(fn)
        if js: print(json.dumps(o), flush=True); continue
        sh = o["reversed_shell_down_to_r"]; (fM, fa), (kM, kJ) = o["fit_M_a_relative_error"], o["komar_M_J_relative_error"]
        print(TEXT % dict(o, r0=o["residual_at"][0], t0=o["residual_at"][1], fM=fM, fa=fa, kM=kM, kJ=kJ, shell="one sign in the whole body" if sh is None else "reversed sign in a shell that reaches down to r = %.3f" % sh), flush=True)
