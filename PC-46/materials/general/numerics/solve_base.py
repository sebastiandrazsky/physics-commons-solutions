"""soft/solve.py -- range/solve.py for the law p = al (eps - eps_s), al = 1/(1+gam) (gam = 0: the stiff law).
Extension: N = H^(gam/2), H + qh H^(-gam) = Q (law_a, Lemma 1.1), and the equations (1.4) of law_a/proof.md.
Older header:
Copy of final_baro/numerics/solve.py with one extension: the density constant is a further unknown,
    eps_s = 3 e/(4 pi) (1 - 16 e/5 + e^2 sig2),
and one further equation fixes it.  norm="pub": sig2 = 0 (the published choice).  norm="geo": the proper circumference
of the equator of S is 2 pi (1+e/2)^2, so that M/R_circ = e/(1+e/2)^2 exactly.  Everything else is as in the original:

Numerical solution of the exact problem of proof.md, Section 4.  Evidence only, no error bounds.

Least-squares Gauss-Newton collocation; residuals in 113-bit arithmetic, factorisation in double precision.

The conformal exponent k is NOT taken from its Poisson equation (k) with boundary value (B2).  It is taken from
the radial part of the first-order equation Theta = 0, started from k = ln(1+beta) at the centre.  So the Poisson
equation (k), the angular part of Theta = 0, the value and the normal derivative of k on S, and the axis condition
away from the centre are never imposed.  They are tested afterwards by check4d.py.
"""
import sys, time, numpy as np, scipy.linalg as sl
Q = np.longdouble; CQ = np.clongdouble
assert np.finfo(Q).eps < 1e-33, "needs IEEE quad long double (aarch64 Linux)"
def q(x): return Q(x)                       # exact for strings and small integers
PI = Q("3.14159265358979323846264338327950288419716939937510582")

# ---------------------------------------------------------------- quadrature and polynomials (quad)
def leg(n, x):
    """P_0..P_n and first two derivatives at x, arrays [n+1, ...]."""
    x = np.asarray(x, dtype=Q); P = np.zeros((n+2,)+x.shape, dtype=Q); D = P.copy(); E = P.copy()
    P[0] = 1; P[1] = x; D[1] = 1
    for i in range(1, n+1):
        P[i+1] = ((2*i+1)*x*P[i]-i*P[i-1])/Q(i+1)
        D[i+1] = D[i-1]+(2*i+1)*P[i]
        E[i+1] = E[i-1]+(2*i+1)*D[i]
    return P, D, E
def gauss01(n):
    x = np.cos(np.pi*(np.arange(n)+0.75)/(n+0.5)).astype(Q)
    for _ in range(12):
        P, D, _E = leg(n, x); x = x-P[n]/D[n]
    P, D, _E = leg(n, x); w = 2/((1-x*x)*D[n]**2)
    return (x[::-1]+1)/2, w[::-1]/2
def jac(n, a, b, x):
    """Jacobi P_n^{(a,b)}(x) by the three-term recurrence."""
    p0 = np.ones_like(x)
    if n == 0: return p0
    p1 = (a+1)+(a+b+2)*(x-1)/2
    for k in range(2, n+1):
        c = 2*k+a+b
        A1 = 2*k*(k+a+b)*(c-2); A2 = (c-1)*(a*a-b*b); A3 = (c-2)*(c-1)*c; A4 = 2*(k+a-1)*(k+b-1)*c
        p0, p1 = p1, ((A2+A3*x)*p1-A4*p0)/A1
    return p1
def radial(n, j, y):
    """R = y^j P_n^{(0,2j+1/2)}(2y-1), with d/dsigma and d^2/dsigma^2, sigma = ln r."""
    x = 2*y-1; b = Q(2*j)+Q(1)/2
    P = jac(n, Q(0), b, x); z = np.zeros_like(x)
    P1 = (n+b+1)/2*jac(n-1, Q(1), b+1, x) if n > 0 else z
    P2 = (n+b+1)*(n+b+2)/4*jac(n-2, Q(2), b+2, x) if n > 1 else z
    f = 4*y*P1; g = 8*y*P1+16*y*y*P2; yj = y**j
    return yj*P, yj*(2*j*P+f), yj*(4*j*j*P+4*j*f+g)

class D:
    """first-order dual numbers: value, d/ds, d/(sin th d th)"""
    __slots__ = ("v", "s", "g")
    def __init__(a, v, s, g): a.v, a.s, a.g = v, s, g
    def __add__(a, b): return D(a.v+b.v, a.s+b.s, a.g+b.g) if isinstance(b, D) else D(a.v+b, a.s, a.g)
    __radd__ = __add__
    def __neg__(a): return D(-a.v, -a.s, -a.g)
    def __mul__(a, b): return D(a.v*b.v, a.s*b.v+a.v*b.s, a.g*b.v+a.v*b.g) if isinstance(b, D) else D(a.v*b, a.s*b, a.g*b)
    __rmul__ = __mul__
    def inv(a): i = 1/a.v; return D(i, -a.s*i*i, -a.g*i*i)
    def exp(a): x = np.exp(a.v); return D(x, a.s*x, a.g*x)
GAM = Q(0)                                    # module variable: gam = 1/al - 1, set by lib
def solveH(QQ, qh, gam):
    """H + qh H^-gam = Q, the root that tends to Q for qh -> 0"""
    if gam == 0: return QQ-qh
    H = QQ-qh
    for _ in range(60):
        P = qh*np.exp(-gam*np.log(H)); d = (H+P-QQ)/(1-gam*P/H); H = H-d
        if np.nanmax(np.abs(d)) < 1e-33: break
    return H
NF = 5; NAMES = ["u", "alpha", "chi", "b", "kap"]
class Disc:
    """Collocation nodes and jets.  Jet of f: f, f_s, f_th/sin, f_ss, f_thth, f_sth/sin  (s = ln r)."""
    def __init__(self, Nr, J, extra=(6, 4)):
        self.Nr, self.J = Nr, J
        self.idx = [(n, j) for j in range(J+1) for n in range(Nr-j+1)]; self.nc = len(self.idx)
        r, wr = gauss01(Nr+extra[0]); c, wc = gauss01(J+extra[1])
        self.r1, self.c1 = r, c
        Rg, Cg = np.meshgrid(r, c, indexing="ij"); self.y = (Rg*Rg).ravel(); self.c = Cg.ravel()
        self.w = np.sqrt(np.outer(wr*r, wc)).ravel()
        self.B = self.jets(r, c)                              # [6, nodes, nc]
        self.cb = c; self.wb = np.sqrt(wc)
        self.Bb = self.jets(np.array([Q(1)]), c)
        P, _, _ = leg(2*J+2, c)
        one = np.array([Q(1)])
        ZR = [radial(n, j, one) for n, j in self.idx]
        self.Z = np.zeros((len(c), self.nc), dtype=Q)         # int_0^c (b + b_s) dc'
        for m, (n, j) in enumerate(self.idx):
            I = c if j == 0 else (P[2*j+1]-P[2*j-1])/Q(4*j+1)
            self.Z[:, m] = I*(ZR[m][0][0]+ZR[m][1][0])
        self.B0 = self.jets(np.array([Q(0)]), np.array([Q(1)/2]))[0, 0]   # value at r = 0
    def jets(self, r, c):
        P, D, E = leg(2*self.J+1, c); s2 = 1-c*c
        out = np.zeros((6, len(r)*len(c), self.nc), dtype=Q); y = r*r
        for m, (n, j) in enumerate(self.idx):
            R, R1, R2 = radial(n, j, y); T = P[2*j]; Tg = -D[2*j]; Tt = s2*E[2*j]-c*D[2*j]
            for d, (a, b) in enumerate([(R, T), (R1, T), (R, Tg), (R2, T), (R, Tt), (R1, Tg)]):
                out[d, :, m] = np.outer(a, b).ravel()
        return out

GX, GW = gauss01(20)
class Laws:
    """L = s ell(s), B = s bb(s);  ell, bb Chebyshev series in 2 s/S - 1."""
    def __init__(self, NL, S): self.NL, self.S = NL, Q(S)
    def cheb(self, a, s):
        x = 2*s/self.S-1; T0 = np.ones_like(x); T1 = x; U0 = np.zeros_like(x); U1 = np.ones_like(x)
        f = a[0]*T0; g = np.zeros_like(x)
        for n in range(1, self.NL):
            f = f+a[n]*T1; g = g+a[n]*U1
            T0, T1, U0, U1 = T1, 2*x*T1-T0, U1, 2*T1+2*x*U1-U0
        return f, g*2/self.S

class Prob:
    def __init__(self, mu, j, disc, NL, S=None, norm="geo"):
        self.gam = GAM; self.norm = norm; self.mu = Q(mu); self.j = Q(j); e = self.e = self.mu**2; self.d = disc
        self.M = e; self.a = self.j*e; self.c2 = self.M**2-self.a**2
        self.epss = 3*e/(4*PI)*(1-(16+self.gam)*e/5); self.Beq = disc.jets(np.array([Q(1)]), np.array([Q(0)]))[0, 0]; self.c0 = np.sqrt(3*e/(4*PI))*e
        self.laws = Laws(NL, S if S is not None else Q("0.6")*abs(self.j)); self.NL = NL
        self.n = NF*disc.nc+2*NL+2
    def seteps(self, lp): self.epss = 3*self.e/(4*PI)*(1-(16+self.gam)*self.e/5+self.e**2*lp[2*self.NL+1])
    # ---- background parts of the fields
    def fields(self, Jt, y):
        """Jt [5][6] arrays -> physical jets of U, A, X, q, k  (om = t A, psi = c0 t X, rho = varpi q)."""
        e = self.e; e2 = e*e; e3 = e2*e
        U = [e3*v for v in Jt[0]]; A = [e2*v for v in Jt[1]]; X = list(Jt[2])
        qq = [e2*v for v in Jt[3]]; k = [e2*v for v in Jt[4]]
        U[0] = U[0]+e*(y-3)/2+e2*(18*y-9*y*y-9)/20; U[1] = U[1]+e*y+e2*(9*y-9*y*y)/5; U[3] = U[3]+2*e*y+e2*(18*y-36*y*y)/5; K = 3*self.gam/40
        U[0] = U[0]-e2*K*(1-y)**2; U[1] = U[1]+e2*4*K*y*(1-y); U[3] = U[3]+e2*4*K*(2*y-4*y*y)
        b0, b1, b2 = (3*y-y*y)/4, (3*y-2*y*y)/2, 3*y-4*y*y
        qq[0] = qq[0]+1+e2*b0; qq[1] = qq[1]+e2*b1; qq[3] = qq[3]+e2*b2
        k[0] = k[0]+e2*b0; k[1] = k[1]+e2*b1; k[3] = k[3]+e2*b2
        return U, A, X, qq, k
    def matter(self, y, c, f, lp):
        """everything algebraic; returns a dict"""
        self.seteps(lp)
        U, A, X, qq, k = f; e = self.e; e2 = e*e; c0 = self.c0; es = self.epss; NL = self.NL
        s2 = 1-c*c; t = y*s2; F = np.exp(2*U[0]); m = np.exp(2*k[0])/F; q0 = qq[0]
        s = t*X[0]; T0 = np.exp(-2*e)*(1+e2*e*lp[2*NL])
        ell, ell1 = self.laws.cheb(lp[:NL], s); bb, bb1 = self.laws.cheb(lp[NL:2*NL], s)
        Lp = ell+s*ell1; Bp = bb+s*bb1
        T = np.sqrt(T0+2*e2*s*bb); rs = np.sqrt(es); wt = -rs*T
        Wbt = np.zeros_like(s); P1 = np.zeros_like(s)
        for x, w in zip(GX, GW):
            Wbt = Wbt-w*rs*np.sqrt(T0+2*e2*x*s*self.laws.cheb(lp[NL:2*NL], x*s)[0])
            P1 = P1+w*x*self.laws.cheb(lp[:NL], x*s)[0]
        dot = lambda f, g: (f[1]*g[1]+s2*f[2]*g[2])/y
        ax = lambda f: (f[1]+c*f[2])/y
        Gpsi = 4*X[0]**2+4*t*X[0]*ax(X)+t*dot(X, X)            # |d(tX)|^2/t
        Gom = 4*A[0]**2+4*t*A[0]*ax(A)+t*dot(A, A)
        Gtt = -1/F+F*t*A[0]**2/q0**2; Gtp = F*A[0]/q0**2; Gq = F/q0**2     # G^{phi phi} = Gq/t
        ww = Gtt*wt**2+2*Gtp*wt*c0*s*ell+Gq*c0**2*t*X[0]**2*ell**2
        QQ = -ww/es; qh = c0**2*Gpsi/(m*q0**2*es); H = solveH(QQ, qh, self.gam); lH = np.log(H); ka = self.gam+2
        N = np.exp(self.gam/2*lH); p = es*(np.exp(ka/2*lH)-1)/ka; row = QQ-qh-1
        return dict(t=t, s2=s2, F=F, m=m, q=q0, s=s, ell=ell, Lp=Lp, bb=bb, Bp=Bp, wt=wt, Wbt=Wbt, P1=P1, dot=dot, ax=ax,
                    Gpsi=Gpsi, Gom=Gom, Gtt=Gtt, Gtp=Gtp, Gq=Gq, p=p, H=H, N=N, QQ=QQ, qh=qh, row=row, T0=T0, ell1=ell1)
    def dlnN(self, M, y, c, f, lp):
        """first derivatives of ln N; contains second derivatives of chi"""
        U, A, X, qq, k = f; e = self.e; c0 = self.c0; es = self.epss; g_ = self.gam; o = np.zeros_like(y); s2 = M["s2"]
        d = lambda h: D(h[0], h[1], h[2]); Y = D(y, 2*y, o); S2 = D(s2, o, 2*c); Cc = D(c, o, o-1); t = Y*S2
        Ud, Ad, Xd, qd, kd = map(d, f); XP = D(X[1], X[3], X[5]); XG = D(X[2], X[5], (X[4]-c*X[2])/s2)
        G = 4*Xd*Xd+4*S2*Xd*(XP+Cc*XG)+S2*(XP*XP+S2*XG*XG)
        F = (2*Ud).exp(); Fi = F.inv(); mi = (2*Ud+(-2)*kd).exp(); qi = qd.inv(); qi2 = qi*qi
        s = t*Xd; ell = D(M["ell"], M["ell1"]*s.s, M["ell1"]*s.g); a = es*e*e*M["Bp"]/M["wt"]; wt = D(M["wt"], a*s.s, a*s.g)
        ww = (-Fi+F*t*Ad*Ad*qi2)*wt*wt+2*c0*F*Ad*qi2*wt*s*ell+c0**2*F*qi2*t*Xd*Xd*ell*ell
        qh = (c0**2/es)*G*mi*qi2; H = M["H"]; P = np.exp(-g_*np.log(H)); den = (1-g_*M["qh"]*P/H)*H
        self.chkH = float(np.max(np.abs(-ww.v/es-M["QQ"]))+np.max(np.abs(qh.v-M["qh"])))
        return [o, g_/2*(-ww.s/es-P*qh.s)/den, g_/2*(-ww.g/es-P*qh.g)/den]
    def theta_rhs(self, y, c, f, M):
        """D k from Theta = 0, D = W d/dW = (d_s + i d_theta)/2."""
        U, A, X, qq, k = f; s = np.sqrt(M["s2"]); I = CQ(1j); r = np.sqrt(y)
        D = lambda g: (g[1]+I*s*g[2])/2
        Z = M["s2"]-I*s*c; W = I*r*(c-I*s); vp = r*s
        Dq = D(qq); DDq = (qq[3]-qq[4]+2*I*s*qq[5])/4
        Dom = vp*D(A)+A[0]*W; Dps = self.c0*(vp*D(X)+X[0]*W)
        num = Z*(DDq-Dq+2*M["q"]*D(U)**2-(M["F"]**2*Dom**2/2+8*PI*Dps**2/M["N"])/M["q"])+Dq
        return num/(M["q"]+2*Z*Dq)
    def interior(self, Jt, lp):
        d = self.d; y, c = d.y, d.c; e = self.e; c0 = self.c0; f = self.fields(Jt, y); M = self.matter(y, c, f, lp)
        U, A, X, qq, k = f; dot, ax = M["dot"], M["ax"]; t, F, m, q0 = M["t"], M["F"], M["m"], M["q"]
        lap = lambda g, n: (g[3]+g[4])/y+(n-2)*ax(g)
        wt, Wbt, P1, x = M["wt"], M["Wbt"], M["P1"], X[0]; ell = M["ell"]
        N = M["N"]; g_ = self.gam; lN = self.dlnN(M, y, c, f, lp) if g_ != 0 else None
        Stt = 8*PI*N*wt**2-4*PI*(self.epss+g_*M["p"])*F-128*PI**2*t*(c0*x*Wbt/q0)**2
        E1 = (lap(U, 3)+dot(qq, U)/q0+F**2*M["Gom"]/(2*q0**2)-m/F*Stt)/e**3
        br = N*wt*(c0*x*ell+A[0]*wt)-16*PI*t*c0*x*Wbt*(c0**2*x*x*P1+A[0]*c0*x*Wbt)/q0**2
        E2 = (lap(A, 5)+4*dot(U, A)-dot(qq, A)/q0+2*A[0]*(4*ax(U)-ax(qq)/q0)+16*PI*m/F*br)/e**2
        GWW = M["Gtt"]*t*(c0*x*Wbt)**2+2*M["Gtp"]*t*t*c0**3*x**3*Wbt*P1+M["Gq"]*c0**4*t*t*x**4*P1**2
        E3 = (lap(qq, 4)-16*PI*m*q0*M["p"]-8*PI*c0**2*M["Gpsi"]/(q0*N)-128*PI**2*m*GWW/q0)/e**2
        wtp = self.epss*e*e*M["Bp"]/(c0*wt); s = M["s"]
        GwWp = M["Gtt"]*wt*wtp+M["Gtp"]*(wt*M["Lp"]+c0*s*ell*wtp)+M["Gq"]*c0*x*ell*M["Lp"]
        GwW = M["Gtt"]*wt*c0*x*Wbt+M["Gtp"]*(wt*c0**2*t*x*x*P1+c0**2*s*ell*x*Wbt)+M["Gq"]*c0**3*t*x**3*ell*P1
        E4 = lap(X, 5)-dot(qq, X)/q0-2*x*ax(qq)/q0+m*(N**2*q0**2*GwWp-16*PI*N*GwW)/c0
        if g_ != 0: E4 = E4-dot(lN, X)-2*x*ax(lN)
        E5 = (k[1]-2*self.theta_rhs(y, c, f, M).real)/e**2/np.sqrt(y)
        return [E1, E2, E3, E4, E5]
    def kerr(self, rho, z):
        """U_K and om_K/rho^2 of (3.1), analytic in its arguments"""
        M, a, c2 = self.M, self.a, self.c2; R2 = rho*rho+z*z
        X = np.sqrt((R2+c2+np.sqrt((R2+c2)**2-4*c2*z*z))/2); y2 = (z/X)**2
        N = X*X-M*M+a*a*y2
        return np.log(N/((X+M)**2+a*a*y2))/2, -2*M*a*(X+M)/(N*(X*X-c2))
    def boundary(self, Jt, zz, lp):
        d = self.d; c = d.cb; y = np.ones_like(c); e = self.e; f = self.fields(Jt, y); M = self.matter(y, c, f, lp)
        U, A, X, qq, k = f; s = np.sqrt(1-c*c)
        rw = s*qq[0]; rw1 = s*(qq[0]+qq[1]); zw = c*(1+e*e)+e*e*zz; zw1 = c*qq[0]+(1-c*c)*qq[2]
        h = Q("1e-40"); I = CQ(1j)
        UK, AK = self.kerr(rw+I*h*rw1, zw+I*h*zw1)
        UK1, AK1 = UK.imag/h, AK.imag/h; UK, AK = UK.real, AK.real
        return [(U[0]-UK)/e**3, (U[1]-UK1)/e**3, (A[0]-qq[0]**2*AK)/e**2,
                (A[1]-2*qq[0]*qq[1]*AK-qq[0]**2*AK1)/e**2, X[0], M["row"]/e**3]
    # ---- assembly
    def split(self, v): return v[:NF*self.d.nc].reshape(NF, self.d.nc), v[NF*self.d.nc:]
    def residual(self, v):
        C, lp = self.split(v); d = self.d
        Ji = [[d.B[i]@C[f] for i in range(6)] for f in range(NF)]; Jb = [[d.Bb[i]@C[f] for i in range(6)] for f in range(NF)]
        zz = d.Z@C[3]
        return self.pack(self.interior(Ji, lp), self.boundary(Jb, zz, lp), C, lp), Ji, Jb, zz
    WB = [3, 1, 3, 1, 3, 1]
    def scale(self, uab, lp):
        """the equation that fixes the unit of length (or eps_s)"""
        if self.norm == "pub": return lp[2*self.NL+1]
        e = self.e; U = -e+e**3*uab[0]; q0 = 1+e*e*(Q(1)/2+uab[2]); F = np.exp(2*U)
        return (np.sqrt(q0**2/F-F*(e*e*uab[1])**2)-(1+e/2)**2)/e**2
    def pack(self, Ei, Eb, C, lp):
        d = self.d; q0 = 1+self.e**2*(d.B0@C[3])
        cen = (self.e**2*(d.B0@C[4])-np.log(q0))/self.e**2
        return np.concatenate([d.w*E for E in Ei]+[W*d.wb*E for W, E in zip(self.WB, Eb)]+[np.array([cen, self.scale([self.Beq@C[f] for f in (0, 1, 3)], lp)])])
    def jacobian(self, v, Ji, Jb, zz):
        """central differences in the local jets (113 bit), chain rule through the basis matrices"""
        C, lp = self.split(v); d = self.d; nc = d.nc; ni, nb = len(d.y), len(d.cb); N = 5*ni+6*nb+2
        Jm = np.zeros((N, self.n)); Bd = d.B.astype(float); Bbd = d.Bb.astype(float); w = d.w.astype(float); wb = d.wb.astype(float)
        def pert(Jt, f, i, h): J2 = [list(a) for a in Jt]; J2[f][i] = J2[f][i]+h; return J2
        h = Q("1e-12")
        for f in range(NF):
            for i in range(6):
                ep = self.interior(pert(Ji, f, i, h), lp); em = self.interior(pert(Ji, f, i, -h), lp)
                for a in range(5):
                    g = ((ep[a]-em[a])/(2*h)).astype(float)
                    if np.any(g): Jm[a*ni:(a+1)*ni, f*nc:(f+1)*nc] += (w*g)[:, None]*Bd[i]
                ep = self.boundary(pert(Jb, f, i, h), zz, lp); em = self.boundary(pert(Jb, f, i, -h), zz, lp)
                for a in range(6):
                    g = ((ep[a]-em[a])/(2*h)).astype(float)
                    if np.any(g): Jm[5*ni+a*nb:5*ni+(a+1)*nb, f*nc:(f+1)*nc] += self.WB[a]*(wb*g)[:, None]*Bbd[i]
        ep = self.boundary(Jb, zz+h, lp); em = self.boundary(Jb, zz-h, lp)
        for a in range(6): Jm[5*ni+a*nb:5*ni+(a+1)*nb, 3*nc:4*nc] += self.WB[a]*(wb*((ep[a]-em[a])/(2*h)).astype(float))[:, None]*d.Z.astype(float)
        for m in range(len(lp)):
            l1 = lp.copy(); l2 = lp.copy(); l1[m] += h; l2[m] -= h
            ep = self.interior(Ji, l1)+self.boundary(Jb, zz, l1); em = self.interior(Ji, l2)+self.boundary(Jb, zz, l2)
            col = [((p_-m_)/(2*h)).astype(float) for p_, m_ in zip(ep, em)]
            Jm[:-2, NF*nc+m] = np.concatenate([w*x for x in col[:5]]+[W*wb*x for W, x in zip(self.WB, col[5:])])
        uab = [self.Beq@C[f] for f in (0, 1, 3)]
        for i, f in enumerate((0, 1, 3)):
            a = list(uab); b = list(uab); a[i] += h; b[i] -= h
            Jm[-1, f*nc:(f+1)*nc] = float((self.scale(a, lp)-self.scale(b, lp))/(2*h))*self.Beq.astype(float)
        if self.norm == "pub": Jm[-1, -1] = 1
        Jm[-2, 4*nc:5*nc] = d.B0.astype(float); Jm[-2, 3*nc:4*nc] = -(d.B0/(1+self.e**2*(d.B0@C[3]))).astype(float)
        return Jm
    def guess(self, sign):
        """leading solution, only chi and the linear laws; everything else zero"""
        lam = Q("5.76345919689454979"); A = 5*self.j/(2*lam); d = self.d
        v = np.zeros(self.n, dtype=Q); C, lp = self.split(v)
        r = np.sqrt(d.y); x = lam*r; j1 = lambda x: (np.sin(x)/x-np.cos(x))/x
        g = lambda r: j1(lam*r)/(r*j1(lam))
        # chi0 = D (g(r) - 1): vanishes with its derivative at r = 1;  Lap5 chi0 + lam^2 chi0 = -D lam^2 = B'
        # alpha'(1) = 12 lam int chi0 r^4 dr = 6 j fixes D
        gx, gw = gauss01(40); D = self.j/(2*lam)/np.sum(gw*(g(gx)-1)*gx**4)
        X0 = sign*np.sqrt(Q("11.333225803740829")-self.gam*(4*lam**2/21-5))*abs(A)
        tgt = D*(g(r)-1)+self.mu*X0*(d.y-1)/2
        W = d.w; C[2] = np.linalg.lstsq((W[:, None]*d.B[0]).astype(float), (W*tgt).astype(float), rcond=None)[0].astype(Q)
        lp[0] = lam*np.sign(D/D); lp[self.NL] = -D*lam**2
        return v
    def solve(self, v, tol=1e-27, maxit=60, verbose=True, newj=6):
        last = None; fac = None; hist = []
        for it in range(maxit):
            R, Ji, Jb, zz = self.residual(v); nr = float(np.sqrt(np.sum(R*R)))
            if fac is None or (it < newj and hist and hist[-1] > 1e-9):
                Jm = self.jacobian(v, Ji, Jb, zz); sc = np.linalg.norm(Jm, axis=0); sc[sc == 0] = 1
                QQ, RR = sl.qr(Jm/sc, mode="economic"); fac = True
                self.cond = np.linalg.cond(RR)
            nrm = float(np.max(np.abs(R))) or 1.0
            dx = np.zeros(self.n, dtype=Q); res = R.copy()
            y = sl.solve_triangular(RR, QQ.T@((res/nrm).astype(float)))/sc
            dx = -(y.astype(Q)*nrm); v = v+dx; st = float(np.max(np.abs(dx))); hist.append(st)
            if verbose: print(f"  it {it:2d} |R|2 {nr:.3e} step {st:.3e} cond {self.cond:.2e}", flush=True)
            if st < max(tol, 1e-7*nr*(it > 3)) or (it > 8 and st > 0.5*hist[-2] and st < 1e-20): break
        self.hist = hist; self.resnorm = nr
        return v

def embed(v, d1, NL1, d2, NL2):
    """coefficients of one resolution into another"""
    o = np.zeros(NF*d2.nc+2*NL2+2, dtype=Q); pos = {k: i for i, k in enumerate(d2.idx)}
    for f in range(NF):
        for i, k in enumerate(d1.idx):
            if k in pos: o[f*d2.nc+pos[k]] = v[f*d1.nc+i]
    a, b = NF*d1.nc, NF*d2.nc; n = min(NL1, NL2)
    o[b:b+n] = v[a:a+n]; o[b+NL2:b+NL2+n] = v[a+NL1:a+NL1+n]; o[-2:] = v[-2:]
    return o
