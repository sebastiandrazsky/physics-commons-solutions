"""Exterior from axis data, exact rational series in M/R (R^2 = rho^2+z^2, c = z/R).  TEST quality (truncated series).
Axis data: xi = (1-E)/(1+E) = M (z + i beta)/(z^2 + i gamma z + delta), beta, gamma in units of M, delta in units of M^2.
Moments: mass M, spin J = (beta-gamma) M^2, quadrupole M_2 = -(delta + gamma^2 - beta gamma) M^3.
Kerr: beta = delta = 0, gamma = -j.   Tomimatsu-Sato 2: beta = 0, gamma = -j, delta = (1-j^2)/4.
Method: Ernst equation order by order; xi = a + i b with a even, b odd in c, real polynomials in c.
    U = sum U_n(c) (M/R)^n,   omega/rho^2 = (1/M) sum w_n(c) (M/R)^(n+2)."""
import numpy as np
from flint import fmpq, fmpq_poly as P
Q = np.longdouble; ONE = P([1]); S2 = P([1, 0, -1])
def frac(s): a, _, b = str(s).partition("/"); return fmpq(int(a), int(b or "1"))
def dec(s):                       # decimal or fraction string -> exact rational
    s = str(s)
    if "/" in s: return frac(s)
    sg = -1 if s[0] == "-" else 1; i, _, f = s.lstrip("+-").partition("."); return sg*fmpq(int((i or "0")+f), 10**len(f))
def axis(beta, gam, dl, N):
    """m_n = i^(n mod 2) * r_n, real r_n"""
    # (z + i b)/(z^2 + i g z + d) = sum c_n z^(-n-1):  c_0 = 1, c_1 = i(b-g), c_n = -i g c_(n-1) - d c_(n-2);  c_odd = i r
    r = [fmpq(1), beta-gam]
    for n in range(2, N): r.append((gam*r[-1] if n % 2 == 0 else -gam*r[-1])-dl*r[-2])
    return r[:N]
def smul(f, g, K):
    o = [P([0]) for _ in range(K+1)]
    for i, x in enumerate(f):
        if x != 0:
            for k in range(min(len(g), K+1-i)):
                if g[k] != 0: o[i+k] += x*g[k]
    return o
def slog1(f, K):                  # ln(1+f), f = O(t):  k L_k = k f_k - sum i L_i f_(k-i)
    L = [P([0])]*(K+1)
    for k in range(1, K+1):
        s = k*f[k]
        for i in range(1, k): s -= i*L[i]*f[k-i]
        L[k] = s*fmpq(1, k)
    return L
def sinv1(f, K):                  # 1/(1+f)
    o = [ONE]+[P([0])]*K
    for k in range(1, K+1):
        s = P([0])
        for i in range(1, k+1): s -= f[i]*o[k-i]
        o[k] = s
    return o
def lap(f, n): return n*(n+1)*f+(S2*f.derivative()).derivative()
def series(beta, gam, dl, K):
    """U_n, w_n for n <= K"""
    r = axis(beta, gam, dl, K); Z = P([0]); a, b = [Z]*(K+4), [Z]*(K+4); la, lb = [Z]*(K+4), [Z]*(K+4)   # coefficient of t^k
    N, AB, C = [Z]*(K+4), [Z]*(K+4), [Z]*(K+4)
    gd = lambda f, g, i, k: i*k*f[i]*g[k]+S2*f[i].derivative()*g[k].derivative()
    for n in range(K):
        k = n+3                   # new right side at t^(n+3)
        for m in (n+1, n+2):      # needs coefficients of a, b up to t^(m-1)
            N[m] = sum((a[i]*a[m-i]+b[i]*b[m-i] for i in range(1, m)), Z)
            if m >= 4:
                AB[m] = sum((gd(a, a, i, m-2-i)-gd(b, b, i, m-2-i) for i in range(1, m-2)), Z); C[m] = sum((gd(a, b, i, m-2-i) for i in range(1, m-2)), Z)
        Ra = sum((N[i]*la[k-i]-2*(a[i]*AB[k-i]+2*b[i]*C[k-i]) for i in range(1, k)), Z)
        Rb = sum((N[i]*lb[k-i]-2*(2*a[i]*C[k-i]-b[i]*AB[k-i]) for i in range(1, k)), Z)
        for odd, (R, f, l) in enumerate(((Ra, a, la), (Rb, b, lb))):
            co = [fmpq(0)]*(n+3); 
            for d in range(R.degree(), -1, -1):
                q = n*(n+1)-d*(d+1); v = R[d]-(d+2)*(d+1)*co[d+2]
                if q == 0: assert v == 0; continue
                co[d] = v/q
            p = P(co); 
            if n % 2 == odd: L = P.legendre_p(n) if hasattr(P, "legendre_p") else leg(n); p += L*(r[n]-p(fmpq(1)))
            else: assert p == 0
            f[n+1] = p; l[k] = R; assert lap(p, n) == R
    a, b = a[:K+1], b[:K+1]; NN = smul(a, a, K); bb = smul(b, b, K); NN = [x+y for x, y in zip(NN, bb)]
    D = [2*x+y for x, y in zip(a, NN)]                       # |1+xi|^2 = 1 + D
    U = [(x-y)*fmpq(1, 2) for x, y in zip(slog1([-x for x in NN], K), slog1(D, K))]
    iD = sinv1(D, K); chi = [-2*x for x in smul(b, iD, K)]; i1 = sinv1([-x for x in NN], K)
    D1 = [ONE+D[0]]+D[1:]; G = smul(smul(D1, i1, K), smul(D1, i1, K), K)                          # 1/F^2
    X = smul([x.derivative() for x in chi], G, K); assert X[1] == 0 and X[0] == 0
    w = [Z]+[X[n+1]*fmpq(1, n) for n in range(1, K)]
    return U, w
def leg(n):
    a, b = ONE, P([0, 1])
    if n == 0: return a
    for k in range(2, n+1): a, b = b, (P([0, 2*k-1])*b-(k-1)*a)*fmpq(1, k)
    return b
def toq(x):
    s = 1 if x >= 0 else -1; x = abs(x); p, q = int(x.p), int(x.q)
    if p == 0: return Q(0)
    from decimal import Decimal, getcontext; getcontext().prec = 45
    return s*Q(str(Decimal(p)/Decimal(q)))
class Exterior:
    """U and omega/rho^2, analytic in (rho, z); mass e"""
    cache = {}
    def __init__(s, beta, gam, dl, K=56):
        s.par = tuple(map(str, (beta, gam, dl))); b, g, d = map(dec, s.par); s.K = K
        s.jj = toq(b-g); s.q = toq(d+g*g-b*g)
        U, w = series(b, g, d, K); f = lambda p, o: [toq(p[k]) for k in range(o, max(p.degree(), 0)+1, 2)]
        s.U, s.w = [], []         # polynomial in c^2, times c^par
        for lst, src in ((s.U, U), (s.w, w)):
            for p in src:
                assert all(p[k] == 0 for k in range(1, p.degree()+1, 2)); lst.append(f(p, 0))
    def __call__(s, e, rho, z):
        R2 = rho*rho+z*z; t = e/np.sqrt(R2); c2 = z*z/R2; out = []
        for lst in (s.U, s.w):
            o = 0*t
            for p in reversed(lst):
                v = 0*t
                for a in reversed(p): v = v*c2+a
                o = o*t+v
            out.append(o)
        return out[0], out[1]*t*t/e
    def tail(s, e): return float(max(sum(abs(a) for a in p)*Q(e)**n for n, p in enumerate(s.U) if n >= s.K-2))
