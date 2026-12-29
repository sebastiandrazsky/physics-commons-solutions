"""Closed form of the same exteriors (double soliton, determinant formulas of Sibgatullin, Manko, Ruiz, Martin), with exact
second-order jets in (rho, z).  Independent of series.py.  F, omega, G = exp(2 k): metric
-F (dt - omega dphi)^2 + (G (drho^2 + dz^2) + rho^2 dphi^2)/F."""
import numpy as np
from einstein4 import J, Q
CQ = np.clongdouble
def cj(a): return J([np.conj(x) for x in a.c])
def re(a): return J([x.real for x in a.c])
def im(a): return J([x.imag for x in a.c])
def det(m):                      # entries J or numbers; expansion along the first row
    if len(m) == 1: return m[0][0]
    o = None
    for k, x in enumerate(m[0]):
        if not isinstance(x, J) and x == 0: continue
        v = det([r[:k]+r[k+1:] for r in m[1:]])*x if not isinstance(x, J) else x*det([r[:k]+r[k+1:] for r in m[1:]])
        if k % 2: v = -v
        o = v if o is None else o+v
    return o
def csq(x): x = CQ(x); return np.sqrt(x)
class Closed:
    """xi on the axis = M (z + i beta)/(z^2 + i gam z + dl); lengths in units of M"""
    def __init__(s, M, beta, gam, dl):
        s.M, s.p = Q(M), tuple(map(Q, (beta, gam, dl))); b, g, d = s.p; I = CQ(1j)
        # poles of e: z^2 + i g z + d + z + i b = 0
        B, C = 1+I*g, d+I*b; w = csq(B*B-4*C); s.be = [(-B+w)/2, (-B-w)/2]
        # e + e^bar = 0: (z^2+d)^2 + g^2 z^2 = z^2 + b^2
        B, C = 2*d+g*g-1, d*d-b*b; w = csq(B*B-4*C); x1, x2 = csq((-B+w)/2), csq((-B-w)/2); s.al = [x1, -x1, x2, -x2]
        bb = [np.conj(x) for x in s.be]
        s.A = [[1/(a-x) for a in s.al] for x in s.be]; s.Ab = [[1/(a-x) for a in s.al] for x in bb]
        s.K0 = det([list(r) for r in s.A+s.Ab])
        s.jj, s.q = b-g, d+g*g-b*g
    def jets(s, rho, z):
        """rho, z: jets (real, lengths in the units of M) -> F, omega, G"""
        i = 1/s.M; x, y = rho*i, z*i; t = x*x
        r = [((J([v+0*CQ(1j) for v in (y+0).c])+(-a))*(J([v+0*CQ(1j) for v in (y+0).c])+(-a))+t).sqrt() for a in s.al]
        one = x*0+(CQ(1)); zj = y+CQ(0); up = [[r[n]*s.A[l][n] for n in range(4)] for l in (0, 1)]; lo = [[one*s.Ab[l][n] for n in range(4)] for l in (0, 1)]
        zero = one*0; top = [one]*4
        E = lambda sg: det([[one]+top, [one*sg]+up[0], [one*sg]+up[1], [zero]+lo[0], [zero]+lo[1]])
        Ep, Em = E(1), E(-1)
        G = det([[zero]+[r[n]+s.al[n]-zj for n in range(4)], [-one]+up[0], [-one]+up[1], [zero]+lo[0], [zero]+lo[1]])
        H = det([[zj]+top, [one*(-s.be[0])]+up[0], [one*(-s.be[1])]+up[1], [one]+lo[0], [one]+lo[1]])
        a = 2*re(Ep*cj(Em)); b = 2*re(Em*cj(Em)); F = a*b.inv()
        om = im(Em*cj(H)-cj(Em)*G)*2*a.inv()*s.M
        k0 = s.K0*np.conj(s.K0); pr = r[0]*r[1]*r[2]*r[3]; g = re(a*(pr*(2*k0)).inv())
        return F, om, g
class TS2:
    """Tomimatsu-Sato delta = 2 in prolate coordinates; p = sqrt(1-j^2), sigma = M p/2, spin j M^2"""
    def __init__(s, M, j): s.M, s.jj = Q(M), Q(j); s.pp = np.sqrt(1-s.jj**2); s.q = s.jj**2+s.pp**2/4
    def jets(s, rho, z):
        p, q, M = s.pp, s.jj, s.M; sg = M*p/2; t = rho*rho; rp, rm = ((z+sg)*(z+sg)+t).sqrt(), ((z-sg)*(z-sg)+t).sqrt()
        x = (rp+rm)*(1/(2*sg)); y = z*x.inv()*(1/sg); a = x*x-1; b = 1-y*y; X2 = x*x; Y2 = y*y; b3 = b*b*b; a2 = a*a; b2 = b*b
        A = p**4*(a2*a2)+q**4*(b2*b2)-2*p*p*q*q*(a*b*(2*a2+2*b2+3*(a*b)))
        u = p*p*(X2*X2)+q*q*(Y2*Y2)-1+2*p*(x*a); v = p*(x*(X2-Y2))+b; B = u*u+4*q*q*(Y2*(v*v))
        C = p*p*(a*(a*b-4*(X2*(X2-Y2))))-p**3*(x*(a*(2*(X2*X2-1)+(X2+3)*b)))+q*q*((1+p*x)*b3)
        d = X2-Y2; d2 = d*d; Ai = A.inv(); return A*B.inv(), 2*M*q*(b*C*Ai), A*(p**4*(d2*d2)).inv()
class Kerr:
    def __init__(s, M, j): s.M, s.jj = Q(M), Q(j); s.q = s.jj**2
    def jets(s, rho, z):
        M, a = s.M, s.jj*s.M; c = M*M-a*a; R = rho*rho+z*z+c; X = ((R+(R*R-4*c*(z*z)).sqrt())*Q("0.5")).sqrt(); y = z*X.inv(); y2 = y*y
        n = X*X-M*M+a*a*y2; ni = n.inv(); return n*((X+M)*(X+M)+a*a*y2).inv(), -2*M*a*((X+M)*(1-y2)*ni), n*(X*X-c*y2).inv()
def make(M, beta, gam, dl):
    b, g, d = map(Q, (beta, gam, dl))
    if b == 0 and d == 0: return Kerr(M, -g)
    if b == 0 and abs(d-(1-g*g)/4) < 1e-30: return TS2(M, -g)
    return Closed(M, b, g, d)
def einstein_metric(rho, z, F, om, G):
    """4 metric components as jets, coordinates (t, phi, rho, z)"""
    g = [[None]*4 for _ in range(4)]; ze = rho*0; Fi = F.inv()
    g[0][0] = -F; g[0][1] = g[1][0] = F*om; g[1][1] = rho*rho*Fi-F*om*om; g[2][2] = g[3][3] = G*Fi
    for a, b in ((0, 2), (0, 3), (1, 2), (1, 3), (2, 3)): g[a][b] = g[b][a] = ze
    return g
if __name__ == "__main__":
    """series.py against the closed forms, and the Einstein tensor of the closed forms"""
    from series import Exterior; from einstein4 import G_mixed
    x = np.array([.02, .2, .4, .6, .8, .95, .999], dtype=Q); r = np.sqrt(1-x*x); o = 0*x; R = J([r, o+1, o, o, o, o]); Z = J([x, o, o+1, o, o, o])
    for nm, par, e in (("Kerr j=0.6", ("0", "-0.6", "0"), "0.02"), ("Tomimatsu-Sato 2 j=0.6", ("0", "-0.6", "0.16"), "0.02"), ("Tomimatsu-Sato 2 j=0.6", ("0", "-0.6", "0.16"), "0.1"),
                       ("same, quadrupole 1.001 times", ("0", "-0.6", "0.16052"), "0.02"), ("family j=0.3 q=0", ("0.3", "0", "0"), "0.1"), ("family j=0.3 q=0.15", ("0.3", "0", "0.15"), "0.05")):
        F, om, G = make(Q(e), *par).jets(R, Z); S = Exterior(*par); U, w = S(Q(e), r, x)
        M = G_mixed(einstein_metric(R, Z, F, om, G)); M[1] *= r; M[:, 1] /= r
        print(f"{nm:30s} M={e}: series - closed form: U {float(abs(np.log(F.c[0])/2-U).max()):.1e}, omega {float(abs(om.c[0]-w*r*r).max()):.1e}; Einstein tensor of closed form {float(abs(M).max()):.1e} (size of e^2k - 1: {float(abs(G.c[0]-1).max()):.1e})")
