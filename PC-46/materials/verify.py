#!/usr/bin/env python3
"""verify.py -- tests of the algebraic identities in proof.md.

Run:      python3 verify.py            (Python 3.8 or later with the package mpmath; well under a minute)
Output:   one line per test.  "deviation" is the largest error found.  "control" is the error of the same
          test after one sign or factor has been changed on purpose; it has to be much larger.
Meaning:  these are tests at random points.  No step of the proof uses them.

Parts A and K use exact rational arithmetic (deviation 0 means equality of rational numbers).  Parts B to I use
multi-precision numbers.  Part J tests two inequalities, not identities, in double precision; there
"deviation" is the largest violation.
"""
import random, sys, time
from fractions import Fraction as Fr
from mpmath import mp, mpf, mpc
import mpmath as mpm

T0 = time.time()
random.seed(20)
FAILED = []


def report(ref, text, good, bad, tol, badtol):
    """ref: place in proof.md; good, bad: deviation and control."""
    ok = good <= tol and bad >= badtol
    if not ok:
        FAILED.append(ref)
    print("%-4s %-17s %-62s deviation %-9s control %s" % (
        "ok" if ok else "FAIL", ref, text, mpm.nstr(mpf(1) * num(good), 2), mpm.nstr(mpf(1) * num(bad), 2)))
    sys.stdout.flush()


def num(x):
    return mpf(x.numerator) / x.denominator if isinstance(x, Fr) else mpf(x)


# ------------------------------------------------------------------------------------------------
# Taylor polynomials in (varpi, z) about a point, truncated at total degree DEG
# ------------------------------------------------------------------------------------------------
DEG = 3


class J:
    __slots__ = ("c",)

    def __init__(s, c):
        s.c = c if isinstance(c, dict) else {(0, 0): c}

    def __add__(s, o):
        o = o if isinstance(o, J) else J(o)
        c = dict(s.c)
        for k, v in o.c.items():
            c[k] = c[k] + v if k in c else v
        return J(c)
    __radd__ = __add__

    def __neg__(s):
        return J({k: -v for k, v in s.c.items()})

    def __sub__(s, o):
        return s + (-o)

    def __rsub__(s, o):
        return -s + o

    def __mul__(s, o):
        if not isinstance(o, J):
            return J({k: v * o for k, v in s.c.items()})
        c = {}
        for (a, b), v in s.c.items():
            for (p, q), w in o.c.items():
                if a + b + p + q <= DEG:
                    k = (a + p, b + q)
                    c[k] = c[k] + v * w if k in c else v * w
        return J(c)
    __rmul__ = __mul__

    def inv(s):
        a0 = s.c[0, 0]
        d = J({k: -v / a0 for k, v in s.c.items() if k != (0, 0)})
        out = t = J(Fr(1, a0) if isinstance(a0, int) else 1 / a0)
        for _ in range(DEG):
            t = t * d
            out = out + t
        return out

    def __truediv__(s, o):
        if isinstance(o, J):
            return s * o.inv()
        return J({k: Fr(v, o) if isinstance(v, int) and isinstance(o, int) else v / o for k, v in s.c.items()})

    def __rtruediv__(s, o):
        return s.inv() * o

    def __pow__(s, n):
        if n < 0:
            return (s ** (-n)).inv()
        out = J(1)
        for _ in range(n):
            out = out * s
        return out

    def D(s, i):
        c = {}
        for (a, b), v in s.c.items():
            if i == 0 and a:
                c[a - 1, b] = a * v
            if i == 1 and b:
                c[a, b - 1] = b * v
        return J(c)

    @property
    def v(s):
        return s.c.get((0, 0), 0)


def compose(taylor, x):
    """sum taylor[n] (x-x0)^n, taylor[n] = n-th Taylor coefficient of a function at x0 = x.v"""
    d = J({k: v for k, v in x.c.items() if k != (0, 0)})
    out, t = J(taylor[0]), J(1)
    for n in range(1, DEG + 1):
        t = t * d
        if n < len(taylor):
            out = out + t * taylor[n]
    return out


def jexp(x):
    a = mpm.exp(x.v)
    return compose([a / mpm.factorial(n) for n in range(DEG + 1)], x)


def jlog(x):
    a = x.v
    return compose([mpm.log(a)] + [mpf(-1) ** (n + 1) / n / a ** n for n in range(1, DEG + 1)], x)


def jsqrt(x):
    a = x.v
    return compose([mpm.binomial(mpf(1) / 2, n) * mpm.sqrt(a) / a ** n for n in range(DEG + 1)], x)


def rnd_fr():
    return Fr(random.randint(-9, 9), random.randint(2, 7))


def rnd_jet(c0=None):
    c = {(a, b): rnd_fr() for a in range(DEG + 1) for b in range(DEG + 1 - a)}
    if c0 is not None:
        c[0, 0] = Fr(c0)
    return J(c)


def grad2(a, b):
    return a.D(0) * b.D(0) + a.D(1) * b.D(1)


def lap(a):
    return a.D(0).D(0) + a.D(1).D(1)


EPS = [[0, 1], [-1, 0]]            # epsilon_{varpi z} = 1


# ------------------------------------------------------------------------------------------------
# The reduced equations (U), (omega), (Y), (k), (psi) and Theta of Section 2
# ------------------------------------------------------------------------------------------------
class Reduced:
    """fields: jets F, om, Y, m, psi; laws: jets wA, dwA (d/dpsi), WA; k8 stands for 8 pi."""

    def __init__(s, F, om, Y, m, psi, w, dw, W, k8, es, flip=None):
        s.__dict__.update(F=F, om=om, Y=Y, m=m, psi=psi, w=w, dw=dw, W=W, k8=k8, es=es)
        s.Ginv = [[-1 / F + F * om * om / (Y * Y), F * om / (Y * Y)], [F * om / (Y * Y), F / (Y * Y)]]
        s.G = [[-F, F * om], [F * om, Y * Y / F - F * om * om]]
        s.Ui = [F.D(i) / (2 * F) for i in (0, 1)]
        s.ki = [(m.D(i) / m + F.D(i) / F) / 2 for i in (0, 1)]
        ww, wW, WW, wdw = s.ip(w, w), s.ip(w, W), s.ip(W, W), s.ip(w, dw)
        s.ww, s.WW = ww, WW
        gU2 = s.Ui[0] * s.Ui[0] + s.Ui[1] * s.Ui[1]
        lapU, lapk = s.Ui[0].D(0) + s.Ui[1].D(1), s.ki[0].D(0) + s.ki[1].D(1)
        gY = [Y.D(0), Y.D(1)]
        gom2, gpsi2 = grad2(om, om), grad2(psi, psi)
        s.gpsi2 = gpsi2
        sg = -1 if flip == "Wt" else 1
        Stt = k8 * w[0] * w[0] - k8 / 2 * es * F - sg * 2 * k8 ** 2 * W[0] * W[0] / (Y * Y)
        s.EqU = lapU + (gY[0] * s.Ui[0] + gY[1] * s.Ui[1]) / Y + F * F * gom2 / (2 * Y * Y) - m / F * Stt
        A = F * F / Y
        s.Eqom = (A * om.D(0)).D(0) + (A * om.D(1)).D(1) + 2 * k8 * m * F / Y * (
            w[0] * (w[1] + om * w[0]) - 2 * k8 * W[0] * (W[1] + om * W[0]) / (Y * Y))
        s.EqY = lap(Y) + k8 * m * Y * (ww + es) - 2 * k8 ** 2 * m * WW / Y
        s.Eqk = 2 * lapk - (2 * m / F * Stt - F * F * gom2 / (2 * Y * Y) - 2 * gU2 - lap(Y) / Y
                            - 4 * k8 ** 2 * m * WW / (Y * Y) - k8 * gpsi2 / (Y * Y) - k8 * m * es)
        s.Res = (psi.D(0) / Y).D(0) + (psi.D(1) / Y).D(1) + m * Y * wdw - 2 * k8 * m / Y * wW
        # Theta = Theta_re + i Theta_im
        re = lambda a, b: (a[1] * b[1] - a[0] * b[0]) / 4
        im = lambda a, b: -(a[1] * b[0] + a[0] * b[1]) / 4
        go, gp = [om.D(0), om.D(1)], [psi.D(0), psi.D(1)]
        s.Th = [2 * f(s.ki, gY) - d2 - 2 * Y * f(s.Ui, s.Ui) + F * F * f(go, go) / (2 * Y) + k8 * f(gp, gp) / Y
                for f, d2 in ((re, (Y.D(1).D(1) - Y.D(0).D(0)) / 4), (im, -Y.D(0).D(1) / 2))]

    def ip(s, a, b):
        return sum((s.Ginv[A][B] * a[A] * b[B] for A in (0, 1) for B in (0, 1)), J(0))


# ------------------------------------------------------------------------------------------------
# Part A.  Section 2 in exact rational arithmetic
# ------------------------------------------------------------------------------------------------
def metric4(G, Ginv, m, K):
    """K[A][i]; coordinates (t, phi, varpi, z)"""
    g = [[J(0)] * 4 for _ in range(4)]
    h = [[J(0)] * 4 for _ in range(4)]
    for A in (0, 1):
        for B in (0, 1):
            g[A][B] = G[A][B]
            h[A][B] = Ginv[A][B] + (K[A][0] * K[B][0] + K[A][1] * K[B][1]) / m
        for i in (0, 1):
            g[A][2 + i] = g[2 + i][A] = sum((G[A][B] * K[B][i] for B in (0, 1)), J(0))
            h[A][2 + i] = h[2 + i][A] = -K[A][i] / m
    for i in (0, 1):
        for l in (0, 1):
            g[2 + i][2 + l] = sum((G[A][B] * K[A][i] * K[B][l] for A in (0, 1) for B in (0, 1)),
                                  m if i == l else J(0))
            h[2 + i][2 + l] = 1 / m if i == l else J(0)
    return g, h


def pd(x, a):
    return x.D(a - 2) if a >= 2 else J(0)


def ricci(g, h):
    R4 = range(4)
    low = [[[(pd(g[d][c], b) + pd(g[d][b], c) - pd(g[b][c], d)) / 2 for c in R4] for b in R4] for d in R4]
    Gam = [[[sum((h[a][d] * low[d][b][c] for d in R4), J(0)) for c in R4] for b in R4] for a in R4]
    return [[sum((pd(Gam[a][b][c], a) - pd(Gam[a][b][a], c)
                  + sum((Gam[a][a][d] * Gam[d][b][c] - Gam[a][c][d] * Gam[d][b][a] for d in R4), J(0))
                  for a in R4), J(0)) for c in R4] for b in R4]


def frame(T, K):
    """components in the frame (d_A, e_i = d_i - K^A_i d_A)"""
    E = [[J(1), J(0), J(0), J(0)], [J(0), J(1), J(0), J(0)],
         [-K[0][0], -K[1][0], J(1), J(0)], [-K[0][1], -K[1][1], J(0), J(1)]]
    return [[sum((E[a][c] * E[b][d] * T[c][d] for c in range(4) for d in range(4)), J(0)).v
             for b in range(4)] for a in range(4)]


def part_A():
    dev = {k: Fr(0) for k in ("ginv", "AB", "Ai", "ij", "Y", "om", "U", "k", "Th", "mix", "w", "bi", "conf")}
    ctl = {k: Fr(0) for k in dev}

    def rec(k, good, bad):
        dev[k] = max(dev[k], abs(good))
        ctl[k] = max(ctl[k], abs(bad))
    for trial in range(3):
        F, Y, m, om = rnd_jet(2), rnd_jet(3), rnd_jet(5), rnd_jet()
        K = [[rnd_jet(), rnd_jet()], [rnd_jet(), rnd_jet()]]
        zero = [J(Fr(0)), J(Fr(0))]
        r = Reduced(F, om, Y, m, J(Fr(0)), zero, zero, zero, Fr(1), Fr(0))
        G, Gi = r.G, r.Ginv
        g, h = metric4(G, Gi, m, K)
        for a in range(4):
            for b in range(4):
                x = sum((g[a][c] * h[c][b] for c in range(4)), J(0)).v - (a == b)
                y_ = sum((g[a][c] * h[c][b] * (-1 if (c < 2) != (b < 2) else 1) for c in range(4)), J(0)).v - (a == b)
                rec("ginv", x, y_)
        R = frame(ricci(g, h), K)
        fu = [K[A][1].D(0) - K[A][0].D(1) for A in (0, 1)]
        fl = [G[A][0] * fu[0] + G[A][1] * fu[1] for A in (0, 1)]
        ff = fl[0] * fu[0] + fl[1] * fu[1]
        # Lemma 2.1, first formula
        YJ = [[[Y * sum((G[A][C].D(j) * Gi[C][B] for C in (0, 1)), J(0)) for B in (0, 1)] for A in (0, 1)]
              for j in (0, 1)]
        dYJ = [[YJ[0][A][B].D(0) + YJ[1][A][B].D(1) for B in (0, 1)] for A in (0, 1)]
        for A in (0, 1):
            for B in (0, 1):
                main = -sum((dYJ[A][C] * G[C][B] for C in (0, 1)), J(0)) / (2 * Y * m)
                q = fl[A] * fl[B] / (2 * m * m)
                rec("AB", R[A][B] - (main + q).v, R[A][B] - (main - q).v)
            for i in (0, 1):
                x = sum((EPS[i][l] * (Y * fl[A] / m).D(l) for l in (0, 1)), J(0)) / (2 * Y)
                rec("Ai", R[A][2 + i] - x.v, R[A][2 + i] + x.v)
        l_ = [Y.D(i) / Y for i in (0, 1)]
        q_ = [r.ki[i] - r.Ui[i] for i in (0, 1)]
        for i in (0, 1):
            for n in (0, 1):
                def rhs(c):
                    Q = (Y.D(i).D(n) / Y - l_[i] * r.Ui[n] - l_[n] * r.Ui[i] + 2 * r.Ui[i] * r.Ui[n]
                         - F * F * om.D(i) * om.D(n) / (2 * Y * Y))
                    x = -Q + l_[i] * q_[n] + l_[n] * q_[i]
                    if i == n:
                        x = x - (q_[0].D(0) + q_[1].D(1) + l_[0] * q_[0] + l_[1] * q_[1] + ff / (c * m))
                    return x.v
                rec("ij", R[2 + i][2 + n] - rhs(2), R[2 + i][2 + n] - rhs(-2) if i == n else 1)

        # fluid ansatz; 8 pi is replaced by a random rational number, which the identities allow
        k8, es = Fr(random.randint(3, 9), 4), Fr(random.randint(2, 9), 5)
        psi = rnd_jet()
        ca, cb = [rnd_fr() for _ in range(3)], [Fr(0)] + [rnd_fr() + 10 for _ in range(2)]
        pol = lambda c, x: sum((ck * x ** n for n, ck in enumerate(c)), J(Fr(0)))
        dpol = lambda c: [n * ck for n, ck in enumerate(c)][1:]
        ipol = lambda c: [Fr(0)] + [ck / (n + 1) for n, ck in enumerate(c)]
        w = [pol(ca, psi), pol(cb, psi)]
        dw = [pol(dpol(ca), psi), pol(dpol(cb), psi)]
        W = [pol(ipol(ca), psi), pol(ipol(cb), psi)]
        r = Reduced(F, om, Y, m, psi, w, dw, W, k8, es)
        bad = Reduced(F, om, Y, m, psi, w, dw, W, k8, es, flip="Wt")
        fl = [2 * k8 * m / Y * W[A] for A in (0, 1)]                       # (2.6)
        fu = [Gi[A][0] * fl[0] + Gi[A][1] * fl[1] for A in (0, 1)]
        K = []
        for A in (0, 1):
            K1 = rnd_jet()
            d = fu[A] + K1.D(1)
            K.append([K1, J(dict([((0, b), rnd_fr()) for b in range(DEG + 1)]
                                 + [((a + 1, b), v / (a + 1)) for (a, b), v in d.c.items() if a + b < DEG]))])
        g, h = metric4(G, Gi, m, K)
        vi = [psi.D(1) / Y, -psi.D(0) / Y]
        wc = [w[0], w[1]] + [w[0] * K[0][i] + w[1] * K[1][i] + vi[i] for i in (0, 1)]
        Ric = ricci(g, h)
        E = frame([[Ric[a][b] - k8 * wc[a] * wc[b] - k8 / 2 * es * g[a][b] for b in range(4)] for a in range(4)], K)
        Gv = [[Gi[a][b].v for b in (0, 1)] for a in (0, 1)]
        tr = sum(E[A][B] * Gv[A][B] for A in (0, 1) for B in (0, 1))
        rec("Y", tr + (r.EqY / (Y * m)).v, tr - (r.EqY / (Y * m)).v)
        mixed = [sum(E[0][B] * Gv[B][C] for B in (0, 1)) for C in (0, 1)]
        rec("om", mixed[1] + (r.Eqom / (2 * Y * m)).v, mixed[1] + (bad.Eqom / (Y * m)).v)
        rec("U", mixed[0] - om.v * mixed[1] + (r.EqU / m).v, mixed[0] - om.v * mixed[1] + (bad.EqU / m).v)
        trh = E[2][2] + E[3][3]
        rec("k", trh + r.Eqk.v - 2 * r.EqU.v, trh + bad.Eqk.v - 2 * r.EqU.v)
        rec("Th", Y.v * (E[3][3] - E[2][2]) / 4 - r.Th[0].v, Y.v * (E[3][3] - E[2][2]) / 4 + r.Th[0].v)
        rec("Th", -Y.v * E[2][3] / 2 - r.Th[1].v, -Y.v * E[2][3] / 2 + r.Th[1].v)
        for A in (0, 1):
            for i in (0, 1):
                rec("mix", E[A][2 + i], E[A][2 + i] + k8 * (w[A] * vi[i]).v)
        # (2.9)
        wu = [sum((h[a][b] * wc[b] for b in range(4)), J(0)) for a in range(4)]
        dwc = [[pd(wc[b], a) - pd(wc[a], b) for b in range(4)] for a in range(4)]
        for i in (0, 1):
            e_i = [-K[0][i], -K[1][i], J(1 - i), J(i)]
            lhs = sum((wu[a] * dwc[a][b] * e_i[b] for a in range(4) for b in range(4)), J(0)).v
            rhs = (-psi.D(i) * r.Res / (m * Y)).v
            rec("w", lhs - rhs, lhs + rhs)
        # (2.11), the identity without use of the equations
        dz = lambda f: (f.D(1) / 2, -f.D(0) / 2)
        cm = lambda a, b: (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
        lhs = ((r.Th[0].D(1) - r.Th[1].D(0)) / 2, (r.Th[0].D(0) + r.Th[1].D(1)) / 2)   # d_{zeta bar}
        kz, Uz = (r.ki[1] / 2, -r.ki[0] / 2), (r.Ui[1] / 2, -r.Ui[0] / 2)
        for part in (0, 1):
            def rh(c):
                return ((c * k8 / 2 * dz(psi)[part] * r.Res + dz(Y)[part] / 4 * (r.Eqk - r.EqY / Y)
                         + kz[part] / 2 * r.EqY - dz(r.EqY)[part] / 4 - Y * Uz[part] * r.EqU
                         + dz(om)[part] / 4 * r.Eqom)).v
            rec("bi", lhs[part].v - rh(1), lhs[part].v - rh(-1))
        # (2.10): Phi(zeta) = zeta_0 + a1 d + a2 d^2 + a3 d^3 with complex rational coefficients
        a_ = [(rnd_fr() + 2, rnd_fr() + 5), (rnd_fr(), rnd_fr()), (rnd_fr(), rnd_fr())]
        d = (J({(0, 1): Fr(1)}), J({(1, 0): Fr(1)}))
        P, dP, pw = (J(Fr(0)), J(Fr(0))), (J(Fr(0)), J(Fr(0))), (J(Fr(1)), J(Fr(0)))
        for n, a in enumerate(a_):
            t = cm((J(a[0]), J(a[1])), pw)
            dP = (dP[0] + (n + 1) * t[0], dP[1] + (n + 1) * t[1])
            pw = cm(pw, d)
            t = cm((J(a[0]), J(a[1])), pw)
            P = (P[0] + t[0], P[1] + t[1])
        sub = lambda f: sum((v * P[1] ** a * P[0] ** b for (a, b), v in f.c.items()), J(Fr(0)))
        n2 = dP[0] * dP[0] + dP[1] * dP[1]
        r2 = Reduced(sub(F), sub(om), sub(Y), n2 * sub(m), sub(psi), [sub(x) for x in w], [sub(x) for x in dw],
                     [sub(x) for x in W], k8, es)
        j2 = n2.v
        for nm in ("EqU", "Eqom", "EqY", "Eqk", "Res"):
            rec("conf", getattr(r2, nm).v - j2 * getattr(r, nm).v, getattr(r2, nm).v - getattr(r, nm).v)
        q2 = cm(dP, dP)
        T2 = cm(q2, tuple(J(t.v) for t in r.Th))
        rec("conf", r2.Th[0].v - T2[0].v, r2.Th[0].v - r.Th[0].v)
        rec("conf", r2.Th[1].v - T2[1].v, r2.Th[1].v - r.Th[1].v)
    text = {"ginv": ("(2.2)", "inverse metric; control: sign of K^A_i in it"), "AB": ("Lemma 2.1", "R_AB; control: sign of f_A f_B"),
            "Ai": ("Lemma 2.1", "R(d_A, e_i); control: sign"),
            "ij": ("Lemma 2.1", "R(e_i, e_j); control: sign of f_A f^A"),
            "Y": ("Prop. 2.2", "trace of E_AB = -(Y)/(Ym)"), "om": ("Prop. 2.2", "E_t^phi = -(omega)/(2Ym)"),
            "U": ("Prop. 2.2", "E_t^t - omega E_t^phi = -(U)/m; control: sign of W_t^2"),
            "k": ("Prop. 2.2", "E_ii = -(k) + 2(U)"), "Th": ("(2.7)", "Theta = Y E(d_zeta, d_zeta)"),
            "mix": ("(2.6)", "mixed components vanish"), "w": ("(2.9)", "w^a (dw)_ab = -(mY)^-1 d_i psi Res"),
            "bi": ("(2.11)", "derivative of Theta, no equation used"),
            "conf": ("(2.10)", "conformal covariance of the five equations and Theta")}
    for k in text:
        report(text[k][0], text[k][1], dev[k], ctl[k], 0, Fr(1, 10 ** 6))


# ------------------------------------------------------------------------------------------------
# Part B.  Kerr in Weyl, Boyer-Lindquist and Kerr-Schild form; the jump relation (3.3)
# ------------------------------------------------------------------------------------------------
def point_jets(x0, z0):
    return J({(0, 0): mpf(x0), (1, 0): mpf(1)}), J({(0, 0): mpf(z0), (0, 1): mpf(1)})


def kerr(Yw, zw, M, a):
    """(3.1): F_K, omega_K / Y_W^2, e^{2 k_K} as jets"""
    c2 = M * M - a * a
    R2 = Yw * Yw + zw * zw
    X2 = (R2 + c2 + jsqrt((R2 + c2) ** 2 - 4 * c2 * zw * zw)) / 2
    X = jsqrt(X2)
    y2 = zw * zw / X2
    N = X2 - M * M + a * a * y2
    return N / ((X + M) ** 2 + a * a * y2), -2 * M * a * (X + M) / ((X2 - c2) * N), N / (X2 - c2 * y2)


def part_B():
    mp.dps = 40
    zero = [J(mpf(0)), J(mpf(0))]
    dv = cv = de = ce = ds = cs = dj = cj = mpf(0)
    for (M, a) in ((mpf("0.05"), mpf("0.03")), (mpf("0.05"), mpf("-0.045")), (mpf("0.03"), mpf("0.049"))):
        for _ in range(3):
            x0, z0 = mpf(random.uniform(0.3, 1.2)), mpf(random.uniform(-1, 1))
            Y, z = point_jets(x0, z0)
            F, o, e2k = kerr(Y, z, M, a)
            om = Y * Y * o
            for flip in (1, -1):
                r = Reduced(F, om * (1 if flip == 1 else 2), Y, e2k / F, J(mpf(0)), zero, zero, zero, 8 * mp.pi, 0)
                x = max(abs(t.v) for t in (r.EqU, r.Eqom, r.EqY, r.Eqk, r.Th[0], r.Th[1]))
                if flip == 1:
                    dv = max(dv, x)
                else:
                    cv = max(cv, x)
            # Boyer-Lindquist line element
            X = mpm.sqrt((Y * Y + z * z).v / 2 + (M * M - a * a) / 2 + mpm.sqrt(
                ((Y * Y + z * z).v + M * M - a * a) ** 2 - 4 * (M * M - a * a) * z0 ** 2) / 2)
            rB, ct = X + M, z0 / X
            s2, Sg, Dl = 1 - ct ** 2, rB ** 2 + a * a * ct ** 2, rB ** 2 - 2 * M * rB + a * a
            gBL = [[-(1 - 2 * M * rB / Sg), -2 * M * a * rB * s2 / Sg],
                   [-2 * M * a * rB * s2 / Sg, (rB ** 2 + a * a + 2 * M * rB * a * a * s2 / Sg) * s2]]
            G = [[-F.v, (F * om).v], [(F * om).v, (Y * Y / F - F * om * om).v]]
            de = max([de] + [abs(G[A][B] - gBL[A][B]) for A in (0, 1) for B in (0, 1)])
            ce = max(ce, abs(G[0][1] + gBL[0][1]))
            # Y_W = sqrt(Dl) sin, z_W = (rB - M) cos : m (dY^2 + dz^2) = Sg dr^2/Dl + Sg dth^2
            st = mpm.sqrt(s2)
            Jac = [[(rB - M) / mpm.sqrt(Dl) * st, mpm.sqrt(Dl) * ct], [ct, -(rB - M) * st]]
            mv = (e2k / F).v
            hh = [[mv * sum(Jac[c][p] * Jac[c][q] for c in (0, 1)) for q in (0, 1)] for p in (0, 1)]
            de = max(de, abs(hh[0][0] - Sg / Dl), abs(hh[1][1] - Sg), abs(hh[0][1]))
            # Kerr-Schild form (13.2), pulled back to (t, phi, rB, th)
            ph = mpf(random.uniform(0, 6))
            for sgn in (1, -1):
                e_ = (rB + sgn * 1j * a) * mpm.expj(ph) * st
                X1, X2, X3 = e_.real, e_.imag, rB * ct
                dZ = [0, 1j * e_, e_ / (rB + sgn * 1j * a) + 1j * a / Dl * e_, e_ / st * ct]
                dT = [1, 0, 2 * M * rB / Dl, 0]
                d3 = [0, 0, ct, -rB * st]
                H = 2 * M * rB ** 3 / (rB ** 4 + a * a * X3 ** 2)
                l = [dT[i] + ((rB * X1 + a * X2) * mpf(mpc(dZ[i]).real) + (rB * X2 - a * X1) * mpf(mpc(dZ[i]).imag))
                     / (rB ** 2 + a * a) + X3 * d3[i] / rB for i in range(4)]
                g = [[-dT[i] * dT[n] + (mpc(dZ[i]) * mpm.conj(dZ[n])).real + d3[i] * d3[n] + H * l[i] * l[n]
                      for n in range(4)] for i in range(4)]
                ref = [[0] * 4 for _ in range(4)]
                for A in (0, 1):
                    for B in (0, 1):
                        ref[A][B] = gBL[A][B]
                ref[2][2], ref[3][3] = Sg / Dl, Sg
                x = max(abs(g[i][n] - ref[i][n]) for i in range(4) for n in range(4))
                if sgn == 1:
                    ds = max(ds, x)
                else:
                    cs = max(cs, x)
    report("(3.1)", "Kerr fields solve Section 2 with w = 0; control: 2 omega_K", dv, cv, mpf(10) ** -30, 1e-3)
    report("(3.1)", "Weyl form = Boyer-Lindquist form; control: sign of omega", de, ce, mpf(10) ** -30, 1e-3)
    report("(13.2)", "Kerr-Schild form = Boyer-Lindquist form; control: r - ia", ds, cs, mpf(10) ** -30, 1e-4)
    # (3.3): at a point of r = 1 give Y the jump 8 pi psi_r^2/Y of the second r-derivative and k the jump nu
    for _ in range(4):
        th = mpf(random.uniform(0.3, 2.8))
        x, z = point_jets(mpm.sin(th), mpm.cos(th))
        rm1 = jsqrt(x * x + z * z) - 1
        M, a, nu, pr = mpf("0.04"), mpf("0.03"), mpf(random.uniform(0.2, 1)), mpf(random.uniform(0.3, 1))
        zc, zb = z + 1j * x, z - 1j * x
        ft = lambda q: q + (q ** 3 - q.inv()) / 50
        Y, zw = (ft(zc) - ft(zb)) / 2j, (ft(zc) + ft(zb)) / 2
        fp2 = (1 + (3 * zc ** 2 + zc ** -2) / 50) * (1 + (3 * zb ** 2 + zb ** -2) / 50)
        F, o, e2k = kerr(Y, zw, M, a)
        for c in (1, -1):
            Yin = Y + rm1 * rm1 * (4 * c * mp.pi * pr ** 2 / Y.v)
            r = Reduced(F, Y * Y * o, Yin, e2k * fp2 / F * jexp(2 * nu * rm1), rm1 * pr, zero, zero, zero, 8 * mp.pi, 0)
            zeta = mpm.expj(th)
            want = nu * (Y.D(1).v - 1j * Y.D(0).v) / 2 / zeta
            dd = abs(r.Th[0].v + 1j * r.Th[1].v - want)
            if c == 1:
                dj = max(dj, dd)
            else:
                cj = max(cj, dd)
    report("(3.3)", "Theta on S = nu d_zeta Y / zeta; control: sign of the jump of Y''", dj, cj, mpf(10) ** -30, 1e-2)


# ------------------------------------------------------------------------------------------------
# States: polynomials in (zeta, zeta bar) with mpf coefficients
# ------------------------------------------------------------------------------------------------
class Pol:
    def __init__(s, c):
        s.c = {k: v for k, v in c.items() if v != 0}

    def __add__(s, o):
        o = o if isinstance(o, Pol) else Pol({(0, 0): mpf(o)})
        c = dict(s.c)
        for k, v in o.c.items():
            c[k] = c.get(k, 0) + v
        return Pol(c)
    __radd__ = __add__

    def __mul__(s, o):
        if not isinstance(o, Pol):
            return Pol({k: v * o for k, v in s.c.items()})
        c = {}
        for (a, b), v in s.c.items():
            for (p, q), w in o.c.items():
                c[a + p, b + q] = c.get((a + p, b + q), 0) + v * w
        return Pol(c)
    __rmul__ = __mul__

    def __sub__(s, o):
        return s + o * mpf(-1)

    def at(s, zc, zb):
        pw = {}

        def P(x, n, tag):
            if (tag, n) not in pw:
                pw[tag, n] = x ** n
            return pw[tag, n]
        return sum((v * P(zc, a, 0) * P(zb, b, 1) for (a, b), v in s.c.items()), 0 * zc)

    def lie(s, h):
        """(h(zeta) d_zeta + h(zeta bar) d_zeta bar) s,  h = {odd power: coefficient}"""
        c = {}
        for (a, b), v in s.c.items():
            for n, hn in h.items():
                if a:
                    c[a - 1 + n, b] = c.get((a - 1 + n, b), 0) + a * v * hn
                if b:
                    c[a, b - 1 + n] = c.get((a, b - 1 + n), 0) + b * v * hn
        return Pol(c)


ZC, ZB = Pol({(1, 0): mpf(1)}), Pol({(0, 1): mpf(1)})
RHO, YY = ZC * ZB, (ZC - ZB) * (ZC - ZB) * mpf(-0.25)
ONE = Pol({(0, 0): mpf(1)})


def im_over(h):
    """Im h / varpi = (h(zeta)-h(zeta bar))/(zeta-zeta bar) as a polynomial"""
    c = {}
    for n, hn in h.items():
        for i in range(n):
            c[i, n - 1 - i] = c.get((i, n - 1 - i), 0) + hn
    return Pol(c)


def rnd_pol(deg=2):
    out = ONE * 0
    for i in range(deg + 1):
        for n in range(deg + 1 - i):
            t = ONE * mpf(random.uniform(-1, 1))
            for _ in range(i):
                t = t * RHO
            for _ in range(n):
                t = t * YY
            out = out + t
    return out


def on_S(p):
    """Laurent coefficients in zeta of p on zeta bar = 1/zeta, and of r d_r p"""
    v, d = {}, {}
    for (a, b), c in p.c.items():
        v[a - b] = v.get(a - b, 0) + c
        d[a - b] = d.get(a - b, 0) + (a + b) * c
    return v, d


def ph_of(P0, P1):
    """Laurent coefficients c_k of the odd function g holomorphic near S with
    2i Im g = sum P0_k zeta^k and 2i r d_r Im g = sum P1_k zeta^k on S; the real part vanishes at theta = pi/2"""
    out = {}
    for k in set(P0) | set(P1):
        if k > 0:
            s_, d_ = P1.get(k, 0) / k, P0.get(k, 0)
            out[k], out[-k] = (s_ + d_) / 2, (s_ - d_) / 2
    return out


class State:
    """chi, al, b, ka, u: Pol; X: Pol evaluated on S; L, B: lists of coefficients (from power 1); tau"""

    def __init__(s, chi, al, b, ka, u, X, L, B, tau, mu, j):
        s.__dict__.update(chi=chi, al=al, b=b, ka=ka, u=u, X=X, L=L, B=B, tau=tau, mu=mu, j=j)
        e = s.e = mu ** 2
        s.sig = 1 - 16 * e / 5
        s.es = 3 * e / (4 * mp.pi) * s.sig
        s.c0 = mpm.sqrt(3 * e / (4 * mp.pi)) * e
        s.th = mpm.exp(-2 * e) * (1 + e ** 3 * tau)
        s.U = (RHO + -3) * (e / 2) + (RHO * mpf(18) + RHO * RHO * -9 + -9) * (e ** 2 / 20) + u * e ** 3
        s.beta1 = RHO * mpf(0.75) + RHO * RHO * mpf(-0.25)
        s.R = ONE + (s.beta1 + b) * e ** 2
        s.k = (s.beta1 + ka) * e ** 2
        s.om = YY * al * e ** 2
        s.s_ = YY * chi
        v, d = on_S((ZC - ZB) * b)
        s.phc = ph_of(v, d)
        s.fc = {k: e ** 2 * c for k, c in s.phc.items()}
        s.fc[1] = s.fc.get(1, 0) + 1 + e ** 2 * mpf(0.75)
        s.fc[-1] = s.fc.get(-1, 0) + e ** 2 / 4

    def law(s, c, sj, n):
        """jet of the n-th derivative of sum c_i x^i at x = sj, i from 1"""
        return sum((ci * mpm.ff(i, n) * sj ** (i - n) for i, ci in enumerate(c, 1) if i >= n), 0 * sj)

    def q(s, x):
        return mpm.sqrt(s.th + 2 * s.e ** 2 * sum(c * x ** i for i, c in enumerate(s.B, 1)))

    def jets(s, x, z):
        zc, zb = z + 1j * x, z - 1j * x
        re = lambda p: J({k: mpm.re(v) for k, v in p.at(zc, zb).c.items()})
        U, om, R, k, sj = re(s.U), re(s.om), re(s.R), re(s.k), re(s.s_)
        F = jexp(2 * U)
        m = jexp(2 * k) / F
        L, dL = s.law(s.L, sj, 0), s.law(s.L, sj, 1)
        B, dB = s.law(s.B, sj, 0), s.law(s.B, sj, 1)
        q = jsqrt(s.th + 2 * s.e ** 2 * B)
        c0, ses = s.c0, mpm.sqrt(s.es)
        # integral of q as a jet: value by quadrature, derivatives from q
        s0 = sj.v
        tq = [s.q(s0)]
        g = mpm.taylor(s.q, s0, DEG - 1)
        Iq = compose([mpm.quad(s.q, [0, s0])] + [g[n] / (n + 1) for n in range(DEG)], sj)
        w = [-ses * q, c0 * L]
        dw = [-ses * s.e ** 2 * dB / q / c0, dL]
        W = [-c0 * ses * Iq, c0 ** 2 * s.law([0] + [c / (i + 1) for i, c in enumerate(s.L, 1)], sj, 0)]
        red = Reduced(F, om, x * R, m, c0 * sj, w, dw, W, 8 * mp.pi, s.es)
        red.__dict__.update(U=U, R=R, kj=k, s=sj, L=L, dL=dL, B=B, dB=dB, q=q, Iq=Iq)
        return red

    def F15(s, x, z, r=None):
        """F_1..F_5 from the definition (4.3)"""
        r = r or s.jets(x, z)
        e, R = s.e, r.R
        return [R * r.Res / (s.c0 * x), R * r.Eqom / (e ** 2 * r.F ** 2 * x), r.EqY / (e ** 2 * x),
                (r.Eqk - r.EqY / r.Y) / e ** 2, r.EqU / e ** 3]

    def p(s, r):
        return -(r.ww + r.gpsi2 / (r.m * r.Y * r.Y) + s.es) / 2

    def bracket(s, x, z, fc=None):
        """[U], [omega]/y, [k], [Y] as jets near a point of S"""
        fc = fc or s.fc
        zc, zb = z + 1j * x, z - 1j * x
        ev = lambda c, q: sum((v * q ** k for k, v in c.items()), 0 * q)
        df = {k - 1: k * v for k, v in fc.items()}
        f1, f2 = ev(fc, zc), ev(fc, zb)
        Yw, zw = (f1 - f2) / 2j, (f1 + f2) / 2
        FK, oK, e2k = kerr(Yw, zw, s.e, s.j * s.e)
        g = lambda p: p.at(zc, zb)
        y = x * x
        return [g(s.U) - jlog(FK) / 2, g(s.al) * s.e ** 2 - Yw * Yw * oK / y,
                g(s.k) - jlog(e2k) / 2 - (jlog(ev(df, zc)) + jlog(ev(df, zb))) / 2, x * g(s.R) - Yw]

    def bdry(s, th):
        """F_7 .. F_12 at the point theta of S from the definition (4.8), and F_13"""
        x, z = point_jets(mpm.sin(th), mpm.cos(th))
        rdr = lambda f: (x * f.D(0) + z * f.D(1)).v
        U, o, k, _ = s.bracket(x, z)
        e = s.e
        zc, zb = z + 1j * x, z - 1j * x
        ev = lambda p: p.at(zc, zb)
        y, F = (x * x).v, mpm.exp(2 * ev(s.U).v)
        mm = mpm.exp(2 * ev(s.k).v) / F
        R, al, X = ev(s.R).v, ev(s.al).v, ev(s.X).v
        F12 = s.sig / e ** 3 * (s.th / F - 1 - e ** 4 * F * y * al ** 2 * s.th / R ** 2) - y * X ** 2 / (mm * R ** 2)
        return [k.v / e ** 2, o.v / e ** 2, rdr(o) / e ** 2, U.v / e ** 3, rdr(U) / e ** 3, F12,
                rdr(ev(s.chi)) - s.mu * X]


def generic_state(mu, j, chi_zero_on_S=False):
    chi = rnd_pol(1)
    if chi_zero_on_S:
        chi = (ONE - RHO) * chi
    return State(chi, rnd_pol(1), rnd_pol(1), rnd_pol(1), rnd_pol(1), rnd_pol(1),
                 [mpf("1.3"), mpf("0.7"), mpf("-0.4")], [mpf("0.9"), mpf("0.6"), mpf("0.2")], mpf("0.37"), mu, j)


LAP = lambda n, f, x: lap(f) + (n - 2) * f.D(0) / x


# ------------------------------------------------------------------------------------------------
# Part C.  Section 4: scaling, limits, boundary conditions
# ------------------------------------------------------------------------------------------------
def part_C():
    mp.dps = 50
    j = mpf("0.8")
    pi = mp.pi
    d44 = c44 = dw_ = cw_ = d131 = c131 = mpf(0)
    lim, lim_bad, blim, blim_bad = [], mpf(0), [], mpf(0)
    save = random.getstate()
    for mu in (mpf("0.1"), mpf("1e-3"), mpf("1e-4")):
        random.setstate(save)
        st = generic_state(mu, j)
        e = st.e
        worst = bad = mpf(0)
        for _ in range(2):
            r_, th = random.uniform(0.3, 0.95), random.uniform(0.4, 2.7)
            x, z = point_jets(r_ * mpm.sin(th), r_ * mpm.cos(th))
            r = st.jets(x, z)
            FF = [t.v for t in st.F15(x, z, r)]
            zc, zb = z + 1j * x, z - 1j * x
            re = lambda p: J({k: mpm.re(v) for k, v in p.at(zc, zb).c.items()})
            chi, al, b, ka, u = map(re, (st.chi, st.al, st.b, st.ka, st.u))
            y, R, F, m, Y, s_ = x * x, r.R, r.F, r.m, r.Y, r.s
            fl = lambda f: f.D(0) / x
            lnR = jlog(R)
            g = 4 * r.U - lnR
            w, W = r.w, r.W
            om = r.om
            Stt = 8 * pi * w[0] ** 2 - 4 * pi * st.es * F - 128 * pi ** 2 * W[0] ** 2 / Y ** 2
            wdw, wW = r.ip(w, r.dw), r.ip(w, W)
            # (4.4)
            if mu == mpf("0.1"):
                G = [LAP(5, chi, x) - grad2(chi, lnR) - 2 * chi * fl(lnR)
                     + (m * y * R ** 2 * wdw - 16 * pi * m * wW) / (st.c0 * y),
                     LAP(5, al, x) + grad2(al, g) + 2 * al * fl(g) + 16 * pi * m / (e ** 2 * F * y) * (
                         w[0] * (w[1] + om * w[0]) - 16 * pi * W[0] * (W[1] + om * W[0]) / Y ** 2),
                     (LAP(4, R, x) + 8 * pi * m * R * (r.ww + st.es) - 128 * pi ** 2 * m * r.WW / (y * R)) / e ** 2,
                     (2 * lap(r.kj) - 2 * m / F * Stt + F ** 2 * grad2(om, om) / (2 * Y ** 2) + 2 * grad2(r.U, r.U)
                      + 8 * pi * r.gpsi2 / Y ** 2 - 8 * pi * m * r.ww + 384 * pi ** 2 * m * r.WW / Y ** 2) / e ** 2,
                     (LAP(3, r.U, x) + grad2(lnR, r.U) + F ** 2 * grad2(om, om) / (2 * Y ** 2) - m / F * Stt) / e ** 3]
                d44 = max([d44] + [abs(a - t.v) for a, t in zip(FF, G)])
                c44 = max(c44, abs(FF[3] - (G[3] - 16 * pi * m * r.ww / e ** 2).v))
                # the four products used in the proof of Lemma 4.1
                s0, q = s_.v, r.q.v
                L1, I1 = r.L.v / s0, r.Iq.v / s0
                I2 = r.W[1].v / st.c0 ** 2 / s0 ** 2
                Fv, Rv, yv, al_, ch, se = F.v, R.v, y.v, al.v, chi.v, mpm.sqrt(st.es)
                a0 = 1 / Fv - e ** 4 * Fv * yv * al_ ** 2 / Rv ** 2
                D1 = -st.es * q ** 2 * a0 - 2 * e ** 2 * Fv * al_ / Rv ** 2 * st.c0 * se * q * yv * ch * L1 \
                    + Fv / Rv ** 2 * st.c0 ** 2 * yv * ch ** 2 * L1 ** 2
                D2 = -a0 * st.sig * r.dB.v - e * mpm.sqrt(st.sig) * Fv * al_ / Rv ** 2 * (
                    q * r.dL.v + e ** 2 * r.L.v * r.dB.v / q) + Fv / Rv ** 2 * ch * L1 * r.dL.v
                D3 = lambda c: (c * a0 * st.es * q * ch * I1 - e ** 2 * Fv * al_ / Rv ** 2 * st.c0 * se * yv * ch ** 2
                                * (q * I2 + L1 * I1) + Fv / Rv ** 2 * st.c0 ** 2 * yv * ch ** 3 * L1 * I2)
                D4 = -st.c0 * se * q * ch * L1 / e ** 2 + st.es * q ** 2 * al_
                D5 = -st.c0 * se * ch * I1 * (st.c0 ** 2 * ch ** 2 * I2 - e ** 2 * al_ * st.c0 * se * ch * I1) \
                    * yv / (e ** 2 * Rv ** 2)
                have = [r.ww.v, wdw.v / st.c0, (wW / y).v / st.c0, (w[0] * (w[1] + om * w[0]) / y).v / e ** 2,
                        (W[0] * (W[1] + om * W[0]) / (y * Y ** 2)).v / e ** 2]
                for a, t in zip(have, [D1, D2, D3(-1), D4, D5]):
                    dw_ = max(dw_, abs(a - t) / st.es)
                cw_ = max(cw_, abs(have[2] - D3(1)) / st.es)
                # (13.1)
                for sg in (1, -1):
                    chf = fl(chi).v
                    gc2 = grad2(chi, chi).v
                    P = q ** 2 / Fv - 1 - e ** 4 * Fv * yv * al_ ** 2 * q ** 2 / Rv ** 2 \
                        + sg * 2 * e ** 3 / mpm.sqrt(st.sig) * Fv * al_ * q * yv * ch * L1 / Rv ** 2 \
                        - e ** 2 / (st.sig * Rv ** 2) * (Fv * yv * ch ** 2 * L1 ** 2
                                                         + (yv * gc2 + 4 * yv * ch * chf + 4 * ch ** 2) / m.v)
                    x_ = abs(P - 2 * st.p(r).v / st.es)
                    if sg == 1:
                        d131 = max(d131, x_)
                    else:
                        c131 = max(c131, x_)
            # limits (4.5)
            rho = (x * x + z * z).v
            rdb = (x * b.D(0) + z * b.D(1)).v
            g0 = -mpf(27) / 5 - mpf(117) / 5 * rho + mpf(181) / 10 * rho ** 2
            lims = [(LAP(5, chi, x).v + (r.L * r.dL / y).v - r.dB.v), LAP(5, al, x).v - 12 * (r.L / y).v,
                    LAP(4, b, x).v, 2 * lap(ka).v, LAP(3, u, x).v - 6 * ka.v - 12 * r.B.v + rdb - g0]
            worst = max([worst] + [abs(a - t) for a, t in zip(FF, lims)])
            bad = max(bad, abs(FF[4] - lims[4] - 2 * g0))
        lim.append(worst)
        lim_bad = bad
        # boundary limits (4.9)
        worst = mpf(0)
        for th in (mpf("0.7"), mpf("1.1"), mpf("2.2")):
            x, z = mpm.sin(th), mpm.cos(th)
            zc = mpc(z, x)
            B_ = st.bdry(th)
            ev = lambda p: p.at(zc, 1 / zc).real
            drv = lambda p: sum((a + b) * v * zc ** (a - b) for (a, b), v in p.c.items()).real
            ph = sum(c * zc ** k for k, c in st.phc.items())
            dph = sum(k * c * zc ** (k - 1) for k, c in st.phc.items())
            zph = (ph / zc).real                                    # Re(zeta bar ph) on S
            # d_r( r^-3 Re(zeta bar ph) ) on S:  -3 Re + Re(zeta bar ph)' = -3 zph + zph + Re ph'
            dzph = -3 * zph + zph + dph.real
            P2 = (3 * z ** 2 - 1) / 2
            L_ = [ev(st.ka) - dph.real, ev(st.al) + 2 * j, drv(st.al) - 6 * j,
                  ev(st.u) - zph - (mpf(2) / 3 - j ** 2 / 2 + mpf(3) / 2 * j ** 2 * z ** 2),
                  drv(st.u) - dzph + 3 * j ** 2 * P2 + mpf(1) / 2,
                  st.tau - 2 * ev(st.u) - x ** 2 * ev(st.X) ** 2, drv(st.chi)]
            worst = max([worst] + [abs(a - t) for a, t in zip(B_, L_)])
            blim_bad = max(blim_bad, abs(B_[2] - L_[2] - 12 * j)) if mu == mpf("1e-4") else mpf(0)
        blim.append(worst)
    report("(4.4)", "scaled equations = definition (4.3), mu = 0.1", d44, c44, mpf(10) ** -30, 1e-3)
    report("Lemma 4.1", "products <w,w>, <w,w'>, <w,W>, ...; control: other sign of eps_s q chi I_1", dw_, cw_,
           mpf(10) ** -30, 1e-3)
    report("(13.1)", "pressure formula = (2.5); control: sign of the omega term", d131, c131, mpf(10) ** -30, 1e-9)
    print("     (4.5) distance to the limit at mu = 1e-3, 1e-4:", mpm.nstr(lim[1], 3), mpm.nstr(lim[2], 3),
          "   (4.9):", mpm.nstr(blim[1], 3), mpm.nstr(blim[2], 3))
    report("(4.5)", "interior limits, difference O(mu^2)", abs(lim[1] / lim[2] / 100 - 1), lim_bad, 1e-2, 1e-1)
    report("(4.9)", "boundary limits, difference O(mu); control: sign of 6j", blim[2], blim_bad, 1e-2, 1)


# ------------------------------------------------------------------------------------------------
# Part D.  Section 5: the explicit solution
# ------------------------------------------------------------------------------------------------
def j_l(l, x):
    return mpm.sqrt(mp.pi / (2 * x)) * mpm.besselj(l + mpf(1) / 2, x)


def part_D():
    mp.dps = 40
    lam = mpm.findroot(lambda x: j_l(2, x), 5.76)
    j = mpf("0.7")
    A = 5 * j / (2 * lam)
    J1 = j_l(1, lam)
    # G = 1 - j_1(lam r)/(r j_1(lam)) as a power series in rho
    N = 45
    g = [-(lam / J1) * mpf(-1) ** n * lam ** (2 * n) / (mpf(2) ** n * mpm.factorial(n) * mpm.fac2(2 * n + 3))
         for n in range(N)]
    g[0] += 1
    pv = lambda c, x: mpm.polyval(c[::-1], x)
    dc = lambda c: [n * c[n] for n in range(1, len(c))]
    G = lambda x: pv(g, x)
    I = lambda f: mpm.quad(f, [0, mpf(1) / 2, 1])
    d = max(abs(G(1)), abs(pv(dc(g), 1)), abs(I(lambda r: G(r * r) * r ** 4) - mpf(1) / 5),
            abs(I(lambda r: G(r * r) * r ** 6) - (mpf(1) / 7 - 2 / lam ** 2)))
    report("Lemma 5.1", "G(1) = G'(1) = 0, two moments; control: 1/7 - 1/lambda^2", d, 1 / lam ** 2, mpf(10) ** -30, 1e-2)
    # v_0 = v00(rho) + v02(rho) r^2 P_2 with y = (2/3) rho (1 - P_2): Lap_3(f r^l P_l) = (4 rho f'' + (4l+6) f') r^l P_l
    src0 = [12 * lam ** 2 * A * A * mpf(2) / 3 * (g[n - 1] if n else 0) for n in range(N)]
    for n, c in enumerate((-mpf(27) / 5, -mpf(117) / 5, mpf(181) / 10)):
        src0[n] += c
    src2 = [-12 * lam ** 2 * A * A * mpf(2) / 3 * g[n] for n in range(N)]
    integ = lambda src, l: [mpf(0)] + [src[n] / ((n + 1) * (4 * n + 4 * l + 6)) for n in range(N)]
    v00, v02 = integ(src0, 0), integ(src2, 2)
    v00[0] = mpf(2) / 3 - j ** 2 / 2 + j ** 2 / 2 - sum(v00)     # Dirichlet value: z^2 = (1 + 2 P_2)/3
    v02[0] = j ** 2 - sum(v02)
    # Re(zeta bar h) = h1 + h3 cos 2 theta on S, cos 2 theta = (4 P_2 - 1)/3
    d0 = 2 * pv(dc(v00), 1)
    d2 = 2 * pv(dc(v02), 1) + 2 * sum(v02)
    h3 = -(d2 + 3 * j ** 2) / 3 * mpf(3) / 4
    h1 = -(d0 + mpf(1) / 2) / 3 + h3 / 3
    P2 = lambda c: (3 * c * c - 1) / 2

    def fields(x, z):
        """chi, alpha, b, kappa, u as jets"""
        rho, y = x * x + z * z, x * x
        ser = lambda c: sum((c[n] * rho ** n for n in range(N + 1 if len(c) > N else N)), 0 * rho)
        G_ = ser(g)
        chi = A * G_
        al = 12 * lam * A * ((rho - 1) / 10 + (1 - G_) / lam ** 2 - 1 / lam ** 2) - 2 * j
        zc, zb = z + 1j * x, z - 1j * x
        h = lambda q: h1 * q + h3 * q ** 3
        dh = lambda q: h1 + 3 * h3 * q ** 2
        r2P2 = z * z - y / 2
        v = ser(v00) + ser(v02) * r2P2
        return chi, al, (h(zc) - h(zb)) / (zc - zb), (dh(zc) + dh(zb)) / 2, (zb * h(zc) + zc * h(zb)) / 2 + v

    dev, bad = mpf(0), mpf(0)
    for _ in range(3):
        r_, th = random.uniform(0.3, 0.95), random.uniform(0.4, 2.7)
        x, z = point_jets(r_ * mpm.sin(th), r_ * mpm.cos(th))
        chi, al, b, ka, u = fields(x, z)
        rho, y = (x * x + z * z).v, (x * x).v
        rows = [LAP(5, chi, x).v + lam ** 2 * chi.v - lam ** 2 * A, LAP(5, al, x).v - 12 * lam * chi.v,
                LAP(4, b, x).v, lap(ka).v,
                LAP(3, u, x).v - 6 * ka.v - 12 * lam ** 2 * A * y * chi.v + (x * b.D(0) + z * b.D(1)).v
                + mpf(27) / 5 + mpf(117) / 5 * rho - mpf(181) / 10 * rho ** 2]
        dev = max([dev] + [abs(t) for t in rows])
        bad = max(bad, abs(rows[4] + 12 * ka.v))
    report("Theorem 5.2", "interior equations of Xi_0; control: sign of 6 kappa", dev, bad, mpf(10) ** -25, 1e-2)
    X2 = A ** 2 * (144 * lam ** 2 / 175 - 16)
    dev = bad = mpf(0)
    u_at = lambda th: fields(*point_jets(mpm.sin(th), mpm.cos(th)))
    # value of u_0 at the pole, from the formula u_0 = h1 + h3 cos 2 theta + v_0 on S
    tau = 2 * (h1 + h3 + mpf(2) / 3 - j ** 2 / 2 + mpf(3) / 2 * j ** 2)
    for th in (mpf("0.5"), mpf("1.2"), mpf("2.0")):
        x, z = point_jets(mpm.sin(th), mpm.cos(th))
        chi, al, b, ka, u = u_at(th)
        rd = lambda f: (x * f.D(0) + z * f.D(1)).v
        zc = mpc(z.v, x.v)
        h, dh = h1 * zc + h3 * zc ** 3, h1 + 3 * h3 * zc ** 2
        zh = (h / zc).real
        rows = [chi.v, rd(chi), al.v + 2 * j, rd(al) - 6 * j, ka.v - dh.real,
                u.v - zh - (mpf(2) / 3 - j ** 2 / 2 + mpf(3) / 2 * j ** 2 * z.v ** 2),
                rd(u) - (-2 * zh + dh.real) + 3 * j ** 2 * P2(z.v) + mpf(1) / 2,
                tau - 2 * u.v - x.v ** 2 * X2]
        dev = max([dev] + [abs(t) for t in rows])
        bad = max(bad, abs(tau - 2 * u.v - x.v ** 2 * (X2 + 2 * A ** 2)))
    report("Theorem 5.2", "boundary conditions of Xi_0; control: 14 for 16 in X_0^2", dev, bad, mpf(10) ** -25, 1e-3)
    r_ = X2 / (2 * j ** 2)
    report("Section 5", "X_0^2/(2 j^2) = 18/7 - 50/lambda^2 = 1.0661962, |X_0|/j = 1.4603; control: 49",
           max(abs(r_ - mpf(18) / 7 + 50 / lam ** 2), abs(r_ - mpf("1.0661962")) - mpf("5e-8"),
               abs(mpm.sqrt(X2) / j - mpf("1.4603")) - mpf("5e-5"), 0), abs(r_ - mpf(18) / 7 + 49 / lam ** 2),
           mpf(10) ** -30, 1e-2)
    # (5.1)
    dev = bad = mpf(0)
    for n in (1, 3, 5):
        x, z = point_jets(mpf("0.6"), mpf("0.35"))
        zc, zb = z + 1j * x, z - 1j * x
        Re = (zb * zc ** n + zc * zb ** n) / 2
        q = (zc ** n - zb ** n) / (zc - zb)
        dRe = n * (zc ** (n - 1) + zb ** (n - 1)) / 2
        l_, r1 = LAP(3, Re, x).v, (6 * dRe).v
        dev = max(dev, abs(l_ - r1 + (x * q.D(0) + z * q.D(1)).v))
        bad = max(bad, abs(l_ - r1 - (x * q.D(0) + z * q.D(1)).v))
    report("(5.1)", "Lap_3 Re(zeta bar h) = 6 Re h' - r d_r (Im h/varpi)", dev, bad, mpf(10) ** -30, 1e-2)
    return lam


# ------------------------------------------------------------------------------------------------
# Part E.  Section 6: the determinant
# ------------------------------------------------------------------------------------------------
def part_E(lam):
    mp.dps = 25
    J1 = j_l(1, lam)
    G = lambda r: 1 - j_l(1, lam * r) / (r * J1) if r > mpf(10) ** -8 else 1 - lam / (3 * J1)
    dev = bad = mpf(0)
    low, low_bad = mpf(10), mpf(10)
    for n in range(1, 13):
        l = 2 * n - 1
        gl = lambda r: j_l(l, lam * r) / r ** l if r > mpf(10) ** -8 else lam ** l / mpm.fac2(2 * l + 1)
        Q = lambda f: mpm.quad(f, [mpf(10) ** -12, mpf(1) / 2, mpf(3) / 4, 1])
        I, K = Q(lambda r: G(r) ** n * r ** (4 * n)), Q(lambda r: G(r) ** (n - 1) * r ** (4 * n))
        g1 = Q(lambda r: gl(r) * G(r) ** n * r ** (4 * n)) / I
        g2 = Q(lambda r: gl(r) * G(r) ** (n - 1) * r ** (4 * n)) / K
        low = min(low, ((n + 1) * g1 - n * g2) / g1)
        low_bad = min(low_bad, ((n - 1) * g1 - n * g2) / g1)
        if n <= 4:
            # the four matrix entries as double integrals over the ball, compared with (6.3)
            dP = lambda c: mpm.diff(lambda t: mpm.legendre(l, t), c)
            ang = mpm.quad(lambda c: (1 - c * c) ** n * dP(c), [-1, 0, 1])
            c_n = [1, K * g2, -(n + 1) * I * g1, K, -n * I]
            s0 = lambda r, c: r * r * (1 - c * c) * G(r)
            ker = [lambda r, c: s0(r, c) ** (n - 1), lambda r, c: -(n + 1) * s0(r, c) ** n / (r * r * (1 - c * c)),
                   lambda r, c: s0(r, c) ** (n - 1), lambda r, c: -n * s0(r, c) ** n / (r * r * (1 - c * c))]
            tst = [lambda r: j_l(l, lam * r) / r, lambda r: j_l(l, lam * r) / r,
                   lambda r: r ** (l - 1), lambda r: r ** (l - 1)]
            for i in range(4):
                c0 = mpf("0.3")            # the angular factor is common: evaluate it once
                rad = Q(lambda r: ker[i](r, c0) * tst[i](r) * r ** 4) / (1 - c0 * c0) ** (n - 1)
                dev = max(dev, abs(rad - c_n[i + 1]) / abs(I))
                bad = max(bad, abs(rad + c_n[i + 1]) / abs(I))
            if abs(ang) < mpf(10) ** -10:
                dev = mpf(1)
    report("(6.3)", "matrix entries for n = 1..4; control: sign", dev, bad, mpf(10) ** -15, 1e-2)
    report("(6.3)", "min over n <= 12 of det/(I J <g>_1) = %s >= 1; control: n-1 for n+1" % mpm.nstr(low, 5),
           max(mpf(0), 1 - low), max(mpf(0), 1 - low_bad), mpf(10) ** -12, 0.5)


# ------------------------------------------------------------------------------------------------
# Part F.  Sections 7 and 8: coordinates, integrals along characteristics, Abel operator
# ------------------------------------------------------------------------------------------------
def part_F(lam):
    mp.dps = 40
    dev, bad = {}, {}

    def rec(k, g, b=None):
        dev[k] = max(dev.get(k, mpf(0)), abs(g))
        if b is not None:                          # every control has to be large, so keep the smallest
            bad[k] = min(bad.get(k, mpf(10) ** 9), abs(b))
    p, q = rnd_pol(2), rnd_pol(2)
    zc, zb = mpc("0.7", "0.4"), mpc("0.9", "-0.3")                # independent variables
    D1 = lambda f: Pol({(a - 1, b): a * v for (a, b), v in f.c.items() if a})
    D2 = lambda f: Pol({(a, b - 1): b * v for (a, b), v in f.c.items() if b})
    at = lambda f: f.at(zc, zb)
    V, Vb = lambda f: zc * at(D1(f)), lambda f: zb * at(D2(f))
    rho, w, T = zc * zb, zb / zc, zc ** -2
    grad = 2 * (at(D1(p)) * at(D2(q)) + at(D2(p)) * at(D1(q)))
    rec("72", grad - 2 / rho * (V(p) * Vb(q) + Vb(p) * V(q)), grad + 2 / rho * (V(p) * Vb(q) + Vb(p) * V(q)))
    flat = 1j * (at(D1(p)) - at(D2(p))) / ((zc - zb) / 2j)
    rec("72", flat - 2 / rho * (w * V(p) - Vb(p)) / (w - 1), flat - 2 / rho * (w * V(p) - Vb(p)) / (w + 1))
    for n in (2, 3, 4, 5):
        nu = mpf(n - 2) / 2
        L = 4 * at(D1(D2(p))) + (n - 2) * flat
        # d_rho at fixed T of V = zeta d_zeta p:  d_rho|_T = zeta^-1 d_zetabar
        dV = at(D2(ZC * D1(p))) / zc
        rhs = lambda c: 4 * dV + 4 * nu / rho * V(p) + c * 4 * nu / rho * (V(p) - Vb(p)) / (w - 1)
        rec("73", L - rhs(1), L - rhs(-1) if n > 2 else None)
    y = -(zc - zb) ** 2 / 4
    rec("74", y + rho ** 2 * T / 4 * (1 - 1 / (rho * T)) ** 2, y - rho ** 2 * T / 4 * (1 - 1 / (rho * T)) ** 2)
    rec("74", y + rho / 4 * (w - 1) ** 2 / w)
    # one-sided powers: S' = rho^a T^m
    for a, m, n in ((mpf(1), 2, 5), (mpf("0.3"), 3, 5), (mpf(2), 1, 3), (mpf("1.5"), 4, 4)):
        nu, r0 = mpf(n - 2) / 2, mpf("0.55")
        Vc = lambda r: r ** (a + 1) / (4 * (nu + a + 1))                        # I_n S' / T^m
        num_ = mpm.quad(lambda r: r ** (nu + a), [0, r0]) * r0 ** -nu / 4
        rec("82", num_ - Vc(r0), num_ - 2 * Vc(r0))
        rec("82", 4 * (a + 1) * Vc(r0) / r0 + 4 * nu / r0 * Vc(r0) - r0 ** a)
        JV = lambda r: -mpm.quad(lambda s: Vc(s) * (r * r / (s * s)) ** m / s, [r, 1])
        Tt = mpf("0.8")
        f = lambda r, t: JV(r) * t ** m
        VF = r0 * mpm.diff(lambda r: f(r, Tt), r0) - 2 * m * f(r0, Tt)
        rec("82", VF - Vc(r0) * Tt ** m, VF + Vc(r0) * Tt ** m)
        if n == 5:
            g_ = mpf("0.37")
            lhs = mpm.quad(lambda r: r ** mpf(1.5) * (JV(r) + g_ * r ** (2 * m)), [0, mpf(1) / 2, 1])
            br = lambda c: g_ - Vc(mpf(1)) + c * 1 / (4 * (mpf(5) / 2 + a + 1))
            rec("83", lhs - br(1) / (mpf(5) / 2 + 2 * m), lhs - br(-1) / (mpf(5) / 2 + 2 * m))
            rec("83", Vc(1) - 1 / (4 * (a + mpf(5) / 2)))
    for m in (0, 1, 2, 7):
        am = mpm.sqrt(mp.pi) * mpm.gamma(m + 1) / mpm.gamma(m + mpf(3) / 2)
        x0 = mpm.quad(lambda v: (1 - v * v) ** m, [-1, 1])
        rec("84", x0 - am, x0 - am / 2)
        inv = (m + mpf(1) / 2) / mp.pi * mpm.beta(m + mpf(1) / 2, mpf(1) / 2)
        rec("84", inv * am - 1, 2 * inv * am - 1)
    names = {"72": ("(7.2)", "gradient product and flat derivative"), "73": ("(7.3)", "Lap_n in characteristic form"),
             "74": ("(7.4)", "y in terms of rho and T"), "82": ("(8.2)", "integrals along the two characteristics"),
             "83": ("(8.3)", "moments"), "84": ("(8.4)", "Abel operator and its inverse on powers")}
    for k in names:
        report(names[k][0], names[k][1], dev[k], bad[k], mpf(10) ** -20, 1e-3)
    # Lemma 8.5 for f = x^m, chi = chi_0: int rho^{3/2} s_*^m drho / (W g_c a_m Sigma^m) -> 1
    mp.dps = 25
    J1 = j_l(1, lam)
    G = lambda r2: 1 - j_l(1, lam * mpm.sqrt(r2)) / (mpm.sqrt(r2) * J1)
    M_ = lambda x: x * x * G(x)
    rs = mpm.findroot(lambda x: mpm.diff(M_, x), 0.43)
    gc = (-mpm.diff(M_, rs, 2) / (2 * M_(rs))) ** (-mpf(1) / 2)
    rat = []
    for m in (40, 80, 160):
        v = mpm.quad(lambda x: x ** mpf(1.5) * (M_(x) / M_(rs)) ** m, [mpf("0.02"), rs - mpf("0.1"), rs, rs + mpf("0.1"), 1])
        am = mpm.sqrt(mp.pi) * mpm.gamma(m + 1) / mpm.gamma(m + mpf(3) / 2)
        rat.append(v / (rs ** mpf(1.5) * gc * am))
    print("     (8.6) ratio integral / main term for m = 40, 80, 160:", [mpm.nstr(t, 6) for t in rat],
          "  rho_* =", mpm.nstr(rs, 7), " M_* =", mpm.nstr(M_(rs), 7))
    ex = 2 * rat[2] - rat[1]
    report("(8.6)", "extrapolated ratio is 1; control: a_m/2", abs(ex - 1), abs(2 * ex - 1), 1e-3, 0.5)


# ------------------------------------------------------------------------------------------------
# Part G.  Section 9: the gauge lemma at a generic state (not a solution), finite mu
# ------------------------------------------------------------------------------------------------
def part_G():
    mp.dps = 60
    mu, j, t = mpf("0.1"), mpf("0.8"), mpf(10) ** -18
    st = generic_state(mu, j, chi_zero_on_S=True)
    e = st.e
    h = {1: mpf("0.4"), 3: mpf("-0.3"), 5: mpf("0.2")}
    dh = {n - 1: n * c for n, c in h.items()}
    lie = lambda p: p.lie(h) * e ** 2
    Imh = im_over(h)
    Redh = Pol({(n, 0): c / 2 for n, c in dh.items()}) + Pol({(0, n): c / 2 for n, c in dh.items()})
    dchi = lie(st.chi) + Imh * st.chi * (2 * e ** 2)
    dal = lie(st.al) + Imh * st.al * (2 * e ** 2)
    db = st.R * Imh + lie(st.beta1 + st.b)
    dka = Redh + lie(st.beta1 + st.ka)
    U0, U1 = (RHO + -3) * mpf(0.5), (RHO * 18 + RHO * RHO * -9 + -9) * mpf("0.05")
    du = (U0 + U1 * e + st.u * e ** 2).lie(h)
    # dX = mu^-1 d_r dchi on S, as a polynomial with the same values on S
    dX = Pol({(a, b): (a + b) * v / mu for (a, b), v in dchi.c.items()})

    def shifted(t):
        return State(st.chi + dchi * t, st.al + dal * t, st.b + db * t, st.ka + dka * t, st.u + du * t,
                     st.X + dX * t, st.L, st.B, st.tau, mu, j)
    sp, sm = shifted(t), shifted(-t)
    evh = lambda c, q: sum((v * q ** k for k, v in c.items()), 0 * q)
    # interior (9.2)
    dev = bad = mpf(0)
    pi_ = (2, 2, 1, 0, 0)
    x, z = point_jets(mpf("0.45"), mpf("0.52"))
    zc, zb = z + 1j * x, z - 1j * x
    F0, Fp, Fm = st.F15(x, z), sp.F15(x, z), sm.F15(x, z)
    H_ = evh(h, zc)
    hr, hi = J({k: mpm.re(v) for k, v in H_.c.items()}), J({k: mpm.im(v) for k, v in H_.c.items()})
    for i in range(5):
        lhs = (Fp[i].v - Fm[i].v) / (2 * t)
        X_ = e ** 2 * (hr.v * F0[i].D(1).v + hi.v * F0[i].D(0).v)
        c1 = 2 * e ** 2 * evh(dh, zc).v.real * F0[i].v
        c2 = e ** 2 * hi.v / x.v * F0[i].v
        dev = max(dev, abs(lhs - X_ - c1 - pi_[i] * c2))
        bad = max(bad, abs(lhs - X_ + c1 - pi_[i] * c2))
    report("(9.2)", "gauge variation of F_1..F_5 at a generic state", dev, bad, mpf(10) ** -25, 1e-4)
    # boundary (9.1): d[U] = X_h[U] - dU_K(f_2), and so on, before the parts that contain F are removed
    dev, bad = [mpf(0)] * 6, mpf(0)
    # f_2: Im f_2 = 0, d_r Im f_2 = e^2 H d_r^2 [Y] on S.  Coefficients from Laurent polynomials on S.
    YR = (ZC - ZB) * st.R                                             # 2i varpi R
    lau = {}
    for (a, b), v in YR.c.items():                                    # (r d_r)^2 - r d_r = r^2 d_r^2
        d = a + b
        lau[a - b] = lau.get(a - b, 0) + v * d * (d - 1)
    for k, v in st.fc.items():                                        # f(zeta) - f(zeta bar), powers r^k
        lau[k] = lau.get(k, 0) - v * k * (k - 1)
        lau[-k] = lau.get(-k, 0) + v * k * (k - 1)
    HS = {}
    for n, c in h.items():                                            # H = Re(zeta bar h) on S
        for k in (n - 1, 1 - n):
            HS[k] = HS.get(k, 0) + c / 2
    prod = {}
    for k, v in lau.items():
        for n, c in HS.items():
            prod[k + n] = prod.get(k + n, 0) + e ** 2 * v * c
    f2 = ph_of({}, prod)
    fplus = {k: st.fc.get(k, 0) + t * f2.get(k, 0) for k in set(st.fc) | set(f2)}
    fminus = {k: st.fc.get(k, 0) - t * f2.get(k, 0) for k in set(st.fc) | set(f2)}
    for th in (mpf("0.6"), mpf("1.3"), mpf("2.1")):
        x, z = point_jets(mpm.sin(th), mpm.cos(th))
        rdr = lambda f: x * f.D(0) + z * f.D(1)
        zc, zb = z + 1j * x, z - 1j * x
        H_, Hb = evh(h, zc), evh(h, zb)
        Xh = lambda f: e ** 2 * ((H_ + Hb) / 2 * f.D(1) + (H_ - Hb) / 2j * f.D(0))
        br = st.bracket(x, z)
        kp, km = st.bracket(x, z, fplus), st.bracket(x, z, fminus)
        dK = [(a - b) / (2 * t) for a, b in zip(kp, km)]              # minus the derivative of the Kerr side along f_2
        dU, dk = Xh(br[0]) + dK[0], Xh(br[2]) + dK[2]
        y = x * x
        do = Xh(br[1]) + br[1] * Xh(y) / y + dK[1]
        lhs = [(a - b) / (2 * t) for a, b in zip(sp.bdry(th), sm.bdry(th))]
        want = [dk.v / e ** 2, do.v / e ** 2, rdr(do).v / e ** 2, dU.v / e ** 3, rdr(dU).v / e ** 3]
        for i in range(5):
            dev[i] = max(dev[i], abs(lhs[i] - want[i]))
        bad = max(bad, abs(lhs[4] - (rdr(Xh(br[0]))).v / e ** 3))
        # component 12
        r = st.jets(x, z)
        ps = st.p(r)
        evp = lambda p: p.at(zc, zb).v.real
        chr_, X0, dX0 = rdr(st.chi.at(zc, zb)).v.real, evp(st.X), evp(dX)
        Q2 = lambda s: s.c0 ** 2 * y.v / (2 * mpm.exp(2 * s.k.at(zc, zb).v.real - 2 * s.U.at(zc, zb).v.real)
                                          * s.R.at(zc, zb).v.real ** 2)
        dQ2 = (Q2(sp) - Q2(sm)) / (2 * t)
        Hv = (H_ / zc).v.real
        # p_chi: derivative of p with respect to the value of chi, gradient of chi fixed
        def p_of(c):
            q2 = st.th + 2 * e ** 2 * sum(b_ * (y.v * c) ** i for i, b_ in enumerate(st.B, 1))
            L_ = sum(b_ * (y.v * c) ** i for i, b_ in enumerate(st.L, 1))
            wt, wp = -mpm.sqrt(st.es * q2), st.c0 * L_
            G_ = [[r.Ginv[a][b].v for b in (0, 1)] for a in (0, 1)]
            gx, gz = st.chi.at(zc, zb).D(0).v.real, st.chi.at(zc, zb).D(1).v.real
            g2 = (y.v * gx + 2 * x.v * c) ** 2 + (y.v * gz) ** 2
            return -(G_[0][0] * wt ** 2 + 2 * G_[0][1] * wt * wp + G_[1][1] * wp ** 2 + st.es
                     + st.c0 ** 2 * g2 / (r.m.v * r.Y.v ** 2)) / 2
        pchi = (p_of(t) - p_of(-t)) / (2 * t)
        dpS = Xh(ps).v.real + dQ2 * (chr_ ** 2 - mu ** 2 * X0 ** 2) + Q2(st) * 2 * (chr_ - mu * X0) * mu * dX0
        c = 8 * mp.pi / (3 * e ** 4)
        dev[5] = max(dev[5], abs(lhs[5] - c * (dpS - pchi * e ** 2 * Hv * chr_)))
        dev[5] = max(dev[5], abs(lhs[6]))                              # component 13
    report("(9.1)", "gauge variation of F_7..F_11 on S; control: f_2 omitted", max(dev[:5]), bad, mpf(10) ** -22, 1e-6)
    ctl = abs(c * pchi * e ** 2 * Hv * chr_)
    report("(9.1)", "gauge variation of F_12 and F_13; control: p_chi omitted", dev[5], ctl, mpf(10) ** -22, 1e-6)
    # (9.0): mu dX on S, at a state with chi = 0 on S and d_r chi different from mu X
    dev = bad = mpf(0)
    gap = mpf(1)
    for th in (mpf("0.6"), mpf("1.3"), mpf("2.1")):
        x, z = point_jets(mpm.sin(th), mpm.cos(th))
        zc, zb = z + 1j * x, z - 1j * x
        rdr = lambda f: x * f.D(0) + z * f.D(1)
        dth = lambda f: z * f.D(0) - x * f.D(1)
        H_, Hb = evh(h, zc), evh(h, zb)
        Rh, Ih, im = (zb * H_ + zc * Hb) / 2, (zb * H_ - zc * Hb) / 2j, (H_ - Hb) / 2j / x
        c_ = st.chi.at(zc, zb)
        cr = rdr(c_)
        terms = [Rh.v * (rdr(cr).v - cr.v), (rdr(Rh).v - Rh.v) * cr.v, Ih.v * dth(cr).v, 2 * im.v * cr.v]
        lhs = mu * dX.at(zc, zb).v
        dev = max(dev, abs(c_.v), abs(lhs - e ** 2 * sum(terms)))
        bad = max(bad, abs(lhs - e ** 2 * (sum(terms) - terms[2])))
        gap = min(gap, abs(cr.v - mu * st.X.at(zc, zb).v))
    report("(9.0)", "mu dX on S for a state with F_13 != 0; control: third term omitted",
           dev if gap > mpf("1e-3") else mpf(1), bad, mpf(10) ** -25, 1e-6)


# ------------------------------------------------------------------------------------------------
# Part H.  (10.2): derivative of the limit operator at Xi_0, on S
# ------------------------------------------------------------------------------------------------
def part_H(lam):
    """The rows of (10.2) are compared with difference quotients of F(Xi; mu) at small mu.
    The state is Xi_0 with truncated power series; only the linear parts are tested."""
    mp.dps = 100
    j, mu = mpf("0.7"), mpf(10) ** -7
    A = 5 * j / (2 * lam)
    J1 = j_l(1, lam)
    N = 16
    chi0 = ONE * 0
    pw = ONE
    for n in range(N):
        c = -(lam / J1) * mpf(-1) ** n * lam ** (2 * n) / (mpf(2) ** n * mpm.factorial(n) * mpm.fac2(2 * n + 3))
        chi0 = chi0 + pw * (A * (c + (1 if n == 0 else 0)))
        pw = pw * RHO
    # correct the truncated series so that chi_0 = d_r chi_0 = 0 on S exactly
    v = sum(chi0.c.values())
    d = sum((a + b) * c for (a, b), c in chi0.c.items())
    chi0 = chi0 + ONE * (-v + d / 2) + RHO * (-d / 2)
    X0 = -mpm.sqrt(A ** 2 * (144 * lam ** 2 / 175 - 16))
    z3 = ONE * 0
    base = lambda **kw: State(*[kw[k] for k in ("chi", "al", "b", "ka", "u", "X", "L", "B", "tau")], mu, j)
    s0 = dict(chi=chi0, al=rnd_pol(1), b=rnd_pol(1), ka=rnd_pol(1), u=rnd_pol(1), X=ONE * X0,
              L=[lam, mpf(0), mpf(0)], B=[lam ** 2 * A, mpf(0), mpf(0)], tau=mpf("0.2"))
    om = ONE - RHO
    # variation with b = 0 on S, plus a gauge variation h
    h = {1: mpf("0.5"), 3: mpf("-0.35")}
    var = dict(chi=rnd_pol(1), al=rnd_pol(1), b=om * rnd_pol(1), ka=rnd_pol(1), u=rnd_pol(1), X=rnd_pol(1),
               L=[mpf("0.3"), mpf("-0.8"), mpf("0.5")], B=[mpf("0.6"), mpf("0.4"), mpf("-0.9")], tau=mpf("0.77"))
    e = mu ** 2
    st = base(**s0)
    Imh = im_over(h)
    dh = {n - 1: n * c for n, c in h.items()}
    Redh = Pol({(n, 0): c / 2 for n, c in dh.items()}) + Pol({(0, n): c / 2 for n, c in dh.items()})
    U0, U1 = (RHO + -3) * mpf(0.5), (RHO * 18 + RHO * RHO * -9 + -9) * mpf("0.05")
    dchi = st.chi.lie(h) * e ** 2 + Imh * st.chi * (2 * e ** 2)
    g = dict(chi=dchi, al=st.al.lie(h) * e ** 2 + Imh * st.al * (2 * e ** 2),
             b=st.R * Imh + (st.beta1 + st.b).lie(h) * e ** 2, ka=Redh + (st.beta1 + st.ka).lie(h) * e ** 2,
             u=(U0 + U1 * e + st.u * e ** 2).lie(h),
             X=Pol({(a, b): (a + b) * c / mu for (a, b), c in dchi.c.items()}), L=[mpf(0)] * 3, B=[mpf(0)] * 3, tau=mpf(0))
    t = mpf(10) ** -16

    def moved(t):
        kw = {}
        for k in s0:
            if k in ("L", "B"):
                kw[k] = [a + t * (b + c) for a, b, c in zip(s0[k], var[k], g[k])]
            elif k == "tau":
                kw[k] = s0[k] + t * var[k]
            else:
                kw[k] = s0[k] + (var[k] + g[k]) * t
        return base(**kw)
    sp, sm = moved(t), moved(-t)
    v_, d_ = on_S((ZC - ZB) * var["b"])
    ph = ph_of(v_, d_)
    dev, bad = mpf(0), mpf(0)
    for th in (mpf("0.6"), mpf("1.3"), mpf("2.4")):
        zc = mpm.expj(th)
        ev = lambda p: p.at(zc, 1 / zc).real
        dr = lambda p: sum((a + b) * c * zc ** (a - b) for (a, b), c in p.c.items()).real
        H = (evL(h, zc) / zc).real
        P, dP = evL(ph, zc), evL({k - 1: k * c for k, c in ph.items()}, zc)
        zP = (P / zc).real
        phs = -2 * zP + dP.real                                     # ph^#
        want = [ev(var["ka"]) - dP.real, ev(var["al"]), dr(var["al"]), ev(var["u"]) - zP,
                dr(var["u"]) - phs + 3 * H,
                var["tau"] - 2 * ev(var["u"]) - 2 * H - 2 * mpm.sin(th) ** 2 * X0 * ev(var["X"]), dr(var["chi"])]
        have = [(a - b) / (2 * t) for a, b in zip(sp.bdry(th), sm.bdry(th))]
        dev = max([dev] + [abs(a - b) for a, b in zip(have, want)])
        bad = max(bad, abs(have[4] - want[4] + 6 * H))
        dev = max(dev, abs(P - evL(ph, 1 / zc)))                     # ph(zeta bar) = ph(zeta) when b = 0 on S
    # interior rows
    x, z = point_jets(mpf("0.5"), mpf("0.45"))
    re = lambda p: J({k: mpm.re(v) for k, v in p.at(z + 1j * x, z - 1j * x).c.items()})
    chi, al, b, ka, u = (re(var[k]) for k in ("chi", "al", "b", "ka", "u"))
    y, s = (x * x).v, (x * x).v * re(chi0).v
    dL, dB = var["L"], var["B"]
    E = sum(c * s ** i for i, c in enumerate(dL))
    sE1 = sum(i * c * s ** i for i, c in enumerate(dL))
    dBp = sum((i + 1) * c * s ** i for i, c in enumerate(dB))
    dBv = sum(c * s ** (i + 1) for i, c in enumerate(dB))
    c0v = re(chi0).v
    want = [LAP(5, chi, x).v + lam ** 2 * chi.v - (dBp - lam * c0v * (sE1 + 2 * E)),
            LAP(5, al, x).v - 12 * lam * chi.v - 12 * c0v * E, LAP(4, b, x).v, 2 * lap(ka).v,
            LAP(3, u, x).v - 6 * ka.v - 12 * dBv - 12 * lam ** 2 * A * y * chi.v + (x * b.D(0) + z * b.D(1)).v]
    have = [(a.v - b_.v) / (2 * t) for a, b_ in zip(sp.F15(x, z), sm.F15(x, z))]
    di = max(abs(a - b_) for a, b_ in zip(have, want))
    bi = abs(have[0] - want[0] + 2 * lam * c0v * E)
    report("(10.2)", "rows 1-5, difference O(mu); control: E for 2E in P_1", di, bi, 1e-5, 1e-3)
    report("(10.2)", "rows 7-13 with the gauge part 3H, -2H; control: -3H", dev, bad, 1e-5, 1e-2)


def evL(c, q):
    return sum((v * q ** k for k, v in c.items()), 0 * q)


# ------------------------------------------------------------------------------------------------
# Part I.  Constants quoted in the text
# ------------------------------------------------------------------------------------------------
def part_I(lam):
    mp.dps = 30
    J1 = j_l(1, lam)
    print("     lambda = %s   G(0) = %s   144 lambda^2/175 - 16 = %s   4 (A G(0))^2/j^2 = %s" % (
        mpm.nstr(lam, 12), mpm.nstr(1 - lam / (3 * J1), 7), mpm.nstr(144 * lam ** 2 / 175 - 16, 7),
        mpm.nstr(4 * (5 / (2 * lam) * (1 - lam / (3 * J1))) ** 2, 6)))
    z1 = mpm.findroot(lambda x: mpm.tan(x) - x, 4.49)
    low = lambda l: min(j_l(l, lam * k / 200) for k in range(1, 201))
    ok = z1 < lam and j_l(1, lam) < 0 and all(low(l) > 0 for l in range(3, 12))
    report("Section 5", "j_1(lambda) < 0 and j_l > 0 on (0, lambda], l = 3..11; control: l = 1", 0 if ok else 1,
           1 if low(1) < 0 else 0, 0, 1)
    t_ = lambda x: 0 if mpm.tan(x) < x and x ** 2 > mpf(175) / 9 else 1
    report("Section 5", "tan x < x at x = 4.41 and 4.41^2 > 175/9; control: x = 4.50", t_(mpf("4.41")), t_(mpf("4.50")), 0, 1)


# ------------------------------------------------------------------------------------------------
# Part J.  Section 7: the two inequalities of Lemma 7.2 at random complex points (double precision)
# ------------------------------------------------------------------------------------------------
def part_J(lam):
    import cmath, math
    lam, J1 = float(lam), float(j_l(1, lam))
    j, K, sig, C1, a0, rho_a, eps = 0.8, 2e5, 0.9, 40.0, 0.02, 0.03, 2e-2
    A = 5 * j / (2 * lam)
    co, f = [], -(lam / J1)
    for n in range(26):
        co.append(f / (2 ** n * math.factorial(n) * math.prod(range(1, 2 * n + 4, 2))))
        f *= -lam ** 2
    co[0] += 1

    cs = [co, [n * co[n] for n in range(1, 26)], [n * (n - 1) * co[n] for n in range(2, 26)]]
    cs = [c[17::-1] for c in cs]

    def ser(x, d=0):
        out = 0j
        for t in cs[d]:
            out = out * x + t
        return out
    rs, Ms = 0.4323750348, 0.4760096024
    Lam = A / 4 * Ms
    Tm, R2 = sig * K / Lam, K / (40 * Lam)
    chi = lambda r, T: ser(r) + eps * (r * r * T + 1 / T) / Tm          # symmetric perturbation of chi_0/A
    chr_ = lambda r, T: ser(r, 1) + 2 * eps * r * T / Tm
    s_ = lambda r, T: -A / 4 * T * (r - 1 / T) ** 2 * chi(r, T)

    def crit(T):
        r = complex(rs)
        for _ in range(7):
            g = 2 * chi(r, T) + (r - 1 / T) * chr_(r, T)
            dg = 3 * chr_(r, T) + (r - 1 / T) * (ser(r, 2) + 2 * eps * T / Tm)
            r -= g / dg
        return r, s_(r, T)
    step = lambda x: 0.0 if x <= 0 else 1.0 if x >= 1 else math.exp(-1 / x) / (math.exp(-1 / x) + math.exp(-1 / (1 - x)))
    cen = lambda r: min(1.0, abs(r) / rho_a)

    def data(Th):
        """d, h phi_c at T hat"""
        if abs(Th) <= R2:
            return 1 - 1 / (16 * sig), 0.0
        rc, S = crit(Th)
        return 1 - max(abs(S) / K, 1 / 16) / sig, step((abs(S) / K - 0.125) * 8) * cmath.phase(rc)
    eta = lambda a: step(3 - abs(math.log(a / rs)) / a0)

    def lev(r, T, use=True):
        d, hp = data(cen(r) * T)
        off = cmath.phase(r) - (eta(abs(r)) * hp if use else 0)
        return d - C1 * abs(off) - C1 * max(abs(r) - 1, 0), off
    rng = random.Random(5)
    ve = ce = vd = cd = 0.0
    ne = nd = 0
    while ne < 4000 or nd < 800:
        a = rs * math.exp(rng.uniform(-.1, .1)) if rng.random() < .5 else rng.uniform(rho_a / 4, 1 + 1 / C1)
        Th = Tm * math.exp(-rng.random() ** 2 * 3.4) * cmath.exp(2j * math.pi * rng.random())
        T = Th / min(1.0, a / rho_a)
        d, hp = data(Th)
        r = a * cmath.exp(1j * (eta(a) * hp + rng.choice([0, rng.uniform(-1, 1) / C1])))
        t, off = lev(r, T)
        if t <= 0 or abs(r * T) < 1:
            continue
        left = 1 - abs(s_(r, T)) / (sig * K)
        rc, S = crit(T) if abs(T) < 1.2 * Tm else (0, 0)
        if a >= rho_a and abs(S) >= K / 4:
            ne += 1
            ve = max(ve, min(.5, t + .1 * (a - abs(rc)) ** 2) - left)
            r0 = complex(abs(rc))
            t0 = lev(r0, T, False)[0]
            if 0 < t0 < .5:
                ce = max(ce, t0 - (1 - abs(s_(r0, T)) / (sig * K)))
        else:
            ve = max(ve, .5 - left)
        if a < 1 and nd < 800:
            nd += 1
            for x in [math.log(1 / a) * i / 8 for i in range(1, 9)]:
                for ctl in (False, True):
                    o = off * (1 - min(x, 1) / 2 * (0 if ctl else 1))
                    ph = o
                    for _ in range(6):
                        r1 = a * math.exp(x) * cmath.exp(1j * ph)
                        ph = eta(abs(r1)) * data(cen(r1) * r * r * T / r1 ** 2)[1] + o
                    r1 = a * math.exp(x) * cmath.exp(1j * ph)
                    gap = min(.5, t + min(x, 1) / 32) - lev(r1, r * r * T / r1 ** 2)[0]
                    if ctl:
                        cd = max(cd, gap)
                    else:
                        vd = max(vd, gap)
    report("(7.14)", "level of s, %d points, c = 0.1; control: offset omitted" % ne, max(ve, 0), ce, 1e-12, 1e-6)
    report("(7.13)", "level along zeta bar = const, %d paths, c = 1/32; control: offset kept" % nd, max(vd, 0), cd, 1e-12, 1e-3)


# ------------------------------------------------------------------------------------------------
# Part K.  Remark 5.3 in exact arithmetic: M = R = 1, Omega a polynomial in v = varpi^2 = 1 - c^2
# ------------------------------------------------------------------------------------------------
def part_K():
    def mul(a, b):
        o = [Fr(0)] * (len(a) + len(b) - 1)
        for i, p in enumerate(a):
            for n, q in enumerate(b):
                o[i + n] += p * q
        return o

    def in_c(p):
        """polynomial in v = 1 - c^2 as a polynomial in c"""
        o, w = [Fr(0)], [Fr(1)]
        for q in p:
            o = [(o[i] if i < len(o) else 0) + (q * w[i] if i < len(w) else 0) for i in range(max(len(o), len(w)))]
            w = mul(w, [Fr(1), Fr(0), Fr(-1)])
        return o
    I01 = lambda p: sum((q / (n + 1) for n, q in enumerate(p)), Fr(0))
    wgt = [Fr(0), Fr(0), Fr(1), Fr(0), Fr(-1)]                         # c^2 (1 - c^2)
    P2 = [Fr(-1, 2), Fr(0), Fr(3, 2)]
    dev = bad = viol = cviol = Fr(0)
    for k in range(40):
        Om = [Fr(1)] + [rnd_fr() / 4 for _ in range(k % 4)]            # k % 4 == 0: rigid rotation
        if k % 4 == 1:
            Om[1] /= 50                                                # nearly rigid
        Om2 = mul(Om, Om)
        Psi = [Fr(0)] + [q / (2 * (n + 1)) for n, q in enumerate(Om2)]   # d Psi / dv = Omega^2 / 2
        psi2 = 5 * I01(mul(in_c(Psi), P2))
        A2, A1 = I01(mul(wgt, in_c(Om2))), I01(mul(wgt, in_c(Om)))
        # J = eps_s int Omega varpi^2 dV with eps_s = 3/(4 pi): integrate over the ball in shells of radius r
        Jd = Fr(0)
        for n, q in enumerate(Om):                                     # int_0^1 r^(2n+4) dr, int (1-c^2)^(n+1) dc
            Jd += Fr(3, 4) * 2 * q * 2 * I01(in_c([Fr(0)] * (n + 1) + [Fr(1)])) / (2 * n + 5)
        dev = max(dev, abs(psi2 + Fr(5, 2) * A2), abs(Jd - 3 * A1))
        bad = max(bad, abs(psi2 + Fr(3, 2) * A2))
        Q, J_ = Fr(3, 2) * psi2, 3 * A1
        ratio = -Q / J_ ** 2
        viol = max(viol, Fr(25, 8) - ratio, abs(ratio - Fr(25, 8)) if k % 4 == 0 else Fr(0))
        cviol = max(cviol, Fr(26, 8) - ratio)
    report("Remark 5.3", "Psi_2 and J of a circular flow, 40 rotation laws; control: 3/2 for 5/2", dev, bad, 0, 1e-3)
    report("(5.2)", "-MQ/J^2 >= 25/8 R/M, equality if rigid; control: 26/8", viol, cviol, 0, 1e-2)


if __name__ == "__main__":
    part_A()
    part_B()
    part_C()
    lam = part_D()
    part_E(lam)
    part_F(lam)
    part_G()
    part_H(lam)
    part_I(lam)
    part_J(lam)
    part_K()
    print("time %.0f s;" % (time.time() - T0), "all tests passed" if not FAILED else "FAILED: %s" % FAILED)
    sys.exit(1 if FAILED else 0)
