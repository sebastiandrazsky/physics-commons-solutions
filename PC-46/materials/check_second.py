# Tests for second_proof.md. Nothing here is used as a step of the proof.
# (a) constants of Lemma 2.1; (b) identities (1.3), (1.7), (1.8); (c) boundary forms (1.11) at complex points against the
# exact Kerr functions; (d) geometry of Section 2 for a perturbed profile at random points; (e) growth of the inverse of the
# moment map; (f) formula (8.1) against (1.1); (g) Kerr-Schild form of Lemma 8.2 against Boyer-Lindquist.
# Notation: b_0 = 8 epsilon, B_* = b_S, N_1 = m_1, N_2 = m_2 of the text.
import random
from mpmath import mp, mpf, mpc, findroot, sin, cos, exp, log, sqrt, pi, diff, nstr, quad, fabs
mp.dps = 40
random.seed(7)
j1 = lambda x: sin(x)/x**2-cos(x)/x
j2 = lambda x: (3/x**3-1/x)*sin(x)-3*cos(x)/x**2
lam = findroot(j2, 5.76)
def G(r2):
    r2 = mp.mpmathify(r2)
    if abs(r2) < mpf(10)**-12: return 1-lam/(3*j1(lam))
    r = sqrt(r2); return 1-j1(lam*r)/(r*j1(lam))
E = lambda q: q*q*G(q)
qs = findroot(lambda q: diff(E, q), 0.43); Es = E(qs); k0 = -diff(E, qs, 2)/(2*Es)
print('(a) lambda', nstr(lam, 12), ' rho_*', nstr(qs, 10), ' E_*/A', nstr(Es, 10), ' k_0', nstr(k0, 8),
      ' G(0)', nstr(G(0), 8), ' G(0) rho_2^2/E_*', nstr(G(0)*mpf('0.19')**2/Es, 6), ' 0.02 k_0', nstr(k0/50, 6))
kap1 = qs**1.5/4/sqrt(k0); ch = G(qs)
print('    varkappa_1', nstr(kap1, 10), ' G(rho_*)', nstr(ch, 10))

# (b) identities, by numerical differentiation of random polynomials
c = [mpc(random.uniform(-1, 1), 0) for _ in range(12)]
Q = lambda z, e: z*e; Y = lambda z, e: -(z-e)**2/4
f = lambda z, e: c[0]+c[1]*Q(z, e)+c[2]*Y(z, e)+c[3]*Q(z, e)*Y(z, e)+c[4]*Y(z, e)**2+c[5]*Q(z, e)**2*Y(z, e)
Dz = lambda F, z, e: diff(lambda a: F(a, e), z); De = lambda F, z, e: diff(lambda a: F(z, a), e)
Dze = lambda F, z, e: diff(F, (z, e), (1, 1))
def lap(n, F, z, e):
    return 4*Dze(F, z, e)+2*(n-2)*(Dz(F, z, e)-De(F, z, e))/(e-z)
z0, e0 = mpc('0.31', '0.27'), mpc('0.9', '-0.4')
bad = 0
for n in (2, 3, 4, 5):
    nu = mpf(n-2)/2
    FF = lambda z, e: (e-z)**nu*f(z, e)
    bad = max(bad, abs(Dze(FF, z0, e0)-((e0-z0)**nu*lap(n, f, z0, e0)/4-nu*(nu-1)*FF(z0, e0)/(e0-z0)**2)))
    # (rho,y)-form of Lap_n
    g = lambda q, y: c[0]+c[1]*q+c[2]*y+c[3]*q*y+c[4]*y*y+c[5]*q*q*y
    q, y = Q(z0, e0), Y(z0, e0); d = lambda a, b: diff(g, (q, y), (a, b))
    bad = max(bad, abs(lap(n, f, z0, e0)-(4*q*d(2, 0)+8*y*d(1, 1)+2*n*d(1, 0)+4*y*d(0, 2)+2*(n-1)*d(0, 1))))
h = lambda w: c[6]*w+c[7]*w**3+c[8]*w**5; dh = lambda w: c[6]+3*c[7]*w**2+5*c[8]*w**4
R3 = lambda z, e: (e*h(z)+z*h(e))/2; gq = lambda z, e: (h(z)-h(e))/(z-e)
bad = max(bad, abs(lap(3, R3, z0, e0)-3*(dh(z0)+dh(e0))+z0*Dz(gq, z0, e0)+e0*De(gq, z0, e0)))
bad = max(bad, abs(lap(4, gq, z0, e0)))
print('(b) largest residual of the identities', nstr(bad, 3))

# (c) exact Kerr boundary data at complex points of rho = 1, value and zeta D_zeta
mp.dps = 90
j = mpf('0.8'); H1, H3 = mpf('0.37'), mpf('-0.21')
hh = lambda w: H1*w+H3*w**3; dhh = lambda w: H1+3*H3*w*w
b0s, b1s = mpf('0.3'), mpf('-0.45')                      # B_*(x) = b0s + b1s x
Bs = lambda w: b0s+b1s*(mpf(1)/2-(w*w+w**-2)/4)
# h_*' = (1-w^-2) B_*(x(w)), odd primitive:  B_* = p + q (w^2+w^-2)
p_, q_ = b0s+b1s/2, -b1s/4
hs = lambda w: p_*(w+1/w)+q_*(w**3/3-1/w-w+w**-3/3)
dhs = lambda w: (1-w**-2)*Bs(w)
print('(c) h_*(1/w)-h_*(w), h_*\' - (1-w^-2)B_*:', nstr(abs(hs(1/mpc('0.3', '0.2'))-hs(mpc('0.3', '0.2'))), 2),
      nstr(abs(diff(hs, mpc('0.3', '0.2'))-dhs(mpc('0.3', '0.2'))), 2))
def kerr(a1, b1, M, a):
    c2 = M*M-a*a; YW2 = -(a1-b1)**2/4; zW = (a1+b1)/2; R2 = a1*b1
    s = sqrt((R2+c2)**2-4*c2*zW*zW); s = s if (s/(R2+c2)).real > 0 else -s
    X2 = (R2+c2+s)/2; X = sqrt(X2); X = X if X.real > 0 else -X
    y2 = zW*zW/X2; N = X2-M*M+a*a*y2
    U = log(N/((X+M)**2+a*a*y2))/2; al = -2*M*a*(X+M)/((X2-c2)*N); k = log(N/(X2-c2*y2))/2
    return U, al, k                                        # omega_K = Y_W^2 * al
Hf = lambda w: hh(w)+hs(w); dHf = lambda w: dhh(w)+dhs(w)
for e in (mpf(10)**-12, mpf(10)**-14):
    M, a = e, j*e; res = []
    ff = lambda w: w+e*e*(mpf(3)/4*w+1/(4*w)+Hf(w)); dff = lambda w: 1+e*e*(mpf(3)/4-1/(4*w*w)+dHf(w))
    for z in (mpc('0.3', '0.2'), mpc('0.02', '0.013'), exp(mpc(0, '0.7')), 1+mpc(1, 2)*mpf(10)**-9):
        et = 1/z; x = Y(z, et); C = 1-x
        u = lambda z_, e_: (kerr(ff(z_), ff(e_), M, a)[0]-e*(z_*e_-3)/2-e*e*(mpf(9)/10*z_*e_-mpf(9)/20*(z_*e_)**2-mpf(9)/20))/e**3
        al = lambda z_, e_: ((ff(z_)-ff(e_))/(z_-e_))**2*kerr(ff(z_), ff(e_), M, a)[1]/e**2
        st = mpf(10)**-30
        dz = lambda F: (F(z+st, et)-F(z-st, et))/(2*st)*z
        u_lin = (et*Hf(z)+z*Hf(et))/2+mpf(2)/3-j*j/2+mpf(3)/2*j*j*C
        # (4.9) of the shared part: r-derivative of the fixed function is -1/2-3j^2P_2; zeta D_zeta = (r d_r + zeta d/dzeta on S)/2
        fix = (-mpf(1)/2-3*j*j*(3*C-1)/2+mpf(3)/2*j*j*(z*z-z**-2)/2)/2
        du_lin = dHf(z)/2-mpf(3)/4*Hf(z)/z-z*Hf(et)/4+fix
        kk = (kerr(ff(z), ff(et), M, a)[2]+(log(dff(z))+log(dff(et)))/2)/e**2-mpf(1)/2
        res += [abs(u(z, et)-u_lin), abs(dz(u)-du_lin), abs(al(z, et)+2*j), abs(dz(al)-3*j), abs(kk-(dHf(z)+dHf(et))/2)]
    print('    e =', nstr(e, 2), ' largest deviations of u, zD u, alpha, zD alpha, kappa:', [nstr(max(res[i::5]), 2) for i in range(5)])

# (d) geometry: Sigma = (rho-zeta^2)^2 chi, chi = G + small perturbation; b_0 = 0.01, iota = b_0/200, c = 0.0005
mp.dps = 20
b0 = mpf('0.01'); eps = b0/8; io = b0/200; cc = mpf('0.0005'); K = Es/(4*cc*cc); th3 = 1+3*eps
pert = mpf(10)**-10
al = [mpf(random.uniform(-1, 1)) for _ in range(4)]
chi = lambda z, q: G(q)+pert*(al[0]+al[1]*q+(-(z-q/z)**2/4)*cc**2*(al[2]+al[3]*q))
Sig = lambda z, q: (q-z*z)**2*chi(z, q)
def crit(z): return findroot(lambda q: diff(lambda p: Sig(z, p), q), qs)
def dlt(z): return log(4*K*abs(z)**2/abs(Sig(z, crit(z))))
low = mpf(10); viol = 0; cnt = 0; rate = mpf(10)
for _ in range(250):
    z = cc*(1+eps*mpf(random.uniform(0.02, 2.9)))*exp(mpc(0, random.uniform(0, 6.283)))
    d0 = dlt(z); rc = crit(z)
    if d0 <= 0: continue
    if random.random() < .7: xi0 = mpf(random.uniform(-2, 2))*b0*mpf(random.random())**2
    else: xi0 = mpf(random.uniform(-0.25, 0.55))
    im = mpf(random.uniform(-1, 1))*(abs(xi0)+sqrt(d0))/10
    q = rc+mpc(xi0, im)
    w = min(1, (3*b0-abs(abs(q)-qs))/b0)
    if w <= 0: q = mpc(abs(q), 0)
    elif abs(mp.arg(q)) > io*w: q = abs(q)*exp(mpc(0, 1)*io*w*(1 if q.imag > 0 else -1))
    xi = q-rc
    if abs(xi.imag) >= (abs(xi.real)+sqrt(d0))/10: continue
    cnt += 1
    low = min(low, (1-abs(Sig(z, q)/(4*z*z))/K)/(d0+abs(xi)**2))
    # horizontal path
    et = q/z; um = log(th3*cc/abs(z)); um = min(um, -log(abs(q)))
    for i in range(1, 5):
        u_ = um*i/4; ar = mp.arg(q); a2 = max(0, abs(ar)-2*io*u_/b0)*(1 if ar > 0 else -1)
        q2 = abs(q)*exp(u_)*exp(mpc(0, 1)*a2); z2 = q2/et; d2 = dlt(z2); x2 = q2-crit(z2)
        if u_ > 0: rate = min(rate, (d2-d0)/u_)
        if abs(x2.imag) >= (abs(x2.real)+sqrt(d2))/10: viol += 1
print('(d) points', cnt, ' min (1-|s|/K)/(delta+|xi|^2) =', nstr(low, 4), ' violations along H-paths', viol, ' least growth rate of delta', nstr(rate, 6))

# (e) leading behaviour of the moment map at s_0 (A = 1): top coefficients x^n of (N_1,N_2) for beta = s^n, ell = s^n, against Lemma 4.3 and (4.5)
mp.dps = 60
lam = findroot(j2, 5.76); J1 = j1(lam); G1 = lambda r: 1-j1(lam*r)/(r*J1)
def jl_ratio(l, r):                                      # r^-l j_l(lam r) / j_l(lam), power series
    def ser(v):
        t = mpf(1); s = t; k = 0
        while fabs(t) > mpf(10)**-70 or k < 5:
            k += 1; t *= -v/(2*k*(2*l+2*k+1)); s += t
        return s
    return ser((lam*r)**2)/ser(lam**2)
rs = sqrt(qs); tab = {}
for n in (10, 20, 40, 80, 160):
    pts = [0, rs-mpf('0.35'), rs-mpf('0.1'), rs, rs+mpf('0.1'), rs+mpf('0.25'), 1]; sc = Es**n
    w = lambda r: jl_ratio(2*n+1, r)
    I = lambda p, ww: quad(lambda r: G1(r)**p*ww(r)*r**(4*n+4), pts)/sc
    one = lambda r: mpf(1)
    a0, a1, b0_, b1_ = I(n, w)/2, I(n+1, w)/2, I(n, one), I(n+1, one)
    N1b, N1l = a0, -lam*(n+2)*a1                          # N_1 from beta_n, ell_n
    N2b = 6/lam*(b0_-2*N1b); N2l = 6/lam*(-lam*(n+2)*b1_-2*N1l)+6*b1_
    D = N1b*N2l-N1l*N2b; m = mpf(n)
    tab[n] = [N1b/D/m**.5, -N2b/D*m**.5, N2l/D/m**.5, -N1l/D/m**1.5]
ks = [1/(12*ch*kap1*sqrt(pi)), mpf(3)/2*lam*(1-qs)/(12*ch*kap1*sqrt(pi)), 0, lam*ch/(12*ch*kap1*sqrt(pi))]
ks[2] = 1/(kap1*sqrt(pi))+lam*ch*ks[1]
for i, nm in enumerate(('ell <- N_2, n^(1/2) ', 'ell <- N_1, n^(-1/2)', 'beta <- N_1, n^(1/2)', 'beta <- N_2, n^(3/2)')):
    v = [tab[n][i] for n in (20, 40, 80, 160)]; ex = v[:]
    for p in (1, 2, 3): ex = [(2**p*ex[k+1]-ex[k])/(2**p-1) for k in range(len(ex)-1)]
    print('(e)', nm, 'predicted', nstr(ks[i], 7), ' n=40,80,160:', [nstr(t, 7) for t in v[1:]], ' extrapolated', nstr(ex[0], 7))

# (f) formula (8.1) against (1.1), random values
mp.dps = 30
rnd = lambda a=0.3, b=1.3: mpf(random.uniform(a, b)); worst = 0
for _ in range(20):
    e, F, R, m, y, T, L1 = rnd(0.01, 0.1), rnd(), rnd(), rnd(), rnd(0.1, 1), rnd(), rnd()
    al, ch, cw, cz = [rnd(-1, 1) for _ in range(4)]       # alpha, chi, first derivatives of chi in varpi and z
    sg = 1-16*e/5; es = 3*e/(4*pi)*sg; c0 = sqrt(3*e/(4*pi))*e; v = sqrt(y); Yy = v*R; om = e*e*y*al
    Gi = mp.inverse(mp.matrix([[-F, F*om], [F*om, Yy**2/F-F*om**2]])); wt = -sqrt(es)*T; wp = c0*y*ch*L1
    grad = (c0*(2*v*ch+y*cw))**2+(c0*y*cz)**2
    one = (-Gi[0, 0]*wt**2-2*Gi[0, 1]*wt*wp-Gi[1, 1]*wp**2-grad/(m*Yy**2)-es)/es
    two = T**2/F-1-e**4*F*y*al**2*T**2/R**2+2*e**3/sqrt(sg)*F*al*T*y*ch*L1/R**2 \
        - e**2/(sg*R**2)*(F*y*ch**2*L1**2+(y*(cw**2+cz**2)+4*ch*v*cw+4*ch**2)/m)
    worst = max(worst, abs(one-two))
print('(f) largest deviation of (8.1)', nstr(worst, 3))

# (g) Kerr-Schild form against Boyer-Lindquist form, coordinates (t, phi, r_B, theta)
worst = 0
for _ in range(8):
    M = rnd(0.01, 0.1); a = M*rnd(-2, 2); x0 = [rnd(), rnd(0, 6), rnd(0.8, 2), rnd(0.3, 2.8)]
    D = lambda x: x*x-2*M*x+a*a
    def chart(t, ph, rB, th):
        Z = mpc(rB, a)*mp.expj(ph+quad(lambda x: a/D(x), [1, rB]))*sin(th)
        return [t+quad(lambda x: 2*M*x/D(x), [1, rB]), Z.real, Z.imag, rB*cos(th)]
    Jm = mp.matrix(4, 4); hstep = mpf(10)**-9
    for k in range(4):
        up, dn = list(x0), list(x0); up[k] += hstep; dn[k] -= hstep; up, dn = chart(*up), chart(*dn)
        for i in range(4): Jm[i, k] = (up[i]-dn[i])/(2*hstep)
    rB, th = x0[2:]; _, X1, X2, X3 = chart(*x0); fac = 2*M*rB**3/(rB**4+a*a*X3**2)
    l = [1, (rB*X1+a*X2)/(rB**2+a*a), (rB*X2-a*X1)/(rB**2+a*a), X3/rB]
    ks_ = mp.matrix(4, 4); bl = mp.matrix(4, 4)
    for i in range(4):
        for k in range(4): ks_[i, k] = ((-1 if i == 0 else 1) if i == k else 0)+fac*l[i]*l[k]
    S = rB**2+a*a*cos(th)**2; s2 = sin(th)**2
    bl[0, 0] = -1+2*M*rB/S; bl[0, 1] = bl[1, 0] = -2*M*a*rB*s2/S; bl[1, 1] = s2*(rB**2+a*a+2*M*a*a*rB*s2/S)
    bl[2, 2] = S/D(rB); bl[3, 3] = S; dif = Jm.T*ks_*Jm-bl
    worst = max(worst, max(abs(dif[i, k]) for i in range(4) for k in range(4)))
print('(g) largest deviation of the Kerr-Schild form', nstr(worst, 3))
