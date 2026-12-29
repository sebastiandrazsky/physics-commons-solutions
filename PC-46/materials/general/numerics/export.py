"""raw solver output -> small self-contained text file (monomials in y=r^2, t=varpi^2 and in s)
python3 export.py raw.txt star.txt al      (exact change of basis with 100-digit arithmetic)"""
import sys, mpmath as mp
mp.mp.dps = 100
raw, out, al = sys.argv[1:4]
L = open(raw).read().split("\n"); mu, j, Nr, J, NL, S, *par = L[0].split(); Nr, J, NL = int(Nr), int(J), int(NL)
v = [mp.mpf(x) for x in L[1:] if x.strip()]
idx = [(n, jj) for jj in range(J+1) for n in range(Nr-jj+1)]; nc = len(idx)
def pmul(a, b):
    o = [mp.mpf(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for k, y in enumerate(b): o[i+k] += x*y
    return o
def jacobi(n, b):          # P_n^{(0,b)}(2y-1) in powers of y : sum_k (-1)^(n-k) C(n,k) (n+b+1)_k... with P(y=1)=1
    # P_n^{(0,b)}(x) = (-1)^n P_n^{(b,0)}(-x) = (-1)^n (b+1)_n/n! 2F1(-n, n+b+1; b+1; y)
    c = [mp.mpf(-1)**n*mp.rf(b+1, n)/mp.factorial(n)*mp.rf(-n, k)*mp.rf(n+b+1, k)/mp.rf(b+1, k)/mp.factorial(k) for k in range(n+1)]
    return c
def solid(l2):             # r^{2j} P_{2j}(cos) = sum_k a_k (z^2)^k y^{j-k},  z^2 = y - t  -> {(p,q):c}
    l = 2*l2; d = {}
    for m in range(l2+1):
        a = mp.mpf(-1)**m*mp.binomial(l, m)*mp.binomial(2*l-2*m, l)/mp.mpf(2)**l    # x^{l-2m}
        k = l2-m
        for q_ in range(k+1):
            key = (k-q_+m, q_); d[key] = d.get(key, mp.mpf(0))+a*mp.binomial(k, q_)*(-1)**q_
    return d
SOL = [solid(jj) for jj in range(J+1)]; JAC = {(n, jj): jacobi(n, mp.mpf(2*jj)+mp.mpf(1)/2) for n, jj in idx}
names = ["u", "alpha", "chi", "b", "kap"]; F = []
for f in range(5):
    d = {}
    for m, (n, jj) in enumerate(idx):
        c = v[f*nc+m]
        for (p, q), a in SOL[jj].items():
            for k, g in enumerate(JAC[n, jj]): d[p+k, q] = d.get((p+k, q), mp.mpf(0))+c*a*g
    F.append(d)
def cheb2mono(a):          # sum a_n T_n(2 s/S - 1), times s
    S_ = mp.mpf(S); x = [mp.mpf(-1), 2/S_]; T0, T1 = [mp.mpf(1)], x; o = [a[0]]
    for n in range(1, len(a)):
        o = [ (o[i] if i < len(o) else 0)+(a[n]*T1[i] if i < len(T1) else 0) for i in range(max(len(o), len(T1)))]
        T2 = pmul([2*t for t in x], T1); T2 = [T2[i]-(T0[i] if i < len(T0) else 0) for i in range(len(T2))]; T0, T1 = T1, T2
    return [mp.mpf(0)]+o
o = nc*5; Lc, Bc, tau, sig2 = cheb2mono(v[o:o+NL]), cheb2mono(v[o+NL:o+2*NL]), v[-2], v[-1]
w = lambda x: mp.nstr(x, 30, min_fixed=0, max_fixed=0)
with open(out, "w") as fh:
    fh.write(f"""# Rotating perfect-fluid ball with a prescribed vacuum exterior, computed by solve.py. Floating point, NOT an exact solution
# line "exterior beta gamma delta": xi = (1-E)/(1+E) = M (z + i beta)/(z^2 + i gamma z + delta) on the axis, beta, gamma in units of M, delta in units of M^2
# Law p = al (eps - eps_s), g = 1/al - 1
# Units G=c=1. e = mu^2, mass M = e, angular momentum j e^2. Body: r <= 1 in isothermal coordinates (varpi, z), r^2 = varpi^2 + z^2.
# y = r^2, t = varpi^2. A field line "name p q c" means the term c * y^p * t^q.
# eps_s = 3 e/(4 pi) (1 - (16+g) e/5 + e^2 sig2), c0 = sqrt(3 e/(4 pi)) e, T0 = exp(-2 e)(1 + e^3 tau), s = t chi, psi = c0 s
# U = e (y-3)/2 + e^2 (18 y - 9 y^2 - 9)/20 - e^2 (3 g/40) (1-y)^2 + e^3 u        F = exp(2U)
# om = e^2 t alpha,  rho = varpi (1 + e^2 ((3 y - y^2)/4 + b)),  k = e^2 ((3 y - y^2)/4 + kap),  m = exp(2k)/F
# w_phi = c0 L(s),  w_t = -sqrt(eps_s (T0 + 2 e^2 B(s))),  L = sum L_n s^n,  B = sum B_n s^n
# metric: -F (dt+K^t)^2 + 2 F om (dt+K^t)(dphi+K^phi) + (rho^2/F - F om^2)(dphi+K^phi)^2 + m (dvarpi^2 + dz^2)
# d_varpi K^A_z - d_z K^A_varpi = 16 pi (m/rho) G^AB W_B,  W_A = int_0^psi w_A dpsi
# fluid: H + q H^(-g) = -(G^AB w_A w_B)/eps_s, q = |d psi|^2/(m rho^2 eps_s); N = H^(g/2); p = eps_s (H^((g+2)/2)-1)/(g+2),
# eps = eps_s + p/al, u_a = w_a/(eps_s H)^(1/2), w_varpi = d_z psi/(N rho), w_z = -d_varpi psi/(N rho)
""")
    fh.write(f"exterior {' '.join(par)}\nmu {mu}\nj {j}\nal {al}\nresolution {Nr} {J} {NL}\ntau {w(tau)}\nsig2 {w(sig2)}\n")
    for n, c in enumerate(Lc):
        if n: fh.write(f"L {n} {w(c)}\n")
    for n, c in enumerate(Bc):
        if n: fh.write(f"B {n} {w(c)}\n")
    for nm, d in zip(names, F):
        for (p, q) in sorted(d, key=lambda k: (k[1], k[0])): fh.write(f"{nm} {p} {q} {w(d[p,q])}\n")
