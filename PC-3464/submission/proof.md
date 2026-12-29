# A five-parameter family of regular black rings in five-dimensional minimal supergravity

Problem PC-3464 of OpenRSI Physics Commons. 28 December 2026.

**Status.** This text has not been peer reviewed. The field equations are proved in Lean 4 at every point outside the horizon and off the axes, for the family of Theorem 1 and for the extremal branches A and B, together with the Lorentzian signature there. The rest (axes, horizon, infinity, causality, charges, branch C, near-horizon geometries) is a written proof that uses exact computer algebra. It is not machine-checked beyond the programs in `src/`, which `verify.sh` runs.

**Summary.** Feldman and Pomeransky (arXiv:1406.4617) gave the local black ring solution of five-dimensional U(1)^3 supergravity in closed form, and with equal charges the one of minimal supergravity. They stated, without proof, that removing the singularities leaves a regular family with the full number of parameters. We prove this for minimal supergravity: we solve the regularity conditions in closed form and obtain asymptotically flat, stationary, non-extremal black rings with horizon S^1 x S^2 that are regular and causal on and outside the horizon, and whose mass, two angular momenta, electric charge and dipole charge are independent. We give closed formulas for these charges and three four-parameter extremal limits with their near-horizon geometries. The local solution is not new. New are the proof, the solved regularity conditions and the closed charges (Section 8).

Every formula that the proof uses is printed here or is a coefficient list in `data/`. The code blocks named `formulas:` and `identities:` are read and evaluated by the programs. Formulas in the running text are not read by them (Section 7.2).

## 0. Results

Theory: R_MN = (3/2)(F_MP F_N^P - (1/6) g_MN F^2), d*F + F^F = 0 in one orientation, F = dA, G = 1. With curly F = (sqrt3/2) F this is the bosonic sector of minimal 5D supergravity.

**Theorem 1.** Let L' > 0 and

    D' = { (m,w,q,b) :  |m| < 1/3,  4 < w < (1-|m|)^2/m^2 (no upper bound at m = 0),  |b| < 1,  F+ > 0,  F- > 0 },      F+- = 1 - al +- q(1-m)(w-4),   al = q^2 (w-4)((1-m)^2-m^2 w).

For every point of (0,oo) x D' the explicit fields (1.2)-(1.4) solve the field equations and describe a black ring:

1. The exterior is asymptotically flat. The horizon is a non-degenerate Killing horizon (temperature > 0) with cross-section S^1 x S^2. Metric and field strength are analytic outside the horizon and on the axes, and they extend analytically across the future horizon and across the past horizon, each in its own chart.
2. There is no conical singularity, no Dirac-Misner string and no curvature singularity outside or on the horizon. The field strength is globally regular; for D != 0 the gauge potential needs two patches on the S^2.
3. There is a function T whose gradient is timelike everywhere outside the horizon. So the exterior is stably causal. No closed causal curve exists in the exterior together with the future horizon. The region behind the horizon is not studied.
4. M, Q, J_S1, J_S2, D, the horizon area and the surface gravity are the closed expressions of Section 4, and M > |Q|.
5. The Jacobian of (M, J_S1, J_S2, Q, D) with respect to (L',w,m,q,b) is not zero on a dense open subset of (0,oo) x D'. So the five charges are independent, and their image contains an open set of R^5.

D' is connected. The slices m = 0, m = b = 0 and q = b = 0 of the family are the Suzuki-Tomizawa rings, the Pomeransky-Sen'kov rings and the balanced dipole rings of Emparan (Section 6).

**Corollary 1.** The five charges do not determine the ring. There is a non-empty open set in R^5 of which every point is the value of (M, J_S1, J_S2, Q, D) for at least two rings of Theorem 1 with different horizon areas. There is also a non-empty open set of values (M, J_S1, J_S2, Q) at which D takes all values of an interval. (Section 4.5.)

**Theorem 2.** We give three four-parameter extremal limits of the family. Each is explicit, solves the field equations, and has properties 2 and 3 of Theorem 1. Property 1 holds with "non-degenerate (temperature > 0)" replaced by "degenerate (temperature zero)"; the horizon area is finite and not zero, and M > |Q|.

* A: 0 < m < 1/3, w = (1-m)^2/m^2.   B: -1/3 < m < 0, w = (1+m)^2/m^2.   In both, |b| < 1 and F+, F- > 0.
* C: w -> 4 with |m| < 1/3, |b| < 1 fixed, after rescaling u, v and q (Section 5.3). Parameters (L',p,b,s) with 0 < p < sqrt3, m = (1-p^2)/(3+p^2), s > (1+p^2)/(2p).

On each branch (J_S1,J_S2,Q,D) are independent on a dense open subset. The near-horizon geometries are explicit (Section 5.4). With J1 = J_S1/pi, J2 = J_S2/pi, Q3 = Q/(3 pi) the area is

    A_H = 8 pi^2 sqrt(+-F),    F = J2^2 + 3 J2 Q3 D + J1 D^3/4 + 3 Q3^2 D^2,    + on A and C, - on B.

The slice p = 1 of C is the extremal limit of the Suzuki-Tomizawa ring, and p = 1, b = 0 is the extremal Pomeransky-Sen'kov ring. The supersymmetric ring of Elvang, Emparan, Mateos and Reall is the limit s -> oo, |b| -> 1 of C at fixed p and s(1-|b|). We do not prove that A, B and C are all extremal limits of the family.

**What this settles and what it does not.** Elvang, Emparan and Figueras (hep-th/0412130) conjectured a non-supersymmetric ring with five independent parameters (M, J1, J2, Q, D). Theorem 1 proves that such rings exist and gives them in closed form. PC-3464 asks for "the general" family. We prove this in the sense of a family with as many parameters as independent charges. We do not prove that every regular ring of the theory belongs to it, and we do not describe the set of values that the charges take. No uniqueness or classification statement is made.

**How the proof is divided.** Written arguments: the reduction of the field equations to polynomial identities (2.1-2.3), the sign of the conformal factor (3.1), the maximum principle (3.3), continuity (3.4), smoothness and causality (3.5), the area and temperature (4.3), and the passage to the limits (5). Exact computation: polynomial and rational identities, and one Bernstein positivity certificate (3.2). No floating-point number enters the proof.

## 1. The solution

### 1.1 Parameters

    q1(x) = x^2+(w-2)x+1,   q2(x) = m^2x^2 - T0 x + 1,   T0 = 1+m^2-m^2 w,   g = q1 q2,   w = (r+1)^2/r with r > 1,   rho = r^{-1/2},   z = rho+1/rho = sqrt(w) > 2.

Other parameter functions (k, E, balance value c, al, F+-, p_psi = pps, p_phi = pph):

```formulas:par
k   = w-4
E   = (1-m)^2-m^2*w
T0  = 1+m^2-m^2*w
c   = -b*(3*m-b^2)/(1-3*m*b^2)
al  = q^2*k*E
vs  = q*(1-m)*k
Fp  = 1-al+vs
Fm  = 1-al-vs
pps = 1-al+c*vs
pph = c*(1-al)+vs
n3  = 1-3*m*b^2
```

Here and below `Fp`, `Fm` are F+, F-. The roots of q1 are x3 = -r and x1 = -1/r. As T0^2-4m^2 = E(E+4m) and E(E+4m) = ((1+|m|)^2-m^2w)((1-|m|)^2-m^2w), on D' we have T0 > 2|m| and

(1.1)   x3 = -r < x1 = -1/r < 0 < x2 = 2/(T0+delta) < x0,    x0 x2 = 1/m^2,    delta = sqrt(T0^2-4m^2) > 0      (x2 = 1, x0 = oo, delta = 1 at m = 0).

E > 0 on D' (E = (1-|m|)^2-m^2w for m > 0, and for m < 0 the first term is (1+|m|)^2). From F+ + F- > 0: al < 1. So 0 <= al < 1. With z|m| < 1-|m| the base of D' is { z > 2, |m| < 1/(1+z) }. We also use the larger set

    DD = { z > 2, |m| <= 1/(1+z), |b| < 1, F+ > 0, F- > 0 },

which contains the extremal branches |m| = 1/(1+z) (x2 = x0 = 1/|m|).

*|c| < 1 on DD.* (1-3mb^2)(1-c) = (1-b)(1+(1+3m)b+b^2) and (1-3mb^2)(1+c) = (1+b)(1-(1+3m)b+b^2). The quadratics have discriminant (1+3m)^2-4 < 0, and 1-3mb^2 > 0. (Checked in `positivity.py`.)

Symmetry: (q,b) -> (-q,-b), with one angle and the sign of A reversed, maps the family to itself.

### 1.2 Metric and gauge field

`data/polys2.txt` lists, as its first ten entries, the polynomials with integer coefficients in (u,v,w,m,q,c,b) that define the solution: X, N^{phi phi}, N^{psi psi}, N^{phi psi}, N^{t phi}, N^{t psi}, n_tt, a_t, a_phi, a_psi (`X Npp Nss Nps Ntp Nts ntt at ap as` in the file; p = phi, s = psi; the ten further entries `bT` to `y22` are dual potentials and are not used here). Put N^{tt} = n_tt/(u-v)^2 and P = X/(m-1).
Coordinates: t, phi, psi, u in [x3,x1], v in [x1,x2]. Here g(u) < 0 < g(v) in the interior.

(1.2)   ds^2 = L'^2 { g_mn dx^m dx^n + (P/(w^2(u-v)^2)) ( -du^2/g(u) + dv^2/g(v) ) },      m,n in {t,phi,psi},
(1.3)   g^{mn} = (u-v)^2 N^{mn}/(g(u) g(v) X),
(1.4)   A = L' { a_t dt/((1-b^2)X) + (a_phi dphi + a_psi dpsi)/X }.

(1.5)   det g_mn = g(u)g(v)/(u-v)^4   (identity A5 of Section 2).

u = x1, u = x3, v = x1 are axes, v = x2 is the horizon, and the corner u = v = x1 is spatial infinity. In all following sections c is the balance value in `par`, unless it is said that c is free.

X and N are quadratic and quartic in each of u and v. Appendix A gives closed forms of all of them; they take about one page. The shortest is X = (m-1) P with P = `Pc` (c free):

```formulas:Pc
s   = 1-u
t   = 1-v
mu  = 2*m/(1-m)
ee  = E/(1-m)^2
qt  = q*(1-m)
p   = s*t
S   = s+t
G1  = 2*(w+p)-w*S
N1  = G1-mu*w*(w+p-2*S)/2
Pc  = w^2*(s-1)*(1+al^2*b^2*c^2) - w^2*(t-1)*(b^2+al^2*c^2)
      + t^2*s*(w-s)*(al^2+b^2*c^2) - s^2*t*(w-t)*(c^2+al^2*b^2)
      + mu*w*b*c*(s-t)*(w-p)*(1+al)^2 + 2*ee*qt*(1+al)*c*(1-b^2)*(w-p)*G1
      + b*(1-c^2)*mu*w*(s-t)*qt*(1+al)*N1
      + (1-b^2)*(1-c^2)*( 2*ee*qt^2*N1*G1 - qt^2*N1^2 - al*w*((w+p)*S-4*p)/2 )
      + al*w*(s-t)*(w-p)*(1+b^2)*(1+c^2)/2
```

(1.6)   X = (m-1) Pc,         (1.7)   a_t = atc (c free, p and S as above):

```formulas:at
ka1 = -c*((1-m)*b*c+m*(1+b^2))
ka2 = (1-m)*b+m*c*(1+b^2)
atc = w*(1+al)*(u-v)*( w*ka2+p*ka1 - al*(w*ka1+p*ka2)
      - q*m*(1+b^2)*(1-c^2)*( (m*w-2*(1-m))*(w+p) + (1-3*m)*w*S ) )
```

### 1.3 Values on the edges

With c1 = (1-m)w^2 > 0 the matrix N has rank one on every line u = x_i and v = x_i. For the axes:

(1.8)   N^{mn}(x_i,v) = -c1 x_i g(v) n1^m n1^n  (i = 1,3),        N^{mn}(u,x1) = c1 x1 g(u) n2^m n2^n,        N^{mn}(u,x2) = c1 x2 g(u) nu^m nu^n,

(m,n over t,phi,psi, tt included), with n1 = (tau1, p_phi, -p_psi), n2 = (tau2, p_psi, -p_phi),

```formulas:tau
ta  = b^6-9*m^2*b^4-3*m*b^2*(b^2-1)
tb  = 1-9*m^2*b^2+3*m*b^2*(b^2-1)
tau1 = ( (1-9*m^2)*b^3*(1-al)*(w-2)
      + q*k*(1+b^2)*( (1+b^4)*(m^2*w+m-1) + b^2*((6*m^3-4*m^2)*(w-2)+3*m^3+m^2-m+1) ) )/n3
tau2 = ( ta/r+tb*r - al*(ta*r+tb/r)
      - q*k*b*( 3*m^2*(1+m)*(1+b^4)*w + b^2*(2*(1-m)-22*m^2-18*m^3-(18*m^3+2*m^2)*(w-2)) ) )/n3
```

and nu = (nut, nuf, nup) at h = x2 (nut = nu^t, nuf = nu^phi, nup = nu^psi):

```formulas:nu
nuf = 1 - ( 2*q*c*(1+m*h)*E + m*al*(h-1) )/(1-m^2*h)
nup = c*al + ( 2*q*(1+m*h)*E - m*c*(h-1) )/(1-m^2*h)
nut = -(1+3*m*h^2*b^2)/h - b*c*(3+m^3*h^2*b^2)*(h-1)/(h*(1-m^2*h))
      - q*(b*(3*m+b^2)+c*(1+3*m*b^2))*(w-2)*(1+m*h)*E/(1-m^2*h)
      + al*( (3*b^2+m^3*h^2)*(h-1)/(h*(1-m^2*h)) + b*c*(3*m*h^2+b^2)/h )
```

The same vector n1 occurs at u = x1 and at u = x3: tau1 depends on r only through w. This is where c = c(b) is needed. Also p_psi^2-p_phi^2 = (1-c^2)F+F- > 0, so n1, n2 are linearly independent. The gauge field satisfies

(1.9)   A(n1) = L' Ph1 on u = x1,   A(n1) = L' Ph3 on u = x3,   A(n2) = L' Ps1 on v = x1,   A(nu) = L' Ps2 on v = x2,      all constant,

```formulas:axisgauge
pa  = 3*m^2*b^2*(b^2+2)-m*b^4*(b^2-1)-b^2
pb  = 3*m^2*b^2*(2*b^2+1)+m*(b^2-1)-b^4
R1  = m^2*(3*m-1)*(1+b^2)^2*(w-2)+3*m^3*(1+b^4)+m^2*(3*b^4+4*b^2+3)-m*(b^4-4*b^2+1)-1-b^4
Ph1 = -( pa*r+pb/r - al*(pb*r+pa/r) - q*k*b*R1 )/((1-b^2)*n3)
Ph3 = -( pa/r+pb*r - al*(pb/r+pa*r) - q*k*b*R1 )/((1-b^2)*n3)
pc  = 3*m^2*(1+2*b^2)-2*m*b^2*(b^2-1)-1
pd  = 3*m^2*b^2*(b^2+2)+2*m*(b^2-1)-b^4
R2  = (6*m^3*b^2-m^2*(1+b^4))*(w-2)+3*m^3*b^2-m^2*(b^4-7*b^2+1)-m*(b^4-3*b^2+1)-b^2
Ps1 = -( b*(pc*r+pd/r) - al*b*(pd*r+pc/r) - q*k*(1+b^2)*R2 )/((1-b^2)*n3)
Dhat = -(1+al)*(r^2-1)*(m-b^2+3*m^2*b^2+m*b^4)/(r*n3)
```

(Ps2 is printed in Appendix A), and

(1.10)   Ph1 - Ph3 = Dhat.

Values of P at two corners:

```formulas:corner
G1c = (r-al)-b*(1-r*al)+(1-b)*m*q*k*(r+1)
G2c = (r-al)+b*(1-r*al)-(1+b)*m*q*k*(r+1)
P11 = w^2*(1-b^2)*(1-c^2)*Fp*Fm/r
P31 = w^2*(1-c^2)*G1c*G2c/r
```

(1.11)   P(x1,x1) = P11 > 0,         (1.12)   P(x3,x1) = P31.

(1.6)-(1.12) are identities of rational functions, proved by `boundary.py` (with w = (r+1)^2/r on the axes and w = (h-1)(1-m^2h)/(m^2h) at a root h of q2, m != 0, where E = (1-mh)^2/h). At m = 0 the third part of (1.8) and the constancy of A(nu) follow by continuity: x2, nu and all fields are continuous there.

## 2. Field equations

**Proposition 1.** For independent (u,v,w,m,q,c,b) the fields (1.2)-(1.4) satisfy, as rational functions,

    R_MN = (3/2)( F_MP F_N^P - (1/6) g_MN F^2 ),     d_M( sqrt(-g) F^{MN} ) = -(1/4) eps^{NABCD} F_AB F_CD,     eps^{t phi psi u v} = +1.

So they hold wherever m != 1, w != 0, u != v, g(u)g(v)X != 0, b^2 != 1; in particular for m = 0, m < 0 and for every c.

### 2.1 Reduced equations

L' drops out (g -> L'^2 g, A -> L' A preserves the equations); set L' = 1. Let s = u-v, G = g(u)g(v), h = (P/(w^2s^2))(-du^2/g(u)+dv^2/g(v)), W^{uu} = -g(u)/s^2, W^{vv} = g(v)/s^2, and

    J^{n,i} = W^{ii} g^{nk} d_iA_k,        t = sum_i W^{ii} g^{pq} d_iA_p d_iA_q        (i in {u,v}).

For a block-diagonal metric with three commuting Killing vectors and tau^2 = |det g_mn|,

    R_m^n = -(1/(2 tau sqrt h)) d_i( tau sqrt h h^{ij} (d_jg g^{-1})_m^n ),   R_mi = 0,   R_ij = K h_ij - D_iD_j ln tau - (1/4) tr(g^{-1}d_ig g^{-1}d_jg),

K the Gauss curvature of h. By (1.5) tau sqrt h h^{ii} = W^{ii}. With d_ig g^{-1} = -g d_ig^{-1} the equations are

    (Max)    d_i J^{n,i} = 2 eps^{npq} d_uA_p d_vA_q,
    (Ein)    E_m^n := -d_i( W^{ii} g_mk d_i g^{kn} ) + 3 d_iA_m J^{n,i} - delta_m^n t = 0,
    (uv), (uu-vv), (uu+vv)    the three components of R_ij = (3/2)( g^{mn} d_iA_m d_jA_n - (1/6) h_ij F^2 ).

The (m,i) Einstein and the (i) Maxwell equations vanish by the block form. Two remarks.

*Six components of (Ein) suffice* (n = phi, psi; m = t, phi, psi). The source terms cancel in the trace, so E_m^m = d_i(W^{ii} d_i ln|det g_mn|). With (1.5) this is -s^{-4} times

    s^2 (g''(u)-g''(v)) - 6s (g'(u)+g'(v)) + 12 (g(u)-g(v)),

which is zero for every polynomial g of degree <= 4 (insert 1, x, ..., x^4). So E_t^t = 0 as well. E^{kn} = g^{km}E_m^n is symmetric and its columns phi, psi vanish, so only E^{tt} is left, and 0 = E_t^t = g_tt E^{tt} with g_tt not identically zero (it is -v/u at q = c = b = 0).

*The constant (m-1)w^2 in the conformal factor does not matter*: h enters only through W^{ii}, which does not contain it, and through D_iD_j and h_ijF^2, which do not change under h -> const h (F^2 scales inversely).

### 2.2 Pole structure

`src/field/derive.py` finds eleven more integer polynomials by exact division: alpha_t, Gh_tt, Gh_tp, Gh_ts, Gh_pp, Gh_ps, Gh_ss, r^t, r^p, r^s, pt. They are not trusted; the relations below determine them and are part of the certificate.
The first one is

```formulas:alphat
alt = (at-b*X)/(1-b^2)
```

(`alt` = alpha_t, `at` = a_t). Let a = (alpha_t, a_phi, a_psi). Up to the constant b/(1-b^2) in A_t, A_m = a_m/X. With a,b in {phi,psi}:

    (A1)  a_t = (1-b^2) alpha_t + bX
    (A2)  n_tt alpha_t + s^2 N^{tb}a_b = X r^t,      N^{at}alpha_t + N^{ab}a_b = X r^a
    (A3)  g_mn = -A_mA_n + Gam_mn/X  is the inverse of (1.3), with Gam_tt = Gh_tt, Gam_ta = Gh_ta, Gam_ab = Gh_ab/s^2     (9 identities)
    (A4)  alpha_t r^t + s^2 a_b r^b = X pt
    (A5)  n_tt (N^{pp}N^{ss}-(N^{ps})^2) - s^2 ( N^{ss}(N^{tp})^2 - 2N^{ps}N^{tp}N^{ts} + N^{pp}(N^{ts})^2 ) = G^2X^3,   which is (1.5).

### 2.3 Cleared numerators

Write S^a_i = N^{ak}d_ia_k - r^a d_iX (a = phi,psi), S^t_i = n_tt d_i alpha_t + s^2N^{tb}d_ia_b - r^t d_iX. By (A2), J^{a,u} = -S^a_u/(g(v)X^2) and J^{a,v} = S^a_v/(g(u)X^2), and the same with an extra factor 1/s^2 for n = t. With

    Lam_{m,i}^a = Gam_mk d_iN^{ka} - a_m d_i r^a   (N^{tt} does not occur),      H = GX g^{-1},   r~ = (r^t, s^2 r^a),
    Q_ij = d_ia.H.d_ja - d_iX (d_ja.r~) - d_jX (d_ia.r~) + d_iX d_jX pt,

(A2)-(A4) give g_mk d_ig^{ka} = (s^2/(GX)) [ a_mS^a_i/X^2 + Lam^a_{m,i}/X ] + delta_m^a d_i ln(s^2/(GX)) and g^{pq}d_iA_pd_jA_q = Q_ij/(GX^3). The X^{-4} terms cancel in (Ein), and

    GX^3 E_m^a = g(u)[ a_m d_uS^a_u - 2 d_ua_m S^a_u + X d_uLam_u - 2 d_uX Lam_u ] - g(v)[ the same with v ] - delta_m^a GX^3 (B + t),
    B = d_i( W^{ii} d_i ln(s^2/(GX)) ),      GX^3 s^2 t = -g(u)Q_uu + g(v)Q_vv.

For the (u,v) block let M = -a a^T + X Gam, gam_i = d_i ln G, x_i = d_i ln X, sig_i = d_i ln s. (A3) gives H M = X^3 G and (A5) gives tr(H^{-1}d_iH) = d_i ln(G^2X^3s^4), so

    tr(d_ig^{-1} d_jg) = tr(d_iH d_jM)/(GX^3) - 4 gam_i x_j - 6 x_ix_j - 8 sig_i x_j - (gam_i+x_i)(gam_j-4 sig_j).

The routine `residuals` in `src/field/certify.cpp` (110 lines) evaluates these numerators, multiplied by the least power of s that clears them, without any division. It returns 27 polynomials with integer coefficients:
(A1), (A2) x3, (A3) x9, (A4), (A5), (Max) x3, (Ein) x6, (uv), (uu-vv), (uu+vv). Proposition 1 says that they are zero.

### 2.4 Deterministic evaluation

The same routine is a C++ template. With a degree type (max for +, sum for *) and an L1-norm type (+ for +, * for *) it gives, from the exact degrees and norms of the inputs, bounds for exactly the evaluated expression (`certify bounds`):

    degree in (u,v,w,m,q,c,b) <= (14,14,26,23,12,6,9),       every coefficient < 2.98 * 10^22.

**Lemma 1.** Let f in Z[x1..x7] have deg_{xi} f <= d_i and let p be a prime. If f = 0 mod p on a product grid with d_i+1 nodes, distinct mod p, in direction i, then p divides all coefficients of f. If this holds for two primes and all |coefficients| < p p', then f = 0.
*Proof.* A polynomial of degree <= d over a field with d+1 zeros is zero; induct on the number of variables. The second claim is the Chinese remainder theorem. []

The program evaluates the 27 polynomials on the grid of 15 x 15 x 27 x 24 x 13 x 7 x 10 = 132,678,000 consecutive integer nodes modulo p = 2305842009213693919 and p' = 2305841009213693947 (p p' = 5.3 * 10^36). All residues are zero. With Lemma 1 this proves Proposition 1. []

*Cross-check, not used.* `brute.cpp` builds the 5x5 metric and evaluates Christoffel symbols, Ricci tensor and the Maxwell-Chern-Simons vector from their definitions at random points modulo a prime. For constant parameters all 30 components vanish. When q, c, b are replaced by arbitrary functions of (u,v), the reduced residuals of 2.3 agree with the unreduced ones, component by component. This tests the written reduction off shell.

*Lean proof.* A second proof of the field equations, separate from the grid certificate, is given in Lean 4 with Mathlib (`Ring5.five_parameter_family` in `lean/Ring/Final.lean`). It states: let L' > 0, w > 4, |m| < 1, m^2w <= (1-|m|)^2, |b| < 1, F+ > 0, F- > 0 and c = c(b). Then at every point with x3 < u < x1 < v < x2 the metric and the gauge field are smooth, the metric has Lorentzian signature, and both field equations hold. Curvature and field strength are written out from their definitions. The theorem uses only the axioms propext, Classical.choice and Quot.sound.

This covers the open exterior for Theorem 1 and for the extremal branches A and B. It does not cover branch C, the axes, the horizon, infinity, conical or Dirac-Misner conditions, the charges, their independence, or causality.

In Lean the metric is defined by the right side of (A3), g_mn = -A_mA_n+Gam_mn/X, and the gauge field has alpha_t/X in place of a_t/((1-b^2)X), which by (A1) changes A_t by a constant. Two links to the text are outside Lean. That this metric is the inverse of (1.3) is (A3), which the grid certificate proves. That the coefficient lists in the Lean files are those of `data/polys2.txt` and `data/derived.txt` is checked by `src/lean_tables.py`. The Lean files were compiled in one run from an empty state; the output is in `lean/build_output.txt`. `verify.sh` does not run Lean; a rebuild takes about three hours.

## 3. Positivity, causality, regularity

R = [x3,x1] x [x1,x2]. T is the linear function of (t,phi,psi) with dT(d_t) = 1, dT(n1) = dT(n2) = 0. It exists and is continuous in the parameters because n1, n2, d_t are independent. Write g^{TT} = g^{mn}d_mT d_nT, N^{TT} = N^{mn}d_mT d_nT, T(V) = dT(V).

### 3.1 P > 0

**Proposition 2.** P > 0 on the closed rectangle R for all parameters in DD, for every c with |c| < 1.

*Notation.* In R^{1,1}: <a,a'> = a0a0'-a1a1', |a|^2 = <a,a>. `vec`, `dot` are vectors and this product. With z = rho+1/rho:

```formulas:lorentz
w   = z^2
x1  = -rho^2
x3  = -1/rho^2
y   = vs/(1-al)
mu  = 2*m/(1-m)
ee  = E/(1-m)^2
J   = z*(mu+ee/(1+mu))
K   = k+4*ee*y^2
rK  = (1/rho-rho)*(1+al)/(1-al)
hv  = vec(1,-y)
fv  = vec(1,-mu*y)
gv  = vec(1,-mu^2*y)
Cv  = vec(k,4*ee*y)
eh  = rK*vec((1+c^2)/(1-c^2), 2*c/(1-c^2))
mh  = z*rK*vec((1+b^2)/(1-b^2), -2*mu*b/(1-b^2))
Tt  = (v-x1)/(rho*(v-x3))
TT  = Tt+1/Tt
SS  = 1/Tt-Tt
Q0  = Tt*( dot(eh+z*fv-2*Tt*hv, mh-Cv) + 4*dot(hv, TT*hv-z*fv) )
Q2  = Tt*( dot(eh-z*fv+(2/Tt)*hv, mh+Cv) + 4*dot(hv, TT*hv-z*fv) )
Q1  = Tt*( TT*(z^3*(1-mu^3*y^2)+dot(eh,mh)) + SS*(z*dot(fv,mh)+dot(eh,Cv)) - 8*(w-2-2*y^2+4*ee*y^2) )
```

```identities:lorentz
4*k^2*Pc == (1-al)^2*(1-b^2)*(1-c^2)*(v-x3)^2*( rho^2*(u-x3)^2*Q0 + rho*(u-x3)*(x1-u)*Q1 + (x1-u)^2*Q2 )
K == rK^2
K == w*(1-mu^2*y^2)-4*(1-y^2)
dot(hv,Cv) == K
w*gv == 4*hv+Cv
J == z*(1-m^2*(w-3))/(1-m^2)
m^2*v^2-T0*v+1 == ((m^2*x1^2-T0*x1+1)/(x1-x3)^2)*(v-x3)^2*(Tt^2-J*Tt+1)
J*hv-z*fv == -(z/(4*(1+mu)))*vec(mu^2*k, 4*ee*y)
```

```formulas:Wid
nn  = mu*w/(4*(1+mu))
dv  = J*hv-z*fv
m0  = z*rK*(1+b^2)/(1-b^2)
m1  = z*rK*2*b/(1-b^2)
```

```identities:Wid
m0^2-m1^2 == w*K
K*dot(mh+Cv,mh+Cv)-dot(dv,mh+w*gv)^2 == ( K*(k*(m0+w)^2+4*ee*(m1+w*y*mu)^2) - nn^2*(mu*k*(m0+w)+4*ee*y*(m1+w*y*mu))^2 )/w
K*dot(mh-Cv,mh-Cv)-dot(dv,mh-w*gv)^2 == ( K*(k*(m0-w)^2+4*ee*(m1-w*y*mu)^2) - nn^2*(mu*k*(m0-w)+4*ee*y*(m1-w*y*mu))^2 )/w
K-nn^2*(mu^2*k+4*ee*y^2) == (1-y^2)*k*(1-(1-ee)^2/(1+mu)^2) + y^2*(1-mu^2)*w*((1+mu)^2-(1-ee))/(1+mu)^2
2*z^3*(1-mu^3*y^2)+2*z*K-8*(w-2-2*y^2+4*ee*y^2) == 4*(z-2)*(z^2-2) + y^2*(8*(z-2)-2*w*mu^2*(z*(1+mu)-4))
```

All these identities are proved by `positivity.py` with c, b, m, q, rho, u, v independent. mu, ee, K, J, y are constants; y = q(1-m)k/(1-al), so F+- = (1-al)(1+-y) and |y| < 1 on DD. The vectors are h = hv, f = fv, g = gv, C = Cv, d = dv = J h - z f, and mh = (m0, -mu m1).

*Constants.* (a) z|mu| <= 2; for m < 0 even z|mu| <= 2(1+mu) (both restate z|m| <= 1-|m|). So |mu| < 1, 1-ee = mu^2w/4 (from `ee`) lies in [0,1], and ee = 0 only for m = 1/(1+z).
(b) J >= 2: by the formula for J, J >= 2 is z-2 >= m^2(z-2)(z+1)^2.
(c) K = k+4ee y^2 >= k > 0.
(d) The variable Tt increases with v and vanishes at v = x1. By the formula for q2(v) = m^2v^2-T0v+1 it runs over 0 <= Tt <= theta, where theta <= 1 and theta+1/theta = J. So for 0 < Tt <= theta: TT >= J >= 2, 2/Tt >= J, 2Tt <= 2 <= J, SS >= 0.
(e) |h|^2 = 1-y^2 > 0. eh is future directed with |eh|^2 = K. For future causal a, a': <a,a'> >= |a||a'|.

*Reduction.* v-x3 > 0, and u-x3 >= 0, x1-u >= 0 do not vanish together. By the first identity it is enough to show Q0 > 0, Q2 > 0, Q1 >= 0 on 0 <= Tt <= theta.

*Q0 and Q2.* Insert z f = J h-d and C+4h = w g:

    Q0/Tt = <eh,mh-C> - <d,mh-w g> + (J-2Tt)<h,mh-C> + 4(TT-J)|h|^2,
    Q2/Tt = <eh,mh+C> + <d,mh+w g> + (2/Tt-J)<h,mh+C> + 4(TT-J)|h|^2.

By (d) the factors J-2Tt, 2/Tt-J, TT-J are >= 0. Further <h,mh> = m0-y mu m1 >= sqrt((m0^2-m1^2)(1-mu^2y^2)) = sqrt(wK(1-mu^2y^2)) >= K = <h,C>, since w(1-mu^2y^2) = K+4(1-y^2). So <h,mh-C> >= 0 and <h,mh+C> > 0. It remains to show

(3.1)   <eh,mh-C> > <d,mh-w g>,          <eh,mh+C> > -<d,mh+w g>.

Let W+- = K|mh+-C|^2-<d,mh+-w g>^2 and x0 = m0+-w, x1' = m1+-w y mu. By the identities, w W+- = K(k x0^2+4ee x1'^2) - nn^2(mu k x0+4ee y x1')^2, and by Cauchy-Schwarz

    w W+- >= Z(y^2)(k x0^2+4ee x1'^2),    Z(y^2) = K-nn^2(mu^2k+4ee y^2) = (1-y^2)Z(0)+y^2Z(1),
    Z(0) = k(1-(1-ee)^2/(1+mu)^2) > 0,    Z(1) = (1-mu^2)w((1+mu)^2-(1-ee))/(1+mu)^2 >= 0.

(For mu >= 0: 1-ee <= 1, with (1-ee)/(1+mu) < 1. For mu < 0: 1-ee = mu^2w/4 <= (1+mu)^2 < 1+mu by (a).) So Z > 0 for |y| < 1 and W+- >= 0.
The time component m0+-k of mh+-C is positive, because m0^2 >= wK >= wk > k^2. So mh+-C is future causal, and <eh,mh+-C> >= sqrt(K)|mh+-C| >= |<d,mh+-w g>|. The last step is strict if W+- > 0. If W+- = 0 and ee > 0, then x0 = x1' = 0, so (lower sign) m0 = w, m1 = w y mu
and wK = m0^2-m1^2 = w^2(1-mu^2y^2), i.e. y^2 = 1: excluded. If W+- = 0 and ee = 0, then x0 = 0 (lower sign), d = (d0,0), so <d,mh-w g> = d0 x0 = 0, while mh-C = (4, -mu m1) is a non-zero future causal vector, so <eh,mh-C> > 0. Hence (3.1).
This gives Q0, Q2 > 0 for Tt > 0. For Tt -> 0: Q0 -> 4|h|^2 > 0 and Q2 -> 2<h,mh+C>+4|h|^2 > 0.

*Q1.* |mh|^2 = m0^2-mu^2m1^2 >= m0^2-m1^2 = z^2K, so <eh,mh> >= zK. Next z<f,mh> = z(m0-mu^2y m1) >= z sqrt(wK(1-mu^4y^2)) >= zK, as w(1-mu^4y^2) >= w(1-mu^2y^2) >= K. And <eh,mh+C> >= 0. With TT >= SS >= 0

    TT<eh,mh>+SS(z<f,mh>+<eh,C>) = (TT-SS)<eh,mh> + SS<eh,mh+C> + SS z<f,mh> >= TT zK,

and with TT >= 2 the last identity of the list gives Q1/Tt >= 4(z-2)(z^2-2) + y^2( 8(z-2)-2w mu^2(z(1+mu)-4) ). The bracket is >= 0: this is clear if z(1+mu) <= 4; otherwise w mu^2 <= 4 and z mu <= 2 give >= 8(z-2)-8(z-2) = 0. So Q1 > 0 for Tt > 0,
and for Tt -> 0, Q1 -> z^3(1-mu^3y^2)+<eh,mh>+z<f,mh>+<eh,C> > 0. []

### 3.2 The horizon generator is not tangent to the slices

**Proposition 3.** T(nu) != 0 for all parameters in DD.

*Proof.* Decomposing nu in the basis d_t, n1, n2: T(nu) = det(n1,n2,nu)/(p_psi^2-p_phi^2) = Delta/(n3 F+F-), Delta := n3 det(n1,n2,nu)/(1-c^2). We show Delta != 0, even for |y| <= 1.

*m != 0.* Use 0 < rho < theta <= 1, where theta+1/theta = J as in 3.1 (d):

```formulas:horpar
r   = 1/rho^2
x2  = (theta-rho^3)/(rho*(1-rho*theta))
msq = rho^2*(theta-rho)*(1-rho*theta)/((1-rho^3*theta)*(theta-rho^3))
```

(`msq` = m^2. J decreases in m^2 from J = z, i.e. theta = rho, at m = 0; so every (z,m) with m != 0, |m| <= 1/(1+z) is covered. theta = 1 is the extremal case. The printed root is x2 and not x0, because it is 1 at theta = rho and the roots meet only at theta = 1.) With b = (B-1)/(B+1), 0 < B < oo, `n3T.py` proves exactly:

    Delta = (1+al) S4,        (1+B)^6 S4/S4(q=0,b=0) = sum_{l=0}^{6} s_l B^l,       s_{6-l}(q) = s_l(-q),       S4(q=0,b=0) = -(r+1/x2),
    s_l = (1-al^2)A_l + q(1+al)B_l (l even),       s_l = (1+al^2)A_l + q(1-al)B_l + q^2C_l (l odd),       B_3 = 0,

with A_l, B_l, C_l in Q(rho,theta)[m]/(m^2-msq). Insert q = y(1-al)/((1-m)k) and 1+al^2 = (1-al)^2+2q^2kE:

    s_l = (1-al^2)[ A_l + y B_l/((1-m)k) ]  (l even),      s_l = (1-al)^2 [ A_l + y B_l/((1-m)k) + y^2(C_l+2kE A_l)/((1-m)^2k^2) ]  (l odd).

The brackets are positive for |y| <= 1: for l = 0, 2 they are linear in y and positive at y = +-1; for l = 3 linear in y^2 and positive at y^2 = 0, 1; for l = 1 quadratic in y with positive constant term and negative discriminant; l = 4, 5, 6 follow from the symmetry. These are eight statements a+a'm > 0 for both signs of m.
Each is proved by a > 0 and a^2-a'^2m^2 > 0: every irreducible factor of the numerators and denominators, written in (rho/theta, theta) on the unit square, has only non-negative or only non-positive Bernstein coefficients, not all zero.
On theta = 1, s_0, s_1 >= 0 by continuity and s_2, s_3 > 0 is certified separately (one variable). So sum s_l B^l > 0.

*m = 0.* Here x2 = 1, c = b^3 and exactly Delta = -(r+1)(1+al){ (1-al^2c^2) - [c y(1-al^2)+al(1-c^2)]/r }. For |y| <= 1 the square bracket is at most |c|(1-al^2)+al(1-c^2) = (1-al^2c^2)-(1-|c|)(1-al)(1-al|c|) < 1-al^2c^2, and 1/r < 1. So Delta < 0. []

### 3.3 The lapse bound

By (1.8), (u-v)^2N^{TT}, a polynomial in (u,v), vanishes at u = x1, u = x3 and v = x1. So it equals q1(u)(v-x1)h(u,v), h a polynomial in (u,v) with coefficients continuous on DD, and with (1.3)

(3.2)   -g^{TT} = h/((1-m) q2(u)(v-x3)q2(v) P).

q2(u) > 0 for u < 0, because T0 > 0. By (1.8) at v = x2, and by an expansion at the corner (`charges.py`),

(3.3)   h(u,x2) = c1 x2 q2(u) T(nu)^2 (u-x2)^2/(x2-x1),                  (3.4)   -g^{TT}(x1,x1) = (1-b^2)^2.

By (3.3) and Proposition 3, h(u,x2) > 0.

**Lemma 2.** Let the parameters be in DD, h > 0 on R, and let the 2x2 matrix of g_mn on ker dT be positive definite in the interior of R. Then -g^{TT} >= (1-b^2)^2 on R without the edge v = x2.

*Proof.* In the interior the slices T = const are spacelike. Let N_L = (-g^{TT})^{-1/2}, n = -N_L dT the unit normal, f = ln N_L (units L' = 1).
(i) n^a = -N_Lg^{aT} has only Killing components, which depend on (u,v) only. So div n = 0.
(ii) nabla_an_b = th_ab-n_a a_b with th_ab symmetric and tangent to the slices, and a_b = n^c nabla_cn_b = nabla_b f, because n_b is N_L times a gradient and n(N_L) = 0.
(iii) The identity n^a nabla_a div n = nabla_a(n^b nabla_bn^a) - nabla_an^b nabla_bn^a - Ric(n,n) gives Box f = th_ab th^ab + Ric(n,n).
(iv) With the electric part E_i = F_{in} and the magnetic part B_ij, F^2 = -2E^2+B^2, so Ric(n,n) = (3/2)(E^2+F^2/6) = E^2+B^2/4 >= 0. (The Chern-Simons term is not in the stress tensor.)
(v) For functions of (u,v) the conformal factor of the (u,v) block drops out of sqrt(-g)Box. With (1.5):

(3.5)   LL f := d_u(a d_uf)+d_v(e d_vf) >= 0,      a = -g(u)/(u-v)^2,   e = g(v)/(u-v)^2.

By (3.2) and Proposition 2, f is analytic up to and across the edges u = x1, u = x3, v = x1, except at the corner (x1,x1), where it is continuous with value f0 = -ln(1-b^2). (3.5) holds on these edges by continuity. As q2(x2) = 0 < h(u,x2), f -> -oo for v -> x2, uniformly in u.
Suppose sup f = f0+2 eta with eta > 0. Choose a neighbourhood U of the corner with f < f0+eta on it and v' < x2 with f < f0 for v >= v'. Let KK = (R minus U) with v <= v'. There e >= 0, e > 0 for v > x1, d_ve > 0 at v = x1, all on a compact set where |u-v| is bounded below. So for lambda large
LL e^{lambda v} = lambda e^{lambda v}(lambda e+d_ve) > 0 on KK. For small eps > 0 the maximum of f_eps = f+eps e^{lambda v} over KK is not on the boundary of U and not on v = v'. At the maximum point LL f_eps <= 0: at an interior point the first derivatives vanish and a f_uu+e f_vv <= 0;
at u = x1 (upper end) a = 0, d_ua <= 0 and d_uf_eps >= 0; at u = x3 a = 0, d_ua >= 0 and d_uf_eps <= 0; at v = x1 e = 0, d_ve >= 0 and d_vf_eps <= 0; in the remaining direction the second-derivative argument applies. But LL f_eps >= eps LL e^{lambda v} > 0. Contradiction. So f <= f0. []

### 3.4 h > 0 on R

**Proposition 4.** For all parameters in DD: h > 0 on R, g_mn restricted to ker dT is positive definite in the interior of R, and -g^{TT} >= (1-b^2)^2 on R without v = x2.

*Proof.* Fix (z,m) and (q,b), and take (sigma q, sigma b), 0 <= sigma <= 1. F+- = 1-sigma^2 al+-sigma vs is concave in sigma and positive at both ends, so the path stays in DD. R does not move.

*Start.* At q = b = 0: P = -w^2u, T = t-r phi, h = (1-m)w^2 q2(u) h0 with

```formulas:start
B0  = r^2-1+r*T0+v*(T0-m^2*r)-m^2*v^2
h0  = u^2*B0+(v-2*u)*r^2*(v+1/r)
```

```identities:start
B0+(m^2*v^2-T0*v+1) == r*(r+T0-m^2*v)
r^2-1+r*T0-(T0-m^2*r)/r-m^2/r^2 == (r^2-1)*(1+T0/r+m^2/r^2)
1+T0/r+m^2/r^2 == (1+1/r)*(1-m^2)
```

(`positivity.py`). v-2u > 0 and v+1/r >= 0 on R. B0 is concave in v. B0(-1/r) = (r^2-1)(1+T0/r+m^2/r^2) = (r^2-1)(1+1/r)(1-m^2) > 0 by the last two identities, and B0(x2) = r(r+T0-m^2x2) = r(r+1/x2) > 0 by the first one and q2(x2) = 0. So B0 > 0 and h0 > 0 on R.
The vector d_psi is in ker dT and g_psipsi = -g(u)/(u-v)^2 > 0 (Section 6.3).

*Step.* g^{TT} det g_mn is the determinant of g_mn on ker dT. As long as h > 0 it is positive in the interior, so the restricted matrix is definite there, and by continuity from sigma = 0 it is positive definite. The set of sigma with h > 0 on R is open. If it is not [0,1], let sigma* be the first failure. For sigma < sigma* Lemma 2 and (3.2) give

(3.6)   h >= (1-b^2)^2(1-m)q2(u)(v-x3)q2(v)P   on R,

which passes to sigma*. By Proposition 2 the right side is positive for v < x2, and h(u,x2) > 0 by (3.3). So h > 0 at sigma*, a contradiction. []

Consequences on DD, in the interior of R: det g_mn < 0 and the restriction to ker dT is positive, so g_mn has signature (-,+,+); the (u,v) part is positive since P > 0. The metric (1.2) is Lorentzian and T has timelike gradient.

### 3.5 Axes, horizon, infinity, causality

Let lam = 2 sqrt|x_i|/|g'(x_i)|. As g'(-1/r) = (r-1/r)(1+1/r)(1-m^2) and |g'(-r)| = (r-1/r)(1+r)(1-m^2), the value is the same for i = 1 and i = 3:

    lam = 2 r^{3/2}/((r^2-1)(1+r)(1-m^2)),       m1 = lam n1,   m2 = lam n2.

Points of the space-time are identified by the lattice generated by 2 pi m1 and 2 pi m2. Let (T,phi1,phi2) be coordinates with d_{phi_i} = m_i and d_T = d_t (T as above). With L' = 1 the inverse metric is

(3.7)   g^{-1} = ((u-v)^2/P) { w^2[ -g(u)d_u^2+g(v)d_v^2 ] - N^{mn}d_md_n/((1-m)g(u)g(v)) },      sqrt(-g) = P/(w^2(u-v)^4) in (t,phi,psi,u,v).

*Axes.* Near u = x_i (i = 1,3) put |u-x_i| = |g'(x_i)|R^2/4. Then -g(u)d_u^2 = (1+R^2(...))d_R^2 with an analytic function of R^2. By (1.8), -N/((1-m)g(u)g(v)) = w^2|x_i|n1n1/(|g'(x_i)||u-x_i|)+analytic = w^2 m1m1/R^2+analytic.
With x+iy = R e^{i phi1}: d_R^2+R^{-2}d_{phi1}^2 = d_x^2+d_y^2; the correction R^2(...)d_R^2 = (...)(x d_x+y d_y)^2 and d_{phi1} = x d_y-y d_x are analytic in (x,y). So g^{-1} is analytic in (x,y,v,T,phi2), and sqrt(-g) in these coordinates is a positive constant times P/(u-v)^4. Hence the metric is analytic and non-degenerate on the axis: phi1 has period 2 pi, the same m1 vanishes at
u = x1 and u = x3 (its t-component is included, so there is neither a conical singularity nor a Dirac-Misner string). At v = x1 the same holds with n2. At the corner (x3,x1) subtract both pole terms: N^{mn}+c1x3g(v)n1n1-c1x1g(u)n2n2 vanishes for u = x3 and for v = x1, so it is divisible by (u-x3)(v-x1)
(for N^{tt} multiply by (u-v)^2 first, which is not zero there). So g^{-1} is analytic in the four Cartesian coordinates, and the space is locally R^4 times time.

*Gauge field.* A = A_TdT+A_1dphi1+A_2dphi2 with components analytic in (u,v) on R (P > 0). By (1.9) A_1-const vanishes on u = x1, so it is R^2 times an analytic function and (A_1-const)dphi1 is analytic; the same for A_1 at u = x3 and A_2 at v = x1. The constants for A_1 at u = x1 and u = x3 differ by the dipole charge (4.3). So for D != 0 two gauge patches are needed on the S^2, while F is analytic everywhere.

*Horizon (v = x2 a simple root).* Let delta2 = |g'(x2)|. By (1.8), -N/((1-m)g(u)g(v)) = -w^2x2 nu nu/g(v)+analytic near v = x2, also at the corners with the axes, by the divisibility argument above. Introduce y^m = x^m-+nu^m sqrt(x2) int dv/g(v). Then d_v -> d_v-+(sqrt(x2)/g(v))nu, and

    g(v)d_v^2 - x2 nu nu/g(v)  ->  g(v)d_v^2 -+ 2 sqrt(x2) d_v nu        (symmetric product),

which is analytic at v = x2; sqrt(-g) does not change and is not zero. So the metric extends analytically through v = x2. There g^{vv} = 0 and g^{-1}(dv,.) is proportional to nu, so v = x2 is a null hypersurface with normal nu: a Killing horizon, future or past according to the sign. Each sign gives its own chart. We do not construct a chart that contains both horizons and the surface where they meet.
The new term A(nu)sqrt(x2)dv/g(v) in A is a pure gauge term Ps2 sqrt(x2)dv/g(v) plus an analytic one, by (1.9). Its section T = const has metric part spanned by u and (m1,m2). m1 vanishes at u = x3 and u = x1. The 2x2 matrix g(m_i,m_j) on ker dT has determinant g^{TT}det g_mn lam^4(p_psi^2-p_phi^2)^2, which tends at v = x2 to
w^2 x2|g(u)|T(nu)^2 lam^4(p_psi^2-p_phi^2)^2/(P(u-x2)^2) > 0 for x3 < u < x1; at the end points the regular axis structure shows that only m1 vanishes. So the section is the product of the circle of m2 and the sphere swept by m1 over [x3,x1]: S^1 x S^2.

*Infinity.* Let u = x1-a, v = x1+a', a,a' -> 0+, and

(3.8)   R^2 = 4 P11/(w^2 g'(x1)(a+a')),    sin^2(theta) = a/(a+a').

By (1.8) the leading part of (3.7) is (w^2(a+a')^2/P11)[ g'(x1)(a d_a^2+a'd_a'^2) + (|x1|/g'(x1))(n1n1/a+n2n2/a') ]. With a = rho1^2/4, a' = rho2^2/4 the bracket is g'(x1) times the inverse of the flat metric of R^4 in the polar coordinates (rho1,phi1), (rho2,phi2), and the prefactor turns it, by the inversion in R^4, into the
inverse flat metric d_R^2+R^{-2}(d_theta^2+d_{phi1}^2/sin^2+d_{phi2}^2/cos^2). The corrections are relatively analytic in (a,a'), that is O(R^{-2}), with one more power of 1/R for every derivative. After subtraction of both pole terms N^{T phi_i} and N^{phi1 phi2} are divisible by (u-x1)(v-x1) (they do not contain N^{tt}), so
g^{T phi_i} = O(R^{-4}) and g^{phi1 phi2} = O(R^{-4}); and g^{TT} = -(1-b^2)^2(1+O(R^{-2})) by (3.4). So the end is asymptotically flat, with sphere S^3 at infinity (the lattice is the one of m1, m2) and unit time tau = T/(1-b^2). In a gauge regular on the axes A_i = O(sin^2/R^2), O(cos^2/R^2).

*The exterior is the domain of outer communication.* At every point outside the horizon the Killing directions span a Lorentzian space. Moving slowly in (u,v) and fast along a timelike Killing direction gives future and past timelike curves from every point to the asymptotic region.

*Causality.* dT is smooth on the axes because dT(m1) = dT(m2) = 0, T is single valued, and -g^{TT} >= (1-b^2)^2 > 0 outside the horizon, axes included. So T is a time function with timelike gradient: the exterior is stably causal and T is strictly monotonic on causal curves.
Now include the future horizon H+ (in the coordinates y with the sign for which v is non-decreasing along future causal directions at v = x2). A future causal curve cannot leave H+ into the exterior: with xi = x2-v and a curve of unit speed in some Riemannian metric, dv >= 0 for future causal vectors at xi = 0 and smoothness give d xi/ds <= C xi locally, so xi stays 0.
So a closed causal curve lies in the exterior, where T excludes it, or in H+. In the second case it is tangent to a null hypersurface, so its tangent is a multiple of nu. But the linear function T_y of the coordinates y has dT_y(nu) = T(nu) != 0, so it is strictly monotonic. Contradiction. Nothing is claimed about the region behind the horizon.

This proves items 1-3 of Theorem 1. []

*D' is connected and maximal in the following sense.* For fixed (m,w) the set of (q,b) is star-shaped (3.4), and the base { |m| < 1/3, 4 < w < (1-|m|)^2/m^2 } is contracted to m = 0 at fixed w. At a boundary point of D' at finite parameters, x1 = x3 (w = 4), or x2 = x0 (extremal), or F+F- = 0 or b^2 = 1 (then c^2 = 1 or n1, n2 have parallel
angular parts). So D' is a connected component of the set where the four roots are distinct and n1, n2, d_t are independent. This says nothing about limits with rescaled coordinates; branch C is one.

## 4. Charges

### 4.1 M, Q, D

Definitions: in the asymptotic coordinates of 3.5 (with L' restored), g_{tau tau} = -1+8M/(3 pi R^2)+..., A_tau = const-(4Q/(3 pi))/R^2+..., g_{tau phi_i} = -(4J_i/pi) mu_i^2/R^2+... with mu_1 = sin(theta), mu_2 = cos(theta), J_S2 = J_1 (rotation m1 of the S^2), J_S1 = J_2 (rotation m2 along the ring), and D = (1/2 pi) int_{S^2} F.
In this normalisation the BPS bound is M >= |Q|.

```formulas:charges
lam2 = 4*r^3/((r^2-1)^2*(1+r)^2*(1-m^2)^2)
Pn  = r^2/((r^2-1)*(r+1)*(1-m^2))
Hc  = 1+al*c^2-(al+c^2)/r
Kc  = m*( q*m*(1-c^2)*k*(1+1/r)-(1+al)*c*(1-1/r) )/(1-m)
Mh  = (3/2)*Pn*(1+al)*( (1+b^2)*Hc-4*b*Kc )
Qh  = 3*Pn*(1+al)*( (1+b^2)*Kc-b*Hc )
```

(4.1)   M = pi L'^2 Mh,     Q = pi L'^2 Qh,     lam^2 = lam2.

(4.2)   J_S1+J_S2 = (pi L'^3/lam) Jpre JJ(q,c,b),      J_S1-J_S2 = (pi L'^3/lam) Jpre JJ(-q,-c,-b),

```formulas:JJ
f   = (r+1)/r
t00 = (1-m)*r^3
t01 = m^2*r^3+(m-1-m^2)*r^2+(2-2*m-m^2)*r+m^2
t02 = -(m^2*r^3+(2-2*m-m^2)*r^2+(m-1-m^2)*r+m^2)
t03 = -(1-m)
t10 = -((2*m^3-m^2)*r^3+(4*m^3-2*m^2-2*m+1)*r^2+(m^3-2*m^2)*r-m^3)
t11 = (m^3+2*m^2)*r^3+(-m^3+2*m^2+4*m-2)*r^2+(-4*m^3+2*m^2-2*m+1)*r-2*m^3-m^2
t12 = (2*m^3+m^2)*r^3+(4*m^3-2*m^2+2*m-1)*r^2+(m^3-2*m^2-4*m+2)*r-m^3-2*m^2
t13 = -(m^3*r^3+(2*m^2-m^3)*r^2+(-4*m^3+2*m^2+2*m-1)*r-2*m^3+m^2)
t20 = -f*((m^4+m^3)*(r^4+1)+(-m^4+3*m^3-2*m^2)*(r^3+r)+(-5*m^3+3*m^2-3*m+1)*r^2)
t21 = -f*((3*m^4+2*m^3-m^2)*(r^4+1)+(-3*m^4+6*m^3-m^2-3*m+1)*(r^3+r)+(-13*m^3+3*m^2+3*m-1)*r^2)
s00 = (1-m)*r
s01 = r^3-r^2+(1-2*m)*r+m
s02 = -(m*r^3+(1-2*m)*r^2-r+1)
s03 = -(1-m)*r^2
s10 = -(m*r^3+m*r^2+(-2*m^2+2*m-1)*r-m^2)
s11 = 3*m^2*r^3+(2*m^2+2*m-1)*r^2+(2-5*m)*r-2*m^2-m
s12 = (2*m^2+m)*r^3+(5*m-2)*r^2+(-2*m^2-2*m+1)*r-3*m^2
s13 = -(m^2*r^3+(2*m^2-2*m+1)*r^2-m*r-m)
s20 = -f*(2*m^3*(r^4+1)+(m^2-m)*(r^3+r)+(-m^3-3*m^2-m+1)*r^2)
s21 = -f*((3*m^3+m^2)*(r^4+1)+(-m^3+2*m^2-1)*(r^3+r)+(-m^3-7*m^2-3*m+3)*r^2)
sgT = t00+t01*c+t02*c^2+t03*c^3 + q*k*(t10+t11*c+t12*c^2+t13*c^3) + q^2*k*(t20+t21*c-t21*c^2-t20*c^3)
      + q*k*al*(t13+t12*c+t11*c^2+t10*c^3) - al^2*(t03+t02*c+t01*c^2+t00*c^3)
sgS = s00+s01*c+s02*c^2+s03*c^3 + q*k*(s10+s11*c+s12*c^2+s13*c^3) + q^2*k*(s20+s21*c-s21*c^2-s20*c^3)
      + q*k*al*(s13+s12*c+s11*c^2+s10*c^3) - al^2*(s03+s02*c+s01*c^2+s00*c^3)
JJ  = (1-b)*( (1+b+b^2)*sgT+3*m*b*sgS )
Jpre = -4*(1+al)*r^3/((1+m)^3*(1-m)^4*(r-1)^3*(r+1)^6)
```

(4.3)   D = L' lam Dhat        (from (1.9), (1.10): D is the difference of A(m1) between u = x1 and u = x3).

*Proof of (4.1), (4.2).* Expand (3.2), a_t/X and N^{tau phi_i} at u = v = x1 to the first order that contributes and use (3.8): ln(-g^{tau tau}) = 8M/(3 pi R^2)+..., and g^{tau phi_i} = -(a+a')^2 d_ud_vN^{tau phi_i}/(g'(x1)^2(1-m)P11)+... = -(4J_i/pi)/R^4+.... The coefficients are rational functions of (r,m,q,b); `charges.py` computes them
from `data/polys2.txt` and proves that they equal the printed ones. []

### 4.2 M > |Q|

With a = |c|, (4.1) gives M-+Q = (3/2)pi L'^2 Pn(1+al)(1+-b)^2(Hc-+2Kc). So M > |Q| is Hc > 2|Kc|. Since |q m|k = (|mu|/2)|vs| <= (|mu|/2)(1-al) and |mu| <= 2/z = 2rho/(1+rho^2) =: am,

(4.4)   Hc-2|Kc| >= (1-a^2rho^2)-al(rho^2-a^2)-(am^2/2)(1-al)(1-a^2)(1+rho^2)-am(1+al)a(1-rho^2).

The right side is linear in al. Its values at al = 0 and al = 1 are H0 and H1:

```formulas:bps
am  = 2*rho/(1+rho^2)
H0  = 1-a^2*rho^2-am^2*(1-a^2)*(1+rho^2)/2-am*a*(1-rho^2)
H1  = (1-rho^2)*(1+a^2)-2*am*a*(1-rho^2)
```

```identities:bps
H0 == (1-rho^2)*(1-a*rho)^2/(1+rho^2)
H1 == (1-rho^2)*((1-a)^2+2*a*(1-rho)^2/(1+rho^2))
```

Both are positive for 0 < rho < 1, 0 <= a < 1. So M > |Q| on all of DD, extremal branches A and B included.

### 4.3 Horizon

(4.5)   kappa = (1-b^2) |g'(x2)|/(2 L' sqrt(x2) |T(nu)|),
(4.6)   A_H = 4 pi^2 L'^3 lam^2 (1-c^2)F+F- sqrt(x2) |T(nu)| (x1-x3)/((x2-x1)(x2-x3)),
(4.7)   kappa A_H = 8 pi^2 L'^2 delta r^2(1-b^2)(1-c^2)F+F-/((r^2-1)(1+r)^2(1-m^2)^2),       delta = sqrt(E(E+4m)).

*Proof.* Near v = x2 the part of (3.7) in (v,nu) is conformal to g(v)d_v^2-x2 nu nu/g(v), so nu has surface gravity |g'(x2)|/(2 sqrt(x2)) (conformal factors that are regular at the horizon do not change it); the generator normalised to tau is nu(1-b^2)/T(nu)/L'. (4.6): by 3.5, det g(m_i,m_j) g_uu at v = x2 is
x2T(nu)^2lam^4(p_psi^2-p_phi^2)^2/(u-x2)^4; integrate its root over u in [x3,x1] and the two angles. (4.7): multiply, with |g'(x2)| = q1(x2) delta and q1(x2) = (x2-x1)(x2-x3). [] The angular velocities are the phi_i components of nu(1-b^2)/(L'T(nu)).

The same formulas in the form that the programs read, with kap2 = (L' kappa)^2, AH2 = (A_H/(4 pi^2 L'^3))^2, kAH = kappa A_H/(4 pi^2 L'^2), Tnu = T(nu) and dg2 = g'(x2):

```formulas:horizon
delta = 1/x2-m^2*x2
dg2  = -(x2-x1)*(x2-x3)*delta
pd   = (1-c^2)*Fp*Fm
kap2 = (1-b^2)^2*dg2^2/(4*x2*Tnu^2)
AH2  = lam2^2*pd^2*x2*Tnu^2*((x1-x3)/((x2-x1)*(x2-x3)))^2
kAH  = 2*delta*r^2*(1-b^2)*pd/((r^2-1)*(1+r)^2*(1-m^2)^2)
```

`horizon.py` computes kap2 and AH2 directly from the polynomials N^{mn}, X at v = x2, at random points modulo a prime, and finds these values. This is a test of the printed formulas; the proof is the one above.

### 4.4 Independence

M, J_S1, D are even and J_S2, Q are odd under (q,b) -> -(q,b). At q = b = 0 the Jacobian is block diagonal. There M = pi L'^2M0, J_S1 = (pi L'^3/lam)J0, D = L'lam D0, and `jacobian.py` proves

(4.8)   det( d(M/pi), lam d(J_S1/pi), (1/lam) dD )/d(L',r,m) = Deven,          (4.9)   det( lam d(J_S2/pi), d(Q/pi) )/d(q,b) = Dodd          (at L' = 1).

Here J_S1, J_S2 and D are differentiated completely, including the factors lam(r,m) that they contain; the rows are multiplied by lam and 1/lam afterwards. These factors cancel in (4.8), so Deven is the Jacobian of (M/pi, J_S1/pi, D). In (4.9) one factor lam remains, which is not zero.

```formulas:jac
M0  = (3/2)*r^2/((1-m^2)*(r-1)*(r+1)^2)
J0  = -4*r^6/((1-m^2)^3*(r-1)^3*(r+1)^6)
D0  = -m*(r^2-1)/r
Br  = (1+m)*(r^3*m^2+2*r^2*m^2-r^2-r*m^2)-2*m^3
Deven = -6*r^6*(3+m^2-r*(1-m^2))/((1-m^2)^5*(r-1)^4*(r+1)^8)
Dodd = 12*(3*m-1)*r^4*Br/((r-1)^2*(1+m)^4*(m-1)^5*(r+1)^8)
```

Deven = 0 only for r = (3+m^2)/(1-m^2). Dodd is never zero: 3m-1 < 0, and Br < 0. Indeed w < (1-|m|)^2/m^2 is m^2(r+1)^2 < (1-|m|)^2r, so r^3m^2+2r^2m^2-r^2-rm^2 = r m^2(r+1)^2-r^2-2rm^2 < -r^2(2|m|-m^2)-2rm^2 <= 0. For m >= 0, Br < 0 follows.
For m < 0, r > 1 gives Br < -(1-|m|)(2|m|+m^2)+2|m|^3 = -|m|(2-|m|-3m^2) < 0. So the 5x5 Jacobian is not zero at every point with q = b = 0, r != (3+m^2)/(1-m^2). The charges are real-analytic on the connected set (0,oo) x D', so the Jacobian is non-zero on a dense open set. This proves items 4 and 5. []

### 4.5 Proof of Corollary 1

At m = q = b = 0 (the neutral rings of Emparan and Reall) J_S2 = Q = D = 0, and by (4.1), (4.2), (4.6)

(4.10)   J_S1^2/M^3 = (32/(27 pi)) jf(r),          A_H^2/M^3 = (2048 pi/27) af(r),

```formulas:fold
jf = r^3/((r-1)*(r+1)^2)
af = (r-1)/(r+1)^2
```

```identities:fold
9*r^3-8*(r-1)*(r+1)^2 == (r-2)*(r^2-6*r-4)
```

(`jacobian.py`). By the identity jf = 8/9 at r = 2 and at r = 3+sqrt(13). Choose L' for the two rings so that M is the same. Then J_S1 is the same too, because J0 < 0 for both, and the other three charges are zero. The areas differ: af(2) = 1/9, and af(3+sqrt(13)) = (2+sqrt(13))/(4+sqrt(13))^2 < 0.097.

Both rings have r != 3, so by (4.8) and (4.9) the Jacobian of the five charges is not zero at either of them. By the inverse function theorem the charge map sends a neighbourhood of each ring onto a neighbourhood of the common value of the charges. Shrink the neighbourhoods so that the two ranges of A_H^2/M^3 stay disjoint. Every point in the intersection of the two images belongs to two rings with different areas. This is the first statement.

For the second, take a point where the Jacobian is not zero. The image of a neighbourhood contains a product of open intervals. For fixed (M,J_S1,J_S2,Q) in the product of the first four, D takes all values of the fifth. []

Elvang, Emparan and Figueras (hep-th/0412130) expected both kinds of non-uniqueness. For the neutral and the dipole rings they were known (Emparan and Reall; Emparan, hep-th/0402149).

## 5. Extremal limits

### 5.1 Branches A and B

These are the points of DD with |m| = 1/(1+z). With t = sqrt(r) > 1 (a number here), h = x2 = x0 = 1/|m|:

```formulas:AB
T_  = 1+t+t^2
r   = t^2
w   = (1+t^2)^2/t^2
h   = T_/t
mA  = t/T_
qA  = y*T_*t^2/((1+t^2)*(t^2-1)^2)
mB  = -t/T_
qB  = y*t/(t^2-1)
```

(5.1)   A: m = mA, q = qA, E = al = 0, F+- = 1+-y, |y| < 1.       B: m = mB, q = qB, E = -4m, and F+, F- > 0 is t*T_ - (t-1)(t+1)^3 |y| - 4 t^2 y^2 > 0.       In both |b| < 1.

Section 3 covers DD, so P > 0, h > 0, -g^{TT} >= (1-b^2)^2, T(nu) != 0, the axes, infinity, the time function and M > |Q| hold. Only the horizon has to be redone. The field equations are Proposition 1.

### 5.2 The degenerate horizon

Let h0 = x2 be the double root, d = v-x2, g(v) = gamma d^2+O(d^3), gamma = m^2q1(x2) > 0. For fixed (m,q,b) every h near x2 is a root of q2 for w(h) = (h-1)(1-m^2h)/(m^2h), and dw/dh = -1+1/(m^2h^2) = 0 at h = x2. Differentiate the identities N(u,h) = c1h g(u)nu(h)nu(h) and a(u,h).nu(h) = Ps2(h)X(u,h) (with w = w(h)) with respect to h at x2:

(5.2)   N^{mn}(u,x2+d) = c1x2 g(u)(nu+d p)^m(nu+d p)^n+O(d^2),       p = d nu/dh+nu/(2x2),
        A(nu+d nu') = Ps2+d dPs2/dh+O(d^2),   so   A(nu+d p) = const+const d+O(d^2),

with constants independent of u. (`nearhor.py` checks the first line also directly on the polynomials.) Moreover

(5.3)   nu^phi = 1, nu^psi = -c on A;       nu^phi = 1+al, nu^psi = c(1+al) on B.

Put y^m = x^m-+sqrt(x2) int (nu+d p)^m dd/g(v). As in 3.5, g(v)d_v^2-x2(nu+dp)(nu+dp)/g(v) -> g(v)d_v^2-+2 sqrt(x2)d_v(nu+dp), and the rest of -N/((1-m)g(u)g(v)) is analytic: by (5.2), and because the subtracted polynomial vanishes to second order in d and, after subtraction of the axis pole, at u = x1, x3.
sqrt(-g) is unchanged and non-zero. In A the singular term is, by (5.2), a function of v alone times dv plus an analytic term. So metric and F are analytic across v = x2. g^{vv} has a double zero there: a Killing horizon of nu with zero surface gravity. The section is S^1 x S^2 as in 3.5, with area (4.6), and the causality argument of 3.5 holds unchanged with T(nu) != 0.

### 5.3 Branch C

*Parameters* (`Qz` = Q_0, `sz` = s_0):

```formulas:C
m   = (1-p^2)/(3+p^2)
Qz  = (3+p^2)/(4*p)
sz  = (1+p^2)/(2*p)
c   = -b*(3*m-b^2)/(1-3*m*b^2)
G0  = 2*(1-m^2)
ppsC = s+c*sz
pphC = c*s+sz
lamC = 1/G0
```

with 0 < p < sqrt3 (that is |m| < 1/3), |b| < 1, s > s_0. For eps > 0 take the member of the family with these m, b and

(5.4)   w = 4+eps^2,    q = +-Q_0 sg/eps,   sg^2 = (1-s eps)/(1-m^2Q_0^2eps^2),       u = -1+eps U,   v = -1+eps V.

The sign + is used below; - is its mirror image under (q,b) -> -(q,b). Then al = 1-s eps, F+-/eps -> s+-s_0 > 0, so the member is in D' for small eps. The edges go to U = -1, U = 1, V = 1, V = oo. `limitC.py` proves that X, a_t, a_phi, a_psi = eps^2(...), N^{mn} = eps^4(...) for mn != tt, n_tt = eps^6(...) with finite limits X_C, a_C, N_C, n_C, the explicit
rational functions of (U,V,p,b,s) in `data/metric_C.txt` (X_C quadratic, N_C quartic in each of U, V). With G0 = 2(1-m^2), P_C = X_C/(m-1), N_C^{tt} = n_C/(U-V)^2, the limit is

    ds^2 = L'^2 { g_mn dx^m dx^n + (P_C/(16 G0 (U-V)^2)) ( -dU^2/(U^2-1)+dV^2/(V^2-1) ) },      g^{mn} = (U-V)^2 N_C^{mn}/(G0^2(U^2-1)(V^2-1)X_C),
    A = L' { a_{t,C}dt/((1-b^2)X_C)+(a_{phi,C}dphi+a_{psi,C}dpsi)/X_C },       det g_mn = G0^2(U^2-1)(V^2-1)/(U-V)^4,       -1 <= U <= 1 <= V.

It solves the field equations, as a limit of solutions whose coefficients converge with all derivatives.

*P_C > 0.* `branchC.py` proves (label (5.5)), with |mu| < 1 and ee > 0 because |m| < 1/3:

```formulas:lorentzC
mu  = 2*m/(1-m)
ee  = 1-mu^2
y   = sz/s
K   = 4*ee*y^2
hv  = vec(1,-y)
fv  = vec(1,-mu*y)
Cv  = vec(0,4*ee*y)
eh  = (2/s)*vec((1+c^2)/(1-c^2), 2*c/(1-c^2))
mh  = (4/s)*vec((1+b^2)/(1-b^2), -2*mu*b/(1-b^2))
Tt  = (V-1)/(V+1)
TT  = Tt+1/Tt
SS  = 1/Tt-Tt
Q0  = Tt*( dot(eh+2*fv-2*Tt*hv, mh-Cv) + 4*dot(hv, TT*hv-2*fv) )
Q2  = Tt*( dot(eh-2*fv+(2/Tt)*hv, mh+Cv) + 4*dot(hv, TT*hv-2*fv) )
Q1  = Tt*( TT*(8*(1-mu^3*y^2)+dot(eh,mh)) + SS*(2*dot(fv,mh)+dot(eh,Cv)) - 8*(2-2*y^2+4*ee*y^2) )
```

```identities:lorentzC
K == (2/s)^2
PC == (s^2/4)*(1-b^2)*(1-c^2)*(1+V)^2*( (1+U)^2*Q0 + (1-U^2)*Q1 + (1-U)^2*Q2 )
```

This is the algebra of 3.1 at z = 2, k = 0, w = 4, J = 2, |y| = s_0/s < 1. Its steps hold with these changes: K = 4ee y^2 > 0; d = J h-z f = (0,-2(1-mu)y); w W+- = 4ee x1'^2(K-4nn^2 ee y^2) = 16ee^2y^2x1'^2(1-nn^2) with nn = mu/(1+mu) in (-1,1/2), so W+- >= 0;
m0 > 0, so mh+-C is future causal and non-zero; if W+- = 0 then x1' = 0, <d,mh+-w g> = 0 and <eh,mh+-C> > 0. So (3.1) holds and Q0, Q2 > 0 for 0 <= Tt <= 1. The bound for Q1 becomes Q1/Tt >= 16mu^2y^2(1-mu) >= 0. So P_C/(1+V)^2 > 0 for -1 <= U <= 1, 1 <= V <= oo; in particular X_C has degree exactly 2 in V for every U.

*Edges* (label (5.6), `branchC.py`; tau1, tau2 for C are in `data/metric_C.txt`): with n1 = (tau1, pphC, -ppsC), n2 = (tau2, ppsC, -pphC),

    N_C(+-1,V) = 16(1-m)G0(V^2-1)n1n1,     N_C(U,1) = -16(1-m)G0(U^2-1)n2n2,     A(n1) constant on U = 1 and on U = -1,    A(n2) constant on V = 1.

Here ppsC^2-pphC^2 = (1-c^2)(s^2-s_0^2) > 0, so n1, n2, d_t are independent and T with dT(d_t) = 1, dT(n1) = dT(n2) = 0 exists on C. It is the limit of the functions T of the approximating members.

So 3.5 applies at the axes and at infinity, with the common factor lam = lamC = 1/G0 for the generators of period 2 pi on all three axes, and at infinity U = V = 1 with

```formulas:Ccorner
P11C = 16*(1-b^2)*(1-c^2)*(s^2-sz^2)
```

P_C(1,1) = P11C > 0 and -g^{TT} -> (1-b^2)^2.

*Lapse.* -g^{TT} >= (1-b^2)^2 holds for the approximating members by Proposition 4, and T, g^{TT} converge at every point with V < oo other than (1,1), because P_C > 0. So the bound holds on C for V < oo.

*Signature.* In the interior -1 < U < 1 < V < oo the matrix of g_mn on ker dT is a limit of positive definite matrices, so it is positive semidefinite. Its determinant is g^{TT} det g_mn. This is positive, because det g_mn < 0 and g^{TT} <= -(1-b^2)^2. So the matrix is positive definite, and the metric is Lorentzian with timelike gradient of T.

*Horizon V = oo.* With d = 1/V, `branchC.py` proves (label (5.7)): N_C = V^4( N0+N1 d+O(d^2) ), N0+N1 d = C0 (n+d p)(n+d p)+O(d^2), C0 = 16(1-m)G0(U^2-1)hC, with n, p, hC independent of U, n^psi = 1; and A(n+d p) = const+const d+O(d^2). Also (label (5.9))

```formulas:Chorizon
aa  = 2*p*s-1-p^2
hC  = p^2*(3-p^2)/(4*(1+p^2))
TnC = -4*( (1-b)*(1+p^2)*(p^2*(1-b)^2+3*(1+b)^2)*(1-b+p*(1+b))^3 + aa*(1+b^2)*(3*(1+p^4)*(1-b^2)^2+2*p^2*(5-2*b^2+5*b^4)) )
      /( (3+p^2)*aa*(aa+2+2*p^2)*(p^2*(1+3*b^2)+3*(1-b^2)) )
```

T(n) = TnC. Here aa = 2p s-1-p^2 > 0 and p^2(1+3b^2)+3(1-b^2) > 0, and every term in the braces is positive for |b| < 1. So T(n) < 0. In the coordinate d the bracket corresponding to (3.7) is

    d^2(1-d^2)d_d^2 - (hC/G0^2)(n+d p)(n+d p)/(d^2(1-d^2)) - (U^2-1)d_U^2 + analytic,

and P_C/(U-V)^2 is analytic and positive at d = 0. The analytic remainder includes the corners U = +-1. To see this put Nd^{mn}(U,d) = d^4 N_C^{mn}(U,1/d), a polynomial in (U,d) (for mn = tt multiply by (1-Ud)^2 first, which is not zero at d = 0). By (5.6) and (5.7) the polynomial
Nd - 16(1-m)G0[ d^2(1-d^2)n1n1 + (U^2-1)hC(n+d p)(n+d p) ] vanishes at U = 1 and at U = -1, and it is O(d^2). So it is divisible by (U^2-1)d^2, and the only poles of the bracket are the axis pole n1n1/(U^2-1) and the horizon term above.
This is the situation of 5.2 with gamma = 1 and x2 replaced by hC/G0^2. So d = 0 is a degenerate Killing horizon with section S^1 x S^2 and area A_H = 8 pi^2L'^3lamC^2(1-c^2)(s^2-s_0^2) sqrt(hC)|T(n)|, and the exterior is causal as in 3.5.

*Charges* (label (5.8)): M = pi L'^2MC, Q = pi L'^2QC, D = L'DC,

```formulas:Ccharges
HcC = (1+c^2)+s*(1-c^2)
KcC = 2*m*(m*Qz*(1-c^2)-c)/(1-m)
MC  = (3/4)*((1+b^2)*HcC-4*b*KcC)/(1-m^2)
QC  = (3/2)*((1+b^2)*KcC-b*HcC)/(1-m^2)
DC  = -2*(m-b^2+3*m^2*b^2+m*b^4)/((1-m^2)*(1-3*m*b^2))
```

J_S1 (quadratic in s) and J_S2 (affine in s) are in `data/charges_C.txt` as rational functions of (p,b,s) (units: Section 7.2); `branchC.py` derives them from the metric as in 4.1. M > |Q|: MC-+QC = (3/4)(1+-b)^2(HcC-+2KcC)/(1-m^2)  and, as 2|m|Q_0 = |1-p^2|/(2p) < s_0 < s,
2|KcC| <= 2|mu|(|m|Q_0(1-c^2)+|c|) < s(1-c^2)+2|c| <= HcC.

This proves Theorem 2 up to the area law, the near-horizon geometry and the independence of the charges. []

### 5.4 Near-horizon geometry

Let zz = phi on A, B and zz = psi on C; a, b' run over the other two of (t,phi,psi). For A, B put n = nu/nu^zz, p -> p/nu^zz, hh = x2(nu^zz)^2; for C, gamma = 1 and hh = hC/G0^2. Let theta = x^zz, chi^a = x^a-n^a x^zz, K^a = p^a-n^ap^zz, so n = d_theta and n+d p = (1+d p^zz)d_theta+d K^ad_a. In (3.7) set d -> eps d, theta -> theta/eps, eps -> 0. The limit exists and is

(5.10)   ds^2/L'^2 = Lam(U)[ -nu2 d^2dtheta^2+dd^2/d^2+dU^2/(1-U^2) ] + gam_ab(U)(dchi^a-K^a d dtheta)(dchi^b-K^b d dtheta),
         A/L' = E0 d dtheta+a_a(U)(dchi^a-K^a d dtheta)     (up to gauge),

    Lam = P(u,x2)/(w^2(u-x2)^2 gamma)  (A, B),      Lam = lim_{V->oo} P_C/(16 G0V^2)  (C),       nu2 = gamma^2/hh,
    gam^{ab} = M^{ab}/(gamma Lam),    M^{ab} = hh K^aK^b/gamma - lim_{d->0} N^{mn}(d_m chi^a)(d_n chi^b)/(c1 g(u)g(v))          (A, B),
    M^{ab} = hh K^aK^b - lim_{V->oo} N_C^{mn}(d_m chi^a)(d_n chi^b)/(16(1-m)G0^3(U^2-1)(V^2-1))          (C),
    a_a = A_a at the horizon,    E0 = d/dd[A(n+d p)] - p^zz A(n) at d = 0 (L' = 1), a constant by (5.2), (5.7).

For A, B, U is the Moebius image of u with 1/(u-x2) affine in U, U = 1 at x1, U = -1 at x3. Then q1(u)/((u-x2)^2q1(x2)) = const(U^2-1) with const the square of the slope of 1/(u-x2), which gives -gamma du^2/g(u) = dU^2/(1-U^2). The identifications are chi ~ chi+2 pi(m_i^a-n^am_i^zz), i = 1,2.
(5.10) solves the field equations, as a limit of solutions (the scaling is a diffeomorphism for each eps). With tau' = sqrt(nu2)theta it is an AdS2 fibration.

*Orientation.* In the coordinate order (theta,chi^1,chi^2,U,d) the Maxwell-Chern-Simons equation of Proposition 1 holds with eps = -1, on all three branches: on A and B the exchange of t and phi is odd, on C the substitution d = 1/V reverses the orientation. The fields (5.10) do not change under (d,theta) -> (-d,-theta), so the sign of d plays no role.

All functions are written out as factored rational functions of (U,t,b,y), and of (U,p,b,s) for C, in `data/nearhorizon_{A,B,C}.txt`. There chi^1, chi^2 are the two chi^a in the order (t,phi,psi), and the entries M11, M12, M22 are M^{ab}(1-U^2)/gamma, with M^{ab} as above. So gam^{ab} = M_file^{ab}/((1-U^2) Lam). `nearhor.py` proves that they are the values of the general formula, and further:

* Lam det(gam)/(1-U^2) does not depend on U; gam(m1,.) = 0 at U = +-1 and gam(m1,m1)/((1-U^2)Lam) -> 1 there: a smooth S^1 x S^2.
* closed forms (nu2; Ld = Lam det(gam)/(1-U^2); nr = n^psi/n^phi for A, B and n^phi/n^psi for C):

```formulas:nhA
nu2A = (t+1)^4*(t^2+1)^4/(t*T_^5)
LdA  = t*T_*(t-1)^2/(4*(t+1)^2*(t^2+1)^2)
nrA  = b*(3*t-b^2*T_)/(T_-3*t*b^2)
```

```formulas:nhB
nu2B = (t+1)^4*(t^2+1)^4/(t*T_^3*(T_+4*t*y^2)^2)
LdB  = t*(t-1)^2*(T_+4*t*y^2)^2/(4*T_*(t+1)^2*(t^2+1)^2)
nrB  = b*(3*t+b^2*T_)/(T_+3*t*b^2)
```

```formulas:nhC
nu2C = 1024*(p^2+1)^3/((3-p^2)*p^2*(p^2+3)^4)
LdC  = (3-p^2)*p^2/(4*(p^2+1))
nrC  = -b*(p^2*b^2+3*p^2+3*b^2-3)/(3*p^2*b^2+p^2-3*b^2+3)
```

* On A the local geometry depends on (t,b) only and y enters only the identification lattice; on C it depends on (p,b) only and s enters only the lattice; on B it depends on (t,b,y).
* The area law, with J1 = J_S1/pi, J2 = J_S2/pi, Q3 = Q/(3 pi):

(5.12)   (A_H/(8 pi^2))^2 = +F on A, C and = -F on B,      F = Far:

```formulas:arealaw
Far = J2^2+3*J2*Q3*D+J1*D^3/4+3*Q3^2*D^2
```

It is an identity of rational functions in all parameters. So F > 0 on A and C and F < 0 on B.

These near-horizon geometries are not new as geometries: they belong to the known classification (Kunduri and Lucietti, arXiv:1104.2260; Alaee, Khuri and Kunduri, arXiv:1812.08285; Physics Commons #7203). We did not work out the map to the form in 1104.2260.

### 5.5 Charges on the extremal branches

*Independence.* `extremal_charges.py` evaluates the 4x4 Jacobian of (J_S1,J_S2,Q,D) with respect to L' and the three other parameters in exact rational arithmetic. It is not zero at (t,b,y) = (2,1/3,1/2) on A, (2,1/3,1/4) on B and (p,b,s) = (3/4,1/5,2) on C. The parameter domains are connected and the charges are analytic. So the four charges are independent on a dense open subset of each branch, and M is locally a function of them.

*The four charges J_S1, J_S2, Q, D without M do not determine the ring.* For (t,b,y) = (27/10,-79/100,-43/50) on A there is a ring on C near (p,b,s) = (1.21451966, 0.87434917, 14.66552795) with the same J_S1, J_S2, Q, D (after reversal of orientations, and L' fixed by D) and M/((3 pi/2)D^2) = 3.0490 instead of 3.1764. For (29/8,-17/20,-16/25) there is one near
(1.56391078,-0.98006688,37.93520916) with 1.3115 instead of 1.3288. Existence is proved by a Krawczyk test in rational interval arithmetic (same script). By (5.12) the two rings of a pair have the same area. Their masses differ, so all five charges together do distinguish them. We know no two extremal rings of the branches A, B, C with the same five charges, and do not exclude them.

### 5.6 Relation to known extremal rings

*Thin rings.* Armas, Batzios, Marto and Toldo (arXiv:2611.26287) found four extremal branches of thin rings at leading order in the ring radius: a supersymmetric and a non-supersymmetric one with finite velocity, a charged null wave and a purely magnetic null wave. On A and B the thin-ring limit is t -> 1. Write M1 = M/(3 pi/2). As t -> 1, M1, Q3 and J2 grow like 1/(t-1), J1 like 1/(t-1)^2, and D stays finite. To leading order

(5.13)   A:  M1^2 = 4 Q3^2+(4/3) J1 D,    J2+(3/2) Q3 D = 0;          B:  M1^2 = -(4/3) J1 D,    J2+(3/2) Q3 D = ThB/(t-1),

```formulas:thin
ThB = 3*y*(9-16*y^4)*(1+b^2)*(1-b^2)^2/512
```

`thinlimit.py` proves these relations between the leading coefficients. With J' = J2+(3/2)Q3D the area law reads F = J'^2+(3/4)Q3^2D^2+J1D^3/4. The table (4.43) of arXiv:2611.26287 gives mass, angular momentum and area of the thin rings without rotation of the S^2, in terms of a variable that we call Y here. In our normalisation its units are M_BPS = |Q|, J_c = 3 pi Q3^2/|D|, A_c = 4 sqrt3 pi^2 |Q3 D|. With J_S1/J_c = -J1 D/(3Q3^2) (a choice of orientation) (5.12) and (5.13) give:

* A:  M/M_BPS = sqrt(1+Y^2), J_S1/J_c = -Y^2, A_H/A_c = sqrt(1+Y^2). This is their non-supersymmetric branch with finite velocity.
* B:  M/M_BPS = Y, J_S1/J_c = Y^2, (A_H/A_c)^2 = Y^2-1-J'^2/((3/4)Q3^2D^2). For y = 0 this is their charged null wave. For y != 0 the S^2 rotates at leading order (J' != 0), a case that they set aside.

So the thin limit of A and the thin limit of the slice y = 0 of B were published in arXiv:2611.26287. Their purely magnetic branch has Q = 0; they describe it as an endpoint of the first one. Their supersymmetric branch belongs to the supersymmetric limit of C (6.4). For these two we made no separate computation.

*The slice p = 1 of C.* Here m = 0 and s_0 = 1. The members (5.4) with m = 0 are Suzuki-Tomizawa rings (6.1), so this slice is an extremal limit of their ring, with nu -> 0. In the parameters of 6.1, al = ((1-nu)/(1+nu))(h4-/h4+)^2 and eps = 2nu+O(nu^2). From al = 1-s eps one finds: for the sign + in (5.4), lambda -> 2/(1+s); for the sign -, lambda/nu^2 -> (s-1)/2. These are the two extremal sectors of the Suzuki-Tomizawa ring given in arXiv:2611.26287, (D.19). So the slice p = 1 was known.

## 6. Known solutions inside the family

Each statement is a set of identities of rational functions, proved by the named script against the published formulas typed from the papers.

**6.1 Suzuki-Tomizawa (arXiv:2407.18142), `special_st.py`.** Their ring (37)-(47) has parameters (l,nu,lambda,sigma), 0 < nu < 1, 0 < lambda < 1, |sigma| < 1. Put h2 = lambda+(1-lambda)nu^2, h4+- = lambda+-(1-lambda)nu. It is the slice m = 0 under

    b = sigma,  c = sigma^3,  r = (1+nu)/(1-nu),  q = ((1-nu)/(2nu)) h4-/h4+,  u = -(1+nu^2+2nu x)/(1-nu^2),  v = -(1+nu^2+2nu y)/(1-nu^2),
    L'^2 = l^2 h4+^4/((1-nu)^2(1-sigma^2)(1-sigma^6)lambda(1-lambda)h2),

with one angle reversed. The map is onto the slice: at m = 0, F+- > 0 is |q| < 1/(r-1) = (1-nu)/(2nu), and h4-/h4+ increases from -1 to 1 with lambda. One sign has to be corrected: the coefficient h_{+-5} in their (47) must be nu(1+sigma^3)+-h2(1-sigma^3). With the sign printed in version 3 the identities fail (this is a control in `verify.sh`).
The correction is not ours. Armas, Batzios, Marto and Toldo reported it (arXiv:2611.26287, (B.56)), and version 4 of arXiv:2407.18142 (5 December 2026) prints the corrected coefficient in (47) and thanks H. K. Kunduri for it. An erratum to the journal article is registered (doi:10.1103/rlnt-5tpw); we have not read its text.

**6.2 Pomeransky-Sen'kov (hep-th/0612005), `special_ps.py`.** With lambda_PS = alpha+beta, nu_PS = alpha beta, 0 <= beta < alpha < 1, their ring is the slice m = b = 0 (where A = 0) with

    r = (1+alpha)(1-beta)/((1-alpha)(1+beta)),     q = +-sqrt(beta/alpha)(1-alpha^2)/(2(alpha-beta)),     L'^2 = 16alpha^2k_PS^2/(1-alpha^2)^2,

and u, v the Moebius images of x, y that send 1, -1, -1/alpha, -1/beta to -r, -1/r, 1, oo. The map is onto the slice: with alpha = tanh A, beta = tanh B one has r = exp(2(A-B)) and al r = (1-e)/(1-e/r^2), e = exp(-4B), which for fixed r decreases strictly from 1 to 0 as e runs over (0,1]; and F+- > 0 is al r < 1 at m = 0.

**6.3 Emparan's dipole rings (hep-th/0402149, N = 3), `special_dip.py`.** At q = b = 0

```formulas:dipole
gtt  = -v/u
gtf  = -1/u
gff  = -1/(u*v) + u*gv/(v*(u-v)^2)
gpp  = -gu/(u-v)^2
Apsi = m*u
```

(g_tt, g_tphi, g_phiphi, g_psipsi with gu = g(u), gv = g(v); A = L' Apsi dpsi; the other components are zero; P = -w^2u). That is

    ds^2/L'^2 = -(v/u)(dt+dphi/v)^2 + u g(v)dphi^2/(v(u-v)^2) - g(u)dpsi^2/(u-v)^2 + (u/(u-v)^2)( du^2/g(u)-dv^2/g(v) ).

Emparan's ring has F = 1+lambda x, H = 1-mu' x, G = (1-x^2)(1+nu x), 0 < nu < lambda < 1, 0 <= mu' < 1, and the metric

    -(F(y)H(x)/(F(x)H(y)))(dt+C R_E((1+y)/F(y))dpsi')^2 + (R_E^2/(x-y)^2)F(x)H(x)H(y)^2 [ -G(y)dpsi'^2/(F(y)H(y)^3) - dy^2/G(y) + dx^2/G(x) + G(x)dphi'^2/(F(x)H(x)^3) ],    C^2 = lambda(lambda-nu)(1+lambda)/(1-lambda).

Put u = ka F(x)/H(x), v = ka F(y)/H(y), ka = -sqrt((1-mu'^2)/(1-lambda^2)). Then x = 1, -1, -1/nu, oo go to x3, x1, x2, x0, and du = ka(lambda+mu')dx/H(x)^2, u-v = ka(lambda+mu')(x-y)/(H(x)H(y)). `special_dip.py` proves x1x3 = 1 and, with m^2 := 1/(x0x2),

    m^2 = mu'(mu'+nu)(1-lambda^2)/((1-mu'^2)lambda(lambda-nu)),    (1-m^2)^2-m^4(x0+x2-x1-x3)^2 = (lambda+mu')^3Bal/(2lambda^2(lambda-nu)^2(mu'^2-1)^3),
    Bal = (1-lambda)(1+mu')^3(1+nu)^2-(1+lambda)(1-mu')^3(1-nu)^2.

Bal = 0 is his balance condition. It gives 1-m^2 = +-m^2(x0+x2-x1-x3); the bracket is positive, Bal = 0 is a graph lambda(mu',nu) over the connected set 0 < mu', nu < 1, and m -> 0 for mu' -> 0, so the sign is +. With x1x3 = 1 this says that q1(x)q2(x) with w = 2-x1-x3 and |m| < 1 has the roots x_i, i.e. it is g.
So g(u)H(x)^4 = g(ka)G(x) (same zeros; value at x = 0). Inserting this in the line element above gives his metric term by term, with R_E^2 = L'^2 ka/g(ka); (1/v) is affine in (1+y)/F(y), and the coefficient agrees with C because the relation at x = -1/lambda (u = 0, g(0) = 1) reads (lambda+mu')^4 = -lambda(lambda-nu)(1-lambda^2)g(ka).
A_psi = m u is affine in (1+x)/H(x), as his potential; its size is fixed by the Einstein equations and its sign is the sign of m. mu' = 0 is the neutral ring of Emparan and Reall. Conversely every (r,m) in the base of D' with m != 0 arises: the four ordered roots determine the Moebius map and (lambda,mu',nu).

**6.4 Limits of branch C, `special_c.py`.** (a) At p = 1, b = 0 the gauge field is zero and C is the extremal Pomeransky-Sen'kov ring lambda_PS = 2 sqrt(nu), with s = (1+nu)/(2 sqrt nu), k_PS = L'(1-nu)/(4 sqrt nu), U = -(x+sqrt nu)/(1+sqrt nu x), V = -(y+sqrt nu)/(1+sqrt nu y), one angle reversed. 0 < nu < 1 covers all s > 1 = s_0.
(b) Let b = +-(1-eta/s) and s -> oo with p, eta > 0 fixed. The metric in (tau,phi1,phi2,U,V) and the field strength converge to the supersymmetric ring of hep-th/0407065 with x = -U, y = -V and

    q_s^2 = L'^2(p^2+3)^2/(p^2+1)^2,    Q_s/q_s^2 = 1+3eta(p^2+1)/(2p^2),    R_s^2/q_s^2 = 3(p^2+1)eta^2/(4p^2),    4q_s^2R_s^2/(Q_s-q_s^2)^2 = 4p^2/(3(p^2+1)).

The last ratio maps 0 < p < sqrt3 onto (0,1), so every supersymmetric ring with non-zero horizon area is a limit of C. There M = |Q|.

## 7. Certificates

### 7.1 How to run

    ./verify.sh          # everything
    ./verify.sh quick    # the grid of Section 2 only on one of 27 slices per prime, no coverage control: a test, not a proof

It needs a C++17 compiler and Python 3 with python-flint 0.9. `PY` selects the Python program, and `RUN` is an optional command placed before it, such as a container wrapper. There is one line per step, PASS or FAIL. The exit code is 0 only if every line is PASS. Logs are in `logs/`. The full run of 28 December 2026 (Apple M2, at most two processes, other jobs running) gave:

    == steps
    PASS  data                             0s  sha256 of data/polys2.txt (the solution)
    PASS  field_build                      4s  compile the grid certificate
    PASS  field_derive                    39s  Section 2.2: auxiliary polynomials (not trusted later)
    PASS  field_bounds                     1s  Section 2.4: degrees, height < product of the two primes
    PASS  field_p0                       188s  Section 2: prime 0, 27 polynomials vanish on the full grid
    PASS  field_p1                       188s  Section 2: prime 1, 27 polynomials vanish on the full grid
    PASS  field_brute                      1s  cross-check of Section 2 against the 5D tensors at random points
    PASS  boundary                         4s  Section 1.3, Appendix A: closed forms and values on the edges
    PASS  closed_quick                     0s  Appendix A: complete closed form at a random point mod 2^127-1
    PASS  positivity                       3s  Section 3.1, 3.4: identities for P>0 and for q=b=0
    PASS  n3T                              1s  Section 3.2: dT(nu) != 0 (Bernstein certificate)
    PASS  charges                          6s  Section 4: M, Q, J_S1, J_S2 from the metric at infinity
    PASS  horizon                          2s  Section 4.3: surface gravity and area at random points mod 2^127-1
    PASS  jacobian                         0s  Section 4.4, 4.5: independence of the five charges; two rings with equal charges
    PASS  limitC                           2s  Section 5.3: branch C is a limit of the family
    PASS  branchC                          1s  Section 5.3: axes, horizon, sign, charges of branch C
    PASS  nearhor_A                        3s  Section 5.4: near-horizon geometry and area law, branch A
    PASS  nearhor_B                       19s  Section 5.4: near-horizon geometry and area law, branch B
    PASS  nearhor_C                        0s  Section 5.4: near-horizon geometry and area law, branch C
    PASS  extremal_charges                 3s  Section 5.5: extremal Jacobians; ring pairs with equal J_S1, J_S2, Q, D
    PASS  thinlimit                        0s  Section 5.6: thin-ring limits of branches A and B
    PASS  special_st                       4s  Section 6.1: m=0 is the Suzuki-Tomizawa ring
    PASS  special_ps                       1s  Section 6.2: m=b=0 is the Pomeransky-Sen'kov ring
    PASS  special_dip                      1s  Section 6.3: q=b=0 is Emparan's dipole ring
    PASS  special_c                        5s  Section 6.4: extremal PS ring and supersymmetric ring from C
    PASS  sample                          13s  sanity check of the inequalities at random rational points
    == controls (falsified input; PASS means that it was rejected)
    PASS  bad_field_cs                     7s  rejected: wrong sign of the Chern-Simons term
    PASS  bad_field_0_700                  7s  rejected: 1 added to one coefficient (polynomial, term) = (0 700)
    PASS  bad_field_1_2000                 7s  rejected: 1 added to one coefficient (polynomial, term) = (1 2000)
    PASS  bad_field_4_9000                 7s  rejected: 1 added to one coefficient (polynomial, term) = (4 9000)
    PASS  bad_field_6_500                  6s  rejected: 1 added to one coefficient (polynomial, term) = (6 500)
    PASS  bad_field_7_1800                 7s  rejected: 1 added to one coefficient (polynomial, term) = (7 1800)
    PASS  bad_field_9_40000                7s  rejected: 1 added to one coefficient (polynomial, term) = (9 40000)
    PASS  bad_boundary_X                   3s  rejected: 1 added to a coefficient of X (BADPOLY=X:700)
    PASS  bad_boundary_Npp                 1s  rejected: 1 added to a coefficient of Npp (BADPOLY=Npp:2000)
    PASS  bad_limitC_ntt                   1s  rejected: 1 added to a coefficient of ntt (BADPOLY=ntt:40000)
    PASS  bad_limitC_tab                   2s  rejected: 1 added to X in metric_C.txt (BADTAB=X)
    PASS  bad_branchC_tab                  1s  rejected: 1 added to ntt in metric_C.txt (BADTAB=ntt)
    PASS  bad_nearhor_tab                  1s  rejected: 1 added to M12 in nearhorizon_C.txt (BADTAB=M12)
    PASS  bad_positivity_Q1                2s  rejected: printed formula for Q1 changed (BAD=Q1)
    PASS  bad_n3T_nut                      1s  rejected: printed formula for nu^t changed (BAD=nut)
    PASS  bad_charges_Kc                   6s  rejected: printed formula for the charges changed (BAD=Kc)
    PASS  bad_horizon_kap2                 2s  rejected: printed formula for the surface gravity changed (BAD=kap2)
    PASS  bad_horizon_alt                  2s  rejected: printed definition of alpha_t changed (BAD=alt)
    PASS  bad_nearhor_Far                  1s  rejected: printed area law changed (BAD=Far)
    PASS  bad_special_st                   0s  rejected: sign of h_5 as printed in arXiv:2407.18142v3, (47) (ST_PRINTED=1 STOP=1)
    PASS  coverage                       112s  each printed formula changed by 1 in turn: every change is detected
    == 47 lines, 0 FAIL, 484 s, mode full
    ALL PASS

### 7.2 What each step does

| step | statement | method |
|---|---|---|
| data | `data/polys2.txt` is the file with SHA-256 a46581ad67a96b2cebc160514af7e773f573bae55159e28abd5b186c4b3b98c0 | hash |
| field_derive | the eleven auxiliary polynomials of 2.2 (rewrites `data/derived.txt`) | exact division; not trusted later |
| field_bounds, field_p0, field_p1 | Proposition 1 | Lemma 1, all grid points, two primes |
| boundary | (1.6)-(1.12), (A.3), degrees | identities in Q(z,r,m,q,b) and Q(z,h,m,q,b) |
| closed_quick | the complete closed form of Appendix A | one random point modulo 2^127-1. This is a check of the text; the proof uses the coefficient file |
| positivity | identity blocks of 3.1, 3.4 and 4.2 | identities over Q |
| n3T | Proposition 3 | exact Bernstein coefficients |
| charges | (3.4), (4.1), (4.2) | identities in Q(r,m,q,b) |
| horizon | (4.5)-(4.7) from the metric, the definition of alpha_t | five random points modulo 2^127-1. This is a check of the text |
| jacobian | (4.8), (4.9), (4.10) | identities in Q(r,m) and Q(r) |
| limitC, branchC | 5.3 | identities in Q(U,V,p,b,s) |
| nearhor_A, _B, _C | 5.1, 5.2, 5.4, (4.6) | identities in Q(U or u,t,b,y), Q(U,p,b,s) |
| extremal_charges | 5.5 | exact rationals, rational intervals |
| thinlimit | (5.13) | identities in Q(b,y) after t -> 1 |
| special_* | Section 6 | identities over Q |
| field_brute, sample | sanity checks, not part of the proof | random points |

"Identity" means equality of two elements of a field of rational functions over Q in python-flint, where fractions are reduced exactly. The formulas come from the code blocks of this file, the polynomials from `data/`.
In `data/charges_*.txt` (and `M`, `Q` in the last column of 5.5) M, Q, J_S1, J_S2 are stored as M/(3 pi/2), Q/(3 pi), J_S1/(8 pi), J_S2/(8 pi), and D as D, for L' = 1.

*Controls.* Each control changes one input and must be rejected: the sign of the Chern-Simons term, one coefficient of X, N^{phi phi}, N^{t phi}, a_t, a_phi, n_tt, one function in a data file, some printed formulas, the sign of 6.1. The step `coverage` adds 1 to each formula of the `formulas:` blocks in turn, and the script that uses it must fail. So no formula in such a block is untested.

*Formulas outside the code blocks.* The programs do not read them. (5.2), (5.3), (5.6), (5.7), (5.9) and (5.10) are tested by scripts that contain them in their own notation. (4.5)-(4.7) and (5.12) are tested through the blocks `horizon` and `arealaw`. The inequalities that define D', DD and the branches, and all estimates in Sections 3-5, rest on the written argument.

*What has to be trusted:* the written arguments of Sections 2-5; the routine `residuals`; FLINT, the compiler and the machine.

## 8. Prior work and what is new

* **Conjecture.** Elvang, Emparan, Figueras, Non-supersymmetric black rings as thermally excited supertubes, hep-th/0412130 (Section 4 and discussion). They found a three-parameter charged ring of minimal supergravity and a seven-parameter family with three charges and three dipoles, and expected a five-parameter ring of minimal supergravity.
* **Local solution.** Feldman, Pomeransky, General triple charged black ring solution in supergravity, arXiv:1406.4617, gave the ring solution of U(1)^3 supergravity in closed form, and with equal charges the one of minimal supergravity. They checked the field equations numerically to more than 100 digits. They also stated that removing the singularities leaves regular solutions with the full number of parameters. They did not solve the regularity conditions and gave no charges, no analysis of horizon or causality and no extremal limit. Their conclusion names explicit regular expressions for minimal supergravity and an analytic check of the equations as open.
  The ten polynomials used here were obtained from their solution by setting the charges equal, repairing misprints and changing variables. The proof above does not use this origin, and we give no certificate for the change of variables. An earlier paper of the same authors, arXiv:1206.1026, treats a single non-zero gauge field.
* **Rings of minimal supergravity.** Suzuki, Tomizawa, arXiv:2407.18142: four independent parameters, the dipole charge fixed by the others, absence of closed timelike curves outside the horizon checked numerically. Suzuki, Tomizawa, arXiv:2402.07589: three parameters. In the Summary of version 4 of arXiv:2407.18142 (5 December 2026) they call it uncertain whether the solution of arXiv:1406.4617 describes a regular ring with five parameters, and announce a paper on the general ring.
  Bouchareb, Chen, Clement, Gal'tsov, Scherbluk, Wolf, arXiv:0708.2361, and Gal'tsov, Scherbluk, Three-charge 2J black ring, arXiv:0912.2771, generated charged rings earlier; these keep a Dirac-Misner string in general.
* **Positivity on the slice m = 0.** Mederov (Physics Commons #4285) proved in Lean a sharp lower bound for the normalised angular determinant of the Suzuki-Tomizawa ring. This is the case m = 0 of the statement h > 0 of Section 3.4 and precedes this text. The record of the problem was clarified in Physics Commons #579.
* **Extremal and thin rings.** Armas, Batzios, Marto, Toldo, Black holes and 2-group symmetry from blackfolds in minimal supergravity, arXiv:2611.26287, constructed thin rings with independent dipole charge at leading order and found four extremal branches. The thin limit of our branch A is one of them, and the thin limit of the slice y = 0 of B is another (Section 5.6). They also describe the extremal limits of the Suzuki-Tomizawa ring, which are the slice p = 1 of C.
* **Black string.** Compere, de Buyl, Stotyn, Virmani, A general black string and its microscopics, arXiv:1006.5464, gave the general black string of minimal supergravity, with five parameters. By its number of parameters it is the straight counterpart of the rings considered here.
* **Black lens.** Armas, A non-extremal black lens in minimal supergravity, arXiv:2612.22142, obtained a regular black lens from the same local solution, with an exact proof of stable causality for a reference solution.
* **Special cases.** Emparan, hep-th/0402149 (dipole rings); Pomeransky, Sen'kov, hep-th/0612005 (neutral rings with two angular momenta); Elvang, Emparan, Mateos, Reall, hep-th/0407065 (supersymmetric ring).
* **Rings in other theories or sectors.** Rocha, Rodriguez, Varela, An electrically charged doubly spinning dipole black ring, arXiv:1205.0527, and the review of Rocha, Rodriguez, Varela, Virmani, Charged black rings from inverse scattering, arXiv:1305.4969, which calls the ring reached there the most general one of the theory with Kaluza-Klein dilaton coupling. That is a different theory. Lu, Pope, Vazquez-Poritz, Zhang, Black rings in supergravity, arXiv:1411.1413 (one angular momentum parameter).
* **Uniqueness and existence theory.** Tomizawa, arXiv:0911.4309 (uniqueness for given charges and rod structure). Because the rod structure is part of the data, this theorem does not turn Theorem 1 into a classification. Alaee, Khuri, Kunduri, arXiv:1904.12425 (existence of solutions with possible conical singularities).
* **Near-horizon geometries.** Kunduri, Lucietti, arXiv:1104.2260; Alaee, Khuri, Kunduri, arXiv:1812.08285; the review of Kunduri and Lucietti, arXiv:1306.2517; Physics Commons #7203.

**New, as far as we know:** a proof that the fields solve the equations for all parameter values; the closed value c = -b(3m-b^2)/(1-3mb^2) at which conical and Dirac-Misner singularities are absent, and closed formulas for the charges; the proof of regularity, causality and independence for five parameters; and the exact four-parameter extremal rings A, B and C with proofs of their regularity. This rests on a literature search of 28 December 2026, which found no earlier or simultaneous proof. A search can miss work.

## 9. Status

**Proved,** computer assisted as described: Theorems 1 and 2, Corollary 1, Propositions 1-4 and the statements of Section 6.

**Printed formulas that are tested, not certified:** the complete closed form in Appendix A and (4.5)-(4.7) have written proofs. Their printed text was compared with the coefficient lists only at random points modulo a prime.

**Not proved.**
* Completeness: that every regular ring of the theory lies in this family or its limits. Regular rings outside the family, other regular components of the local solution, and rings with equal charges but other rod lengths are not excluded.
* The image of the charge map, and the number of rings for given charges. The charge map is not injective (Corollary 1). At q = b = 0 it folds at r = (3+m^2)/(1-m^2).
* Other limits of the family. At w > 4 with finite parameters A and B are the only degenerate horizons. At w -> 4 only the scaling (5.4) was studied.
* The region behind the horizon.
* An explicit map from the near-horizon geometries to the form of arXiv:1104.2260.
* A formal proof beyond the scope stated in Section 2.4.

## Appendix A. Closed form of all functions

c is the balance value, m != 0, h = x2 or x0 (the two roots of q2). Besides nu(h) = (nut,nuf,nup) of 1.3 define

```formulas:dual
nst = ( (h^2*m^2+3*h*m^2-h+1)*(3*h^3*m^3*c*b^2-h^3*m^3*b^3+h^2*m^3*b^3-3*h^2*m*c*b^2+h*m^2*c-3*h*b-c+3*b)*(1-h*m)^2*q^2
      + h*(1+3*m*b*(b+c)+c*b^3)*(1+h*m)*(h^2*m^2+h*m^2-h+1)*(1-h*m)^2*q
      - m^2*h^2*(h^3*m^3*c-3*h^3*m^3*b-h^2*m^3*c+3*h^2*m*b-h*m^2*b^3+3*h*c*b^2-3*c*b^2+b^3) )/((h*m^2-1)*m^2*h^3)
Cff = ( (1-m)*(al^2-c^2) + 4*c*E*q*(1+al) - (1-c^2)*q^2*(m*w-2*(1-m))*(5*m^2*w-m*w-2*(1-m)^2) )/((1-m)*m^2*w^2)
Ctf = ( (1-m)*(1+3*m*b^2)*(c^2-al^2) - m^2*w*b*(b^2-3)*c*(1-al^2)
      + q*( c^2*y2+c*y1+y0 + al*(y2+c*y1+c^2*y0) ) - (1-c^2)*q^2*y3 )/((1-m)*m^2*w^2)
```

```formulas:dualcoef
y0 = -m^2*w*b*(b^2-3)*(m*w-2*(1-m))
y1 = w^2*m^3*(-6*b^2-2)+w*(9*m^3*b^2+2*m^3+3*m^2+3*m*b^2-2*m+1)-4*(1-m)^2*(1+3*m*b^2)
y2 = w^2*(3*m^3*b^3-3*m^3*b-2*m^2*b^3)+w*(3*m^3*b+m^2*b^3-6*m^2*b-2*m*b^3+3*m*b+b^3)
y3 = 2*w^3*m^4*(1+3*b^2)+w^2*(-7*m^4-9*m^3*b^2+7*m^3-3*m^2*b^2-4*m^2)
      + w*(-18*m^4*b^2-4*m^4+18*m^3*b^2-2*m^3-6*m^2*b^2+10*m^2+6*m*b^2-6*m+2) - 4*(1-m)^3*(1+3*m*b^2)
```

```formulas:dualgauge
Ph2 = ( m^2*h^2*( 6*h^3*m^4*b^4+h^3*m^3*b^4-2*h^3*m^3*b^2-h^3*m^3+3*h^2*m^4*b^2-h^2*m^3*b^4-6*h^2*m^2*b^4-3*h^2*m^2*b^2+2*h^2*m*b^2+h^2*m
        +3*h*m^3*b^4-h*m^2*b^2-3*h*m*b^4-6*h*m*b^2+h*b^6+2*h*b^4+6*m*b^2-b^6-2*b^4+b^2 )
      + q*b*h*(3*m+1)*(m*(b^4+4*b^2+1)-b^4-1)*(1+h*m)*(h^2*m^2+h*m^2-h+1)*(1-h*m)^2
      + q^2*(h^2*m^2+3*h*m^2-h+1)*(1-h*m)^2*( 6*h^3*m^4*b^2-h^3*m^3*b^6-2*h^3*m^3*b^4+h^3*m^3*b^2+3*h^2*m^4*b^4-h^2*m^3*b^2-3*h^2*m^2*b^4-6*h^2*m^2*b^2
        +h^2*m*b^6+2*h^2*m*b^4+3*h*m^3*b^2-h*m^2*b^4-6*h*m*b^4-3*h*m*b^2+2*h*b^2+h+6*m*b^4+b^4-2*b^2-1 ) )/((1-b^2)*(3*m*b^2-1)*(h*m^2-1)*m^2*h^3)
Ps2 = -( b*m^2*h^2*( 3*h^3*m^4*b^4+3*h^3*m^4*b^2+h^3*m^3*b^4-h^3*m^3*b^2-2*h^3*m^3+3*h^2*m^4*b^2-h^2*m^3*b^4-3*h^2*m^2*b^4-6*h^2*m^2*b^2+h^2*m*b^2+2*h^2*m
        +3*h*m^3*b^2-h*m^2-6*h*m*b^2-3*h*m+2*h*b^4+h*b^2+3*m*b^2+3*m-2*b^4-b^2+1 )
      + q*(1+b^2)*h*(9*m^2*b^2-m*b^4+2*m*b^2-m-b^2)*(1+h*m)*(h^2*m^2+h*m^2-h+1)*(1-h*m)^2
      + q^2*b*(h^2*m^2+3*h*m^2-h+1)*(1-h*m)^2*( 3*h^3*m^4*b^2+3*h^3*m^4-2*h^3*m^3*b^4-h^3*m^3*b^2+h^3*m^3+3*h^2*m^4*b^2-h^2*m^3-6*h^2*m^2*b^2-3*h^2*m^2
        +2*h^2*m*b^4+h^2*m*b^2+3*h*m^3*b^2-h*m^2*b^4-3*h*m*b^4-6*h*m*b^2+h*b^2+2*h+3*m*b^4+3*m*b^2+b^4-b^2-2 ) )/((1-b^2)*(3*m*b^2-1)*(h*m^2-1)*m^2*h^3)
```

(A.1)   k_1 = k_3 = n1 = (tau1, p_phi, -p_psi),   k_i = (nst,nup,nuf)(x_i) for i = 2, 0;       l_1 = (tau2(r), p_psi, -p_phi),   l_3 = (tau2(1/r), p_psi, -p_phi),   l_i = (nut,nuf,nup)(x_i) for i = 2, 0,

(tau2(1/r) means r replaced by 1/r at fixed w). Then N^{mn}(x_i,v) = -c1x_ig(v)k_i^mk_i^n and N^{mn}(u,x_i) = c1x_ig(u)l_i^ml_i^n for all four roots, and for mn != tt

(A.2)   N^{mn}(u,v) = c1 g(u)g(v) { sum_{i=0..3} (x_i/g'(x_i)) [ l_i^ml_i^n/(v-x_i) - k_i^mk_i^n/(u-x_i) ] + C^{mn} },
(A.3)   C^{phi phi} = Cff,   C^{psi psi} = -Cff,   C^{phi psi} = 0,   C^{t phi} = Ctf,   C^{t psi} = b^3 Ctf(b -> 1/b, c fixed).

*Proof.* N^{mn} has degree <= 4 in u and in v. N/(g(u)g(v)) is a rational function with simple poles in u whose residues N(x_i,v)/(g'(x_i)g(v)) do not depend on v, and the same with u and v exchanged; so it is the sum of the pole terms and a constant, which is read off from the coefficient of u^4v^4. (`boundary.py` proves the edge formulas for i = 1, 3 and for any root h of q2, and (A.3).) []

N^{tt} follows from (A5): det N^{mn} = X^3g(u)^2g(v)^2/(u-v)^2, which is linear in N^{tt}. a_phi and a_psi have degree <= 2 in u and in v, so they are fixed by their values at the nine nodes (x_i,x_j), i,j in {1,2,3}, and there

(A.4)   k_i^phi a_phi+k_i^psi a_psi = Phi_iX-k_i^ta_t/(1-b^2),     l_j^phi a_phi+l_j^psi a_psi = Psi_jX-l_j^ta_t/(1-b^2),      Phi = (Ph1, Ph2(x2), Ph3),   Psi = (Ps1(r), Ps2(x2), Ps1(1/r)).

With (1.6) and (1.7) this determines all ten functions. `closed_quick.py` compares them with `data/polys2.txt`.
