# Perfect-fluid bodies with a prescribed stationary exterior

Supplement to `proof.md` in the folder above, called the *base text*. "B 4.2" means its Section 4.2 and (B 4.8) its formula (4.8). Notation is taken from there. Units $G=c=1$, signature $(-,+,+,+)$.

The supplement `every_exterior.md` next to this file removes the conditions $J\ne0$ and (1.3) below, by flows with two cells whose velocity is only Lipschitz continuous between the cells. It uses this text.

**Status.** This text has not been refereed by a journal, and no part of it has a machine-checked proof. PROVED means that a complete argument is written below or in the sections of the base text that are named; an error in those sections would also affect this text. Only the first proof of the existence step in the base text (Sections B 7 to B 11) is used, not `second_proof.md`. EXACT means computer algebra or rational arithmetic, FLOAT means floating point without error bounds, OPEN means not proved here. The program is `verify_general.py`, its output `general.out`.

## 1. Results

### 1.1 Statement

**Axis data.** Let $(\varpi,z)$ be Weyl canonical coordinates of a stationary axisymmetric vacuum field, $\mathcal R=(\varpi^2+z^2)^{1/2}$, $\mathcal E$ the Ernst potential ($\mathcal E=-g(\partial_t,\partial_t)+i\cdot$twist potential, $\mathcal E\to1$ at infinity) and $\xi=(1-\mathcal E)/(1+\mathcal E)$. On the upper axis let
$$\xi(z)=\sum_{n\ge0}m_nz^{-n-1},\qquad m_n\in\mathbb R\ (n\text{ even}),\quad m_n\in i\mathbb R\ (n\text{ odd}),\tag{1.1}$$
converge for large $z$. The parity condition expresses reflection symmetry at the equatorial plane [MN]. $m_0=M$ is the mass, $m_1=iJ$ gives the angular momentum, $m_2=M_2$ is the mass quadrupole and $m_3=iS_3$ the current octupole. For $n\le3$ the $m_n$ are the Geroch-Hansen moments, and for $n\ge4$ they differ from them by polynomials in the lower $m_k$ and their conjugates [SA]. This is used only to name the numbers. A convergent series (1.1) belongs to exactly one field that is analytic at infinity (Proposition 3.2; the existence and uniqueness are known, [Bä], Theorem 8). Put
$$\kappa_\ast=\frac{25}7-\frac{50}{\lambda^2}=2.0661961689\ldots,\qquad\lambda=5.7634591968\ldots\ \text{the first positive zero of the spherical Bessel function }j_2 .\tag{1.2}$$

**Theorem G2 (every single field). PROVED.** Let (1.1) converge for large $|z|$, with $m_0=M>0$, $m_1=iJ$, $J\ne0$, and
$$-\frac{M\,M_2}{J^2}<\kappa_\ast .\tag{1.3}$$
Then there is $R_0$ such that for every $R>R_0$ there are a set $\mathcal B\subset\mathbb R^3$, the image of the closed unit ball under a diffeomorphism of $\mathbb R^3$ that commutes with the rotations about the axis, and a stationary, axisymmetric Lorentzian metric $g$ of class $C^1$ on $\mathbb R\times\mathbb R^3$, given in one global chart, with the following properties.

1. Outside $\mathcal B$, $g$ is exactly the vacuum field with the axis data (1.1). It is regular there, $\partial_t$ is timelike, and it is asymptotically flat.
2. On $\mathcal B$, $g$ is smooth up to the boundary from inside, regular on the axis, and solves $G_{ab}=8\pi T_{ab}$ with a perfect fluid $T_{ab}=(\varepsilon+p)u_au_b+p\,g_{ab}$.
3. The law is $p=\varepsilon-\varepsilon_s$ with the constant $\varepsilon_s=\frac{3M}{4\pi R^3}\big(1-\frac{16M}{5R}\big)>0$. So the sound speed equals the speed of light.
4. $\varepsilon\ge\varepsilon_s$ on $\mathcal B$, $p>0$ inside $\mathcal B$ and $p=0$ on $\partial\mathcal B$.
5. $u$ is smooth on $\mathcal B$ up to the boundary and tangent to $\partial\mathcal B$. $u_\varphi$ is not identically $0$, and $u$ has a component in the planes through the axis.

The surface of the body lies at the Weyl radius $\mathcal R=R(1+O(M^2/R^2))$. $R_0$ depends on the field, and no value is given.

**Theorem G1 (uniform statement). PROVED.** Let $P$ be a compact subset of $\lbrace(j,q)\in\mathbb R^2:j\ne0,\ q<\kappa_\ast j^2\rbrace$. There are $e_0,\delta_0\in(0,1)$ and $s_0\ge1$ that depend only on $P$, with the following property. Let $0<e<e_0$, $(j,q)\in P$, and let $(m_n)$ be any sequence as in (1.1) with
$$m_0=e,\quad m_1=ije^2,\quad m_2=-qe^3,\qquad|m_n|\le\begin{cases}\delta_0e^2s_0^{-n}&n\ge3\text{ odd},\\ \delta_0e^3s_0^{-n}&n\ge4\text{ even}.\end{cases}\tag{1.4}$$

(a) The vacuum field with these axis data that is analytic at infinity (Section 3) is, in Weyl coordinates, regular for $\mathcal R\ge\frac12$, with $\partial_t$ timelike there, and asymptotically flat. Call this metric $g_{\rm ext}$.

(b) There are $\mathcal B$ and $g$ as in Theorem G2, with $g=g_{\rm ext}$ outside $\mathcal B$, with properties 2 to 5 and with $\varepsilon_s=\frac{3e}{4\pi}(1-\frac{16}5e)$.

(c) In Weyl coordinates $\partial\mathcal B$ lies at $\mathcal R=1+O(e^2)$. The velocity of the fluid on $\partial\mathcal B$ is meridional and equals $e^{3/2}\sin\theta\,\big[(2(\kappa_\ast j^2-q))^{1/2}+O(e^{1/2}+\delta_0)\big]$.

*Proof of G2 from G1.* Measure lengths in units of $R$. Then $m_n$ becomes $\tilde m_n=m_nR^{-n-1}$. Put $e=M/R$. Convergence gives $C_0$ with $|m_n|\le M(C_0M)^n$, so $|\tilde m_n|\le e(C_0e)^n$. Further $\tilde m_1=ije^2$, $\tilde m_2=-qe^3$ with the constants $j=J/M^2$, $q=-M_2/M^3$, and (1.3) is $q<\kappa_\ast j^2$. Take $P=\lbrace(j,q)\rbrace$. For $n\ge3$, $|\tilde m_n|s_0^n\le e(C_0s_0e)^n\le C_0^3s_0^3e^4$ if $C_0s_0e\le1$, and this is $\le\delta_0e^3$ for small $e$. QED

### 1.2 The hypotheses

- *$J\ne0$.* The flow of the base text has the amplitude $A=5j/(2\lambda)$. For $J=0$ it vanishes, and with it the mechanism.
- *(1.3).* The square of the slip velocity on the surface is $2(\kappa_\ast j^2-q)e^3\sin^2\theta$ at leading order. For $q>\kappa_\ast j^2$ this flow has no real slip velocity (Proposition 5.3). This excludes only this flow, not every fluid body.
- *Reflection symmetry.* The states of the base text are even in $z$.
- *Large radius.* In units of $R$ all moments with $n\ge3$ become small when $R$ grows. This is the only place where G2 uses the size of $R$ beyond the weak field.
- *Convergence of (1.1).* For the relation to asymptotic flatness see Lemma 3.6.

### 1.3 Examples

(i) *Kerr*, every $a\ne0$. $m_n=M(ia)^n$, so $-MM_2/J^2=1<\kappa_\ast$ (since $\lambda^2>\frac{175}9$, B 5). This is the result of the base text.

(ii) *Kerr with changed moments. PROVED from G2.* Change any of the $m_n$, $n\ge2$, by a geometrically bounded sequence of the right parity, with $M_2>-\kappa_\ast J^2/M$. There is no upper bound for $M_2$: prolate exteriors ($M_2>0$) are allowed.

(iii) *Tomimatsu-Sato, $\delta=2$. PROVED from G2.* The axis function is $\xi=2x/(p(x^2+1)-2i\mathsf qx)$, $x=z/\sigma$, $\sigma=Mp/2$, $p^2+\mathsf q^2=1$ [Man, SG]. Expansion gives $J=M^2\mathsf q$ and $M_2=-M^3(\mathsf q^2+\frac14p^2)$. So $-MM_2/J^2=1+p^2/(4\mathsf q^2)$, and (1.3) holds if and only if $|J|/M^2>(4\kappa_\ast-3)^{-1/2}=0.43582\ldots$ For slower rotation the theorem says nothing about this field.

(iv) *The stationary q-metric of Toktarbay and Quevedo [TQ]. PROVED from G2, with the algebra EXACT.* Let $\sigma>0$, $0<|\eta|<1$, $\mathsf d\in\mathbb R$, $r_\pm=((z\pm\sigma)^2+\varpi^2)^{1/2}$, $x=(r_++r_-)/2\sigma$, $y=(r_+-r_-)/2\sigma$, $b_\pm=(x\pm y)^{2\mathsf d}(x^2-1)^{-\mathsf d}$ and
$$\mathcal E=\Big(\frac{x-1}{x+1}\Big)^{\mathsf d}\ \frac{x-1-\eta^2(x+1)b_+b_-+i\eta\,[\,y(b_++b_-)+b_+-b_-]}{x+1-\eta^2(x-1)b_+b_-+i\eta\,[\,y(b_++b_-)-b_++b_-]}.\tag{1.5}$$
With $m=\sigma\frac{1+\eta^2}{1-\eta^2}$, $a=-\frac{2\eta\sigma}{1-\eta^2}$, so that $\sigma^2=m^2-a^2$, the first moments are
$$M=m+\sigma\mathsf d,\quad J=a(m+2\sigma\mathsf d),\quad M_2=\tfrac73\sigma^3\mathsf d-\tfrac13\sigma^3\mathsf d^3+m\sigma^2(1-\mathsf d^2)-3m^2\sigma\mathsf d-m^3.\tag{1.6}$$
If $M>0$, $J\ne0$ and (1.3) holds, then G2 applies: this field, outside a compact set that contains all its singularities, is the exterior of a perfect-fluid body for every sufficiently large $R$. $\mathsf d=0$ is Kerr. For every $0<|a|<m$ the condition holds on an open interval of $\mathsf d$ around $0$, because at $\mathsf d=0$ the quotient $-MM_2/J^2$ is $1$. Its derivative there is $2\sigma^3/(3a^2m)>0$, so for small $\mathsf d\ne0$ the quadrupole differs from the Kerr value for the same mass and spin. The proof is in Section 3.5.

*Remark on (1.5).* Formulas (7) to (9) of the arXiv version of [TQ] differ from (1.5) in the terms with $\eta^2$: in both of them $x^2-1$ has the exponent $-\mathsf d$ in place of $-2\mathsf d$, and in the numerator the sign is $+$ in place of $-$. As printed they do not solve the Ernst equation, not even for $\mathsf d=0$, where the text states the Kerr metric (EXACT). (1.5) solves it, reduces to Kerr for $\mathsf d=0$ and to the static q-metric for $\eta=0$, and has the four moments (13) to (16) printed in [TQ] (EXACT). So (1.5) is what is meant here by the stationary q-metric. The journal version was not seen.

### 1.4 What is not covered

OPEN:

- $-MM_2/J^2\ge\kappa_\ast$, and $J=0$;
- exteriors without reflection symmetry;
- higher moments of full size, $O(e^3)$ for even and $O(e^2)$ for odd $n$, at fixed $e$ (Section 5);
- numerical values of the constants. $e_0$ and $\delta_0$ are very small and $s_0$ is very large. No value of $R_0$ is known for any non-Kerr field;
- everything listed in B 1.3: a law with sound speed below $1$, purely circular flow, strong gravity, a density that vanishes at the surface, stability and uniqueness.

### 1.5 Earlier work

Vacuum fields with prescribed moments are not new. Bäckdahl [Bä] proved that every sequence of moments with a convergent series belongs to exactly one stationary axisymmetric vacuum field near infinity. Part (a) of G1 is a weak-field case with an explicit region and bounds.

Matter for general exteriors is not new either. Roos [Ro1, Ro2] treated perfect fluids that match given stationary axisymmetric vacuum fields in a neighbourhood of a suitable boundary surface. Makino [Mak] states the question for a whole body and a general exterior, and argues that continuing such a layer to the centre fails for almost all data. Viaggiu [Vi] constructs anisotropic matter from any stationary axisymmetric vacuum metric, says that it can be matched to any asymptotically flat exterior of this kind, and says that his method cannot give a perfect fluid. Hernández-Pastora and Herrera [HH, He] give anisotropic interiors for static Weyl exteriors and for Kerr. Ledvinka and Bičák [LB] describe infinitely thin discs as sources of Kerr and of the Tomimatsu-Sato fields with $\delta=2,3$, and Pichon and Lynden-Bell [PL] discs for vacuum fields including Kerr. Bonga and Yang [BY] construct Newtonian bodies with all moments of Kerr. For the static q-metric there are approximate and numerical fluid interiors [QT, Ab].

We know of no earlier theorem that gives a regular body of perfect fluid for a prescribed stationary exterior other than Kerr. This is a statement about a limited search, not a proof that none exists. In particular citation indexes were not searched, and Roos's papers were read only as abstracts. Searches for interiors of the stationary q-metric and of the Manko-Novikov and Quevedo-Mashhoon fields gave no exact fluid body.

The question whether the stationary q-metric with $J\ne0$ and a quadrupole different from Kerr has a regular rotating perfect-fluid source is listed as open problem PC-3470 of Physics Commons. For the members in (iv) with (1.3) G2 answers it with yes, with the law of property 3 and the circulating flow of property 5. For the other members this text leaves it open. The main theorem of `every_exterior.md` covers every member with $M>0$, including $J=0$, by flows whose velocity is only Lipschitz continuous between two cells.

## 2. Where the base text uses Kerr

| place | property used | here |
|---|---|---|
| B 2, B 6, B 7, B 8, B 12, B 13.1 | none | word for word |
| B 3, (B 3.1), *Regularity* | explicit $U_K,\omega_K,k_K$, regular for $\mathcal R\ge\frac12$, solve the vacuum equations with $\Theta=0$ | Section 3 |
| B Theorem 3.1, Step 1 and Step 4 | $\Theta=0$ outside; $k_K=0$ on both halves of the axis | Section 4 |
| B 4.2, (B 4.8), Lemma 4.2, (B 4.10) | holomorphy in $a_1=f(\zeta)$, $b_1=f(\bar\zeta)$; $\omega_K=Y_W^2\Omega_K$; expansion to order $e^3$ in $U$, $e^2$ in $\omega,k$ | (3.3), Lemmas 3.5 and 5.1 |
| B 5 | $j^2$ in the boundary values of $v_0$, in $h_0$ and in $X_0^2$ comes from $M_2=-j^2e^3$; $-2j$ and $6j$ come from $J$ | Theorem 5.2 |
| B 9, *Size of $B_\Xi$* | (B 4.10) for first and second derivatives | Section 6 |
| B 10 | $A=5j/(2\lambda)\ne0$ and the constant $X_0\ne0$; Lemma B 10.2 also uses Lemma B 4.2 and (B 9.3) in the boundary rows 7 to 11 | Lemma 5.1 and Section 6 |
| B 11 | $e_0\le C\mu$ at the start; loss of level $C\mu$ in the step *Limit* | Section 6: $C(\mu+\delta)$ and $C(\nu_1+\mu+\delta)$ |
| B 13.2 | Kerr-Schild chart | Lemma 7.1 (simpler) |
| B 13.3, 13.4 | names; value of $X_0$ | Section 7 |

The $j^2$ in (B 13.1 ff.), $4\chi_0(0)^2=119.6\,j^2$, comes from the flow, that is from $J$, not from the quadrupole. B 13.1 is unchanged, because $U$ depends on $q$ only at order $e^3$.

## 3. The exterior fields

### 3.1 Existence with given axis data

Use the inversion $\hat z=z/\mathcal R^2$, $\hat\varpi=\varpi/\mathcal R^2$, $\hat r=1/\mathcal R$. The Ernst equation for $\xi$ is $(\xi\bar\xi-1)\Delta\xi=2\bar\xi(\nabla\xi)^2$ in flat $\mathbb R^3$. With $\xi=\hat rv$, Kelvin's formula $\Delta\xi=\hat r^5\hat\Delta v$ and $(\nabla\xi)^2=\hat r^4(\hat\nabla(\hat rv))^2$ it becomes
$$\hat\Delta v=\mathsf N(v):=-\frac{2v^c\big[v^2+2v\,\mathsf Dv+\hat r^2(\hat\nabla v)^2\big]}{1-\hat r^2vv^c},\qquad\mathsf D=\hat r\partial_{\hat r},\tag{3.1}$$
where $v^c$ is $v$ with conjugated coefficients. "Analytic at infinity" means that $v$ is a convergent power series in $\hat z,\hat\varpi^2$ near $0$. On the axis $v(\hat z)=\sum m_n\hat z^n$, for both signs of $\hat z$.

**The algebra.** For $s>0$ let $\mathcal A_s$ be the set of series $v=\sum v_{nl}\hat r^nP_l(\cos\theta)$, $0\le l\le n$, $n-l$ even, with
$$\lVert v\rVert_0=\sum s^n|v_{nl}|,\qquad\lVert v\rVert_1=\sum(n+1)s^n|v_{nl}| .$$
Every polynomial in $\hat z,\hat\varpi^2$ has this form. $P_lP_m=\sum_qc_qP_q$ with $c_q\ge0$, $\sum c_q=1$, $|l-m|\le q\le l+m$, $q\equiv l+m$ mod 2 (textbook). So $\lVert\cdot\rVert_0$ is submultiplicative. Let $\hat a=\hat z+i\hat\varpi$, $\hat b=\hat z-i\hat\varpi$. The generating function $(1-t\hat a)^{-1/2}(1-t\hat b)^{-1/2}$ shows that $\hat r^lP_l$ is a combination of the $\hat a^k\hat b^{l-k}$ with positive coefficients of sum $1$. As $\hat r^2=\hat a\hat b$, *every $v\in\mathcal A_s$ is holomorphic for $|\hat a|,|\hat b|<s$, with $|v|\le\lVert v\rVert_0$.*

**Lemma 3.1. PROVED.** (a) For $g\in\mathcal A_s$ there is exactly one $u=\mathsf Tg$, analytic at $0$, with $\hat\Delta u=g$ and $u=0$ on the axis, and $\lVert\mathsf Tg\rVert_1\le s^2\lVert g\rVert_0$. (b) $\lVert vw+v\mathsf Dw+w\mathsf Dv+\hat r^2\hat\nabla v\cdot\hat\nabla w\rVert_0\le3\lVert v\rVert_1\lVert w\rVert_1$.

*Proof.* (a) $\hat\Delta(\hat r^NP_l)=(N(N+1)-l(l+1))\hat r^{N-2}P_l$. For $g=\hat r^{N-2}P_l$, $N\ge2$, $l\le N-2$, put $u=(\hat r^NP_l-\hat r^NP_N)/(N(N+1)-l(l+1))$. The denominator is $\ge N(N+1)-(N-2)(N-1)=4N-2$. So $\lVert u\rVert_1\le\frac{2(N+1)}{4N-2}s^N\le s^N$ for $N\ge2$. Uniqueness: an axisymmetric harmonic function that is regular at $0$ and vanishes on the axis is $0$.

(b) Let $v=\hat r^{n_1}P_l$, $w=\hat r^{n_2}P_m$, $N=n_1+n_2$. From $2\nabla v\cdot\nabla w=\Delta(vw)-v\Delta w-w\Delta v$, the coefficient of $\hat r^NP_q$ in $\hat r^2\hat\nabla v\cdot\hat\nabla w$ is $\frac12c_qB_q$ with
$$B_q=2n_1n_2-\big[q(q+1)-l(l+1)-m(m+1)\big].$$
Let $l\ge m$. The bracket is at most $2lm$ and at least its value at $q=l-m$, which is $-2m(l+1)$. So $0\le B_q\le2n_1n_2+2m(l+1)$. If $m=0$ this is $2n_1n_2$. If $m\ge1$, then $m\le n_2$, $l+1\le2l\le2n_1$, and $B_q\le6n_1n_2$. The case $l<m$ is symmetric. So $\lVert\hat r^2\hat\nabla v\cdot\hat\nabla w\rVert_0\le3\lVert\mathsf Dv\rVert_0\lVert\mathsf Dw\rVert_0$. With $\lVert v\rVert_0+\lVert\mathsf Dv\rVert_0=\lVert v\rVert_1$ the claim follows. QED

**Proposition 3.2. PROVED.** Let $\mathsf H=\sum m_n\hat r^nP_n$ and $s\lVert\mathsf H\rVert_1\le\frac1{10}$. There is exactly one solution $v$ of (3.1), analytic at $0$, with $v=\sum m_n\hat z^n$ on the axis. It lies in $\mathcal A_s$, $\lVert v\rVert_1\le\frac65\lVert\mathsf H\rVert_1$ and $\lVert v-\mathsf H\rVert_1\le11s^2\lVert\mathsf H\rVert_1^3$.

*Proof.* The problem is $v=\mathsf H+\mathsf T\mathsf N(v)$. By Lemma 3.1, $\mathsf{TN}$ is a power series in $(v,v^c)$ with the majorant $\phi(V)=6s^2V^3/(1-s^2V^2)$, $V=\lVert v\rVert_1$. For $V\le\frac65\lVert\mathsf H\rVert_1$ one has $s^2V^2\le0.0144$, so $\phi(V)\le10.6\,s^2\lVert\mathsf H\rVert_1^3\le0.11\lVert\mathsf H\rVert_1$ and $\phi'(V)\le0.27$. So the map is a contraction of the ball $\lVert v\rVert_1\le\frac65\lVert\mathsf H\rVert_1$. For uniqueness among all solutions analytic at $0$, let $v_1,v_2$ be two of them. Both lie in $\mathcal A_{s'}$ for some small $s'>0$, and for $s'\to0$ $\lVert v_i\rVert_1\to|m_0|$, so for small $s'$ the contraction argument gives $v_1=v_2$. QED

For data (1.4) with $s\le\frac12s_0$, $\sum_{n\ge3}(n+1)s^n|m_n|\le4\delta_0e^2$, because $\sum_{n\ge0}(n+1)2^{-n}=4$. So for given $s$ and $(j,q)\in P$, $\lVert\mathsf H\rVert_1\le2e$ if $e$ is small.

### 3.2 $U$, $\omega$, $k$

$\xi=\hat rv$ is analytic for $\mathcal R>1/s$, $|\xi|\le1.2\,\hat r\lVert\mathsf H\rVert_1$. Where $|\xi|<1$, $\mathcal E=(1-\xi)/(1+\xi)$ satisfies $F\Delta\mathcal E=(\nabla\mathcal E)^2$, $F=\mathrm{Re}\,\mathcal E=(1-\xi\bar\xi)/|1+\xi|^2>0$. (Insert $\nabla\mathcal E=-2\nabla\xi/(1+\xi)^2$; the bracket $\bar\xi(1+\xi)+1-\xi\bar\xi=1+\bar\xi$ appears.) Let $U=\frac12\ln F$, $\chi_t=\mathrm{Im}\,\mathcal E$, $Y=\varpi$, and define $\omega,k$ by
$$\partial_\varpi\omega=-YF^{-2}\partial_z\chi_t,\quad\partial_z\omega=YF^{-2}\partial_\varpi\chi_t,\qquad\partial_\zeta k=2iY\Big[(\partial_\zeta U)^2+\frac{(\partial_\zeta\chi_t)^2}{4F^2}\Big],\qquad\omega=k=0\text{ on the axis.}\tag{3.2}$$

**Lemma 3.3. PROVED.** For $\mathcal R>1/s$ these are well defined, $\omega/\varpi^2$ and $k/\varpi^2$ are analytic in $(\varpi^2,z)$, all fields are even in $z$, and the equations (U), ($\omega$), (Y), (k) of B 2.3 with $w=\psi=0$, $\varepsilon_s=0$, and $\Theta=0$ hold. So (B 2.2) is a vacuum metric.

*Proof.* The imaginary part of the Ernst equation is $\partial_i(YF^{-2}\partial_i\chi_t)=0$, so $d\omega$ is closed. (3.2) gives $F^2|\nabla\omega|^2/Y^2=F^{-2}|\nabla\chi_t|^2$. The real part is $\Delta_3\ln F=-F^{-2}|\nabla\chi_t|^2$, which is (U). ($\omega$) is $\partial_i\epsilon_{ij}\partial_j\chi_t=0$, and (Y) holds because $Y=\varpi$. By (3.2) $\partial_\zeta\omega=iYF^{-2}\partial_\zeta\chi_t$, so the formula for $\partial_\zeta k$ says $\Theta=0$ in (B 2.7) with $\partial_\zeta Y=-\frac i2$, $\partial_\zeta^2Y=0$. Now use the identity (B 2.11), valid for arbitrary fields, with $k$ replaced by $0$. It gives $\partial_{\bar\zeta}\Theta^{(0)}=-\frac14(\partial_\zeta Y)\mathsf r$. Here $\Theta^{(0)}$ is $\Theta$ without the term with $k$, and $\mathsf r$ is the right side of (k), which is real and does not contain $k$. As $\partial_\zeta k=-\Theta^{(0)}/(2\partial_\zeta Y)$, $\partial_{\bar\zeta}\partial_\zeta k=\frac18\mathsf r$ is real. So $dk$ is closed and $2\Delta k=\mathsf r$, which is (k).

*Axis.* $d\omega=dk=0$ along the axis. The differences of $\omega$ and of $k$ between the lower and the upper half are integrals over half circles, independent of the radius. $\mathrm{Im}\,v$ is odd in $\hat z$ by parity, so $|\nabla\chi_t|\le C\mathcal R^{-3}$, $|\nabla U|\le C\mathcal R^{-2}$ at infinity. The integrals are $O(\mathcal R\cdot\mathcal R\cdot\mathcal R^{-3})$ and $O(\mathcal R\cdot\mathcal R\cdot\mathcal R^{-4})$ and tend to $0$. So $\omega=k=0$ on both halves. As $\omega,k$ are even in $\varpi$ and analytic, they are $\varpi^2$ times analytic functions of $(\varpi^2,z)$. Under $z\to-z$ $\mathrm{Re}\,v$ is even and $\mathrm{Im}\,v$ odd, because $m_n(-1)^n=\bar m_n$ and the solution is unique. So $U$ is even, $\chi_t$ odd, and $\omega,k$ are even. QED

**Lemma 3.4 (the region $\mathcal R\ge\frac12$). PROVED.** Let (1.4) hold with $s_0\ge16$ and $(j,q)\in P$. There is $C=C(P,s_0)$ such that for small $e$ and $\mathcal R\ge\frac12$: $|U|\le Ce/\mathcal R$, $|\omega|\le Ce^2\varpi^2/\mathcal R^3$, $|k|\le Ce^2\varpi^2/\mathcal R^4$. The metric is asymptotically flat with mass $e$ and angular momentum $je^2$, and $-F<0$, $G^{tt}=-F^{-1}+F\omega^2/\varpi^2<0$.

*Proof.* Take $s=\frac12s_0\ge8$. For $\hat r\le2\le\frac14s$ Cauchy's estimates give $|v|,|\hat\nabla v|\le Ce$. The part of $\mathsf N$ that is odd under $i\to-i$ contains at least one factor $v-v^c$, so $\lVert\mathrm{Im}\,v\rVert_1\le\lVert\mathrm{Im}\,\mathsf H\rVert_1+Ce^2\lVert\mathrm{Im}\,v\rVert_1$, and $\lVert\mathrm{Im}\,v\rVert_1\le Ce^2$. As $\mathrm{Im}\,v$ is odd in $\hat z$, $|\mathrm{Im}\,\xi|\le Ce^2\hat r^2$ and $|\nabla\mathrm{Im}\,\xi|\le Ce^2\hat r^3$, hence $|\nabla\chi_t|\le Ce^2\hat r^3$, $|\nabla U|\le Ce\hat r^2$. By (3.2) the $\theta$-derivatives of $\omega$ and $k$ at fixed $\mathcal R$ are $\le C\varpi e^2\mathcal R^{-2}$ and $\le C\varpi e^2\mathcal R^{-3}$. Integrate from the nearer half of the axis, with $1-|\cos\theta|\le\sin^2\theta$. The last claims follow; the leading terms $U=-e/\mathcal R$, $\omega=-2je^2\varpi^2/\mathcal R^3$ at infinity give mass and angular momentum. QED

This proves Theorem G1(a). In (a) existence and uniqueness are the content of [Bä], Theorem 8; the region $\mathcal R\ge\frac12$ and the bounds are what is needed below.

### 3.3 Holomorphic continuation and expansion

For $0<\kappa\le\frac14$ let
$$\mathcal D_\kappa=\lbrace(a,b)\in\mathbb C^2:\kappa<|a|,|b|<1/\kappa,\ |ab-1|<\tfrac14\rbrace,\quad\mathcal R=(ab)^{1/2},\ Y=\tfrac{a-b}{2i},\ \mathsf z=\tfrac{a+b}2,\ \mathsf C=\mathsf z^2/\mathcal R^2,\ P_2=\tfrac12(3\mathsf C-1).$$
The real points are $b=\bar a=\bar\zeta$. These sets grow when $\kappa$ decreases. We say that three functions $U_e,\Omega_e,k_e$ on $\mathcal D_\kappa$ satisfy $(\mathrm H_\delta)$ at $(j,q)$ if they are holomorphic, unchanged under $(a,b)\to(b,a)$ and $(a,b)\to(-b,-a)$, real at real points, and
$$\Big|U_e+\frac e{\mathcal R}-\frac{e^3}{\mathcal R^3}\Big(qP_2+\frac16-\frac{\mathsf C}2\Big)\Big|\le\delta e^3,\qquad\Big|\Omega_e+\frac{2je^2}{\mathcal R^3}\Big|\le\delta e^2,\qquad\Big|k_e+\frac{e^2(1-\mathsf C)}{2\mathcal R^2}\Big|\le\delta e^2.\tag{3.3}$$
For Kerr this is (B 4.10) with $q=j^2$, $\delta=Ce$.

**Lemma 3.5. PROVED.** Let $\kappa\le\frac14$, $s_0\ge8/\kappa$, and let (1.4) hold with $(j,q)\in P$. The fields of 3.2, with $\Omega_e=\omega/Y^2$, satisfy $(\mathrm H_\delta)$ at $(j,q)$ on $\mathcal D_\kappa$ with $\delta=C_1\delta_0+C_2e$, where $C_1=C_1(\kappa)$, $C_2=C_2(\kappa,s_0,P)$.

*Proof.* Let $\mathcal D'$ be the larger set $\frac12\kappa<|a|,|b|<2/\kappa$, $|ab-1|<\frac12$. On $\mathcal D'$, $|\hat a|=1/|b|<2/\kappa$ and $|\hat b|<2/\kappa$. Take $s=\frac12s_0\ge4/\kappa$. So $v$ is holomorphic there with room for Cauchy's estimates, and $\hat r=(\hat a\hat b)^{1/2}$ is holomorphic with values near $1$, $|\hat r|\le\sqrt2$.

*$v$.* Write $v=e+v'$. By Proposition 3.2, $\lVert v'\rVert_1\le Ce^2$. $\mathsf N(e)=-2e^3/(1-\hat r^2e^2)$, so $\mathsf N(v)=-2e^3+O(e^4)$ in $\lVert\cdot\rVert_0$. As $\mathsf T1=\frac16\hat r^2(1-P_2)=\frac14\hat\varpi^2$,
$$v=e+ije^2\hat z-qe^3\hat r^2P_2-\tfrac12e^3\hat\varpi^2+\sum_{n\ge3}m_n\hat r^nP_n+O(e^4).\tag{3.4}$$
On $\mathcal D'$ the sum over even $n$ is $\le4\delta_0e^3$ and that over odd $n$ is $\le4\delta_0e^2$.

*$U$.* With $\xi^c=\hat rv^c$, $U=\frac12\ln(1-\xi\xi^c)-\frac12\ln(1+\xi)-\frac12\ln(1+\xi^c)=-\frac12(\xi+\xi^c)+\frac14(\xi-\xi^c)^2-\frac16(\xi^3+\xi^{c3})+O(e^4)$. The second term is $O(e^4)$. With $\hat\varpi^2=\hat r^2(1-\mathsf C)$ the terms of order $e^3$ are $\hat r^3[qP_2+\frac12(1-\mathsf C)-\frac13]$, which is (3.3).

*$\omega$.* The form $d\omega=iYF^{-2}(\partial_a\chi_t\,da-\partial_b\chi_t\,db)$ is holomorphic on $\mathcal D'$. In the variables $ab$ and $\theta=\frac1{2i}\ln(a/b)$ one sees that this set is connected, and its fundamental group is generated by the real circle $a=\mathrm e^{i\theta}$, $b=\mathrm e^{-i\theta}$, on which $\omega$ is single valued as an even function of $\theta$. So $\omega$ is holomorphic there. Each point is joined to $(1,1)$, where $\omega=0$, by a path of length $\le C(\kappa)$. From (3.4), $\chi_t=-2\,\mathrm{Im}\,\xi/((1+\xi)(1+\xi^c))=\chi_0+O(e^3+\delta_0e^2)$ with $\chi_0=-2je^2\mathsf z/\mathcal R^3$, and $F^{-2}=1+O(e)$. For $\omega_0=-2je^2Y^2/\mathcal R^3$ one checks directly $\varpi^{-1}\partial_\varpi\omega_0=-\partial_z\chi_0$, $\varpi^{-1}\partial_z\omega_0=\partial_\varpi\chi_0$. So $|\omega-\omega_0|\le C(\kappa)\delta_0e^2+Ce^3$. This difference is unchanged under $(a,b)\to(b,a)$, that is $\theta\to-\theta$, and has the period $2\pi$ in $\theta$, so it is even about $0$ and about $\pi$. It vanishes at $\theta\in\pi\mathbb Z$ by Lemma 3.3. So it has double zeros there, and its quotient by $Y^2=ab\sin^2\theta$ is holomorphic. By the maximum principle on small discs about $\pi\mathbb Z$ it is bounded in the same way on $\mathcal D_\kappa$.

*$k$.* $\partial_ak=2iY[(\partial_aU)^2+(\partial_a\chi_t)^2/(4F^2)]$, and $\partial_bk$ is the same with $-2iY$ and $\partial_b$. With $U=-e/\mathcal R+O(e^3)$ and $\chi_t=O(e^2)$ this is the form for $k_0=-\frac{e^2Y^2}{2\mathcal R^4}$ plus $O(e^4)$; indeed $\partial_ak_0=ie^2Y/(2a^3b)=2iY(\partial_a(e/\mathcal R))^2$. Integrate as before. $1-\mathsf C=Y^2/\mathcal R^2$. QED

### 3.4 Asymptotically flat ends

G2 assumes that (1.1) converges. The following lemma relates this to the usual definition of asymptotic flatness. G2 does not use it.

Let $h=\mathrm e^{2k}(d\varpi^2+dz^2)+Y^2d\varphi^2$ be the conformal metric on the quotient by $\partial_t$ ($F$ times the spatial metric). Say that a stationary axisymmetric vacuum end has property (A) if a neighbourhood of infinity, with one point $\Lambda$ added, is a real-analytic 3-manifold $V$ with an analytic function $\Omega$ such that $\Omega>0$ away from $\Lambda$, $\Omega=0$, $d\Omega=0$ and $\mathrm{Hess}\,\Omega=2\hat h$ at $\Lambda$, $\hat h=\Omega^2h$ is an analytic metric on $V$, and $\Omega^{-1/2}\xi$ is analytic on $V$; all this is invariant under the rotations and under $\varphi\to-\varphi$, which act on $V$ by isometries of $\hat h$ that fix $\Lambda$, and the axis passes through $\Lambda$.

Beig and Simon [BS] and Kundu [Ku] proved that stationary asymptotically flat vacuum fields are analytic at infinity in this sense. Only the abstracts were read, so the agreement of their hypotheses with (A) is not checked here. They use Hansen's potentials $\phi_M+i\phi_J=-\xi/(1-\xi\bar\xi)$. This makes no difference: if $\mathsf g=\Omega^{-1/2}(\phi_M+i\phi_J)$ is analytic, then $v_1=\Omega^{-1/2}\xi$ satisfies $v_1=-\mathsf g\,(1-\Omega|v_1|^2)$, so $|v_1|^2=|\mathsf g|^2(1-\Omega|v_1|^2)^2$ determines $|v_1|^2$ near $\Lambda$ as an analytic function by the implicit function theorem, and then $v_1$.

**Lemma 3.6. PROVED.** For an end with property (A), $v=\xi/\hat r$ is a convergent power series in $\hat z,\hat\varpi^2$ near $0$. So (1.1) converges for large $|z|$, and with reflection symmetry, $M>0$, $J\ne0$ and (1.3) Theorem G2 applies to this end.

*Proof.* Let $\Sigma\subset V$ be the fixed point set of $\varphi\to-\varphi$ near $\Lambda$. It is an analytic surface that contains the axis. Let $w$ be a holomorphic (isothermal) coordinate on $\Sigma$ for $\hat h$, with $w=0$ at $\Lambda$ and $w$ real on the axis. It exists and is analytic because $\hat h$ is analytic. The rotation by $\pi$ acts on $\Sigma$ as $w\to\bar w$. Let $n$ be the component of $\partial_\varphi$ along the unit normal of $\Sigma$ in $\hat h$. It is analytic, odd under $w\to\bar w$, and has a simple zero on the axis, so $n=\mathrm{Im}\,w$ times an analytic function without zeros; choose the normal so that this function is positive. Since $h(\partial_\varphi,\partial_\varphi)=\varpi^2$ in Weyl coordinates, $\varpi:=n/\Omega$ is Weyl's coordinate on $\Sigma$, taken with a sign.

By the vacuum equations $\varpi$ is harmonic on $\Sigma\setminus\Lambda$. $\Omega\ge c|w|^2$ gives $|\varpi|\le C/|w|$. So $\varpi=\mathrm{Im}(c_1/w)+c_2\ln|w|+$ a harmonic function that is regular at $0$. $\varpi$ is odd under $w\to\bar w$, so $c_2=0$ and $c_1$ is real. $c_1\ne0$, because $n/\Omega$ is unbounded. Hence, with the right sign of $z$, $z+i\varpi=c_1/w+$ a holomorphic function, and $\hat z-i\hat\varpi=1/(z+i\varpi)$ is a holomorphic coordinate at $\Lambda$. So $(\hat z,\hat\varpi)$ are analytic coordinates on $\Sigma$ near $\Lambda$, and $\hat r^2=\hat z^2+\hat\varpi^2$.

From $n=\Omega\varpi=\Omega\hat\varpi/\hat r^2$ one has $\Omega/\hat r^2=n/\hat\varpi$. Both $n$ and $\hat\varpi$ are odd with simple zeros on the axis, so this quotient is analytic, and it is positive near $\Lambda$. Therefore $v=\Omega^{-1/2}\xi\cdot(\Omega/\hat r^2)^{1/2}$ is analytic in $(\hat z,\hat\varpi)$ on $\Sigma$. It is even in $\hat\varpi$, which is the first claim. On the axis $v(\hat z)=\sum m_n\hat z^n$. By the uniqueness in Proposition 3.2 the end is the field with these axis data. QED

### 3.5 The stationary q-metric

*Proof of example (iv).* *The Ernst equation.* EXACT, `verify_general.py`, part 4: with $\partial_xb_\pm=2\mathsf d\,b_\pm\big(\frac1{x\pm y}-\frac x{x^2-1}\big)$ and $\partial_yb_\pm=\pm\frac{2\mathsf d\,b_\pm}{x\pm y}$ the equation $\mathrm{Re}\,\mathcal E\,\big[\partial_x((x^2-1)\partial_x\mathcal E)+\partial_y((1-y^2)\partial_y\mathcal E)\big]=(x^2-1)(\partial_x\mathcal E)^2+(1-y^2)(\partial_y\mathcal E)^2$ becomes a polynomial identity in $x,y,\mathsf d,\eta,b_+,b_-$, and this holds.

*Analytic at infinity.* $\hat r\,r_\pm=(1\pm2\sigma\hat z+\sigma^2\hat r^2)^{1/2}$ is analytic in $(\hat z,\hat r^2)$ near $0$. So are $\hat rx$, with the value $1/\sigma$ at $0$, $y/x=(r_+-r_-)/(r_++r_-)$, and $b_\pm=\big[(\hat rx)^2(1\pm y/x)^2/((\hat rx)^2-\hat r^2)\big]^{\mathsf d}$, with the value $1$ at $0$. Put
$$P=1-\eta^2b_+b_-+i\eta\tfrac yx(b_++b_-),\quad\hat rQ=\tfrac1x\big(1+\eta^2b_+b_--i\eta(b_+-b_-)\big),\quad c=\cosh\big(\mathsf d\,\mathrm{artanh}\tfrac1x\big),\quad\hat rs=\sinh\big(\mathsf d\,\mathrm{artanh}\tfrac1x\big).$$
$P,Q,c,s$ are analytic in $(\hat z,\hat r^2)$, because $1/x$ is $\hat r$ times such a function. The numerator of the second factor in (1.5) is $x(P-\hat rQ)$, the denominator $x(P+\hat rQ)$, and $(\frac{x-1}{x+1})^{\mathsf d}=\frac{c-\hat rs}{c+\hat rs}$. So
$$\xi=\frac{1-\mathcal E}{1+\mathcal E}=\hat r\,\frac{cQ+sP}{cP+\hat r^2sQ},$$
and the denominator is $1-\eta^2\ne0$ at $0$. So $v=\xi/\hat r$ is a convergent power series in $\hat z,\hat\varpi^2$, and all singularities of the field lie in a compact set.

*Parity.* On the axis $y=1$, $b_\pm=(\frac{x+1}{x-1})^{\pm\mathsf d}$, and (1.5) gives $\mathcal E(z)\overline{\mathcal E(-z)}=1$, that is $\xi(-z)=-\overline{\xi(z)}$, which is the parity in (1.1).

*Moments.* Expansion of the axis function gives (1.6) and $S_3$ as in (16) of [TQ] (EXACT). So the hypotheses of G2 hold as stated. The derivative of $-MM_2/J^2$ at $\mathsf d=0$ follows from (1.6) (EXACT). QED

FLOAT: the range of $\mathsf d$ around $0$ in which $M>0$, $J/a>0$ and (1.3) hold is $-0.502<\mathsf d<0.016$ for $a/m=0.1$, $-0.524<\mathsf d<0.203$ for $0.3$, $-0.577<\mathsf d<0.827$ for $0.5$, $-0.700<\mathsf d<2.054$ for $0.7$ and $-1.147<\mathsf d<5.224$ for $0.9$.

## 4. The matching theorem

**Setting.** In B 3 replace $U_K,\omega_K,k_K$ by the functions of 3.2, called $U_e,\omega_e=Y_W^2\Omega_e,k_e$. In (B 3.2) and (B 4.8) $U_K\circ f$ becomes $U_e\circ f$, and so on. The hypothesis $M,|a|<\frac1{20}$ is replaced by: the fields are those of Lemma 3.4 and $e$ is small.

**Theorem 4.1. PROVED.** Theorem B 3.1 holds with "the Kerr metric" replaced by $g_{\rm ext}$.

*Proof.* The proof in B 3 uses the exterior in four places. Step 0 and $\tilde f$: the exterior is regular on the image of $r\ge1$, where $|\tilde f|\ge\frac78$; this is Lemma 3.4. Step 1: all equations of B 2 and $\Theta=0$ hold outside, also after composition with $f$ (Lemma 3.3 and (B 2.10)), and $\Delta Y_e=0$. Step 4: $k_e\circ f=0$ at $\zeta=1$, since $f(1)$ is real and $k=0$ on the axis; and the outside metric is smooth in Cartesian coordinates. For $r\ge1$ the pulled-back fields are $U$, $\omega$, $Y=\mathrm{Im}\tilde f$, $k$ in the coordinates $\tilde f$. In the coordinates $(\varpi_W,z_W)=\tilde f$, $\omega/\varpi_W^2$ and $k/\varpi_W^2$ are analytic, so $G_{\varphi\varphi}-\varpi_W^2m=\varpi_W^2F^{-1}(1-\mathrm e^{2k})-F\omega^2$ is $\varpi_W^4$ times an analytic function, and $\tilde f$ is a diffeomorphism of $\mathbb R^3$ that commutes with rotations. Step 5: $K^A=0$ outside. All other steps concern the interior or the conditions (B1) to (B4). QED

## 5. The scaled problem and its limit

Fix $j>0$. Interior equations and Lemma B 4.1 are unchanged. $\mathcal F_6,\dots,\mathcal F_{13}$ are (B 4.8) with $U_e,\omega_e,k_e$. Let $c_l$ be numbers, $l=4,6,\dots$, finitely many not zero; for the theorems all $c_l=0$. Let $\mathcal F_i^0$ denote the expressions in (B 4.9) with
$$\begin{aligned}\mathcal F_{10}^0&=u-\mathrm{Re}(\bar\zeta\mathrm{ph})-\tfrac23-qP_2-\sum_lc_lP_l,\\ \mathcal F_{11}^0&=\partial_ru-\partial_r\big(r^{-3}\mathrm{Re}(\bar\zeta\mathrm{ph})\big)+3qP_2+\tfrac12+\sum_l(l+1)c_lP_l,\end{aligned}\tag{5.1}$$
and the other rows as in (B 4.9). ($\frac23-\frac{q}2+\frac32qz^2=\frac23+qP_2$ on $S$, so for $q=j^2$, $c_l=0$ this is (B 4.9).) $c_l$ stands for a moment $m_l=-c_le^3$.

**Lemma 5.1. PROVED.** Let $K$ be the domain parameter of B 7 and $\Lambda$ as in (B 7.5). There is $\kappa=\kappa(K,\Lambda)$ such that, if $(\mathrm H_\delta)$ holds at $(j,q)$ on $\mathcal D_\kappa$, then $\mathcal F_i=\mathcal F_i^0+D_i$ for $i\ge6$. $D_i$ is a holomorphic function of the arguments listed in Lemma B 4.2. For arguments in a bounded set, $D_i$ and its derivatives of order $\le2$ by the arguments are $\le C(\mu+\delta)$ for small $\mu$, with $C$ depending on $K$ and the bounded set.

*Proof.* On $S$ the states are used only where $|T|,|T|^{-1}\le\mathrm e^{\varepsilon_1}K/\Lambda\le2K/\Lambda$. There $|\zeta|$ and $|\bar\zeta|=|\zeta|^{-1}$ lie between $(\Lambda/2K)^{1/2}$ and its inverse. Let $\kappa$ be the smaller of $\frac14$ and $\frac12(\Lambda/2K)^{1/2}$. As $f=\zeta+O(C(K)e^2)$, the points $(f(\zeta),f(\bar\zeta))$ lie in $\mathcal D_\kappa$ at a distance $\ge c(\kappa)$ from its boundary for small $e$. So the proof of Lemma B 4.2 applies: it uses of the exterior only that $U_e,\Omega_e,k_e$ are holomorphic in $(a_1,b_1)$, the formula $\omega_e\circ f/y=(\mathrm{Im}f/\varpi)^2\Omega_e(f(\zeta),f(\bar\zeta))$, and the leading terms. These are now (3.3), which differs from (B 4.10) only by $qP_2$ in place of $j^2P_2$. The remainders in (3.3) are holomorphic and bounded by $\delta e^3,\delta e^2,\delta e^2$, and by Cauchy's estimates so are their derivatives by $a_1,b_1$, up to a factor $C(\kappa)$. In $\mathcal F_7,\dots,\mathcal F_{11}$ they are divided by the same powers of $e$. The arguments $\mathrm{ph},\mathrm{ph}'$ enter through $f,f'$ with a factor $e^2$, so derivatives by them are bounded too. The rows 6, 12, 13 do not contain the exterior. The terms with $c_l$ are not needed for the theorems; for them note $r\partial_r(r^{-l-1}P_l)=-(l+1)P_l$ on $S$. QED

**Theorem 5.2 (leading state). PROVED.** Let $q<\kappa_\ast j^2$ and all $c_l=0$. Let $\chi_0,L_0,B_0,\alpha_0$ be as in Theorem B 5.2. Let $\mathrm{Lap}_3v_0=12\lambda^2A\,y\chi_0+g_0$ in the ball, $v_0=\frac23+qP_2$ on $S$. Let $h_0=h_{01}\zeta+h_{03}\zeta^3$ with $\mathrm{Re}(\bar\zeta h_0)=-\frac13(\partial_rv_0+3qP_2+\frac12)$ on $S$, $b_0=\mathrm{Im}\,h_0/\varpi$, $\kappa_0=\mathrm{Re}\,h_0'$, $u_0=\mathrm{Re}(\bar\zeta h_0)+v_0$, $\tau_0=2u_0(\text{pole})$, and let $X_0<0$ be the constant with
$$X_0^2=2(\kappa_\ast j^2-q).\tag{5.2}$$
Then $\Xi_0(j,q)$ satisfies $\mathcal F_1^0=\dots=\mathcal F_{13}^0=0$, and its fields are polynomials in $y$ with coefficients entire in $\rho$.

*Proof.* Rows 1, 2, 3, 4, 5, 6, 7, 8, 9, 13 as in Theorem B 5.2; the quadrupole does not occur in them. Row 10 is the boundary value of $v_0$. Row 11: with $u=\mathrm{Re}(\bar\zeta h)+v$, $\mathrm{ph}=h$, it reads $\partial_rv_0+3\mathrm{Re}(\bar\zeta h_0)+3qP_2+\frac12=0$. Row 12: the $P_2$ part $v_{02}$ of $v_0$ satisfies $v_{02}'(1)-2v_{02}(1)=-8\lambda^2A^2\mathcal I_4$ and $v_{02}(1)=q$, with $\mathcal I_4=\frac17-\frac2{\lambda^2}$. So the $P_2$ part of $u_0$ on $S$ is
$$u_{02}=q-\tfrac13(v_{02}'(1)+3q)=\tfrac13(8\lambda^2A^2\mathcal I_4-2q),\qquad\tau_0-2u_0=3u_{02}\,y .$$
Row 12 requires $X_0^2=3u_{02}=8\lambda^2A^2\mathcal I_4-2q$. With $A^2=25j^2/(4\lambda^2)$, $8\lambda^2A^2\mathcal I_4=50j^2(\frac17-\frac2{\lambda^2})=2\kappa_\ast j^2$. QED

For Kerr, $X_0^2=2(\kappa_\ast-1)j^2=2.13239\,j^2$, as in the base text. FLOAT: (5.2) agrees to 30 digits with a direct power-series solution of the radial problem for five pairs $(j,q)$.

**Proposition 5.3 (the exact range for this flow). PROVED.** Let $c_l$ be arbitrary (finitely many) and let $\chi_0,\alpha_0,L_0,B_0$ be fixed as above. There are $b,\kappa,u$ (smooth and even), $\tau$ and a real function $X$ with $\mathcal F^0=0$ if and only if on $S$
$$X^2=2(\kappa_\ast j^2-q)-\frac43\sum_{l\ge4}(l-1)c_l\frac{1-P_l(\cos\theta)}{\sin^2\theta}\ \ge0.\tag{5.3}$$
In particular, with $c_l=0$ the condition is $q\le\kappa_\ast j^2$.

*Proof.* Row 3: $\varpi b$ is harmonic in the plane and vanishes on the axis, so $b=\mathrm{Im}\,h/\varpi$ with $h$ holomorphic, odd, real on the axis, and $\mathrm{ph}[b]=h$. Rows 4, 7: $\kappa=\mathrm{Re}\,h'$. By (B 5.1) $v:=u-\mathrm{Re}(\bar\zeta h)$ solves $\mathrm{Lap}_3v=12B_0(s_0)+g_0$, and row 10 gives its boundary values $\frac23+qP_2+\sum c_lP_l$. So $v=v_0+\sum c_lr^lP_l$. Row 11 gives $\mathrm{Re}(\bar\zeta h)=\mathrm{Re}(\bar\zeta h_0)-\frac13\sum(2l+1)c_lP_l$ on $S$, which determines $h$. So $u|_S=u_0|_S-\frac23\sum(l-1)c_lP_l$. Row 12 at the pole gives $\tau=2u(\text{pole})$, and then $yX^2=\tau-2u$ is (5.3). QED

*Meaning of the sizes in (1.4).*

- $M_2$ of order $e^3$ with a coefficient of any size below $\kappa_\ast j^2$ is what the scaling allows. For $q>\kappa_\ast j^2$ the slip velocity of this flow would be imaginary.
- $m_3,m_5,\dots$ of size $e^2$ with a fixed coefficient change rows 8, 9 at $\mu=0$ and so the flow $\chi_0,L_0,B_0$ itself. Only small coefficients are covered.
- $m_4,m_6,\dots$ of size $e^3$ with a fixed coefficient leave the flow unchanged, and (5.3) is the only condition at leading order. But then $X_0$ is not constant, $X_0^2$ is a polynomial in $\cos^2\theta$ with complex zeros, and step 7 of B 10.3 divides by $X_0$ on a large complex annulus. So the proof covers only small coefficients $\delta_0$. Existence for fixed coefficients that satisfy (5.3) with $>$ is OPEN.
- The factor $s_0^{-n}$ says that the vacuum field continues regularly to the Weyl radius about $1/s_0$ in units of the body radius.
- Kerr has $m_n=O(e^{n+1})$, far inside these bounds for $n\ge3$.

## 6. Existence for the scaled problem

**Theorem 6.1. PROVED.** Let $j_1>0$, $q_1<\kappa_\ast j_1^2$. There are $\kappa_1\in(0,\frac14]$, $\nu_1>0$ and $C$, depending only on $(j_1,q_1)$, with the following property. Let $|j-j_1|+|q-q_1|<\nu_1$, $0<\mu<\nu_1$, $0\le\delta<\nu_1$, $e=\mu^2$, and let $U_e,\Omega_e,k_e$ satisfy $(\mathrm H_\delta)$ at $(j,q)$ on $\mathcal D_{\kappa_1}$. Then $\mathcal F(\Xi;\mu)=0$, with these functions in (B 4.8), has a real solution $\Xi$ whose distance from $\Xi_0(j,q)$, in the sense of Theorem B 1.2, is $\le C(\mu+\delta)$. The regularity statements of Theorem B 1.2 and (B 12.1) hold.

The functions need not come from a vacuum field, and they may depend on $e$ in any way. $\nu_1$ is chosen so small that $j>0$ and $q<\kappa_\ast j^2$ on the whole neighbourhood $|j-j_1|+|q-q_1|<\nu_1$, so that $\Xi_0(j,q)$ exists there.

*Proof.* The exact problem contains $j$ and $q$ only through $U_e,\Omega_e,k_e$. The base text is followed with the fixed reference state $\Xi_0:=\Xi_0(j_1,q_1)$. "Depends on $j$" is read as "depends on $(j_1,q_1)$". The iteration starts from $\Xi_0(j,q)$. By Theorem 5.2 this state depends continuously on $(j,q)$, and $|\Xi_0(j,q)-\Xi_0|_\sigma\le C(K)\nu_1$, since all its fields are finite sums with entire coefficients. So for small $\nu_1$ it is within $\frac14r_0$ of the reference state and admissible (the critical point $\rho_\ast$ is the same, and $\rho_c$ exists by the implicit function theorem as for $\Xi_0$).

*B 6, B 7, B 8.* They use of the state $\Xi_0$ only $\chi_0,L_0,B_0,A,\lambda$, which do not contain $q$, and general properties of admissible states. Word for word.

*B 9.* Replace the index $K$ by $e$ in $[U],[\omega],[k]$ and in (B 9.1). The proof of Lemma B 9.1 uses only the conformal covariance (B 2.10) and the definitions. *Size of $B_\Xi$:* by (3.3) and Cauchy's estimates $e^{-1}[U]=U_0+1/r+O(e)$ with two derivatives, $[k]=O(e^2)$, $[\omega]/y=O(e^2)$. With $f_2=e^4\hat f_2$ the factors of $\hat f_2$ are $e^{-2}\cdot O(e^2)\cdot e^4$ in rows 7, 8, 9 (and $e^{-2}e^4$ from $\mathrm{Re}(f_2'/f')$ in row 7) and $e^{-3}\cdot O(e)\cdot e^4=O(e^2)$ in rows 10, 11. $d\omega_e(f_2)/y$ contains no derivative of $f_2$, because $\omega_e=Y_W^2\Omega_e$. So (B 9.3) holds.

*B 10.* The principal operator (B 10.2) contains the exterior nowhere, and $\Xi_0$ only through $\lambda,A,\chi_\Xi$ and the constant $X_0\ne0$. In Lemma B 10.2 the derivatives of the $D_i$ of Lemma 5.1 replace $\mu$ times the derivatives of the $N_i$ in the boundary rows, with the same lists of arguments. So the bound is $C(K)(\mu+\delta+|\Xi-\Xi_0|_\sigma)\lVert\mathfrak v\rVert_{\mathcal X}$. Lemmas B 10.3, B 10.5 and Proposition B 10.4 do not contain the exterior. In B 10.5 the constants are chosen in the order: the small number called $\delta$ there; $N$; $K$; then $\kappa_1:=\kappa(K,\Lambda)$ of Lemma 5.1; then $r_0$ and an upper bound for $\mu+\delta$. This is consistent, because the first three choices do not involve the exterior.

*B 11.* The start $\Xi_0(j,q)$ has $\mathcal F_6=0$ and $e_0\le C(\mu+\delta)$ by Theorem 5.2, Lemma B 4.1 and Lemma 5.1, all at $(j,q)$. Lemma B 10.2 and Theorem B 10.1 hold for every state within $r_0$ of the reference state. Lemma B 11.1 does not contain the exterior. The iteration step uses that $\mathcal F$ is holomorphic in its arguments with second derivatives bounded uniformly; on $S$ this is Lemma 5.1. All other estimates of the iteration are unchanged, and for small $\mu+\delta$ one has $l_0<\frac12$ and total variation $\le C(\mu+\delta)\le\frac14r_0$. A fixed small $\delta$ does no harm, because each Newton step squares the error. In the step *Limit* the critical data of the iterates are compared with those of the reference state $\Xi_0(j_1,q_1)$, not of the starting state. They differ by at most $C(\nu_1+\mu+\delta)$, where B 11 has $C\mu$. So $\nu_1$ is also chosen so small that $C(\nu_1+\mu+\delta)<\frac1{10}$, which is the margin of level used in that step. The distance of the limit from $\Xi_0(j,q)$ is the total variation, that is $\le C(\mu+\delta)$.

*B 12* concerns the interior near $r=0$ and is unchanged. QED

## 7. Proof of Theorem G1

**Lemma 7.1 (global chart). PROVED.** Let $\Xi$ be a solution of Theorem 6.1 for fields of Lemma 3.4, $e$ small, with $p\ge0$. The chart $(t,x,y,z)$ of Theorem 4.1 covers $\mathbb R\times\mathbb R^3$. In it $g$ is $C^1$, smooth on the closed body $|x|\le1$ and on the closed exterior, stationary and axially symmetric, and asymptotically flat. Everywhere $g(\partial_t,\partial_t)<0$ and $g^{-1}(dt,dt)<0$. So $t$ is a time function, and there are no closed causal curves. The surface is timelike, and $u^t>0$ for one sign of $u$.

*Proof.* The first two sentences are Theorem 4.1. $\tilde f=\mathrm{id}$ for $r\ge1.95$, so asymptotic flatness is Lemma 3.4. $g(\partial_t,\partial_t)=-F$. Outside $g^{-1}(dt,dt)=G^{tt}\circ\tilde f<0$ by Lemma 3.4. Inside it is $G^{tt}+m^{-1}|K^t|^2=-1+O(e)$, because $K^A=O(e^2)$, and $dt(w^\sharp)=G^{tB}w_B-m^{-1}v_iK_i^t=\varepsilon_s^{1/2}(1+O(e))>0$, as in Lemma B 13.2. $\partial_t$ is tangent to the surface and timelike. As $dt$ is timelike and continuous, $t$ is strictly monotone along every causal curve. QED

*Proof of G1(b), (c).* For $j<0$ replace $\varphi$ by $-\varphi$. Let $j>0$ on $P$. Each $(j_1,q_1)\in P$ has the neighbourhood of radius $\nu_1$ of Theorem 6.1. Finitely many of these cover $P$. Let $\kappa$ and $\nu$ be the smallest of the finitely many $\kappa_1$, $\nu_1$, and $C$ the largest constant. Put $s_0=\max(16,8/\kappa)$. By Lemma 3.5 there are $\delta_0$ and $e_0$ such that (1.4) implies $(\mathrm H_\delta)$ at $(j,q)$ on $\mathcal D_\kappa$, which contains all $\mathcal D_{\kappa_1}$, with $\delta\le C_1\delta_0+C_2e<\nu$. So Theorem 6.1 gives $\Xi$ at distance $\le C(e^{1/2}+\delta_0)$ from $\Xi_0(j,q)$.

*The conclusions.* Follow B 13.1 and B 13.3. $p>0$ inside: Lemma B 13.1, which uses only (B 12.1) and rows 6, 12, 13. The hypotheses of Theorem 4.1 are checked as in B 13.3. The chart is Lemma 7.1. $w_\varphi=c_0L(s)$ with $L=\lambda s+O(\mu+\delta_0)$ and $\psi=c_0y\chi$ with $\chi=\chi_0+O(\mu+\delta_0)$ are not identically $0$, if $\delta_0,e_0$ are small. In Weyl coordinates the surface is the image of $|\zeta|=1$ under $f=\zeta+O(e^2)$. The velocity on the surface is that of Lemma B 13.4 with $X=X_0+O(\mu+\delta_0)$ and $X_0$ from (5.2) at $(j,q)$. QED

**Remarks.**

1. For given $e,j$ and $\varepsilon_s$ the bodies of G1 have the same mass, angular momentum, law and surface density, and exteriors that depend on infinitely many free numbers $q,m_3,m_4,\dots$.
2. For one fixed exterior G2 gives a body for every $R>R_0$.
3. Lemma B 13.3 holds with $aM$ replaced by $J$: its proof uses $\partial_\varphi$, $C^1$ matching, vacuum outside and the leading terms at infinity.

## 8. Checks

`verify_general.py` runs in about two minutes and prints `general.out`. Its parts are the following. FLOAT results are evidence, not proof, and no step of the proofs uses them.

1. *Constants.* $\lambda,\kappa_\ast$, formula (5.2) against a direct solution of the radial problem. Control: with the Kerr value $j^2$ kept in row 11 the two disagree by $0.27$.
2. *Lemma 3.1, EXACT,* for all degrees $n_1,n_2\le14$: $0\le B_q\le6n_1n_2$, and the largest quotient $B_q/(n_1n_2)$ is $6$.
3. *Exterior fields, FLOAT.* The recursion for (3.1), started from the axis data, agrees to $3\cdot10^{-16}$ with the closed forms: $U,\omega,k$ for Kerr, $\xi,k$ for Tomimatsu-Sato 2, $\xi$ for (1.5).
4. *Stationary q-metric, EXACT.* Ernst equation, moments, control with the printed formula. The ranges of $\mathsf d$ are FLOAT.
5. *Rows 7 to 12 at the leading state $\Xi_0(j,q)$ with the exact exterior, FLOAT,* at six real and three complex points of $S$. The theory predicts $O(e)$. Largest residual of the six rows:

| exterior | $e=0.01$ | $e=0.0025$ |
|---|---|---|
| Kerr, $j=0.8$ | 0.11 | 0.028 |
| Tomimatsu-Sato 2, $j=0.8$ | 0.10 | 0.027 |
| stationary q-metric, $\eta=-0.3$, $\mathsf d=0.15$, that is $j=0.5436$, $q=0.3449$ | 0.047 | 0.012 |
| control: Tomimatsu-Sato exterior, Kerr state | 0.90 | 0.95 |
| control: Tomimatsu-Sato exterior, slip of Kerr | 0.59 | 0.52 |
| control: octupole of full size, $m_3=0.3\,ie^2$ | 19 | 19 |

6. *The full nonlinear problem, FLOAT.* The equations of B 2.3 and rows 6 to 13 with the exact exterior are solved by Newton's method with finitely many harmonics ($l\le4$, degree $11$ in $\rho$). $\Theta=0$ is not imposed, so its size is a test, and so is the angular momentum of the fluid. In the nine runs in the table the largest residual of the 13 rows is below $10^{-5}$ and $|\Theta|/e^2$ is below $5\cdot10^{-6}$. The pressure is positive at all interior points used, and the angular momentum of the fluid agrees with $J$ to $3\cdot10^{-6}$.

| exterior | mean of $X^2$ on $S$ at $e=0.01,\ 0.005,\ 0.0025$ | extrapolated to $e=0$ | $2(\kappa_\ast j^2-q)$ |
|---|---|---|---|
| prolate, $j=0.8$, $q=-1$, $m_n=0$ for $n\ge3$ | 4.4474, 4.5138, 4.5571 | 4.649 | 4.645 |
| Tomimatsu-Sato 2, $j=0.8$ | 1.0518, 1.1020, 1.1322 | 1.187 | 1.185 |
| stationary q-metric as in part 5 | 0.4706, 0.4937, 0.5075 | 0.532 | 0.532 |

Controls at $e=0.01$, $j=0.8$, $q=-1$: with a $k_e$ that is not a vacuum field $|\Theta|/e^2$ is $0.05$; with an $\omega_e$ that is not a vacuum field the angular momentum is wrong by $2$ percent; for $q=1.6>\kappa_\ast j^2=1.32$ Newton's method does not converge (smallest residual seen: $0.6$).

These runs use $e\le0.01$ and give no information on the size of $e_0$. They were not repeated with higher moments near the bounds (1.4).

## 9. What it means

1. In this class of bodies, weakly gravitating balls of stiff fluid with swirl and circulation, the exact Kerr field is one member of an infinite-dimensional family of possible exteriors, and nothing in the construction singles it out.
2. Mass and spin do not determine the outer field of such a body, in contrast to a black hole. For given $J/M^2\ne0$ and every compact set of values of $-MM_2/J^2$ below $\kappa_\ast=2.066\ldots$ there is a bound on $M/R$ under which all these values occur for the same mass, angular momentum, $R$ and $\varepsilon_s$. The bound depends on the set and may tend to $0$ when the values approach $\kappa_\ast$ or $-\infty$. The higher moments can be prescribed as well, within (1.4).
3. Without circulation, a slowly rotating nearly uniform body has $-MM_2/J^2\ge\frac{25}8R/M$ at leading order (B Remark 5.3, a formal calculation). For weak gravity this is much larger than $1$. The circulation removes this large flattening, and its strength on the surface then adjusts the small remainder.
4. Any single field of the kind described in G2, seen from far enough outside, has a perfect-fluid source. The theorem does not say that the source is compact, stable or made of realistic matter.
5. It gives no information about circular flow, about $-MM_2/J^2>\kappa_\ast$, or about neutron stars.

## 10. Points to check first

1. Lemma 3.1(b), the bound $B_q\le6n_1n_2$, and Lemma 3.5, the double zeros of $\omega-\omega_0$ on the axis.
2. The claim in Section 6 that B 6 to B 8, Lemmas B 10.3, B 10.5, B 11.1 and Proposition B 10.4 do not use the exterior.
3. The order of the constants: in B 10.5 the small number called $\delta$ there, $N$, $K$; then $\kappa_1(K,\Lambda)$, $r_0$, $\nu_1$; then the finite cover of $P$, $s_0$, $\delta_0$, $e_0$.
4. Example (iv): the identification of (1.5) with the metric of [TQ].
5. Lemma 3.6, if G2 is to be applied to an end that is given only as asymptotically flat.

## References

T: relevant parts of the text were read. A: only the abstract was read.

- [Ab] M. Abishev, F. Belissarova, K. Boshkayev, H. Quevedo, S. Toktarbay, A. Mansurova, A. Muratkhan, *Approximate perfect fluid solutions with quadrupole moment*, Int. J. Mod. Phys. D 30 (2021) 2150096, arXiv:1902.03485. T
- [Bä] T. Bäckdahl, *Axisymmetric stationary solutions with arbitrary multipole moments*, Class. Quantum Grav. 24 (2007) 2205-2215, arXiv:gr-qc/0612043. T
- [BS] R. Beig, W. Simon, *On the multipole expansion for stationary space-times*, Proc. R. Soc. London A 376 (1981) 333-341, doi:10.1098/rspa.1981.0095. A
- [BY] B. Bonga, H. Yang, *Mimicking Kerr's multipole moments*, Phys. Rev. D 104 (2021) 084040, arXiv:2106.08342. T
- [He] J. L. Hernández-Pastora, *Connecting the exterior gravitational field with the energy momentum tensor of axially symmetric compact objects*, arXiv:2005.03926. A
- [HH] J. L. Hernández-Pastora, L. Herrera, *Interior solution for the Kerr metric*, Phys. Rev. D 95 (2017) 024003, arXiv:1701.02098. A
- [Ku] P. Kundu, *On the analyticity of stationary gravitational fields at spatial infinity*, J. Math. Phys. 22 (1981) 2006-2011, doi:10.1063/1.525148. A
- [LB] T. Ledvinka, J. Bičák, *Disk sources of the Kerr and Tomimatsu-Sato spacetimes: construction and physical properties*, arXiv:1903.01726. T
- [Mak] T. Makino, *A remark on the matter-vacuum matching problem for axisymmetric metrics governed by the Einstein-Euler equations*, arXiv:1907.09056. T
- [Man] V. S. Manko, *On the physical interpretation of the delta=2 Tomimatsu-Sato solution*, Prog. Theor. Phys. 127 (2012) 1057-1075, arXiv:1110.6564. T
- [MN] R. Meinel, G. Neugebauer, *Asymptotically flat solutions to the Ernst equation with reflection symmetry*, Class. Quantum Grav. 12 (1995) 2045, arXiv:gr-qc/0302114. A
- [PL] C. Pichon, D. Lynden-Bell, *New sources for Kerr and other metrics: rotating relativistic disks with pressure support*, arXiv:astro-ph/9605037. T
- [QT] H. Quevedo, S. Toktarbay, A. Yerlan, *Quadrupolar gravitational fields described by the q-metric*, arXiv:1310.5339. T
- [Ro1] W. Roos, *On the existence of interior solutions in general relativity*, Gen. Relativ. Gravit. 7 (1976) 431-444, doi:10.1007/BF00766138. A
- [Ro2] W. Roos, *The matter-vacuum matching problem in general relativity*, Gen. Relativ. Gravit. 8 (1977) 753-760, doi:10.1007/BF00761785. A
- [SA] T. P. Sotiriou, T. A. Apostolatos, *Corrections and comments on the multipole moments of axisymmetric electrovacuum spacetimes*, Class. Quantum Grav. 21 (2004) 5727-5733, arXiv:gr-qc/0407064. T
- [SG] H. M. Siahaan, M. Ghezelbash, *Tomimatsu-Sato δ=2 solution in Kaluza-Klein theory*, arXiv:2610.29277. T
- [TQ] S. Toktarbay, H. Quevedo, *A stationary q-metric*, arXiv:1510.04155. T
- [Vi] S. Viaggiu, *Generating anisotropic fluids from vacuum Ernst equations*, Int. J. Mod. Phys. D 19 (2010) 1783-1795, arXiv:gr-qc/0606071. T
