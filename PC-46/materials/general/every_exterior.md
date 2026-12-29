# Fluid bodies for every reflection-symmetric stationary axisymmetric vacuum exterior

Supplement to `../proof.md` (the *base text*; "B 7.2" is its Section 7.2, "(B 7.8)" its formula (7.8)) and to `general.md` ("G 5.2" is its Theorem or Section 5.2). Notation is taken from there. Units $G=c=1$, signature $(-,+,+,+)$. $M$ mass, $J$ angular momentum, $M_2$ mass quadrupole, $j=J/M^2$, $q=-M_2/M^3$; so $-MM_2/J^2=q/j^2$, and $q=j^2$ for Kerr.

## 1. Results

### 1.1 What is proved

A *field* means in this text: a stationary, axisymmetric vacuum field with reflection symmetry at the equatorial plane, given by axis data as in (G 1.1), whose series converges near infinity, with $M>0$. This includes the condition that the numbers $m_n$ are real for even and imaginary for odd $n$.

**Main theorem (E3).** *Let a field with $M>0$ be given, with any real $J$ and $M_2$ and any higher moments. There is $R_0$ such that for every $R>R_0$ there is a perfect-fluid body with $p=\varepsilon-\varepsilon_s$, $p>0$ inside and $p=0$ on its surface, whose exterior is exactly the given field. The surface lies at the Weyl radius $R(1+O(M^2/R^2))$.* The fluid has swirl and meridional circulation. The body consists of two cells. In the coordinates used inside the body the surface between them is close to the sphere of radius $0.469\,R$. The velocity is analytic in each closed cell away from the centre, smooth at the centre, and Lipschitz continuous across the separating surface, where its first derivatives jump. The metric is $C^1$ everywhere and smooth in each closed cell and in the closed exterior. There is no surface layer, neither on the surface of the body nor between the cells.

So every such vacuum field is, outside a large radius, the exterior of a perfect-fluid body. The proof uses the base text and `general.md`, and one computation with interval arithmetic (the position of the number $x_0$ of Section 4 and the signs of four numbers, Lemma 5.6). An error in the parts of these texts that are named below would also affect the theorem.

Two theorems give smoother flows under a condition on $J$ and $M_2$. Let $\lambda_n$ be the $n$-th positive zero of the spherical Bessel function $j_2$ and $\kappa_n=\frac{25}7-\frac{50}{\lambda_n^2}$ (values rounded down):

| $n$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | $\infty$ |
|---|---|---|---|---|---|---|---|---|---|
| $\kappa_n$ | 2.0661 | 2.9669 | 3.2421 | 3.3637 | 3.4282 | 3.4667 | 3.4915 | 3.5084 | 25/7 = 3.5714 |

"The field is the exterior of a body for all large $R$" means the conclusion of Theorem G2.

**Theorem E1 (one pair of laws, several cells).** Let $J\ne0$ and $-MM_2<\kappa_8J^2$. Then the field is the exterior of a body for all large $R$. The flow has swirl and circulation, is smooth on the closed body and analytic away from the centre. (`general.md` has $\kappa_1$ in place of $\kappa_8$.) The uniform statement G1 holds on compact subsets of $\lbrace j\ne0,\ q<\kappa_8j^2\rbrace$.

**Theorem E2 (no angular momentum, prolate).** Let $J=0$ and $M_2>0$. Then the field is the exterior of a body for all large $R$, with a flow that is smooth on the closed body. If the exterior is static, the fluid has no swirl: it only circulates in the planes through the axis. The velocity is $O((M/R)^{3/2})$ in the whole body, and on the surface it is $(M/R)^{3/2}\sin\theta\,\big[(2M_2/M^3)^{1/2}+O((M/R)^{1/2})\big]$.

E1 uses an interval computation (Lemma 3.1), E2 uses none.

### 1.2 Labels

PROVED: a complete argument is here or in the named sections of the two other texts. COMPUTED: interval arithmetic. TEST: floating point without error bounds, not used in a proof. OPEN: not proved here. Section 7 lists what a second reader has examined and what nobody except the author has read.

### 1.3 Examples

- Kerr for every $a/M$, including $a=0$ (Schwarzschild), by E3.
- Tomimatsu-Sato, $\delta=2$: $q/j^2=1+p^2/(4\mathsf q^2)$ with $j=\mathsf q$, $p^2+\mathsf q^2=1$ (G 1.3). E1 applies for $|J|/M^2>0.30105$, E3 for every $J\ne0$.
- Zipoy-Voorhees: $q=(\delta^2-1)/(3\delta^2)$. E2 applies for $0<\delta<1$, E3 for every $\delta>0$.
- The stationary q-metric (G 1.3, problem PC-3470 of Physics Commons): E3 for every member with $M>0$.
- Curzon's field $U=-M/\mathcal R$: $q=\frac13$, $J=0$, by E3.

### 1.4 Limits

- *Law of matter.* $p=\varepsilon-\varepsilon_s$, sound speed equal to the speed of light. The density jumps at the surface. Everything in B 1.3 applies.
- *Weak field.* $R_0$ is not computed. It depends on the field and on the flow chosen. In E3 it is not uniform: the constants depend on $(j,q)$ through the two parameters $x,a$ of the flow (Section 4), and nothing is claimed for $q/j^2\to\infty$, or for $j\to0$ with $j\ne0$.
- *$R_0$ is large.* In the examples computed in Section 6 the pressure in the inner cell is positive only for $M/R$ below about $1.4\cdot10^{-3}$, $6\cdot10^{-4}$ and $9\cdot10^{-4}$, that is for $R$ above roughly $700M$ to $1700M$. The parameters were not optimised, so these are not lower bounds on $R_0$. At $M/R=10^{-2}$ the equations still had a solution in one case, with negative pressure inside.
- *Higher moments.* For a fixed field they become small in units of $R$ when $R$ grows, and this is used. Large scaled higher moments are not covered.
- *Reflection symmetry* is used throughout. Exteriors without it are OPEN.
- Uniqueness and stability are not discussed. E3 gives a Lipschitz velocity; whether a smooth flow exists for every field is OPEN.

## 2. The leading problem and its freedom

At $\mu=(M/R)^{1/2}=0$ a flow is a triple $\chi,L,B$ in the unit ball, $s=y\chi$, $y=\varpi^2$, with
$$\mathrm{Lap}_5\chi+y^{-1}LL'(s)=B'(s),\qquad\chi=\partial_r\chi=0\ \text{on }S,\tag{2.1}$$
and $\mathrm{Lap}_5\alpha=12y^{-1}L(s)$, $\alpha=-2j$, $\partial_r\alpha=6j$ on $S$. Let $B_l(r)$ be the coefficient of the Legendre polynomial $P_l(\cos\theta)$ in $B(s)$.

**Lemma 2.1. PROVED.** Given such a flow, the remaining rows of $\mathcal F^0=0$ with the quadrupole $q$ can be solved, with a real function $X$, if and only if on $S$
$$X^2\sin^2\theta=\mathrm{const}-2\sum_{l\ge2}u_lP_l\ge0,\qquad u_2=-\tfrac23q-4\int_0^1B_2r^4dr,\quad u_l=-4\int_0^1B_lr^{l+2}dr\ (l\ge4),\tag{2.2}$$
where the constant makes the right side $0$ at the poles. If $\chi$ depends on $r$ only and $B(s)=b(r)s$, then $u_l=0$ for $l\ge4$, $X$ is constant, and
$$X^2=2(\mathsf Q-q),\qquad\mathsf Q=4\int_0^1b\,\chi\,r^6dr,\qquad j=2\int_0^1y^{-1}L\,r^4dr .\tag{2.3}$$

*Proof.* As in G 5.3, rows 3, 4, 7 give $b=\mathrm{Im}\,h/\varpi$, $\kappa=\mathrm{Re}\,h'$ with a holomorphic odd $h$, and $u=\mathrm{Re}(\bar\zeta h)+v$ with $\mathrm{Lap}_3v=12B(s)+g_0$, $v=\frac23+qP_2$ on $S$. Row 11 reads $\partial_rv+3\mathrm{Re}(\bar\zeta h)+3qP_2+\frac12=0$ on $S$, so for $l\ge2$ $\mathrm{Re}(\bar\zeta h)_l=-\frac13(v_l'(1)+3q\delta_{l2})$. The radial equation for $v_l$, multiplied by $r^{l+2}$ and integrated, gives $v_l'(1)=l\,v_l(1)+12\int B_lr^{l+2}dr$. Insert $v_2(1)=q$ and $v_l(1)=0$ for $l\ge4$. Row 12 is $yX^2=\tau-2u$, and $y=0$ at the poles fixes $\tau$. For radial $\chi$, $y=\frac23r^2(1-P_2)$, so $B_2=-\frac23b\chi r^2$ and $yX^2=3u_2\sin^2\theta$. The formula for $j$ is the flux of $\nabla\alpha$ through $S$. QED

The flow of the base text has one cell, $L=\lambda_1s$, $B'=\mathrm{const}$, and gives $q\le\kappa_1j^2$. Higher zeros of $j_2$ give $n$ cells with the same linear laws and $q\le\kappa_nj^2<\frac{25}7j^2$ (Section 3.1). Two cells with different linear laws reach every pair $(j,q)$ (Section 4).

## 3. Proof of E1 and E2

### 3.1 E1

Replace $\lambda$ by $\lambda_n$, $n\le8$, and let $G(r)=1-j_1(\lambda_nr)/(r\,j_1(\lambda_n))$, $\mathcal M(\rho)=\rho^2G$, $\rho=r^2$. The base text uses that $\lambda$ is the *first* zero of $j_2$ in the following places only.

1. *B 5.1, the signs $G>0$, $G'<0$.* They are used in B 6.2, B 7.1 and for $\chi_0\not\equiv0$. The integrals $\int_0^1Gr^4dr=\frac15$ and $\int_0^1Gr^6dr=\frac17-\frac2{\lambda_n^2}$ need only $j_2(\lambda_n)=0$. So G 5.2 gives $X_0^2=2(\kappa_nj^2-q)$ with $A=5j/(2\lambda_n)$.

2. *B 6.1 and B 6.2, $j_{l+1}(\lambda)\ne0$ for even $l$.* This is PROVED for every zero. $j_1(\lambda_n)\ne0$ and $j_3(\lambda_n)\ne0$, since two neighbouring functions $j_k$ have no common zero. Suppose $j_2(x)=j_k(x)=0$ with $x>0$, $k\ge4$. The recursion $j_{k+1}=\frac{2k+1}xj_k-j_{k-1}$ gives $j_k=\mathsf P\,j_2+\mathsf P'j_3$ with rational functions over $\mathbb Q$, so $\mathsf P'(x)=0$. $\mathsf P'$ is $x^{-(k-3)}$ times a polynomial whose constant term is a product of odd integers. So $x$ is algebraic. But $j_2(x)=\mathrm{Re}(\mathsf a(x)\mathrm e^{ix})$ with $\mathsf a\in\mathbb Q(i)(x)$, and $\mathsf a(x)\ne0$, because $j_2$ and $y_2$ have no common zero. So $\mathrm e^{2ix}$ would be algebraic, against Lindemann's theorem.

3. *B 6.2, the determinants (B 6.3).* For the index $m$, $l=2m-1$, $g=r^{-l}j_l(\lambda_nr)$, one needs
$$D_m=(m+1)\int_0^1\!G^mr^{4m}g\,dr\int_0^1\!G^{m-1}r^{4m}dr-m\int_0^1\!G^mr^{4m}dr\int_0^1\!G^{m-1}r^{4m}g\,dr\ \ne0.\tag{3.1}$$
For $m=1$ the proof in B 6.2 holds for every zero of $j_2$: $\int r^4g=0$ and $\int Gr^4g=-j_1(\lambda_n)^{-1}\int r^2j_1(\lambda_nr)^2dr\ne0$.

4. *B 7.1 and B 7.2(e).* What is used is this: $|\mathcal M|$ has on $(0,1)$ exactly one global maximum $\rho_\ast$, it is not degenerate, and $|\mathcal M|\le(1-3c)|\mathcal M(\rho_\ast)|$ away from it. Other critical points do no harm. If $\mathcal M(\rho_\ast)<0$, then $\Lambda$ and $\Sigma_\ast$ get the other sign, and only $|\Sigma|$ is used. $G(\rho_\ast)\ne0$ is clear.

**Lemma 3.1. COMPUTED** (`every_exterior/dets.cpp`, `dets.out`). For $2\le n\le8$ the statement in 4 holds, and $D_m\ne0$ for all $m\ge2$.

*Proof.* Put $W=\mathcal M/\mathcal M(\rho_\ast)$ as a function of $r$, $\hat g=g/g(0)$, $I=\int_0^1W^mdr$, $J=\int_0^1W^{m-1}r^4dr$, and let $\langle\cdot\rangle_1$, $\langle\cdot\rangle_2$ be the means with the weights $W^m$ and $W^{m-1}r^4$. Up to a nonzero factor $D_m$ is $IJ\big[\langle\hat g\rangle_1+m(\langle\hat g\rangle_1-\langle\hat g\rangle_2)\big]$. For $m<m_0$ the four integrals are enclosed by the midpoint rule with 60000 intervals and bounds for the second derivatives; $m_0=22,29,34,45,61,76,95$ for $n=2,\dots,8$.

*Tail, $m\ge m_0$.* Poisson's integral gives $|\hat g'|\le\lambda_n^2r/(4m+1)$, $|\hat g|\le1$, $\hat g\ge1-\lambda_n^2r^2/(2(4m+1))$. The program finds $h,c_u,c_l,\eta,G_1$ with $c_u(r-r_\ast)^2\le-\ln W\le c_l(r-r_\ast)^2$ and $|(W/r^4)'|\le G_1$ for $|r-r_\ast|\le h$, and $|W|\le\eta<1$ elsewhere. Let $k=m-1$, $r_\pm=r_\ast\pm h$ and
$$I_1=\int_{-h}^h\mathrm e^{-mc_lx^2}dx,\quad J_1=r_-^4\int_{-h}^h\mathrm e^{-kc_lx^2}dx,\quad I_2=I_1-\eta^m\le I,\quad J_2=J_1-\eta^k\le J,\quad V=r_+^4\,\frac{\pi^{1/2}}{2(kc_u)^{3/2}} .$$
The difference $\langle\hat g\rangle_1-\langle\hat g\rangle_2$ is $J/I$ times the covariance of $\hat g$ and $W/r^4$ for the weight $W^kr^4$. Write the covariance as a double integral. Pairs of points in the inner interval contribute at most $\frac{\lambda_n^2}{4m+1}G_1V/J$ times $(1-\eta^k/J_1)^{-1}$, the other pairs at most $\frac{2\lambda_n^2}{4m+1}\eta^k/J^2$. So
$$m\,|\langle\hat g\rangle_1-\langle\hat g\rangle_2|\le\frac{\lambda_n^2}4\Big[\frac{G_1V}{I_2(1-\eta^k/J_1)}+\frac{2\eta^k}{I_2J_2}\Big],\qquad\langle\hat g\rangle_1\ge\frac{1-\frac{\lambda_n^2r_+^2}{2(4m+1)}-\eta^m/I_1}{1+\eta^m/I_1}.$$
For $k\ge1+2/\ln(1/\eta)$ the first bound decreases and the second increases with $m$. The program checks at $m_0$ that the second is larger. QED

Some values are small: $|D_m|/|IJ|$ is about $10^{-3}$ for $n=3$, $m=2$, and its smallest value is about $5\cdot10^{-6}$ for $n=7$ ($m=7$) and for $n=8$ ($m=10$). TEST: two other programs give the same values.

$L$ and $B$ stay single analytic functions on $|x|<\sigma K$. That values of $s$ occur in several cells plays no role in B 7 to B 12, and B 13.1 uses only bounds. So Theorems G1 and G2 hold with $\kappa_n$ in place of $\kappa_\ast$. QED

### 3.2 E2: scaling

Let $m_0=e$, $m_1=0$, $m_2=-qe^3$, $q<0$, $|m_n|\le\delta_0e^3s_0^{-n}$ for all $n\ge3$. For one fixed field with $J=0$ this holds for large $R$, since $|\tilde m_n|\le Ce^{n+1}$ in units of $R$. In (G 3.4) only odd $m_n$ and the nonlinear terms with a factor $\mathrm{Im}\,v$ contribute to $\mathrm{Im}\,v$. So $|\mathrm{Im}\,v|\le C\delta_0e^3$. With this the proof of Lemma G 3.5 gives, besides $(\mathrm H_\delta)$ at $(0,q)$, the bound $|\Omega_e|\le\delta e^3$ on $\mathcal D_\kappa$ with $\delta=C_1\delta_0+C_2e$. In the scaled problem of B 4 put
$$\chi=\mu\hat\chi,\quad s=\mu\hat s,\quad\alpha=\mu^2\hat\alpha,\quad L(s)=\mu^2\hat L(\hat s),\quad B(s)=\mu^2\hat B(\hat s),$$
and divide rows 1, 6, 13 by $\mu$ and rows 2, 8, 9 by $\mu^2$. Then $L_1=\mu\hat L_1$, $I_2=\mu\hat I_2$, $L'(s)=\mu\hat L'$, $B'(s)=\mu\hat B'$. Every term of row 1 in (B 4.4) contains one of $\chi,B',\alpha L',\alpha LB',\chi L_1L'$, and every term of row 2 contains $\alpha$, $\chi L_1$ or $\chi^3I_2$. So the new rows are holomorphic in $\mu$ and in the new arguments, with the same classes I and II, and at $\mu=0$
$$\hat{\mathcal F}_1^0=\mathrm{Lap}_5\hat\chi-\hat B'(\hat s),\quad\hat{\mathcal F}_2^0=\mathrm{Lap}_5\hat\alpha-12y^{-1}\hat L(\hat s),\quad\hat{\mathcal F}_5^0=\mathrm{Lap}_3u-6\kappa+r\partial_rb-g_0,$$
$$\hat{\mathcal F}_8^0=\hat\alpha,\quad\hat{\mathcal F}_9^0=\partial_r\hat\alpha,\quad\hat{\mathcal F}_{13}=\partial_r\hat\chi-X,$$
the other rows as in (G 5.1) with $c_l=0$. The leading state is
$$\hat\chi_0=A(1-\rho),\quad\hat B_0(x)=-10Ax,\quad\hat\alpha_0=\hat L_0=0,\quad X_0=-2A,\quad X_0^2=-2q,$$
with $b_0,\kappa_0,u_0,\tau_0$ from G 5.2 with $A=j=0$ there. Indeed $\mathrm{Lap}_5\rho=10$, $u_{02}=-\frac23q$ by (2.2), and row 12 is $X_0^2=3u_{02}$.

### 3.3 E2: the linear theorem

*Geometry.* $\hat s_0=Ay(1-\rho)$, and $\mathcal M=\rho^2(1-\rho)$ has the only critical point $\rho_\ast=\frac23$ in $(0,1)$, $\mathcal M''(\rho_\ast)=-2$. B 7 and B 8 hold with $G=1-\rho$.

*Gauge lemma.* Lemma B 9.1 is linear in the rows, so it holds after the division. $dX=\partial_r(y^{-1}\mathcal X_h\hat s)|_S=O(e^2)$ by (B 9.0). $[\omega]/y$ is now $O(e^3)$, so rows 8, 9 of $B_\Xi H$ are $O(e^2)$. In row 12 the term $p_\chi\,d\chi$ and the term with $\hat{\mathcal F}_{13}(\hat{\mathcal F}_{13}+2X)$, whose coefficient is $c_0^2\mu^2/e^4=O(1)$ and whose variation is $O(e^2)$, are again $O(e)$. So (B 9.3) holds.

*Principal operator.* Rows 1, 2, 13: $\mathrm{Lap}_5\chi-dB'(\hat s)$; $\mathrm{Lap}_5\alpha-12\chi_\Xi E(\hat s)$ with $dL=xE$; $\partial_r\chi-X$. Row 5: $\mathrm{Lap}_3u-6\kappa+r\partial_rb$. The rest as in (B 10.2). The differences to $D\hat{\mathcal F}$ are $-\hat B''(\hat s)y\chi$, $-12\hat L'(\hat s)\chi$, $-2y(X_\Xi-X_0)X$ and terms with a factor $\mu$. As $\hat B_0''=0$ and $\hat L_0=0$, Lemma B 10.2 holds with the same levels.

*High modes.* The order of the steps in B 10.3 is now $b,\kappa,u,H,d\tau,X$, then $E,dB,\chi,\alpha$. This is possible because $u$ no longer contains $dB$ or $\chi$. $X$ has level $\frac32$ without a factor $K$. Put $v_1:=\frac12\big((g_{13}+X)^+-2T\partial_Tg_6^+\big)$, which has level $\frac52$, $v_2$ as before,
$$D_1=4v_1-\int_0^1\rho^{3/2}g_1^+d\rho,\quad D_2=4v_2-\int_0^1\rho^{3/2}g_2^+d\rho,\quad dB'=\mathcal A^{-1}\Big[\frac{D_1}{W_0}\circ\Sigma^{-1}\Big]_{\ge0},\quad E=\mathcal A^{-1}\Big[\frac{D_2}{12W_0\chi_c}\circ\Sigma^{-1}\Big]_{\ge0}.$$
The proof of B 10.4 applies and is shorter, since the terms with $\lambda$ are absent. One point is new. $X$ is a quotient by $y$ and has low Laurent coefficients. They are Cauchy integrals over $|T|=2R_2$, where the level is at least $\frac12$, so they are bounded by $\mathrm{Del}$ of (B 10.6). The coefficient with index $0$ is the residual of row 13. The others are contained in $v_1$ and so in $D_1$. The low coefficients that $\chi$ gets in this way do no harm, because the term $y\chi$ in row 5, for which B 10.4 excludes them, is absent.

*Low modes.* As in B 10.5 with the order just given. $X$ is a polynomial in $\cos^2\theta$, because its numerator vanishes at the poles. The conditions of B 6.2 become $\langle B_\ast'(\hat s_0),h_l\rangle=\mathrm{known}_l$ and $\langle y^{-1}L_\ast(\hat s_0),h_l\rangle=\mathrm{known}_l'$ for odd $l$. They are triangular, with the diagonal entries $\int_0^1(1-r^2)^{m-1}r^{4m}dr>0$ and $\int_0^1(1-r^2)^mr^{4m}dr>0$ up to nonzero factors.

*Conclusion.* B 11, B 12, B 13.1 and G 6, G 7 apply. $p>0$ follows from (B 13.1), in which $\chi$ is now even smaller. If the exterior is static, then $\omega_e=0$. All rows are unchanged under $(\hat\alpha,\hat L)\to-(\hat\alpha,\hat L)$ up to the sign of rows 2, 8, 9, and the right inverse commutes with this map. So the iteration stays at $\hat\alpha=\hat L=0$, and there is no swirl. QED

## 4. Two cells reach every pair $(j,q)$

Let $\ell=\lambda_2=9.0950\ldots$ and $G=G_2$, the function of Section 3.1 for $n=2$. $r\,dG/dr=\ell j_2(\ell r)/j_1(\ell)$ with $j_1(\ell)>0$ is positive for $r<\lambda_1/\lambda_2$ and negative beyond. $G(1)=0$ and $G(0)=1-\ell/(3j_1(\ell))<0$. So $G$ has exactly one zero $r_1$ in $(0,1)$, $\mathsf d:=G'(r_1)>0$, and $G>0$ on $(r_1,1)$. Let $x_\ast=4.4934\ldots$ be the first zero of $j_1$. Where $j_1(\ell r)=0$ one has $G=1$, hence $\ell r_1<x_\ast$.

For $x\in(x_\ast,\lambda_1)$ put $\ell_i=x/r_1$, $\ell_o=\ell$, and
$$\chi^o=G,\qquad\chi^i=C-\frac{\mathsf dr_1}{\ell_ij_2(x)}\,\frac{j_1(\ell_ir)}r\ (r<r_1),\quad C=\frac{\mathsf d\,j_1(x)}{\ell_ij_2(x)}<0,\qquad L=\ell_cs,\quad B=b_cs,\quad b_i=C\ell_i^2,\ b_o=\ell^2 .\tag{4.1}$$
Here $c=i,o$ marks the cell. $\chi$ is $C^1$ across $r_1$, $\chi<0$ inside and $\chi>0$ outside, and (2.1) holds in both cells. $\chi^{i\prime}=\mathsf d\,\frac{r_1}r\frac{j_2(\ell_ir)}{j_2(x)}>0$. $L$ and $B$ are continuous functions of $s$, linear for $s<0$ and for $s>0$.

**Theorem 4.1 (leading order only). PROVED.** For every $(j,q)\in\mathbb R^2$ there are $x\in(x_\ast,\lambda_1)$ and $a>0$ such that the flow $a\chi$ with the laws $\ell_cs$, $ab_cs$ (and $\varphi\to-\varphi$ if necessary) solves the leading problem for $(j,q)$, with a constant $X_0\ne0$. One can take $x$ in any given neighbourhood of the point $x_0$ defined in the proof.

*Proof.* From (2.1), $\ell_i\int_0^{r_1}\chi r^4dr=\frac15C\ell_ir_1^5-r_1^4\mathsf d/\ell_i$ and $\ell\int_{r_1}^1\chi r^4dr=\frac15\ell(1-r_1^5)+r_1^4\mathsf d/\ell$. Let $S(x)$ be the sum, so $j=2aS(x)$. For $x\to x_\ast$, $C\to0$ and $S\to\frac15\ell(1-r_1^5)+r_1^4\mathsf d\,(1/\ell-r_1/x_\ast)>0$. For $x\to\lambda_1$, $C\to-\infty$ and $S\to-\infty$. So $S(x_0)=0$ for some $x_0$. $S$ is analytic and not constant, so $S\ne0$ at points $x$ arbitrarily close to $x_0$. $\mathsf Q(x)=4\int b\chi r^6>0$, since $b\chi>0$ in both cells. For $j=0$ take $x=x_0$ and $a^2\mathsf Q>q$. For $j\ne0$ take $x$ near $x_0$ with $\mathsf Q(x)/(4S(x)^2)>q/j^2$ and $a=|j|/(2|S(x)|)$. Then $X_0^2=2(a^2\mathsf Q-q)>0$ by (2.3). QED

From now on $x_0$ is the zero in the next line. COMPUTED (`cells_iv.out`): $r_1=0.4694946\ldots$, and $S$ changes sign in $x_0=5.65763339\ldots$ TEST: $\ell_i=12.0505$, $\mathsf Q(x_0)=345.41$.

## 5. Proof of E3

Fix $(j,q)$, then $x$ and $a$ as in Theorem 4.1, with $x$ so close to $x_0$ that (5.15) holds. Put $\rho_1=r_1^2=0.2204\ldots$, $\chi_0^c=a\chi^c$. The laws of the outer cell are kept fixed: $L^o(x)=\ell x$, $B^o(x)=ab_ox$. The unknown laws $L^i,B^i$ belong to the inner cell. They are holomorphic in $|x|<\sigma K$, vanish at $x=0$, and $L^i_0=\ell_ix$, $B^i_0=ab_ix$. "Constant" means as in B 7: depending on $(j,q,x,a)$ only.

*Idea.* The base text needs, for every odd harmonic, two free coefficients in the laws to satisfy two surplus boundary conditions on $S$. Here the laws of the inner cell provide them. The information is carried from $S$ to the inner cell through the outer one, in which there is no unknown law. Nothing in the proof continues a piecewise analytic function: each cell has its own set of fields, which is holomorphic somewhat beyond the interface, and values and first derivatives are matched on the complexified interface.

### 5.1 The exact problem

*Two sheets.* A state is
$$\Xi=(F^i,F^o\ \text{for}\ F=\chi,\alpha,b,\kappa,u;\ X;\ L^i,B^i;\ \tau).$$
$F^i$ and $F^o$ are separate functions of $(\rho,w)$, called the inner and the outer sheet. Rows 1 to 5 of (B 4.4) are imposed on each sheet with its own laws and the same $\tau$. Rows 6 to 13 are imposed on $S$ with the outer sheet and with $U_e,\omega_e,k_e$ of the given field.

*The interface* $\mathcal I$ is the zero set of $\chi^i$ near $\rho=\rho_1$. It is written $\rho=\rho_I(w)$ or $\rho=\rho_I(T)$, $w=T\rho_I(T)$ (Section 5.2). By $\rho_I(w)=\rho_I(1/w)$, functions on $\mathcal I$ are functions of $w$. The new rows are, for each of the five fields,
$$\mathsf A_F(w)=(F^o-F^i)|_{\mathcal I},\qquad\mathsf B_F(w)=\big(r\partial_r(F^o-F^i)\big)|_{\mathcal I},\qquad r\partial_r=2\rho\partial_\rho|_w=V+\bar V.\tag{5.1}$$
They are symmetric under $w\to1/w$. (The jump of $\bar V_F$ alone is not symmetric: by (B 7.1) the reflection turns it into the jump of $V_F$.) All of them vanish if and only if $F$ and $\nabla F$ are continuous across $\mathcal I$.

*Jumps of $V_F$ and $\bar V_F$.* Put $\theta:=T\partial_T\ln\rho_I(T)$ and let $a_F,b_F$ be the values of $\mathsf A_F,\mathsf B_F$ as functions of $T$. Along $\mathcal I$, $T\frac d{dT}a_F=[T\partial_TF]+\theta[\bar V_F]$, and $V_F=\bar V_F-2T\partial_TF$, where $[\cdot]$ is outer minus inner value. With $[V_F]+[\bar V_F]=b_F$ this gives
$$[\bar V_F]=\frac{b_F+2T\,da_F/dT}{2(1+\theta)},\qquad[V_F]=\tilde b_F:=\frac{(1+2\theta)\,b_F-2T\,da_F/dT}{2(1+\theta)}.\tag{5.2}$$

*The leading state.* $\Xi_0$ consists of $\chi_0^c$ and of $\alpha_0,b_0,\kappa_0,u_0,\tau_0,X_0$ from Lemma 2.1. On each sheet it is a finite sum of harmonics with coefficients holomorphic in $\ln\rho$; the outer coefficients contain negative powers of $r$. It satisfies all rows, including (5.1), at $\mu=0$. At $\mu=0$ the right sides of rows 2 to 5 are continuous on $\mathcal I$, because $L$ and $B$ vanish there. So the second derivatives of $\alpha_0,b_0,\kappa_0,u_0$ are continuous, and only $\chi_0$ has a jump at second order, $[\chi_0'']=a(b_o-b_i)$.

### 5.2 Admissible states, levels, geometry

**Lemma 5.1. PROVED.** $\mathcal M(\rho):=\rho^2|\chi_0^i|$ has exactly one critical point $\rho_\ast$ in $(0,\rho_1)$, a maximum with $\mathcal M''(\rho_\ast)<0$.

*Proof.* $|\chi^i|=\mathrm{const}\int_r^{r_1}j_2(\ell_ir')dr'/r'$, and $j_2>0$ on $(0,x]$. In the proof of B 7.1 replace the upper limit $\ln\lambda$ by $\ln x$. Where $\mathcal J'<0$ one has $\mathcal I<\frac{\mathcal J(t)}{|\mathcal J'(t)|}(\mathcal J(t)-\mathcal J(\ln x))$, which is enough. As $\rho\to\rho_1$, $\mathcal J$ stays positive and $\mathcal I\to0$, so $g_1\to\infty$. QED

Let $\mathcal M_\ast=\mathcal M(\rho_\ast)$, $\Lambda=\frac14\mathcal M_\ast$, $\Sigma_\ast(T)=\Lambda T$, $s_\ast=\Lambda T\mathcal M(\rho)/\mathcal M_\ast$. Then $s_0^i=y\chi_0^i=s_\ast(1-\frac1{\rho T})^2$.

*Fixed numbers.* $a_0>0$ is small, so that the intervals $|\ln(\varrho/\rho_\ast)|\le4a_0$ and $|\ln(\varrho/\rho_1)|\le4a_0$ are disjoint and lie in $(0,1)$. $\rho_a<\min(\frac14,\mathrm e^{-4a_0}\rho_\ast)$ with $\rho_a^2\max_{|\rho|\le\rho_1}|\chi_0^i|\le\mathcal M_\ast/16$. $C_1\ge8$ is large, in particular $C_1a_0\ge4$. $\eta_c$ and $h_c$ are as in B 7.2. $\eta_I(\varrho)$ is $1$ for $|\ln(\varrho/\rho_1)|\le2a_0$ and $0$ for $|\ln(\varrho/\rho_1)|\ge3a_0$. $R_2=K/(40\Lambda)$, $\mathrm{cen}$ and $\hat T$ as in B 7.2.

**Admissible state.** A state is admissible at $\sigma\in[\frac34,1]$ if

- (i), (ii) of B 7.3 hold with $s^i=y\chi^i$ on the inner sheet. This defines $\rho_c,\Sigma,\mathcal T_\sigma$.
- (iii) On $\mathcal T_I:=\lbrace T\in\mathcal T_\sigma:|T|>1/(2\rho_1)\rbrace$ there is a holomorphic $\rho_I(T)$ such that $\chi^i$ is holomorphic near $(\rho_I(T),T)$, $\chi^i(\rho_I(T),T)=0$, and $|\ln(\rho_I/\rho_1)|\le\varepsilon_1$, $|\theta|\le\varepsilon_1$.
- (iv) The fields $F^c$ are symmetric and holomorphic on $\Omega^c$ defined below, $X$ is symmetric and holomorphic where $d(T)>0$ on $S$, and $L^i,B^i$ are holomorphic in $|x|<\sigma K$ and vanish at $0$.

The *norm* $|\Xi-\Xi_0|_\sigma$ is that of B 7.3 with the suprema of the fields over $\Omega^i$ and over $\Omega^o$, and with the laws $L^i,B^i$.

*Remarks on (iii).* In the variable $\ln T$ the set $\mathcal T_I$ is bounded by Lipschitz curves with constant $C\varepsilon_1$, and two points are joined by a path of at most twice their distance. So $\ln T\mapsto\ln T+\ln\rho_I(T)$ is injective, and $w=T\rho_I(T)$ is a coordinate on $\mathcal I$. At fixed $w$, $r\partial_r\chi^i\ne0$ near $\rho_1$, so the zero is unique there. Hence $\rho_I$ is, as a function of $w$, symmetric, and it is defined on a whole annulus $\mathcal W_I$ that is mapped to itself by $w\to1/w$ and contains $|w|=1$.

*Size of $\varepsilon_1$.* At a point of $\mathcal I$, $|\chi_0^i(\rho_I)|=|(\chi^i-\chi_0^i)(\rho_I,T)|$ and $\theta=-T\partial_T(\chi^i-\chi_0^i)/(\rho\partial_\rho\chi^i)$, because $\chi_0^i$ is radial. As $\rho\partial_\rho\chi_0^i\ne0$ at $\rho_1$, both numbers in (iii) are at most $C|\Xi-\Xi_0|_\sigma$, once $|\ln(\rho_I/\rho_1)|\le a_1$ with a fixed $a_1$. So with a larger constant $C_2$ the choice $\varepsilon_1=C_2(K^{-1}+r_0)$ of (B 7.12) covers $\rho_c,\Sigma,\rho_I,\theta$, and nothing accumulates when the state is changed several times. The standing assumption $\varepsilon_1\le c_\ast/(C_1N)$ is kept.

*Levels.* Let $\varphi_c=\arg\rho_c$, $\varphi_I=\arg\rho_I$, $h(T)$ and $d(T)$ as in (B 7.8), and $m_I(T):=|\rho_I(T)|^{h(T)}\rho_1^{1-h(T)}$. Put
$$\mathrm{off}=\arg\rho-h(T)\big(\eta_c(\varrho)\varphi_c+\eta_I(\varrho)\varphi_I\big),\qquad\begin{aligned}\mathrm{Lev}^i&=d(\hat T)-C_1|\mathrm{off}|-C_1(\varrho/m_I-1)_+,\\\mathrm{Lev}^o&=d(T)-C_1|\mathrm{off}|-C_1(\varrho-1)_+-C_1(1-\varrho/m_I)_+,\end{aligned}\tag{5.3}$$
$\mathrm{Lev}^o=-\infty$ for $\varrho<\rho_a$, and $\Omega^c=\lbrace\mathrm{Lev}^c>0\rbrace$. For $|w|<1$ the level is that of $(\rho,1/w)$. For $|\hat T|\le2R_2$ one has $h=0$, and the levels are functions $\mathrm{Lev}^c_0(\rho)$ of $\rho$ alone. A point $(\rho_I(T),T)$ with $|\Sigma(T)|\ge K/4$ has offset $0$ and level $d(T)$ on both sheets. If $|\Sigma(T)|<K/4$, then $d(T)\ge\frac23$, and points with $|\ln(\rho/\rho_I)|\le C\varepsilon_1$ have level $\ge\frac12$ on both sheets.

**Lemma 5.2 (geometry). PROVED.** Lemma B 7.2 holds on each sheet with the following changes.

- (a), (b) unchanged.
- (c) *Fixed $T$.* Inner sheet: unchanged. Outer sheet: $\rho$ is joined to $\rho_I(T)$ by two admissible curves on which $\mathrm{Lev}^o\ge\min(\frac12,\mathrm{Lev}^o(\rho,T))$.
- (d) *Fixed $T_S=\rho^2T$.* Outer sheet: there is a path from $\rho$ to $1$ with (B 7.13). Inner sheet: there is a path from $\rho$ to the point $\rho_I'(T_S)$ of $\mathcal I$ with the same $T_S$ on the inner sheet, followed by a path from there to $1$ on the outer sheet, and (B 7.13) holds along the whole path.
- (e) On the inner sheet (B 7.14) holds with $s^i$. On the outer sheet no such statement is needed, because $L^o,B^o$ are linear.

(B 7.10) holds in the form $\mathrm{Lev}^c\le\mathrm{Lev}^c_0$.

*Proof.* (a) is clear. (b) $\varphi_I$ and $\ln m_I$ have, like $\varphi_c$, derivatives $O(\varepsilon_1)$ by $\ln T$, also after multiplication by $h$. So the new terms change by at most $C_1C\varepsilon_1((1-l)+|\phi|)$ under $T\to lT\mathrm e^{i\phi}$, and the proof of (b) absorbs this. (B 7.10): for $|\Sigma|\le K/8$ one has $h=0$; otherwise $d$ is smaller by $\frac1{16\sigma}$, which exceeds $CC_1\varepsilon_1$.

(c) *Inner sheet:* $(\varrho/m_I-1)_+$ decreases with $\varrho$. *Outer sheet:* let $o=\mathrm{off}(\rho,T)$, $|o|\le1/C_1$. Start at $\rho_I(T)$. Let $\varrho'$ increase from $m_I$ to $m_I\mathrm e^{2|o|}$ while the offset goes from $0$ to $o$ with slope $\pm\frac12$. This modulus is $<1$. Then go to $\rho$ with fixed offset $o$ and monotone $\varrho'$. On the first curve the level is at least $d(T)-C_1|o|$, on the second the penalties for $\varrho'$ are at most those at $\rho$. If $|\Sigma(T)|<K/4$, the starting point is off by $C\varepsilon_1$, and the levels near it are $\ge\frac12$.

(d) *Outer sheet.* Take the path of B 7.2(d), with $\arg\rho'$ defined by $\mathrm{off}(\rho',T')=o(x)$ and the offset (5.3). If $\varrho<m_I$, then $C_1(1-\varrho'/m_I(T'))$ falls at a rate $\ge\frac12C_1$, since $m_I(T')$ changes at a rate $O(\varepsilon_1)$. The rest of the proof is unchanged. If the level at the start is below $\frac12$ while $|\Sigma(\hat T')|<K/16$, then one of the penalties is at least $\frac5{24}$, and it decreases by a fixed fraction of itself, or at a fixed rate until it is $0$, for $x\le1$.

*Inner sheet, $\varrho\le m_I$.* Follow the path of B 7.2(d) until $|\rho'|=m_I(T')$. Then move on the curve $|\rho'|=m_I(T')$ until the offset is $0$. There $C_1|\mathrm{off}|$ falls at the rate $C_1$, and all other terms change at rates $\le CC_1\varepsilon_1+C\varepsilon_1$. *Inner sheet, $\varrho>m_I$.* First let $\varrho'$ decrease to $m_I$ at fixed argument. $|T'|$ grows, $d$ falls at a rate $\le3$, and $C_1(\varrho'/m_I-1)$ falls at a rate $\ge\frac12C_1\ge4$. Then proceed as before. The end point has offset $0$ and modulus $m_I(T')$. If $|\Sigma(T')|\ge K/4$ it is the point $\rho=\rho_I(T_S/\rho^2)$ of $\mathcal I$; this equation has one solution $\rho_I'(T_S)$, because $|\theta|\le\varepsilon_1$. Otherwise the end point is within $C\varepsilon_1$ of $\rho_I'(T_S)$ and the levels between them are $\ge\frac12$. From $\rho_I'(T_S)$ continue on the outer sheet. $|\hat T'|$ and $\mathrm{cen}(\rho')$ are bounded as in the base text on each piece.

(e) *Near $\rho_c$* and *other cases* as in the base text. *Away from $\rho_c$:* $\mathcal M(\rho)\le(1-3c)\mathcal M_\ast$ for real $\rho\in[\rho_a,\rho_1]$ with $|\ln(\rho/\rho_\ast)|\ge2a_0$ by Lemma 5.1, and $\rho^2\chi_0^i$ is small near $\rho_1$, also slightly beyond it. QED

B 8.1 to B 8.3 hold on each sheet: at fixed $\rho$ each sheet is an annulus in $w$, and $\mathsf m,\mathsf m_\ast,\mathsf n$ are defined by (B 8.1) with $\mathrm{Lev}^c$ and admissible curves in $\Omega^c$. On the outer sheet $\mathrm{cen}=1$. For functions $g$ on $\mathcal I$ put
$$\mathsf w_I[g](t)=\sup\lbrace|g|:T\in\mathcal T_I,\ |T|\ge R_2,\ d(T)\ge t\rbrace .$$
Symmetric functions on $\mathcal I$ are controlled for $|T|\le R_2$ by the maximum principle in the annulus $\mathcal W_I$, as in Lemma B 8.1(a). $\mathsf w_I$ has the properties of $\mathsf w$, in particular $\mathsf w_I[T\partial_Tg](t)\le\frac Ct\mathsf w_I[g](\frac t2)$.

### 5.3 Norms

$\mathfrak v=(F^i,F^o;X;dL,dB;d\tau;H)$, where $dL=xE$ and $dB$, $dB(0)=0$, belong to the inner cell. $\lVert\mathfrak v\rVert_{\mathcal X}$ is the norm of B 10.1 with the terms for the fields taken on both sheets and added. Data are $g=(g_1^c,\dots,g_5^c;g_6,\dots,g_{13};g_{\mathsf A_F},g_{\mathsf B_F})$. $\lVert g\rVert_{\mathcal Y}$ is the norm of B 10.1 with rows 1 to 5 on both sheets, plus
$$\sum_FK^{-\epsilon_F}\big(\lVert\mathsf w_I[g_{\mathsf A_F}]\rVert_{k_F-1}+\lVert\mathsf w_I[g_{\mathsf B_F}]\rVert_{k_F}\big),\qquad\begin{array}{c|ccccc}F&\chi&\alpha&b&\kappa&u\\\hline k_F&\frac52&\frac32&\frac32&\frac52&\frac32\\\epsilon_F&0&0&0&1&1\end{array}\tag{5.4}$$
So $\mathsf A_F$ has the level of $F$ and $\mathsf B_F$ that of its first derivatives. $\mathcal Y$ is complete by the argument in B 10.1.

### 5.4 Integration through the interface

Let $\nu=\frac{n-2}2$. Given are one-sided functions $S'^i,S'^o$ on the sheets, a one-sided $g$ on $S$, and holomorphic functions $a_F,b_F$ on $\mathcal T_I$. They need not be one-sided in $T$. Let $\tilde b$ be (5.2). For a function $f$ of $T$ that is holomorphic for $1/(2\rho_1)<|T|<2R_2$ let $[f]_{\le0}$ be the part of its Laurent series with powers $T^m$, $m\le0$, and $[f]^+=f-[f]_{\le0}$. $[f]_{\le0}$ is holomorphic for $|T|>1/(2\rho_1)$ and for $|T|\ge R_2$ at most $C\max_{|T'|=R_2/2}|f|$. Define in this order:

$$\begin{aligned}
V^i&=I_nS'^i,\\
V^o(\rho,T)&=\rho^{-\nu}\Big[\rho_I^\nu\big(V^i(\rho_I,T)+\tilde b\big)+\tfrac14\int_{\rho_I}^\rho\rho'^\nu S'^od\rho'-[m_V]_{\le0}\Big],\quad m_V(T)=\rho_I^\nu\big(V^i(\rho_I,T)+\tilde b\big)-\tfrac14\int_{\rho_1}^{\rho_I}\rho'^\nu S'^od\rho',\\
F^o&=g(\rho^2T)+JV^o,\\
F^i(\rho,T)&=(F^o-a_F)|_{\rho_I'(T_S)}-\int_\rho^{\rho_I'}V^i\frac{d\rho'}{\rho'}-[c_I]_{\le0}(T_S),\qquad c_I(T_S)=(F^o-a_F)|_{\rho_I'(T_S)}+\int_{\rho_I'}^{\rho_1}V^i\frac{d\rho'}{\rho'},
\end{aligned}\tag{5.5}$$

with $\rho_I=\rho_I(T)$ and integrals at fixed $T$ in the second line, $T_S=\rho^2T$ and integrals at fixed $T_S$ in the last line. The paths are those of Lemma 5.2. $m_V$ and $c_I$ are needed only for $1/(2\rho_1)<|T|<2R_2$, where all paths through $\rho_1$ have level $\ge\frac12$. For $c_I$, a function of $T_S$, this range is meant for the point $T=T_S/\rho_I'^2$ of the interface. So in $[c_I]_{\le0}$ the radii $1/(2\rho_1),R_2/2,R_2$ are replaced by their products with $\rho_1^2$ (up to factors $1+O(\varepsilon_1)$), and $[c_I]_{\le0}$ is bounded for $|T_S|\ge\frac34\rho_1^2R_2$ by the maximum of $|c_I|$ on $|T_S'|=\frac12\rho_1^2R_2$.

**Lemma 5.3. PROVED.**

(a) $V^o,F^o,F^i$ extend to one-sided functions on their sheets. $V_{F^c}=V^c$, $4\partial_\rho|_TV^c+\frac{4\nu}\rho V^c=S'^c$, and $F^o=g$ on $S$.

(b) On $\mathcal I$, for $|T|\ge R_2$,
$$F^o-F^i=a_F+[c_I]_{\le0}(\rho_I^2T),\qquad[V_F]=\tilde b-\rho_I^{-\nu}[m_V]_{\le0}.$$

(c) For $k>1$
$$\sum_c\Big(\lVert\mathsf m_\ast[F^c]\rVert_{k-1}+\lVert\mathsf m_\ast(V_{F^c},\bar V_{F^c})\rVert_k\Big)\le C\Big(\sum_c\lVert\mathsf n[S'^c]\rVert_k+\lVert\mathsf w[g]\rVert_{k-1}+\lVert\mathsf w_I[a_F]\rVert_{k-1}+\lVert\mathsf w_I[b_F]\rVert_k\Big)$$
if on $|T|\le R_2$ the functions $a_F,b_F$ are bounded by their values on $R_2\le|T|\le2R_2$, which is so in the application below.

(d) $4V^o(1,T)=\int_0^{\rho_I}\rho^\nu S'^id\rho+\int_{\rho_I}^1\rho^\nu S'^od\rho+4\rho_I^\nu\tilde b-4[m_V]_{\le0}$.

(e) For $n=5$ let $P(T)=\int_0^{\rho_I(T)}\rho^{3/2}F^i(\rho,T)d\rho$. Then
$$\big(\tfrac52+2T\partial_T\big)P=(1+2\theta)\,\rho_I^{5/2}F^i|_{\mathcal I}-\tfrac14\int_0^{\rho_I}(\rho_I-\rho)\rho^{3/2}S'^id\rho.\tag{5.6}$$

*Proof.* (a) For $1/(2\rho_1)<|T|<2R_2$ the second line of (5.5) is $V^o=\rho^{-\nu}\big([m_V]^++\frac14\int_{\rho_1}^\rho\rho'^\nu S'^o\big)$, which has only positive powers of $T$ and extends to $T=0$ with value $0$. In the same range $F^i=[c_I]^+(\rho^2T)-\int_\rho^{\rho_1}V^i\,d\rho'/\rho'$. The equations follow, since $V_F$ is the derivative by $\ln\rho$ at fixed $T_S$.

(b) Insert $\rho=\rho_I(T)$, for which $\rho_I'(\rho_I^2T)=\rho_I(T)$.

(c) $V^i$: Lemma B 8.4(a). On $\mathcal I$ it is taken at the level $d(T)$ or at a level $\ge\frac12$, and $d(T)\ge\mathrm{Lev}^o(\rho,T)$. $T\partial_Ta_F$ has level $k$ by Cauchy's estimate. So the first terms of $V^o$ have level $k$. The integral runs along the curves of Lemma 5.2(c). $[m_V]_{\le0}$ is bounded by values at level $\ge\frac12$. $F^o$: Lemma B 8.4(b), (c) with Lemma 5.2(d). $F^i$: along the path of Lemma 5.2(d) the integrals of $V^i$ on the inner part and of $V^o$ on the outer part are estimated as in B 8.4(b); $a_F$ is taken at a level $\ge\min(\frac12,\mathrm{Lev}^i(\rho,T))$. Near $\rho=0$ use the second form of $F^i$: $[c_I]^+(\rho^2T)$ is treated like $g(\rho^2T)$ in B 8.4(c), the integral like $JV$. $\bar V_F=V_F+2T\partial_TF$ is estimated by Cauchy.

(d) Put $\rho=1$ in the second line of (5.5) and use $4\rho_I^\nu V^i(\rho_I,T)=\int_0^{\rho_I}\rho^\nu S'^id\rho$.

(e) $2T\partial_T F=\rho\partial_\rho|_TF-V_F$. So the left side is $2\theta\rho_I^{5/2}F^i|_{\mathcal I}+\int_0^{\rho_I}\partial_\rho(\rho^{5/2}F^i)d\rho-\int_0^{\rho_I}\rho^{3/2}V^id\rho$. The last integral is $\rho_I^{5/2}V^i(\rho_I,T)-\frac14\int\rho^{5/2}S'^i=\frac14\int_0^{\rho_I}(\rho_I-\rho)\rho^{3/2}S'^id\rho$. QED

For symmetric data use $F^{c,\mathrm s}=F^c+F^{c\ast}$. By Lemma B 8.4(d) on each sheet, $\mathrm{Lap}_nF^{c,\mathrm s}=S'^c+S'^{c\ast}+\mathrm{Gr}$. On $\mathcal I$ with $|T|\ge R_2$ the part $F^{c\ast}$ is the value of $F^c$ at $(\rho_I,T^\ast)$ with $|T^\ast|\le C/K$. By Schwarz' lemma it is at most $CK^{-2}\max_{|\hat T'|=2R_2}|F^c(\rho_I,T')|$, a value at a level $\ge\frac12$.

### 5.5 Variation of the new rows

Let $\delta F^c$ be variations of the fields. At fixed $w$, $\delta\rho_I/(2\rho_I)=-\delta\chi^i/(r\partial_r\chi^i)$ on $\mathcal I$. Differentiation of (5.1) gives, on $\mathcal I$,
$$\delta\mathsf A_F=[\delta F]-\frac{\delta\chi^i}{r\partial_r\chi^i}\,\mathsf B_F,\qquad\delta\mathsf B_F=[r\partial_r\delta F]-\mathfrak j_F(\Xi)\,\delta\chi^i,\qquad\mathfrak j_F(\Xi):=\frac{[(r\partial_r)^2F]}{r\partial_r\chi^i}\Big|_{\mathcal I}.\tag{5.7}$$
By 5.1, at $\Xi_0$ one has $\mathfrak j_F=0$ for $F=\alpha,b,\kappa,u$ and
$$\mathfrak j_\chi(\Xi_0)=\mathfrak j:=\frac{r_1(b_o-b_i)}{\mathsf d}>0 .\tag{5.8}$$
The second term of $\delta\mathsf A_F$ is a product of a residual and a variation. It is put into the error term $E_\Xi$, which now is a bilinear function of $\mathfrak v$ and the residuals.

**Lemma 5.4. PROVED.** Lemma B 9.1 and (B 9.3) hold for the enlarged system, with $B_\Xi H$ unchanged: on the rows $\mathsf A_F,\mathsf B_F$ the variation $\mathrm{Lie}_h\Xi$ gives $e^2$ times a bilinear expression in $(h/\zeta,h')$ and ($\mathsf A_F,\mathsf B_F$ and their first derivatives along $\mathcal I$).

*Proof.* On both sheets $\mathrm{Lie}_h$ uses the same $h$. In $du,db,d\kappa,d\chi,d\alpha$ of B 9 the explicit polynomials and $\mathrm{Re}\,h'$ are equal on both sheets. So $D:=F^o-F^i$ varies by $\mathcal X_hD+e^2pD$ with $p=0$ or $p=2\,\mathrm{Im}\,h/\varpi$. The interface of $\Xi+t\,\mathrm{Lie}_h\Xi$ is, to first order in $t$, the image of $\mathcal I$ under the inverse of the flow $\Phi_t$ of $\mathcal X_h$, because $\chi^i$ varies in the same way. So the varied rows are, to first order, combinations of $D$ and its first derivatives at the points $\Phi_t(\cdot)\in\mathcal I$, taken at a point that moves along $\mathcal I$. $D$ and its first derivatives on $\mathcal I$ are combinations of $\mathsf A_F$, $\partial_w\mathsf A_F$, $\mathsf B_F$. No second transversal derivative remains. QED

### 5.6 The principal operator

With $P_1:=dB'(s^i)-\ell_i\chi_\Xi^i\big(sE'+2E\big)(s^i)$ the principal operator $P^{\mathrm{pr}}_\Xi$ is
$$\begin{array}{lll}
&\text{inner sheet}&\text{outer sheet}\\
1:&\mathrm{Lap}_5\chi+\ell_i^2\chi-P_1&\mathrm{Lap}_5\chi+\ell^2\chi\\
2:&\mathrm{Lap}_5\alpha-12\ell_i\chi-12\chi_\Xi^iE(s^i)&\mathrm{Lap}_5\alpha-12\ell\chi\\
3,4:&\mathrm{Lap}_4b,\ 2\mathrm{Lap}_2\kappa&\mathrm{Lap}_4b,\ 2\mathrm{Lap}_2\kappa\\
5:&\mathrm{Lap}_3u-6\kappa-12\,dB(s^i)-12ab_iy\chi+r\partial_rb&\mathrm{Lap}_3u-6\kappa-12ab_oy\chi+r\partial_rb
\end{array}\tag{5.9}$$
together with rows 6 to 13 of (B 10.2) for the outer sheet and
$$\mathsf A_F:\ [F]|_{\mathcal I};\qquad\mathsf B_F:\ [r\partial_rF]|_{\mathcal I}\ \text{for }F\ne\chi,\qquad\mathsf B_\chi:\ \big([r\partial_r\chi]-\mathfrak j\,\chi^i\big)|_{\mathcal I}.\tag{5.10}$$

Lemma B 10.2 holds for the enlarged system. On the outer sheet the terms with $dL,dB$ are absent. In the rows $\mathsf A_F$ there is no difference. In $\mathsf B_F$ it is $-(\mathfrak j_F(\Xi)-\mathfrak j_F(\Xi_0))\chi^i$, whose coefficient is at most $C(K)(\mu+|\Xi-\Xi_0|_\sigma)$ and which has level $\frac32$, while $k_F\ge\frac32$.

**Theorem 5.5 (linear theorem). PROVED.** Theorem B 10.1 holds for the enlarged system: with suitable constants, chosen in the order of B 10.5, for every real admissible state with $\mathcal F_6(\Xi)=0$ and $|\Xi-\Xi_0|_\sigma\le r_0$ there is a linear map $R_\Xi:\mathcal Y\to\mathcal X$ with $P_\Xi R_\Xi g=g$ and $\lVert R_\Xi g\rVert_{\mathcal X}\le C\lVert g\rVert_{\mathcal Y}$. It maps real data to real $\mathfrak v$.

The proof occupies 5.7 and 5.8. Data are split into $g=g^L+g^H$ as in B 10.2. Functions on $\mathcal I$ are split by their powers of $w$. Lemma B 10.3 holds for them, because $\ln T$ and $\ln w$ differ on $\mathcal I$ by a function with derivative $O(\varepsilon_1)$.

### 5.7 High modes

Let $g=g^H$. For each $F$ let $a_F,b_F$ be the parts of $g_{\mathsf A_F},g_{\mathsf B_F}$ with positive powers of $w$, as functions of $T$ on $\mathcal T_I$, and $\tilde b_F$ as in (5.2). Let $\mathrm{Del}$ be as in (B 10.6). As in B 10.4, all quantities that are defined below are at levels $\ge\delta$ bounded by $\mathrm{Del}$ (with their weights $K^{-1}$). In particular the brackets $[m_V]_{\le0}$ and $[c_I]_{\le0}$ of (5.5) are $\le C\,\mathrm{Del}$ for all $|T|\ge R_2$, and so are the coefficients of $T^m$, $1\le m\le N$, in the functions $F^{c}$ of (5.5), at every level: they come only from $[P_1]^+$, $[m_V]^+$, $[c_I]^+$ and from the low coefficients of the functions found before, through the scalar kernels of (B 8.2).

Integrals over $(0,\rho_I)$ and $(\rho_I,1)$ are at fixed $T$ along offset $0$. $v_1,v_2$ are as in (B 10.3), $W_0=\rho_c^{3/2}g_c$, $\chi_c=\chi^i_\Xi(\rho_c(T),T)$, $\chi_\ast=\chi_0^i(\rho_\ast)\ne0$. Put
$$D_1:=4v_1-\int_0^{\rho_I}\rho^{3/2}g_1^{i+}d\rho-\int_{\rho_I}^1\rho^{3/2}g_1^{o+}d\rho-4\rho_I^{3/2}\tilde b_\chi .\tag{5.11}$$

*The function $\chi$ as far as it is known from the data.* Let
$$V_d(\rho,T)=\rho^{-3/2}\Big(v_1(T)-\tfrac14\int_\rho^1\rho'^{3/2}g_1^{o+}d\rho'\Big),\qquad\chi_d=g_6^+(\rho^2T)+JV_d\qquad\text{on the outer sheet},$$
$$W_d=(1+2\theta)\rho_I^{5/2}\big(\chi_d|_{\mathcal I}-a_\chi\big)-\tfrac14\int_0^{\rho_I}(\rho_I-\rho)\rho^{3/2}g_1^{i+}d\rho-\tfrac14(\rho_I-\rho_\ast)D_1,$$
$$\mathsf{Mo}_d=\ell\int_{\rho_I}^1\rho^{3/2}\chi_d\,d\rho+\ell_i\,\mathsf Q\big[[W_d]^+\big],\tag{5.12}$$
$$D_2:=4v_2-\int_0^{\rho_I}\rho^{3/2}g_2^{i+}d\rho-\int_{\rho_I}^1\rho^{3/2}g_2^{o+}d\rho-4\rho_I^{3/2}\tilde b_\alpha-12\,\mathsf{Mo}_d .\tag{5.13}$$
$V_d$ has level $\frac52$ and $\chi_d$ level $\frac32$ by Lemma 5.2(c), (d). So $D_1$ has level $\frac52$, $W_d,\mathsf{Mo}_d,D_2$ have level $\frac32$. All of them contain data only. Now define in this order:

1. $b,\mathrm{ph},\kappa$ as in steps 1, 2 of B 10.3, with (5.5) in place of $JI_n$: $b$ with $n=4$, $S'^c=g_3^{c+}$, $g=0$; $\kappa$ with $n=2$, $S'^c=\frac12g_4^{c+}$, $g=(\mathrm{Re\,ph}'+g_7)^+$.
2. $E:=\mathcal A^{-1}\Big[\dfrac{D_2}{12W_0\chi_c}\circ\Sigma^{-1}\Big]_{\ge0}$, $dL=xE$, and $dB':=\mathcal A^{-1}\Big[\dfrac{D_1}{W_0}\circ\Sigma^{-1}\Big]_{\ge0}+\ell_i\chi_\ast(xE'+2E)$, $dB(0)=0$.
3. $\chi$ from (5.5) with $n=5$, $S'^i=g_1^{i+}+[P_1]^+$, $S'^o=g_1^{o+}$, $g=g_6^+$.
4. $\alpha$ from (5.5) with $n=5$, $S'^i=g_2^{i+}+12\ell_i\chi^{i+}+12[\chi_\Xi^iE(s^i)]^+$, $S'^o=g_2^{o+}+12\ell\chi^{o+}$, $g=g_8^+$.
5. $u$ from (5.5) with $n=3$ and the sources of row 5 in (5.9), $g=(z\,\mathrm{ph}+g_{10})^+$.
6. $H,d\tau,X$ as in step 7 of B 10.3, with the outer sheet.

The bounds follow as in B 10.4 from Lemma 5.3(c).

**Residuals.** *Rows 3 to 5, 1, 2 and 8, 11, 12, 6* as in B 10.4. In row 1 the terms $\ell_c^2\chi$ have level $\frac32$ where $\frac52$ is required, and are small by Lemma B 8.2(v). In row 5 the coefficient $[y\chi]_0$ is $O(\mathrm{Del})$ by the remark on low coefficients.

*Rows 7 and 10.* In B 10.4 their residual is $0$, because $\partial_rb$ has only powers $|m|>N$ of $w$. Here $b$ has low coefficients of size $\mathrm{Del}$. The zeroth coefficient of $\mathrm{Re\,ph}'$ and of $z\,\mathrm{ph}$ is the number $c_1$ of B 10.4. It is a combination of the coefficients of $\partial_rb|_S$ with index $0$ (which vanishes) and $\pm1$, so $|c_1|\le C\,\mathrm{Del}$. The residual of rows 7 and 10 is a multiple of $c_1$.

*Row 13.* By Lemma 5.3(d), $V^o_\chi(1,T)=v_1+r_1$ with
$$4r_1=\int_0^{\rho_I}\rho^{3/2}[P_1]^+d\rho-D_1-4[m_V]_{\le0}.$$
As in B 10.4, Lemma B 8.5 on the inner sheet and the definition of $dB'$ show that $r_1$ is bounded at level $\frac52$ as in (B 10.5).

*Row 9.* By Lemma 5.3(d) the row asks for
$$12\int_0^{\rho_I}\rho^{3/2}[\chi_\Xi^iE(s^i)]^+d\rho=4v_2-\int\rho^{3/2}g_2^+d\rho-4\rho_I^{3/2}\tilde b_\alpha-12\,\mathsf{Mo}+O(\mathrm{Del}),\quad\mathsf{Mo}:=\ell_i\int_0^{\rho_I}\rho^{3/2}\chi^{i+}d\rho+\ell\int_{\rho_I}^1\rho^{3/2}\chi^{o+}d\rho .$$
It remains to show that $\mathsf{Mo}-\mathsf{Mo}_d$ is small at level $\frac32$.

(i) *Outer part.* On the outer sheet $(\rho^{3/2}V^o)'=\frac14\rho^{3/2}g_1^{o+}$, since $P_1$ does not occur there. So $V^o=V_d+\rho^{-3/2}r_1(T)$ and $\chi^{o+}=\chi_d+J(\rho^{-3/2}r_1)$. The second term is small at level $\frac32$ by Lemma B 8.4(b).

(ii) *Inner part.* Let $W$ be the right side of (5.6) for $F^i=\chi^{i+}$. On $\mathcal I$, $\chi^{i+}=\chi^{o+}-a_\chi-[c_I]_{\le0}$. With $\rho_I-\rho=(\rho_I-\rho_\ast)-(\rho-\rho_\ast)$
$$W-W_d=(1+2\theta)\rho_I^{5/2}\big(J(\rho^{-3/2}r_1)|_{\mathcal I}-[c_I]_{\le0}\big)-(\rho_I-\rho_\ast)\big(r_1+[m_V]_{\le0}\big)+\tfrac14\int_0^{\rho_I}(\rho-\rho_\ast)\rho^{3/2}[P_1]^+d\rho .$$
The last integral is small at level $\frac52$ by Lemma B 8.5 with a weight that is $O(\varepsilon_1)$ at $\rho_c$, as in B 10.4. So $W-W_d$ is small at level $\frac32$. $P$ is holomorphic for $|T|>1/(2\rho_1)$, and $\frac52+2T\partial_T$ acts on $T^m$ by the factor $\frac52+2m\ne0$. So $P=\mathsf Q[[W]^+]+\sum_{m\le0}(\frac52+2m)^{-1}W_mT^m$. For $|T|\ge R_2$ the sum is at most $C\max_{|T'|=R_2/2}|W|\le C\,\mathrm{Del}$. $\mathsf Q$ does not lower levels: $\mathsf w[\mathsf Qg']\le C\mathsf w[g']$.

With $12W_0\chi_c(\mathcal AE)(\Sigma(T))=D_2+O(\mathrm{Del})$ and Lemma B 8.5 row 9 is estimated as in B 10.4.

*Rows $\mathsf A_F,\mathsf B_F$.* For $|T|\ge R_2$ the residual of $\mathsf A_F$ is $[c_I]_{\le0}$ plus the terms with $\ast$, that is, values of $F^{c}$ and $a_F$ at $|T^\ast|\le C/K$. So it is $\le C\,\mathrm{Del}$. For $\mathsf B_F$ insert the errors in Lemma 5.3(b) into (5.2), solved for $b_F$: they are $O(\mathrm{Del})$ together with $T\partial_T[c_I]_{\le0}$. For $|T|\le R_2$ use the maximum principle in $\mathcal W_I$. In row $\mathsf B_\chi$ there remains $-\mathfrak j\chi^i$. It has level $\frac32$ where $\frac52$ is required, so by Lemma B 8.2(v) it is at most $C\delta\lVert g\rVert_{\mathcal Y}+C\,\mathrm{Del}$.

So (B 10.5) holds for the enlarged system.

### 5.8 Low modes

At $\Xi_0$ the interface is $\rho=\rho_1$. The order of the steps is that of B 10.5. For $b,\kappa,u,\alpha$ the radial problems are those of the Laplacian with given values on $S$ and given jumps at $r_1$. They have exactly one solution that is bounded at $0$.

*The radial problems for $\chi$.* For odd $l$ the harmonics of $\mathbb R^5$ are $r^{l-1}P_l'(\cos\theta)$. Let $\phi_l$ be the solution, regular at $0$, of
$$\phi''+\tfrac4r\phi'+\Big(\ell_c^2-\frac{(l-1)(l+2)}{r^2}\Big)\phi=0,\qquad\phi\text{ continuous},\quad\phi'(r_1+)-\phi'(r_1-)=\frac{b_o-b_i}{\mathsf d}\,\phi(r_1),\tag{5.14}$$
with $\phi_l=r^{l-1}(1+O(r^2))$ at $0$. (The jump is (5.10) with (5.8).) The problem for $\chi$ with given value on $S$, given source and given interface data has exactly one solution if
$$\phi_l(1)\ne0\quad\text{for all odd }l\ge1.\tag{5.15}$$

**Lemma 5.6. PROVED for $l\ge9$; COMPUTED for $l=1,3,5,7$** (`dets.cpp cells`, `cells_iv.out`). (5.15) holds at $x_0$, hence for all $x$ near $x_0$.

*Proof.* For $l\ge9$, $(l-1)(l+2)\ge88>\ell^2=82.7\ldots>\ell_i^2r^2$ for $r\le r_1$. So $(r^4\phi')'>0$ as long as $\phi>0$, and the jump at $r_1$ is positive, because $b_o>0>b_i$. So $\phi_l$ increases. This does not depend on $x\in(x_\ast,\lambda_1)$. For $l=1,3,5,7$ the enclosures of $\phi_l(1)$ round to $0.2508,-0.0621,0.0295,0.1810$. For $x$ near $x_0$ these four numbers stay nonzero by continuity. QED

*The conditions for the laws.* $\chi$ and then $\alpha$ are defined by rows 1, 6, $\mathsf A,\mathsf B$ and 2, 8, $\mathsf A,\mathsf B$. Rows 13 and 9 remain. Let $\eta_l$ be a solution, regular at $0$ and with the interface conditions of (5.14), of the same equation with right side $\ell_cr^{l-1}$. In the inner cell one can take $\eta_l=(r^{l-1}-\phi_l)/\ell_i$. Green's formula with $\phi_lP_l'$ turns row 13 into a condition on $P_1$, since the interface terms contain only data. Green's formula with $r^{l-1}P_l'$ turns row 9 into a condition on $\ell_c\chi+\chi_0^iE(s_0^i)$, and with $\eta_lP_l'$ the first term is expressed by $P_1$ and data. With $\mathsf R=B_\ast'(s_0)-\ell_iy^{-1}(sL_\ast)'(s_0)$ and integrals over the inner cell the conditions are
$$\langle\mathsf R,\phi_lP_l'\rangle=\mathrm{known}_l,\qquad\langle\mathsf R,\eta_lP_l'\rangle+\langle y^{-1}L_\ast(s_0),r^{l-1}P_l'\rangle=\mathrm{known}_l',\qquad l=1,3,5,\dots\tag{5.16}$$
As in B 6.2 they are block triangular: the coefficients of $x^m$ in $L_\ast,B_\ast$ occur only for $l\le2m-1$. For $l=2m-1$ write $\phi_l=r^{l-1}g$ with $g$ proportional to $r^{-l}j_l(\ell_ir)$. In the unknowns $(\beta,\gamma)$ with $B_\ast=\beta x^m$, $L_\ast=\gamma x^m$ the $2\times2$ matrix is, up to nonzero factors,
$$\begin{pmatrix}m\,\mathsf J_g&-\ell_i(m+1)\,\mathsf I_g\\\frac m{\ell_i}\mathsf J&-m\,\mathsf I\end{pmatrix},\qquad\begin{aligned}\mathsf I&=\int_0^{r_1}(\chi_0^i)^mr^{4m}dr,&\mathsf I_g&=\int_0^{r_1}(\chi_0^i)^mr^{4m}g\,dr,\\\mathsf J&=\int_0^{r_1}(\chi_0^i)^{m-1}r^{4m}dr,&\mathsf J_g&=\int_0^{r_1}(\chi_0^i)^{m-1}r^{4m}g\,dr,\end{aligned}$$
and its determinant is $m\,D_m$ with $D_m=(m+1)\mathsf I_g\mathsf J-m\,\mathsf I\,\mathsf J_g$.

**Lemma 5.7. PROVED.** $D_m\ne0$ for all $m\ge1$ and all $x\in(x_\ast,\lambda_1)$.

*Proof.* $m\ge2$: $r^{-l}j_l(\ell_ir)$ is positive and decreasing on $(0,r_1]$, because $x<\lambda_1$ lies below the first zeros of $j_l$ and $j_{l+1}$, $l\ge3$. $|\chi_0^i|$ is decreasing. So the inequality after (B 6.3) gives $\mathsf I_g/\mathsf I\ge\mathsf J_g/\mathsf J>0$ and $D_m/(\mathsf I\mathsf J)\ge\mathsf I_g/\mathsf I>0$.

$m=1$: take $g=j_1(\ell_ir)/r$ and $a=1$. Let $Y=\int_0^{r_1}r^3j_1(\ell_ir)dr=r_1^3j_2(x)/\ell_i>0$, $Z=\int_0^{r_1}r^2j_1(\ell_ir)^2dr$, $k=\mathsf dr_1/(\ell_ij_2(x))>0$. By (4.1), $\mathsf J=\frac15r_1^5$, $\mathsf J_g=Y$, $\mathsf I=\frac15Cr_1^5-kY$, $\mathsf I_g=CY-kZ$. So $D_1=\frac15CYr_1^5-k\big(\frac25Zr_1^5-Y^2\big)$. Here $C<0$, and $Y^2\le\frac15r_1^5Z$ by Cauchy-Schwarz. So $D_1<0$. QED

*Bounds at complex points* (end of B 10.5). Inner sheet: as in the base text; the path to $\varrho\,\mathrm e^{-1}$ lowers all penalties. Outer sheet: let $p_1,p_2=\rho_1^{2/3},\rho_1^{1/3}$. Join $\rho$ to one of them with $|\ln(\varrho/p)|\ge2/C_1$, by a curve on which $\ln\varrho'$ and $\arg\rho'$ change linearly. It is admissible, because $|\arg\rho|\le1/C_1$. If the level at $\rho$ is below $\frac12$, one of the penalties is at least $\frac5{24}$, since at most two of the three are not $0$; the one with $\arg\rho'$ decreases linearly to $0$, and the others decrease at a rate $\ge c$ until they are $0$. So (B 10.8) holds with another $c$. The interface data enter as Laurent polynomials in $w$ with bounded coefficients. In $P^{\mathrm{pr}}_\Xi-P^0$ the low fields are evaluated on $\mathcal I$ and not on $\rho=\rho_1$. This costs $C(N,K)r_0$.

With 5.7 and 5.8 the argument of B 10.5 proves Theorem 5.5. The new constants depend on $C_1,\rho_1$ and the leading state only, so the order $\delta,N,K,\kappa_1,r_0,\mu$ of B 10.5 and G 6 is kept. QED

### 5.9 The iteration

*Lemma B 11.1.* (a) unchanged. (b) The new critical curve is found as there on the inner sheet. The new interface is found in the same way: for $T\in\mathcal T_I$ with $d(T)>2k'$ the points with $|\ln(\rho/\rho_I(T))|\le c'k'$ have level $>k'$ on both sheets, $|\chi^i|\ge c|\ln(\rho/\rho_I)|$ there, and the variation is at most $\varepsilon'$. By Rouché's theorem there is exactly one zero $\rho_I'(T)$, and $|\ln(\rho_I'/\rho_I)|\le C\varepsilon'$. The bounds in (iii) of 5.2 hold for the new state with the same $\varepsilon_1$, because they are pointwise and refer to $\Xi_0$. So $\varphi_I$, $\ln m_I$ and the levels change by at most $C\varepsilon'\le k'$. At fixed $w$ the point of the interface has $\ln T$ changed by at most $C\varepsilon'$. So the new rows on $\mathcal I$, as functions of $w$, are defined where $d_{\Xi',\sigma'}>0$, and there the old ones were defined at a larger level.

*The step.* Let
$$e_n:=\max\Big\lbrace\sup_{\Omega^c}\mathrm{cen}^{1/4}|\mathcal F_i^c(\Xi_n)|,\ i\le5,\ c=i,o;\ \ \sup_{d(T)>0}|\mathcal F_i(\Xi_n)|,\ i\ge6;\ \ \sup_{\mathcal W_I}|\mathsf A_F(\Xi_n)|,\ \sup_{\mathcal W_I}|\mathsf B_F(\Xi_n)|\Big\rbrace,$$
all for the domains of $\Xi_n$ at $\sigma_n$. $\Xi_0$ satisfies all rows at $\mu=0$ by Theorem 4.1, and it is a finite sum of harmonics with coefficients holomorphic in $\ln\rho$ on each sheet. So $e_0\le C(\mu+\delta)$ with $\delta$ from (G 3.3). (B 11.1) holds with the same or a larger power of $k_n^{-1}$. In (B 11.2) $E_{\Xi_n}$ contains in addition the products in (5.7) and Lemma 5.4; they are $\le Ck_n^{-9}e_n^2$. The second order remainder of $\mathsf A_F,\mathsf B_F$ under a change of the fields and of $\rho_I$ is at most a power of $k_n^{-1}$ times $e_n^2$, since it contains at most third derivatives of the state and products of two variations and their derivatives. The condition $\mathcal F_6=0$ is kept, because row 6 is on the outer sheet. So (B 11.3) holds with some fixed $q'$, and the iteration converges for small $\mu+\delta$. The value $j=0$ is allowed, since the flow does not vanish.

*Regularity.* The limit has two sheets, which are holomorphic near all real points of their closed cells except $r=0$. B 12 applies to the inner sheet at $r=0$, since it uses only the interior equations near this point. (B 12.1) holds in each closed cell.

### 5.10 The interface in space-time. End of the proof

For small $\mu$ the curve $\mathcal I$ is at real points an analytic curve $r=r_I(\theta)$ with $r_I=r_1+O(\mu+\delta)$, $r_I<\frac12$, and $r_I$ is an analytic function of $\cos\theta$. Let the fields be $F^i$ for $r\le r_I$ and $F^o$ for $r\ge r_I$, and use in each cell its own laws.

**Lemma 5.8. PROVED.** If all rows vanish, the conclusions of Theorems B 3.1 and G 4.1 hold, with "smooth on the closed ball" replaced by "$C^1$ on the closed ball and smooth in each closed cell" for the metric and by "Lipschitz continuous on the closed ball and smooth in each closed cell" for $u$.

*Proof.* *Continuity.* The fields and their first derivatives are continuous. $\psi=0$ on $\mathcal I$, all laws satisfy $w_\varphi(0)=0$, $w_t(0)=-(\varepsilon_s\hat\tau)^{1/2}$ with the same $\hat\tau$, and $W_A(0)=0$. So $w_A$, $W_A$, $v_i$, $p$ and $f^A$ are continuous across $\mathcal I$, and they are smooth in each closed cell. (For $w_\varphi/\varpi^2$ and similar quotients on the axis see Step 0 of B 3.1, applied in each cell; the quotients contain a factor $\chi$ and are continuous.)

*$\Theta$.* The right side of (Y) is continuous on $\mathcal I$, and $Y$, $\nabla Y$ are continuous. So all second derivatives of $Y$ are continuous there. $\Theta$ of (B 2.7) contains no other second derivative. So it is continuous across the analytic curve $\mathcal I$. By Lemma B 2.3 it is holomorphic on both sides. Hence it is holomorphic in the open half disc. Steps 1 to 4 of B 3.1 use $\Theta$ in the interior only in this way, and the equation $\partial_z(\ln(1+\beta)-k)=0$ on the axis in each cell with continuity at $\mathcal I$. So $\Theta=0$, and the axis is regular.

*The one-forms $K^A$.* The form $K_{\rm reg}$ in Step 5 of B 3.1 is an integral along lines $z=\mathrm{const}$. By (B 2.6) $f^A$ is a combination of the $W_B(\psi)$. As $W_B(0)=0$ and $W_B'(0)=w_B(0)$ is the same number in both cells, $f^A$ is $C^1$ across $\mathcal I$, but its second derivatives jump. So $K_{\rm reg}$ would in general not be smooth on the planes $z=\mathrm{const}$ that touch $\mathcal I$ at the poles, and these planes run through the outer cell. Use instead the radial gauge
$$K_{\rm c}=-\Big(\int_0^1f^A(t\varpi,tz)\,t\,dt\Big)(z\,d\varpi-\varpi\,dz)=\Big(-\int_0^rf^Ar'dr'\Big)d\theta .$$
As $d\varpi\wedge dz=-r\,dr\wedge d\theta$, $dK_{\rm c}=f^Ad\varpi\wedge dz$. $f^A=\varpi f_1$ with $f_1$ smooth in $(\varpi^2,z)$ in each closed cell and continuous. So $K_{\rm c}=-g_1(z\,\varpi d\varpi-\varpi^2dz)$ with $g_1=\int_0^1f_1(t\varpi,tz)t^2dt$. Every ray meets $\mathcal I$ once and transversally, and $r_I$ is a smooth function of $\cos\theta$. So $g_1$ is smooth in each closed cell. Its first derivatives are integrals of the first derivatives of $f_1$ along the ray and are continuous. So $K_{\rm c}$ is $C^1$ and smooth in each closed cell. On the shell $\frac12\le r\le1$, which belongs to the outer cell, $K_{\rm c}-K_{\rm rad}=-\big(\int_0^1f^Ar'dr'\big)d\theta=d\lambda^A$ with $\lambda^A$ a smooth function of $\cos\theta$ alone. The rest of Step 5 is unchanged; the cut-off of $\lambda^A$ lives in $0.6\le r\le0.9$.

*The equations across $\mathcal I$.* In these coordinates the metric is $C^1$ and smooth on both sides of $\mathcal I$. So its curvature has no distributional part on $\mathcal I$, and the field equations hold in each cell and in the sense of distributions in the whole space-time, without a layer. $u=w^\sharp/|w^2|^{1/2}$ contains $\nabla\psi$ and is Lipschitz. QED

*Conclusion.* $p>0$: in (B 13.1), $2p/\varepsilon_s=e(1-\rho)+e^2q_1$, where $q_1$ is continuous on the ball, vanishes on $S$ and has a bounded gradient in each closed cell. So $|q_1|\le C(1-r)$, and the argument of B 13.1 applies. The chart is that of G 7.1, whose proof uses $K^A=O(e^2)$; this also holds for $K_{\rm c}$. The remaining statements follow as in G 7. $u_\varphi$ is not identically $0$, since $L_0\chi_0\not\equiv0$. The first derivatives of $u$ jump on $\mathcal I$ away from the axis, since $[\partial_r^2\chi]=a(b_o-b_i)+O(\mu+\delta)\ne0$. For one fixed field the numbers $\delta$ and $\mu$ tend to $0$ as $R\to\infty$ (G 1.1), which gives $R_0$. QED

## 6. Numerical test of E3

TEST, floating point; evidence, not part of the proof. `two.py` solves the full nonlinear equations by Newton's method with finitely many harmonics: separate expansions of the five fields in the two cells, unknown inner laws, fixed outer laws, an unknown interface, and $C^1$ matching on it. $\Theta=0$ is not imposed. Three exteriors were computed that `general.md` does not cover: A with $j=0.3$, $q=0.5$, $m_n=0$ for $n\ge3$, $x=5.4$; T, Tomimatsu-Sato $\delta=2$ with $j=0.1$, $x=5.6$; C, Curzon's field, $x=x_0$, $a=0.04$. In A and T, $x$ is not very close to $x_0$; (5.15) was tested there for $l\le9$ (`phi.out`).

| $M/R$ | $X^2$, A (limit 0.6042) | $X^2$, T (1.3415) | $X^2$, C (0.4387) | min of $p/p_{\rm static}$, A, T, C |
|---|---|---|---|---|
| $3\cdot10^{-5}$ | 0.6160 | 1.3595 | 0.4445 | 0.98, 0.95, 0.97 |
| $10^{-4}$ | 0.6269 | 1.3729 | 0.4483 | 0.93, 0.84, 0.89 |
| $3\cdot10^{-4}$ | 0.6454 | 1.3974 | 0.4559 | 0.79, 0.52, 0.67 |
| $10^{-3}$ | 0.6863 | 1.4488 | 0.4720 | 0.28, $-0.59$, $-0.09$ |

- A quadratic fit in $\mu$ gives the limits 0.6038, 1.3433, 0.4398; (2.3) gives 0.6042, 1.3415, 0.4387.
- Case A at $M/R=10^{-3}$, at points off the grid: residuals at most $3\cdot10^{-8}$ in the inner cell, $2\cdot10^{-5}$ in the outer cell, $3\cdot10^{-7}$ on $S$, $2\cdot10^{-6}$ on the interface. They fall with the resolution. $\Theta/e^2$ is $2\cdot10^{-8}$. A separate program part computes $G_{ab}-8\pi T_{ab}$ from the metric: $2\cdot10^{-10}$ against $6\cdot10^{-3}$.
- Only $\chi$ has a jump of its second derivatives on the interface, about 140; $a(b_o-b_i)=137$.
- Controls fail as they should: inner laws frozen at leading order, $a^2\mathsf Q<q$, an exterior $k_e$ or $\omega_e$ that is not a vacuum field, an artificial jump of $\partial_r\kappa$.
- `radial.py` treats the radial free boundary problem with fixed outer laws by direct integration. The Jacobian of $(\chi'(1),j)$ with respect to $(\ell_i,b_i)$ is not $0$, and it agrees with the linear theory only with the interface term (5.8). The determinants for $l=1,3,\dots,11$ are not $0$.

## 7. What has been checked and what not

**Examined by a second reader**, the base text being assumed: Section 2 and Theorem 4.1; the leading states and the algebra of the linear theory in E1, E2 and E3, including Lemmas 5.6 (for $l\ge9$) and 5.7, (5.6), (5.11) to (5.13) and the count of conditions; Section 3.3; the paths, the integration through the interface, the high modes and the iteration of Section 5 in a shorter form; the values $D_m$ of Lemma 3.1 by another program, for all $m<m_0$ and samples up to $m=600$. A separate numerical study is Section 6.

**Changed or added after that reading, and then examined by one further reader** (only these points and the statements in 1.1; formulas derived again):

1. the symmetric row $\mathsf B_F$ in (5.1) and the formula (5.2) that follows from it; an earlier version used the jump of $\bar V_F$, which is not symmetric;
2. the radial gauge for $K^A$ in Lemma 5.8; the gauge of the base text would in general not be smooth inside the outer cell;
3. the residual $c_1$ in rows 7 and 10 (Section 5.7);
4. the written definitions of admissible states, norms and $e_n$ for two sheets, and the statement that $a_F,b_F$ need not be one-sided in $T$;
5. the written proof of the tail bound in Lemma 3.1.

This reading confirmed the five points and led to three small corrections: the range of $T_S$ for $c_I$ in 5.4, the reason for the radial gauge in 5.8 (the second derivatives of $f^A$ jump, not the first), and the word "axisymmetric" in the title. These three corrections have been seen by no other reader.

TEST (`identities.py`): (5.2), (5.6), the radial gauge and the determinant in 5.8 agree with direct evaluation on examples.

**Not examined by a second reader:** the interval arithmetic itself (Lemma 3.1, Lemma 5.6, the sign change at $x_0$). The program uses its own interval type in double precision and assumes that the library functions $\sin,\cos,\exp,\mathrm{erf}$ are accurate to about $10^{-15}$ ($10^{-14}$ for erf). The estimate of $\mathrm{Im}\,v$ in 3.2 is in this group too.

**Not done:** no constant ($N,K,r_0,\mu_0,R_0$) was computed. No body with $\mu>0$ was computed for the new flows of E1 or for E2. No part of this text has a machine-checked proof.

**Points to check first:** Lemma 5.2(c), (d) near the interface; the claim in 5.7 that $\mathsf{Mo}_d$ contains data only and that $\mathsf{Mo}-\mathsf{Mo}_d$ is small; Lemma 5.4; in 3.1 the claim that B 7 to B 12 use nothing else about $\lambda$.

**Programs** in the folder `every_exterior`, each with its output:

| file | content | run |
|---|---|---|
| `dets.cpp` | Lemma 3.1; with the argument `cells` $r_1$, $x_0$ and Lemma 5.6 (interval arithmetic) | `c++ -O2 -ffp-contract=off -o dets dets.cpp && ./dets 8 60000 > dets.out && ./dets cells > cells_iv.out` |
| `cells.py`, `check.py` | leading flows; $D_m$ and (5.15) by another method | `python3 cells.py`, `python3 check.py` |
| `radial.py`, `identities.py` | radial free boundary problem; formulas of Section 5 | `python3 radial.py`, `python3 identities.py` |
| `two.py`, `body.py`, `run.py`, `last.py`, `phi.py` | Section 6 (needs numpy, scipy) | `python3 run.py main > main.out`, the same with `other`, `large`, `res`, `control`; then `last.py`, `phi.py` |

The outputs of `run.py` were not produced again after the programs were copied into this folder; the other outputs were.
