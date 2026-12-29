# Perfect-fluid bodies with exact Kerr exterior: an explicit range of compactness

This text proves an explicit bound on $M/R$ below which perfect-fluid bodies with rotation and meridional circulation and an exactly Kerr exterior exist, for $\frac12\le|a/M|\le1$. It has not been refereed by a journal. It is a supplement to `proof.md` in the folder above, "Weakly gravitating stiff perfect-fluid bodies with meridional circulation and an exact Kerr exterior", which is called the base text here.

The base text proves that for every $a/M\ne0$ there is a number $e_0>0$, depending on $a/M$, with the following property: for every $0<e<e_0$ there is a perfect-fluid body with rotation and meridional circulation, mass $M=e$, a radius $1+O(e)$ and an exactly Kerr exterior. It gives no value of $e_0$. Theorem 1 gives one for $\frac12\le a/M\le1$: there $e_0=10^{-100}$ can be taken. The reflection $\varphi\to-\varphi$ gives the same for $-1\le a/M\le-\frac12$. For all other $a/M\ne0$ no value of $e_0$ is known.

The number $10^{-100}$ comes from crude estimates and has no physical meaning by itself. It is not an estimate of the largest possible $M/R$, and it is far below the $M/R$ of any known body. (For the Sun $M/R$ is about $2\cdot10^{-6}$.)

**Theorem 1.** Let $\frac12\le a/M\le1$ and let $e$ be any number with
$$0<e\le e_\ast:=10^{-100}.$$
There are a set $\mathcal B\subset\mathbb R^3$, the image of the closed unit ball under a smooth diffeomorphism of $\mathbb R^3$ that commutes with the rotations about the axis, and a stationary, axisymmetric Lorentzian metric $g$ of class $C^1$ on $\mathbb R\times\mathbb R^3$ with the following properties.

1. Outside $\mathcal B$, $g$ is exactly the Kerr metric with mass $M=e$ and this $a/M$, in one Kerr-Schild chart. There is no horizon and no ring singularity outside $\mathcal B$.
2. On $\mathcal B$, $g$ is smooth up to the boundary from inside and solves $G_{ab}=8\pi T_{ab}$ for a perfect fluid with the law $p=\varepsilon-\varepsilon_s$, $\varepsilon_s=\frac{3e}{4\pi}(1-\frac{16}5e)$.
3. $\varepsilon\ge\varepsilon_s>0$ on $\mathcal B$, $p>0$ inside, $p=0$ on $\partial\mathcal B$.
4. The four-velocity is smooth on $\mathcal B$ up to the boundary and tangent to $\partial\mathcal B$. It has a rotational part and a meridional part, and neither vanishes identically.
5. In the Kerr-Schild chart $\partial\mathcal B$ lies between the coordinate spheres $|X|=1+e-10^{-80}e$ and $|X|=1+e+10^{-80}e$.

So $M/R=e/(1+e)$ up to a relative error $10^{-80}e$, if $R$ is the coordinate radius of any point of the surface. Multiplying $g$ by a constant gives every mass. *Example with numbers:* there is such a body with $a/M=\frac12$, $M=10^{-100}$ and $R=1+10^{-100}$ up to $10^{-180}$. The theorem states existence. It does not give the body by a closed formula.

*What the proof rests on.* Theorem 1 is proved with computer assistance, given the statements of the base text that Section 1 lists. An error in Sections 2 to 6 of the base text would therefore affect this text too. The computer part consists of a finite list of scalar inequalities (C1) to (C17) and the facts of Section 3, evaluated in ball arithmetic (`prof.py`, `consts.py`), and of exact polynomial identities (`exact.py`). No numerical star, no numerical inverse and no sampling enters. The estimates of Sections 4 to 10 are written out below. There is no machine-checked proof of them. The Lean proof of existence for $a=M$ (folder `lean` of the package) does not cover them, because it gives no value for the bound on $M$. No gap is known.

*Margin.* The computed conditions still hold at $e=10^{-92}$ (`check.out`), but there an error of 15 percent in the constant $C_S$ would spoil them. At $10^{-100}$ they hold also with $25C_M$ or with $100C_S$ in the place of $C_M$, $C_S$ (Section 12).

Labels: PROVED (argument here or in the base text), COMPUTED (ball arithmetic or exact arithmetic, a proven statement), TEST (check of a formula, not a part of the proof).

## 1. What is used, and the plan

*Base text* means `proof.md`. Its formulas, lemmas and sections are cited as [B 4.4], [B Lemma 4.1], [B Section 5]. Used are: the reduced equations and the matching theorem [B Sections 2, 3], the scaled problem [B Section 4], the explicit state $\Xi_0$ [B Section 5], the solvability with finitely many harmonics [B Lemmas 6.1, 6.2], formulas [B 13.1, 13.2]. Sections 7 to 12 of the base text are not used. Section 13 there is redone with numbers in Section 11 here. The law $p=\varepsilon-\varepsilon_s$ is the same as in the base text. Table 13 goes through the base text section by section.

*Plan.* The exact problem is solved as a power series in $\mu=e^{1/2}$ whose coefficients are finite sums of harmonics. Existence and uniqueness of the series are finite algebra (Lemma 2.3). The only analytic question is its radius of convergence. It is bounded from below by a Newton iteration in the truncated series ring. There every object exists by algebra, and only norms have to be estimated. The linear step is an a priori inequality with explicit constants (Theorem 8.1). It works in weighted $\ell^1$ algebras of Laurent series along a complex path that follows the critical curve of the stream function.

*Conventions.* $j=a/M\in[\frac12,1]$, $e=\mu^2$. $\zeta=z+i\varpi$; $\zeta$ and $\bar\zeta$ are treated as independent. $\rho=\zeta\bar\zeta$, $T=\zeta^{-2}$, $w=\bar\zeta/\zeta=\rho T$, $y=\varpi^2=-\frac14(\zeta-\bar\zeta)^2=-\frac T4(\rho-\frac1T)^2$. $V_F=\zeta\partial_\zeta F$, $\bar V_F=\bar\zeta\partial_{\bar\zeta}F$. In the variables $(\rho,T)$
$$\bar V=\rho\partial_\rho|_T,\qquad T\partial_T|_\rho=\tfrac12(\bar V-V).\tag{1.1}$$
$\mathrm{Lap}_n=\Delta+\frac{n-2}\varpi\partial_\varpi$, $n=2+2\nu$, $\nu\in\lbrace0,\frac12,1,\frac32\rbrace$. $F^\flat=\varpi^{-1}\partial_\varpi F$. With $D_F=(V_F-\bar V_F)/(w-1)$,
$$F^\flat=\tfrac2\rho(V_F+D_F),\quad \nabla F\cdot\nabla H=\tfrac2\rho(V_F\bar V_H+\bar V_FV_H),\quad \mathrm{Lap}_nF=4\partial_\rho|_TV_F+\tfrac{4\nu}\rho(V_F+D_F).\tag{1.2}$$
*Proof of (1.2).* $\partial_\varpi=i(\partial_\zeta-\partial_{\bar\zeta})$ and $\varpi=(\zeta-\bar\zeta)/2i$ give $F^\flat=2(\frac{V_F}\zeta-\frac{\bar V_F}{\bar\zeta})/(\bar\zeta-\zeta)=\frac2\rho\frac{wV_F-\bar V_F}{w-1}$. The second formula is $\nabla F\cdot\nabla H=2(\partial_\zeta F\partial_{\bar\zeta}H+\partial_{\bar\zeta}F\partial_\zeta H)$. Finally $\Delta F=4\partial_{\bar\zeta}(V_F/\zeta)=\frac4\rho\bar VV_F=4\partial_\rho|_TV_F$ and $\mathrm{Lap}_nF=\Delta F+2\nu F^\flat$. QED TEST T0.

$\lambda$ is the first positive zero of $j_2$, $A=5j/(2\lambda)$, $\mathsf t=\lambda^2/4$, $\Phi_b(x)=\sum_k(-x)^k/(k!(b)_k)$. $G(\rho)=1-\Phi_{5/2}(\mathsf t\rho)/\Phi_{5/2}(\mathsf t)=\sum G_k\rho^k$ is the function $G$ of [B Section 5]. $m(\rho)=\rho^2G(\rho)/M_\ast$, where $M_\ast=\max_{[0,1]}\rho^2G$ is attained at $\rho_\ast$. $\Lambda=AM_\ast/4$, $\rho_1=1.1$.

## 2. The problem in split variables

**2.1 Unknowns.** Fields are symmetric in $\zeta\leftrightarrow\bar\zeta$ and even. In the state $(\chi,\alpha,b,\kappa,u;X;L,B;\tau)$ of [B Section 4] write $\vartheta$ for the number $\tau$, because $\tau$ is needed below as a variable, and split
$$b=b_H+b^\ast,\quad\kappa=\mathrm{Re}\,h'+k,\quad u=\mathrm{Re}(\bar\zeta h)+v,\quad h(\zeta)=\zeta H(\zeta^2),\quad b_H=\frac{h(\zeta)-h(\bar\zeta)}{\zeta-\bar\zeta},$$
$$L(s)=\lambda s+sE(s),\qquad B(s)=\lambda^2As+\int_0^s\beta .$$
Here $\mathrm{Re}\,h'=\frac12(h'(\zeta)+h'(\bar\zeta))$, $\mathrm{Re}(\bar\zeta h)=\frac12\rho(H(\zeta^2)+H(\bar\zeta^2))$. The conditions $\chi=0$ and $b^\ast=0$ on $S$ are built into the class. On $S$: $\rho=1$, $w=T$, $\zeta^2=1/T$, $\bar\zeta^2=T$.

Put $B^\ast(T)=V_{b^\ast}|_S$. As $b^\ast=0$ on $S$, $V_{b^\ast}=\bar V_{b^\ast}$ there, so $B^\ast(1/T)=B^\ast(T)$. Define $\mathsf H$ by
$$(1-2T\partial_T)\mathsf H=(1-T)B^\ast,\qquad h^\ast(\zeta)=\zeta\,\mathsf H(\zeta^{-2}).\tag{2.1}$$
The factor $1-2k$ is never $0$. Comparing coefficients, $\mathsf H(1/T)=\mathsf H(T)/T$, that is $h^\ast(1/\zeta)=h^\ast(\zeta)$ (TEST E2). So $\mathrm{Im}\,h^\ast=0$ on $|\zeta|=1$, and $V$ of $(h^\ast(\zeta)-h^\ast(\bar\zeta))/(\zeta-\bar\zeta)$ is there $\zeta h^{\ast\prime}(\zeta)/(\zeta-\bar\zeta)=h^{\ast\prime}(\zeta)/(1-T)=B^\ast$. Hence $\mathrm{ph}[b]=h+h^\ast$ in the sense of [B 4.2], and
$$f=\zeta+e^2\big(\tfrac34\zeta+\tfrac14\zeta^{-1}+h+h^\ast\big)\tag{2.2}$$
has $\mathrm{Im}f=Y$, $\partial_r\mathrm{Im}f=\partial_rY$ on $S$. (2.1) is linear and is always satisfied exactly.

**2.2 Rows.** Interior rows (1)-(5) are $\mathcal F_1,\dots,\mathcal F_5$ of [B 4.4]. On $S$ the operator $V$ is used instead of $r\partial_r$:
$$\begin{aligned}&(S1)\ V_\chi-\tfrac12\mu X,\quad(S2)\ \alpha-A_K,\ V_\alpha-V(A_K),\quad(S3)\ e^{-3}(U-U_K\circ f),\quad(S3')\ e^{-3}V(U-U_K\circ f),\\&(S4)\ e^{-2}(k_{\rm metric}-k_K\circ f-\ln|f'|),\quad(S5)\ \mathcal F_{12},\qquad A_K=e^{-2}(\omega_K\circ f)/y .\end{aligned}$$
For a function $F$ near $S$, $2V_F=r\partial_rF-2T\partial_T(F|_S)$, since $V+\bar V=r\partial_r$ and (1.1). So the $V$ rows are combinations of the rows of [B 4.8], and both systems have the same solutions. 
*The rows without their second-order parts.* They are not new formulas. (1)-(5) are the five expressions [B 4.4], and (S2)-(S5) are the rows [B 4.8] with $V$ in the place of $r\partial_r$ and with the formula for $\mathcal F_{12}$ that follows [B 4.8]. In all of them the state [B 4.1] and the products [B 4.2] are inserted. In (1)-(5) the second-order parts $\mathrm{Lap}_5\chi$, $\mathrm{Lap}_5\alpha$, $\mathrm{Lap}_4b$, $2\mathrm{Lap}_2\kappa$, $\mathrm{Lap}_3u$ are split off. The Laplacians of the explicit polynomials stay in the rows: $\mathrm{Lap}_4\beta_1=6-6\rho$, $2\mathrm{Lap}_2\beta_1=6-8\rho$, $\mathrm{Lap}_3U_0=3$, $\mathrm{Lap}_3U_1=\frac{27}5-9\rho$. Then only first-order expressions $\nabla F\cdot\nabla K$, $F^\flat$, $r\partial_rF$ with $F,K\in\lbrace\chi,\alpha,b,u\rbrace$ and values are left. The substitutions on $S$ are those in the proof of Lemma 2.0(b). The same formulas, with $\pi$ cancelled, are written out as programs in `rows.py` (`interior`, `surface`, `pressure`, the last one for [B 13.1]).

**Lemma 2.0 (PROVED; (a) by exact computation, `exact.py`).** (a) `interior` gives $e^{k}$ times the lower-order part of the rows [B 4.4], $k=0,0,2,2,3$, and `pressure` is $\frac{2p}{\varepsilon_s}-e(1-\rho)$ with $p$ from [B 2.5]. (b) `surface` gives the rows (S2)-(S5).

*Proof.* (a) Take $e,\rho,y$, the values $\chi,\alpha,L_1,L',B',J_1,I_2$, all first-order expressions, and $U,k,F=\mathrm e^{2U},\mathrm e^{2k},\mathrm e^{2e},R,q,\hat\tau^{1/2},(3e/4\pi)^{1/2},\sigma_e^{1/2}$ as independent variables. Define $b,\kappa,u,\tau,B$ from them by [B 4.1]. Then both sides are Laurent polynomials with rational coefficients, and $\sigma_e=1-\frac{16}5e$ is the only relation needed. The program writes [B 4.4], [B 2.5] from the definitions [B 4.1, 4.2], subtracts, and finds the zero polynomial in all six cases. A changed coefficient gives a nonzero polynomial.

(b) On $S$ $\bar\zeta=1/\zeta$. Let $f_1=f(\zeta)/\zeta$, $f_2=f(\bar\zeta)/\bar\zeta$. $V$ acts on functions of $f(\zeta),f(\bar\zeta)$ through $f(\zeta)$ only, and $Vf(\zeta)=\zeta f'(\zeta)$. So $\mathcal R^2=f_1f_2$, $V\mathcal R^2=f'(\zeta)f_2$, $z_W^2=\frac14(f_1^2T^{-1}+2f_1f_2+Tf_2^2)$, $Vz_W^2=\frac12f'(\zeta)(f_1T^{-1}+f_2)$, $R=\frac{\mathrm{Im}f}\varpi=\frac{f_1-Tf_2}{1-T}$ and $VR=\frac{f'(\zeta)-R}{1-T}$. The program inserts these into [B 3.1], with $\omega_K=Y_W^2\Omega_K$ as in the proof of [B Lemma 4.2] and $Y_W^2/y=R^2$, and uses the product rule. $U|_S=-e+e^3u$, $V_U|_S=\frac e2+e^3V_u$ and $k|_S=e^2(\frac12+\kappa)$, since $U_0=-1$, $U_1=0$, $U_0'=\frac12$, $U_1'=0$, $\beta_1=\frac12$ at $\rho=1$ (derivatives in $\rho$). (S5) is the explicit formula for $\mathcal F_{12}$ in [B 4.2] with $\hat\tau/F=(1+e^3\tau)\mathrm e^{-2e^3u}$. QED

TEST E1-E4: at finite $e$ all rows agree with a separate numerical implementation of the definitions of the base text to $10^{-56}$; the controls (one changed term, or a relative change $10^{-3}$) are off by $10^{-9}$ or more.

**Lemma 2.1 (PROVED).** Each row is $e^{-k}\mathcal G$ with $\mathcal G$ holomorphic in $e$ and in the arguments, $k=0,0,2,2,3$ for (1)-(5) and $0,0,3,3,2,3$ for (S2), (S3), (S3$'$), (S4), (S5). With $L_1=L/s$ the leading parts (order $e^0$ of the rows) are
$$\begin{aligned}
&(1)\ \mathrm{Lap}_5\chi+\chi L_1L'(s)-B'(s),\quad(2)\ \mathrm{Lap}_5\alpha-12\chi L_1(s),\quad(3)\ \mathrm{Lap}_4b^\ast,\quad(4)\ 2\mathrm{Lap}_2k,\\
&(5)\ \mathrm{Lap}_3v-6k-12B(s)+r\partial_rb^\ast-g_0,\\
&(S2)\ \alpha+2j,\ V_\alpha-3j,\qquad(S3)\ v-\tfrac12(\mathsf H(T)+\mathsf H(\tfrac1T))-d_1(T),\\
&(S3')\ V_v-\tfrac12(1-T)B^\ast+\tfrac34(H(T)+H(\tfrac1T))+\tfrac34\mathsf H(T)+\tfrac14\mathsf H(\tfrac1T)-d_2(T),\\
&(S4)\ k-2yB^\ast,\qquad(S5)\ \vartheta-2u-yX^2,
\end{aligned}$$
with $g_0$ of [B 4.5] and, with $z^2=\frac12+\frac14(T+\frac1T)$,
$$d_1=\tfrac23-\tfrac{j^2}2+\tfrac32j^2z^2,\qquad d_2=-\tfrac14-\tfrac34j^2(3z^2-1)-\tfrac38j^2(T-\tfrac1T).$$

*Proof.* [B Lemmas 4.1, 4.2] give the leading parts in $b,\kappa,u$. $\mathrm{Lap}_4b_H=0$, $\mathrm{Lap}_2\mathrm{Re}\,h'=0$, and [B 5.1] is $\mathrm{Lap}_3\mathrm{Re}(\bar\zeta h)=6\mathrm{Re}\,h'-r\partial_rb_H$. On $S$: $\mathrm{Re}(\bar\zeta\,\mathrm{ph})=\frac12(H(\frac1T)+H(T)+\mathsf H(T)+\mathsf H(\frac1T))$; $V\mathrm{Re}(\bar\zeta h)=\frac12h'(\zeta)+\frac12H(T)$; $V$ of $|f|^{-1}$ gives the terms $\frac34,\frac14$; $\mathrm{Re\,ph}'-\mathrm{Re}\,h'=\frac12[(1-T)+(1-\frac1T)]B^\ast=2yB^\ast$. QED

*Second proof, by exact computation (`exact.py`).* The rows of `rows.py` are expanded in $e$ with all arguments and $j$ as symbols. All coefficients below order $k$ vanish and the coefficient of order $k$ is the leading part, as Laurent polynomials. A changed coefficient is detected. For `pressure` the orders $e^0,e^1$ vanish. TEST X0-X2 repeats this at random rational arguments with separate code for the series.

**Lemma 2.2 (PROVED, [B Theorem 5.2]).** $\Xi_0$: $\chi_0=AG$, $E=\beta=0$, $\alpha_0=12\lambda A[\frac{\rho-1}{10}-\frac{G}{\lambda^2}]-2j$, $b^\ast=\mathsf H=k=0$, $H_0(q)=h_{01}+h_{03}q$, $\mathrm{Lap}_3v_0=12\lambda^2A^2yG+g_0$, $v_0|_S=\frac23-\frac{j^2}2+\frac32j^2z^2$, $X_0^2=A^2(\frac{144\lambda^2}{175}-16)$, $\vartheta_0=2u_0(\text{pole})$ annihilates all leading parts, and (S1) at $\mu=0$. Here $h_{03}=\frac14(X_0^2-3j^2)$ and $h_{01}=\frac13h_{03}-\frac13(10j^2-\frac{27}{15}-\frac{117}{25}+\frac{181}{70}+\frac12)$. TEST T3.

**2.3 The formal solution.** Let $\mathcal A$ be the class: fields $\sum_m g_m(\rho)c_m$ (finite sums, $g_m$ entire), $c_0=1$, $c_m=\zeta^{2m}+\bar\zeta^{2m}$; $E,\beta,H$ polynomials; $X$ and data on $S$ Laurent polynomials in $T$ with the symmetry $T\to1/T$; $\chi=b^\ast=0$ on $S$. For $N'\ge1$ let $\mathcal K=\mathbb R[\mu]/(\mu^{N'})$.

**Lemma 2.3 (PROVED).** Let $\Xi\in\mathcal A\otimes\mathcal K$, $\Xi\equiv\Xi_0$ mod $\mu$. For data $g$ that have the form of a residual (interior data in $\mathcal A$, symmetric data on $S$, and $V$ rows compatible with the Dirichlet rows as in 2.2) the equation $D\mathcal F(\Xi)\,d=g$ has exactly one solution $d\in\mathcal A\otimes\mathcal K$. The problem $\mathcal F(\Xi)=0$ mod $\mu^{N'}$ has exactly one solution $\equiv\Xi_0$ mod $\mu$.

*Proof.* In terms of the rows of [B 4.8] with $r\partial_r$ the data are arbitrary. Let $\mathsf P_0$ be the linearisation of the leading parts at $\Xi_0$. $\mathsf P_0d=g$ is solved in this order. $(\chi,\alpha,E,\beta)$: [B Lemma 6.2] with $L_\ast=sE$, $B_\ast'=\beta$; the solution is unique, because the systems [B 6.3] are regular and [B Lemma 6.1] gives uniqueness. $b^\ast$: Dirichlet problem. $\mathsf H$: (2.1). $k$, $v$: Dirichlet problems. $H$: the radial row for $u$ becomes $\frac34(H(T)+H(1/T))=$ a known symmetric Laurent polynomial, which determines $H$. $\vartheta$: (S5) at $T=1$, where $y=0$. $X$: $2yX_0X'$ is a symmetric Laurent polynomial that vanishes at $T=1$. It is a polynomial in $T+\frac1T$ that vanishes at $2$, so it is divisible by $T+\frac1T-2=-4y$. The coefficients stay entire: with entire right side the radial equations $4(\rho g''+(2m+1+\nu)g')+\Lambda_1g=q$ (see (4.4)) have an entire solution by recursion, and the bounded homogeneous solutions are entire and not $0$ at $\rho=1$. So $\mathsf P_0$ is bijective. $D\mathcal F(\Xi)=\mathsf P_0+\mu\mathsf P_1$ and $\mu$ is nilpotent, so $D\mathcal F(\Xi)$ is bijective (finite Neumann series; $\mu\mathsf P_1d$ is again a datum of the same form). For the nonlinear problem: the residual at $\Xi_0$ is $O(\mu)$, and Newton's iteration doubles the order each time, so it stops after finitely many steps. If two solutions differ first at order $\mu^i$, that coefficient of the difference is in the kernel of $\mathsf P_0$. QED

By uniqueness the coefficients do not depend on $N'$. All norms below are finite on $\mathcal A\otimes\mathcal K$, because sums over harmonics are finite and the $g_m$ are entire. Constants never depend on $N'$. The paths of Section 5 may depend on $N'$; only the final bounds in norms without a path are compared for different $N'$ (Section 11.1).

## 3. Facts on the profile (COMPUTED, `prof.py`)

$\lambda=5.7634591968945\ldots$, $\mathsf t=8.30436\ldots$, $\rho_\ast=0.432375\ldots$, $M_\ast=0.476009\ldots$, $G(0)=12.6048\ldots$, $G(\rho_\ast)=2.54621\ldots$. (On $[5.7,5.8]$ $x^3j_2$ is strictly monotone, because $(x^3j_2)'=x^3j_1<0$ there; on $(0,5.7]$ $j_2>0$ is verified. So the zero found is the first one.) The series of $G,G',G''$ are summed up to $k=69$, and the rest is enclosed by a ball of radius $10^{-120}$, proven for $|\rho|\le1.25$.

- (P1) $m(x)\le1-3(x-\rho_\ast)^2$ on $[0,1]$.
- (P2) $J_n:=\int_0^1x^{3/2}m^n\ge j_0(n+1)^{-1/2}$, $I_n:=\int_0^1x^{3/2}Gm^n\ge i_0(n+1)^{-1/2}$ for $n\ge0$, $j_0=0.0263$, $i_0=0.0502$. (Restrict to $|x-\rho_\ast|\le0.06(n+1)^{-1/2}$, use $m\ge1-c(x-\rho_\ast)^2$ with $c=\frac12\max|m''|$ on $|x-\rho_\ast|\le0.06$, Bernoulli's inequality, and that $G$ decreases.)
- (P3) $\varphi_n(\rho):=\Phi_{2n+5/2}(\mathsf t\rho)$ has $\varphi_0(1)=-0.08617\ldots$ and $\varphi_n(1)\ge0.0907$ for all $n\ge1$. (For $n\ge8$ the series alternates with decreasing terms, so $\varphi_n(1)\ge1-\mathsf t/18.5$.)
- (P4) $\gamma_0:=-\rho_\ast^2m''(\rho_\ast)=3.18042\ldots$, and $|m(\rho_\ast\mathrm e^\ell)-1|\le0.1051$ for complex $|\ell|\le0.2$.
- (P5) the sums $\sum|G_k|(k+a)^p\rho_1^{k+a}$ that occur below; $C_G=\sum|G_k|\rho_1^k\le168.8$, $C_{G'}=\sum k|G_k|\rho_1^k\le355.9$.

**Lemma 3.1 (PROVED).** $|\varphi_n|\le1$ and $|\varphi_n'|\le\mathsf t/(2n+\frac52)$ on $[0,1]$. Let $a_1,a_2$ be the means of $\varphi_n$ on $[0,1]$ with the weights $x^{3/2}Gm^n$ and $x^{3/2}m^n$, and $\mathsf D_n=(n+2)a_1-(n+1)a_2$. Then $\mathsf D_n\ge c_D:=0.0907$ for all $n\ge0$, and $a_2=0$ for $n=0$.

*Proof.* $\Phi_{l+3/2}(x^2/4)$ is $j_l(x)$ divided by the leading term of its series, a mean of $\cos(x\xi)$ against a probability measure, so $|\Phi|\le1$. $\varphi_n'=-\frac{\mathsf t}{2n+5/2}\Phi_{2n+7/2}(\mathsf t\rho)$. For $n\ge1$ $\Phi_{2n+7/2}>0$ on $[0,\mathsf t]$, as $j_l>0$ on $(0,\lambda]$ for $l\ge3$ [B Section 5]. So $\varphi_n$ decreases, and so does $G$. The two weights differ by the factor $G$, hence $a_1\ge a_2$ (Chebyshev) and $\mathsf D_n=a_1+(n+1)(a_1-a_2)\ge a_1\ge\varphi_n(1)$. For $n=0$, $4(x^{5/2}\varphi_0')'=-\lambda^2x^{3/2}\varphi_0$ and $\varphi_0'(1)=0$ (a multiple of $j_2(\lambda)$) give $\int x^{3/2}\varphi_0=0$, so $a_2=0$. Multiplying by $x\varphi_0'$ and integrating gives $\int_0^1x^{3/2}\varphi_0^2=\varphi_0(1)^2$. With $G=1-\varphi_0/\varphi_0(1)$ and $I_0=\frac25$, $a_1=-\frac52\varphi_0(1)$ and $\mathsf D_0=-5\varphi_0(1)>0.43$. QED

## 4. Rings, path rules, basic estimates

**4.1 Parameters.** For all $j\in[\frac12,1]$:
$$R_0=2\cdot10^{17},\ \rho_b=0.005,\ Z=4\rho_b^2R_0,\ r_0=10^{-18},\ r_A=10^{-4},\ \epsilon_p=c_\kappa=\frac{10^4}{R_0},\ \mathsf l=\ln\frac1{\rho_b},\ c_0=\frac\Lambda5 .$$
Weights: $h_\chi=1$, $h_\alpha=10^4$, $h_b=2\cdot10^{21}$ (for $b$, $\kappa$, $H$), $h_B=3\cdot10^{20}$, $h_u=3\cdot10^{21}$ (for $u$, $\vartheta$), $h_X=3\cdot10^5$, $h_{B^\ast}=10$, $h_{\mathsf H}=10^{10}$, $w_5=10^{26}$. The weights only balance the final constants.

**4.2 Rings.** $\mathcal K$ has the norm $\sum|c_k|\nu_0^k$ with $\nu_0=10^{-50}$; $e$ has norm $e_0=\nu_0^2$. For $0\le\sigma\le\frac12$ put $R_\sigma=R_0(1-\sigma)$, $r_\sigma=\frac{R_0}{16}(1+\sigma)$, $\omega_i=R_\sigma^i$ ($i\ge0$), $\omega_i=r_\sigma^i$ ($i<0$). $\mathcal W^\sigma_a$ is the space of Laurent series $\sum f_i\tau^i$ over $\mathcal K$ with $|f|_a=\sum\omega_i(1+|i|)^a|f_i|<\infty$, $0\le a\le\frac52$. Since $r_\sigma\le R_\sigma$ and $1+|i+k|\le(1+|i|)(1+|k|)$, it is a Banach algebra. The norm decreases in $\sigma$. *Tube ring* of radius $\varkappa$: formal power series in two more variables $A_1,A_2$ with coefficients in $\mathcal W^\sigma_a$, norm $\sum\varkappa^{i+k}|c_{ik}|_a$. A dot is $\tau\partial_\tau$, and $\dot A_1=\dot A_2=0$.

$\mathcal P$: series in $\zeta,\bar\zeta$ with only monomials $\zeta^a\bar\zeta^b$, $a-b$ even, where $\zeta^a\bar\zeta^b$ has the weight $\rho_1^{\min(a,b)}Z^{|a-b|/2}$. As $\rho_1\le Z$ this is submultiplicative. $\lVert\cdot\rVert$ without index is this norm (*core norm*). For $F=\sum g_mc_m$, $\lVert F\rVert=\sum\lVert g_m\rVert\lVert c_m\rVert$ with $\lVert g\rVert=\sum|g^{(i)}|\rho_1^i$, $\lVert c_m\rVert=2Z^m$ ($m\ge1$), $\lVert c_0\rVert=1$.

For functions of $x\in[\rho_b,1]$ with values in a ring: $|f|_{\infty,a}$ is the weighted sum over all coefficients of $\sup_x$, $|f|_{1,a}$ the weighted sum of $\int dx$. Always $|f|_{1,a}\le\sup_x|f(x)|_a\le|f|_{\infty,a}$ and $|fg|_{1,a}\le\sup_x|f(x)|_a\,|g|_{1,a}$. The second and the third of these norms differ: in $\sup_x|f(x)|_a$ the supremum is taken after the sum. Bounds at each fixed $x$, such as (5.2), give only $\sup_x|\cdot|_a$.

**4.3 Path.** $\eta(x)=\ln(x/\rho_b)/\ln(\rho_\ast/\rho_b)$ on $[\rho_b,\rho_\ast]$, $\eta=\ln x/\ln\rho_\ast$ on $[\rho_\ast,1]$. So $\eta(\rho_b)=\eta(1)=0$, $\eta(\rho_\ast)=1$, and $c:=x\eta'$ is constant on each side with $|c|\le1.2$. A *path* is a pair $P=(\ell,g)$ of ring elements with
$$|\ell|_{5/2},|g|_{5/2}\le\epsilon_p\quad(\text{so }|\dot\ell|_{3/2},|\dot g|_{3/2}\le\epsilon_p);\qquad\rho=r(x,\tau)=x\,\mathrm e^{\eta(x)\ell(\tau)},\quad T=\tau\,\mathrm e^{g(\tau)}.\tag{4.1}$$
$\hat F(x,\tau)$ is $F$ on the path. On the *tube* of a path, $(\ell,g)$ is replaced by $(\ell+A_1,g+A_2)$.

**Lemma 4.1 (PROVED).** With $\kappa_1=c\ell-2\eta\dot\ell-\dot g$, $\mathsf J=\mathrm e^{(\nu+1)\eta\ell}(1+c\ell)$, $\tilde V=\mathrm e^{\nu\eta\ell}\hat V_F$:
$$x\partial_x\hat F-2\dot{\hat F}=\hat V_F+\kappa_1\hat{\bar V}_F+\dot g\hat V_F,\qquad(1+\dot g+2\eta\dot\ell)\hat{\bar V}_F=2\dot{\hat F}+(1+\dot g)\hat V_F,\tag{4.2}$$
$$\partial_x(x^\nu\tilde V)=\tfrac14x^\nu\mathsf J\,\big(\mathrm{Lap}_nF-\tfrac{4\nu}\rho D_F\big)^\wedge.\tag{4.3}$$

*Proof.* $x\partial_xr=(1+c\ell)r$, so $x\partial_x\hat F=(1+c\ell)\hat{\bar V}_F$. By (1.1) $\dot{\hat F}=\eta\dot\ell\hat{\bar V}_F+\frac12(1+\dot g)(\hat{\bar V}_F-\hat V_F)$. This is (4.2). (4.3) is $\partial_x(r^\nu\hat V_F)=r^\nu\partial_xr(\partial_\rho V_F+\frac\nu\rho V_F)^\wedge$ with (1.2) and $r^\nu\partial_xr=x^\nu\mathsf J$. QED TEST T1.

Small numbers, for (4.1) and weights $\le\frac52$, under (C2): $|T|\le T_5=1.001\cdot4\sqrt2R_0$, $|T|_{3/2}\le T_3=1.001\cdot2\sqrt2R_0$, $|T^{-1}|\le t_5=1.001\cdot64\sqrt2/R_0$, $|r|\le1.001$, $|r^{-1}|\le1.001/x$, $|(\hat w-1)^{-1}|\le1.02t_5/x\le e_w=1.02t_5/\rho_b$, $|y|\le\mathsf Y=\frac12(1.01T_5+\rho_1)$, and in weight $\frac32$ $|\mathsf J-1|,|\kappa_1|\le5\epsilon_p$, $|\mathrm e^{\pm\nu\eta\ell}-1|\le1.6\epsilon_p$. Also $\lVert y\rVert\le\frac12(Z+\rho_1)\le\mathsf Y$.

**Lemma 4.2 (path estimate, PROVED).** Let $a\in\lbrace0,\frac12,\frac32\rbrace$, $\mathrm{Lap}_nF=S$, and let $Q=|\hat V_F(\rho_b)|_a+|\hat F(\rho_b)|_a+|\hat F(1)|_a+|\hat S|_{1,a}$. Then
$$|\hat V_F|_{\infty,a}\le1.1Q,\qquad|\hat F|_{\infty,a},\ |\hat F|_{1,a+1}\le c_NQ,\qquad|\hat{\bar V}_F|_{1,a}\le c_VQ,\qquad c_N=1.13\,\mathsf l+1.1,\quad c_V=2.32\,\mathsf l+3.5 .$$
The same holds in the tube ring.

*Proof.* Let $\mathbf v=|\hat V|_{\infty,a}$, $\mathbf b=|\hat{\bar V}|_{1,a}$. $|\frac{4\nu}r\hat D|_{1,a}\le e_D(\mathbf v+\mathbf b)$ with $e_D=6.1e_w/\rho_b$. Integrate (4.3) from $\rho_b$, coefficient by coefficient; $(t/x)^\nu\le1$ for $t\le x$ and $\eta(\rho_b)=0$: $\mathbf v\le1.001\,(|\hat V(\rho_b)|_a+|\hat S|_{1,a})+0.26\,e_D(\mathbf v+\mathbf b)$. Let $q$ be the right side of (4.2a). $\int|q|_a\frac{dx}x\le1.001\,\mathsf l\,\mathbf v+\frac{5\epsilon_p}{\rho_b}\mathbf b$. The coefficient of $\tau^i$ satisfies $x\hat F_i'-2i\hat F_i=q_i$. For $i\ge0$ integrate from $1$ with the kernel $(x/t)^{2i}\le1$, $t\ge x$; for $i<0$ from $\rho_b$ with $(t/x)^{2|i|}\le1$. This gives the sup bound $|\hat F(1)|_a+|\hat F(\rho_b)|_a+\int|q|_a\frac{dx}x$. For $i\ne0$, exchanging the integrations, $\int_{\rho_b}^1|\hat F_i|\frac{dx}x\le\frac1{2|i|}(\ldots)$, and $1+|i|\le2|i|$; for $i=0$ use the sup bound. So the same number bounds $|\hat F|_{1,a+1}$. By (4.2b) $\mathbf b\le1.001(2|\hat F|_{1,a+1}+1.001\mathbf v)$. Insert, with (C2) $\mathbf v\le1.1Q$, then $|\hat F|\le(1+1.102\,\mathsf l+0.01)Q$ and $\mathbf b\le1.01(2(1.102\,\mathsf l+1.01)+1.11)Q$. All numbers are finite, so the absorption is legitimate. Only ring operations were used, so the tube ring is allowed. QED

**Lemma 4.3 (core, PROVED).** For $F=\sum g_mc_m$
$$\mathrm{Lap}_nF=\sum_m\Big[4(\rho g_m''+(2m+1+\nu)g_m')-8\nu\sum_{k>m}k\rho^{k-1-m}g_k\Big]c_m .\tag{4.4}$$
Let $\mathrm{Lap}_nF=S$, $F|_S=f_0+\sum_{m\ge1}f_m(T^m+T^{-m})$, $\lVert f\rVert'=|f_0|+2\sum_{m\ge1}(1+m)|f_m|Z^m$. Then $\lVert F\rVert,\lVert V_F\rVert,\lVert\bar V_F\rVert\le1.1(\lVert f\rVert'+\lVert S\rVert)$.

*Proof.* (4.4): by (1.2) the part with $V_F$ is direct. At fixed $\rho$ the coefficient of $w^{\pm k}$ in $F$ is $\rho^kg_k$, $V-\bar V=-2w\partial_w$, and $(w^k-w^{-k})/(w-1)=\sum_{i=-k}^{k-1}w^i$, so the coefficient of $w^m$, $m\ge0$, in $D_F$ is $-2\sum_{k>m}k\rho^kg_k$; compare the coefficients of $\bar\zeta^{2m}=\rho^mw^m$. (TEST T2.) $V(g_mc_m)=\rho g_m'c_m+2mg_m\zeta^{2m}$ and the mirror image give $\lVert V_F\rVert,\lVert\bar V_F\rVert\le\sum(\lVert\rho g_m'\rVert+m\lVert g_m\rVert)\lVert c_m\rVert$. The solution of $4(\rho g''+(2m+1+\nu)g')=\rho^i$, $g(1)=0$, is $\frac{\rho^{i+1}-1}{4(i+1)(2m+i+1+\nu)}$. So a source $S'$ contributes at most $0.54\lVert S'\rVert$ to each norm and to $\sum m\lVert g_m\rVert\lVert c_m\rVert$, and $f$ contributes at most $\lVert f\rVert'$. The coupling terms have norm $\le\frac{12}{Z-\rho_1}\sum k\lVert g_k\rVert\lVert c_k\rVert$, because $\sum_{m<k}\rho_1^{k-1-m}\lVert c_m\rVert\le2Z^{k-1}/(1-\rho_1/Z)$. With $Z>10^6$ they are absorbed. QED

**Lemma 4.4 (change of $\tau$, passage at $\rho_b$, PROVED).** Let $|g|_{3/2}\le\epsilon_p$ in $\mathcal W^\sigma$. (a) For a Laurent polynomial $f(T)=\sum f_mT^m$, $\sum_{m\ge0}|f_m|(\frac{R_0}4)^m+\sum_{m<0}|f_m|(\frac{R_0}7)^m\le|f(\tau\mathrm e^g)|_0$. In particular, for symmetric $f$, $\lVert f\rVert'\le|\hat f|_0$ and $|f(1)|\le\lVert f\rVert'\le|\hat f|_0$. (b) For $F\in\mathcal P$ the value at $\rho=\rho_b$, $T=\tau\mathrm e^g$ has $|\hat F(\rho_b)|_a\le\lVert F\rVert$ for $a\le\frac32$. The coefficients of $\hat F(\rho_b)$ in $\tau$ and those of $F(\rho_b,\cdot)$ in $T$, both with weights $\omega_i(1+|i|)^a$, differ by at most $\epsilon_p\lVert F\rVert$ in sum. For $0<\rho\le\rho_b$, $\sum_i\omega_i(1+|i|)^a|F_i(\rho)|\le\lVert F\rVert$, where $F_i(\rho)$ is the coefficient of $T^i$. (c) The part of $|\hat F(\rho_b)|_a$ with $i<0$ is $\le2\epsilon_p\lVert F\rVert$. All this holds in the tube ring too.

*Proof.* (a) Let $\mathcal W'$ be the ring with radii $\frac{R_0}4,\frac{R_0}7$ and weight $0$. Look for $\tilde g\in\mathcal W'$, $|\tilde g|\le2\epsilon_p$, with $\tilde g(T)=-g(T\mathrm e^{\tilde g(T)})$. As $\frac{R_0}4\mathrm e^{2\epsilon_p}\le R_\sigma$ and $\frac{R_0}7\mathrm e^{-2\epsilon_p}\ge r_\sigma$ (note $r_\sigma\le0.094R_0$), the right side has norm $\le|g|_0$, and it is a contraction since $i(\frac{0.094}{0.142})^i\le1$ and $i2^{-i}\le1$. Then $f(T)=\hat f(T\mathrm e^{\tilde g(T)})$ has $\mathcal W'$ norm $\le|\hat f|_0$. The consequences use $2(1+m)Z^m\le(R_0/4)^m$, which holds as $Z=10^{-4}R_0$, and $f_{-m}=f_m$. (b) $\zeta^a\bar\zeta^b=\rho^bT^{(b-a)/2}$. For $n=(b-a)/2>0$ the value at $\rho\le\rho_b$ has weighted size $\le\rho_1^a(\rho_b^2R_0)^n(1+n)^{3/2}=\rho_1^aZ^n4^{-n}(1+n)^{3/2}$, and $4^{-n}(1+n)^{3/2}\le0.71$. For $n<0$ it is at most $\rho_1^bZ^{|n|}\cdot(\frac{16}{R_0Z})^{|n|}(1+|n|)^{3/2}\le10^{-20}\rho_1^bZ^{|n|}$. Replacing $T^n$ by $\tau^n\mathrm e^{ng}$ changes this by the factor $\mathrm e^{ng}$, and the difference is $\le1.01n\epsilon_p4^{-n}(1+n)^{3/2}\mathrm e^{n\epsilon_p}\le\epsilon_p$ relative to $\rho_1^aZ^n$. (c) In $T$ only the monomials with $n<0$ contribute, and they are $\le10^{-20}\lVert F\rVert\le\epsilon_p\lVert F\rVert$. The change from $T$ to $\tau$ costs $\epsilon_p\lVert F\rVert$ by (b). QED

**Lemma 4.5 (one field, PROVED).** Let $\mathrm{Lap}_nF=S$, $a\in\lbrace0,\frac12,\frac32\rbrace$, and $f=|\hat F(1)|_a$, $\mathsf S=|\hat S|_{1,a}+\lVert S\rVert$. Then the core norms of $F,V_F,\bar V_F$ are $\le1.1(f+\mathsf S)$, $|\hat V_F|_{\infty,a}\le3.6(f+\mathsf S)$, $|\hat F|_{\infty,a},|\hat F|_{1,a+1}\le3.2c_N(f+\mathsf S)$, $|\hat{\bar V}_F|_{1,a}\le3.2c_V(f+\mathsf S)$.

*Proof.* Lemmas 4.3, 4.4: $Q\le2\cdot1.1(f+\mathsf S)+f+\mathsf S=3.2(f+\mathsf S)$. QED

If the core norm and the path norm of $S$ are both $\le1$, then $\mathsf S\le2$.

## 5. The adapted path

For a state let $s=y\chi$ and $N(\rho,T):=-\frac s{\Lambda T}=\frac{(\rho-1/T)^2\chi}{AM_\ast}$. A path is *adapted* to the state if at $x=\rho_\ast$, that is at $\rho=\rho_\ast\mathrm e^\ell$, $T=\tau\mathrm e^g$,
$$\bar V_N=0\quad\text{and}\quad s=-\Lambda\tau.\tag{5.1}$$
The states that occur are $\Xi_n=\Xi_0+\sum_{i<n}d_i$. Put $\delta_n=2^{-n-2}$, $\sigma_0=0$, $\sigma_{n+1}=\sigma_n+\delta_n<\frac12$, $\kappa_n=c_\kappa\delta_n$. $\mathcal T_n$ is the tube ring of radius $\kappa_n$.

**Lemma 5.1 (PROVED).** Suppose that for each $i<n$ the functions $F\in\lbrace d_{i,\chi},\bar V_{d_{i,\chi}},\bar V\bar V_{d_{i,\chi}}\rbrace$ on the tube of $P_i$ satisfy $\sup_x|F|_{5/2}\le D_i$ in $\mathcal T_i$ at level $\sigma_{i+1}$, with $D_i\le r_A\kappa_i2^{-i-1}$ and $\sum D_i\le r_0$. Then there are paths $P_i$ in $\mathcal W^{\sigma_i}_{5/2}$, $i\le n$, adapted to $\Xi_i$, with $|P_0|\le500/R_0$, $|P_{i+1}-P_i|\le2c_AD_i$, $|P_n-P_i|\le\kappa_i/8$, where $c_A=1.02/(AG(\rho_\ast))$. The tube of $P_n$ of radius $\kappa_n$ consists of paths in the sense of (4.1) and lies in the tube of $P_i$ of radius $\kappa_i$. With $\hat m:=-\hat s_n/(\Lambda\tau)$ on $P_n$,
$$|\hat m(x)-m(x)|_{3/2}\le\epsilon_3(x-\rho_\ast)^2,\qquad\text{so }|\hat m(x)|_{3/2}\le1-(3-\epsilon_3)(x-\rho_\ast)^2\le1 .\tag{5.2}$$
On the tube of $P_n$, $|\hat m|_{3/2}\le1+\frac{\delta_n}{16}$.

*Proof.* *Equations.* Write $\chi_n=AG+D$, $\psi(\ell)=\ln m(\rho_\ast\mathrm e^\ell)$. At $x=\rho_\ast$ (5.1) reads
$$\partial_\ell\Upsilon=0,\quad\Upsilon=0,\qquad\Upsilon:=g+\psi(\ell)+2\ln(1-\tfrac1w)+\ln\big(1+\tfrac D{AG}\big),$$
because $s=-\Lambda TN$ and $\partial_\ell$ at fixed $T$ is $\bar V$. As $\psi''(0)=-\gamma_0$, this is the fixed point equation
$$\ell=\gamma_0^{-1}\big[\psi'(\ell)+\gamma_0\ell+\tfrac2{w-1}+\partial_\ell\ln(1+\tfrac D{AG})\big],\qquad g=-\psi(\ell)-2\ln(1-\tfrac1w)-\ln(1+\tfrac D{AG}).\tag{5.3}$$
By (P4) $|\psi|\le0.112$ for $|\ell|\le0.2$, so the coefficients of $\psi$ are $\le0.112\cdot5^k$, and $|\psi'(\ell)+\gamma_0\ell|\le45|\ell|^2$, with Lipschitz constant $\le100|\ell|$, for ring elements with $|\ell|\le0.01$.

*$P_0$.* For $D=0$ the right side of (5.3) maps the ball of radius $500/R_0$ into itself by (C3), and it is a contraction by (C4).

*Step.* Let $P_n$ be given. In the ball $|p-P_n|\le\kappa_n/8$ the point $p$ is $P_i+(A_1,A_2)$ with $|A|\le\frac38\kappa_i$, $i\le n$. A power series in $A$ with $\mathcal T_i$ norm $D_i$ has in this ball the Lipschitz constant $\le\frac{D_i}{\kappa_i}\sup_kk(\frac38)^{k-1}\le D_i/\kappa_i\le r_A2^{-i-1}$. So $D$, $\bar V_D$ and $D+d_{n,\chi}$ have Lipschitz constants $\le r_A$ and size $\le r_0\le r_A$. As $\rho G'/G=-2$ and $\rho\partial_\rho(\rho G'/G)=-\gamma_0$ at $\rho_\ast$, both stay below $4$ in modulus near $\rho_\ast$. So $D/(AG)$ has the Lipschitz constant $\le6c_Ar_A$ and its $\partial_\ell$ derivative $\le36c_Ar_A$. The right side of (5.3) with $D+d_{n,\chi}$ then has a Lipschitz constant $\le100\epsilon_p+2000/R_0+60c_Ar_A\le\frac14$ (C4). It moves $P_n$ by at most $1.2c_AD_n$. So there is a fixed point with $|P_{n+1}-P_n|\le2c_AD_n\le\frac18\kappa_n$. Then $|P_n-P_i|\le2c_Ar_A\sum_{k\ge i}\kappa_k2^{-k-1}\le\frac43c_Ar_A\kappa_i\le\frac18\kappa_i$ by (C5), and $500/R_0+\frac18\kappa_0+\kappa_0\le\epsilon_p$ by (C3). Since $\frac18\kappa_i+\kappa_n\le\frac58\kappa_i$ for $i<n$, the tubes are nested.

*(5.2).* Along the path at fixed $\tau$, $\partial_{\ln x}=(1+c\ell)\bar V$ on each side of $\rho_\ast$. By (5.1) $\hat m-m$ and its $\ln x$ derivative vanish at $\rho_\ast$ from both sides. $\partial_{\ln x}^2\hat m=\mathrm e^g(1+c\ell)^2(\bar V\bar VN)^\wedge$. For the part of $N$ with $AG$, which is $M_\ast^{-1}(\rho^2G-2\rho G/T+G/T^2)$, compare the power series in $\rho$ at $r$ and at $x$. The part with $D$ is bounded by $10r_0/(AM_\ast)$, since each $d_i$ is evaluated inside its own tube and $\sum D_i\le r_0$. Together $|\partial^2_{\ln x}(\hat m-m)|_{3/2}\le\epsilon_2:=1.02(K_3\epsilon_p+4K_2\epsilon_p+3t_5K_1)+\frac{10r_0}{AM_\ast}$ with $K_p=M_\ast^{-1}\sum|G_k|(k+2)^p\rho_1^{k+2}$ for $p=2,3$ and $K_1=M_\ast^{-1}\sum|G_k|(k+1)^2\rho_1^{k+1}$. So $|\hat m-m|\le\frac12\ln^2(x/\rho_\ast)\,\epsilon_2$, and $\ln^2(x/\rho_\ast)\le c_{\ln}(x-\rho_\ast)^2$ on $[\rho_b,1]$ with $c_{\ln}=\max\lbrace\rho_\ast^{-2},(\ln(\rho_\ast/\rho_b)/(\rho_\ast-\rho_b))^2\rbrace$. $\epsilon_3:=\frac12c_{\ln}\epsilon_2\le0.1$ is (C6). Then use (P1).

*Tube.* Going from $P_n$ to the tube changes $\hat m$ by at most $\kappa_nC_N$, $C_N=4.8M_\ast^{-1}\sum|G_k|(k+3)\rho_1^{k+2}+3r_A/(AM_\ast)$: for the explicit part expand in $A_1,A_2$; for $d_i$ the total shift is $\le\frac34\kappa_i$ and $\sup_kk(\frac34)^{k-1}\le1.7$. (C7) is $c_\kappa(C_N+1)\le\frac1{16}$. QED

The factor $n$ in the proof of Lemma 5.2 is paid by $(x-\rho_\ast)^2$. This is the reason for the adapted path.

**Lemma 5.2 (composition, PROVED).** Let $f(s)=\sum f_n(-s/\Lambda)^n$. On an adapted path at level $\sigma$, for $0\le a\le\frac32$,
$$|f(\hat s)|_{1,a}\le1.8\sum|f_n|R_\sigma^n(1+n)^{a-1/2},\qquad\Big|f(\hat s)-\sum f_n\tau^nm(x)^n\Big|_{1,a}\le1.1\,\epsilon_3\sum|f_n|R_\sigma^n(1+n)^{a-1/2}.$$
In the core $\lVert s/\Lambda\rVert\le R_0/8$ by (C1), so $\lVert f(s)\rVert\le\sum|f_n|(R_0/8)^n$.

*Proof.* $(-\hat s/\Lambda)^n=\tau^n\hat m^n$ and $|\tau^nu|_a\le R_\sigma^n(1+n)^a|u|_a$. $\int(1-2.9\xi^2)^ndx\le(\pi/2.9n)^{1/2}\le1.48(1+n)^{-1/2}$ for $n\ge1$. $|\hat m^n-m^n|\le n\epsilon_3\xi^2(1-2.9\xi^2)^{n-1}$, $\xi=x-\rho_\ast$, and $(1+n)^{1/2}n\int\xi^2(1-2.9\xi^2)^{n-1}dx\le0.63$. QED

## 6. Linear estimate: norms

Fix $n$ and write $\Xi=\Xi_n$, $P=P_n$, $\sigma=\sigma_n$, $R=R_\sigma$. Suppose $\Xi$ is *within $r_0$ of $\Xi_0$*: for $\Xi-\Xi_0$ all atoms (values, $V$, $\bar V$ of the fields, values on $S$, and $X,\vartheta$) are $\le r_0$ times their weights $h$, on $P$ in $\sup_x|\cdot|_{3/2}$ and in the core norm, and $\sum|E_k|R^k(1+k)^4\le r_0$, the same for $\beta$. Consider
$$D\mathcal F(\Xi)\,d=g .$$
*Data norm* $\mathsf b$: the smallest number such that each row of $g$ is $\le w\mathsf b$ in the norms that follow, where $w=1$ for (1)-(4), (S1), (S2), (S4) and $w=w_5$ for (5), (S3), (S3$'$), (S5). Rows (1)-(5) are measured in the core norm and, separately, in $|\cdot|_{1,a}$ with $a=\frac12$ for (1), (4) and $a=\frac32$ for (2), (3), (5). Rows (S2), (S3), (S3$'$) are measured in $|\cdot|_{3/2}$, rows (S1), (S4), (S5) in $|\cdot|_{1/2}$.

*Weak norm* $\mathfrak M$ of $d$: the maximum of the following numbers (a prime marks components of $d$).

- $\lVert E'\rVert_1=\sum|E'_k|R^k(1+k)$, $\lVert\beta'\rVert_0=\sum|\beta_k'|R^k$.
- $\chi'$: core norms of $\chi',V,\bar V$; $|\hat\chi'|_{\infty,3/2}$, $|\hat V_{\chi'}|_{\infty,1/2}$, $|\hat{\bar V}_{\chi'}|_{\infty,1/2}$.
- For $F=\alpha',b',u'$, divided by $h_\alpha,h_b,h_u$: core norms of $F,V_F,\bar V_F$; $|\cdot|_{1,3/2}$ of $\hat F,\hat V_F,\hat{\bar V}_F$; $|\hat F(1)|_{3/2}$. For $\kappa'$, divided by $h_b$: core norm, $|\hat\kappa'|_{1,3/2}$, $|\hat\kappa'(1)|_{1/2}$.
- $H'(T)$, $H'(\frac1T)$, $h''(\zeta)$ on $S$ in $|\cdot|_{3/2}$, $h''(\bar\zeta)$ in $|\cdot|_{1/2}$ ($h''$ is the derivative of the increment of $h$), all over $h_b$; $|B^{\ast\prime}|_{3/2}/h_{B^\ast}$, $|\mathsf H'|_{5/2}/h_{\mathsf H}$, $|X'|_{1/2}/h_X$, $|\vartheta'|/h_u$.
- Increments of the law values: $L_1(s),I_2$ in $|\cdot|_{1,3/2}$, $L'(s),B'(s)$ in $|\cdot|_{1,1/2}$; $B(s)$ and $J_1:=e^{-2}(I_1-\hat\tau^{1/2})$ in $|\cdot|_{1,3/2}$ over $h_B$; all also in the core norm.

*Which weights suffice.* Rows (2), (3), (5) contain neither $V_\chi,\bar V_\chi$ nor $L'(s),B'(s)$, and rows (S2), (S3), (S3$'$) contain neither $h'(\bar\zeta)$ nor $\kappa$ nor $X$ (see `rows.py`; this is the class distinction of [B Lemma 4.1] and the lists of [B Lemma 4.2]). So every increment that occurs in a row is controlled by $\mathfrak M$ in the norm of that row. This is the reason for the two weights.

**Lemma 6.1 (small terms, PROVED).** In each row the terms of $D\mathcal F(\Xi)d$ that are not listed in (6.1) are, in the norm of the row, $\le w\epsilon\mathfrak M$, $\epsilon=e_0K+r_0c_s+\nu_0h_X$, with $K$ from Section 9 and
$$c_s=\max\lbrace3\lambda+2\mathsf s+2(\lambda+1)\mathsf s\mathsf u+\mathsf u,\ 12(1+\mathsf s\mathsf u),\ 12\mathsf Y/w_5\rbrace,\quad\mathsf s=AC_G+1,\quad\mathsf u=\frac{2\mathsf Y}{\Lambda R_0}.$$
*Main terms.* With $\Gamma:=\mathsf b+\epsilon\mathfrak M$ the following expressions are $\le w\Gamma$ in each norm of the row:
$$\begin{aligned}
&\mathrm{Lap}_5\chi'+\lambda^2\chi'+\lambda\chi_\Xi(2E'+sE'_s)(s)-\beta'(s),\qquad\mathrm{Lap}_5\alpha'-12\lambda\chi'-12\chi_\Xi E'(s),\\
&\mathrm{Lap}_4b^{\ast\prime},\qquad2\mathrm{Lap}_2k',\qquad\mathrm{Lap}_3v'-6k'-12\Big(\int_0^s\beta'+\lambda^2Ay\chi'\Big)+r\partial_rb^{\ast\prime},\\
&V_{\chi'}|_S;\quad\alpha'|_S,\ V_{\alpha'}|_S;\quad\text{(S3), (S3$'$), (S4) as in Lemma 2.1 without }d_1,d_2;\quad\vartheta'-2u'-2yX_\Xi X'.
\end{aligned}\tag{6.1}$$

*Proof.* The part from $N_i$, the difference of a row and its leading part, is Lemma 9.1. The increment of $E(s)$ is $E'(s)+E_{\Xi,s}(s)y\chi'$, and $|yE_{\Xi,s}(\hat s)|_{3/2}\le\frac{\mathsf Y}{\Lambda}\sum k|E_k|R^{k-1}(1+k)^{3/2}\le r_0\mathsf u$, by $|\hat m|_{3/2}\le1$. The same holds for $sE_s+E$ and for $\beta$, with the available power $(1+k)^4$. In row (1) the increment of $\chi L_1L'-B'$ is
$$L_1L'\chi'+\chi[L'(E'+E_{\Xi,s}y\chi')+L_1((sE')_s+(sE_\Xi)_{ss}y\chi')]-\beta'-\beta_{\Xi,s}y\chi'.$$
Subtract the main terms and use $|L_1-\lambda|,|L'-\lambda|\le r_0$, $\sup|\chi_\Xi|\le\mathsf s$. In row (2) the rest is $12(L_1-\lambda)\chi'+12\chi_\Xi E_{\Xi,s}y\chi'$, in row (5) $12\beta_\Xi(s)y\chi'$. In (S1) $\frac12\mu X'$ has norm $\le\frac12\nu_0h_X\mathfrak M$. QED

## 7. Linear estimate: $\chi$, $\alpha$ and the laws

By linearity assume $\Gamma=1$. Write $\mathsf E=\lVert E'\rVert_1$, $\mathsf B=\lVert\beta'\rVert_0$. Put $\epsilon_\chi=1.01AC_{G'}\epsilon_p+r_0$ and $c_X=AG(0)+\epsilon_\chi$. Then $|\hat\chi_\Xi-AG(x)|_{3/2}\le\epsilon_\chi$ and $|\hat\chi_\Xi(x)|_{3/2}\le c_X$ for all $x$, because $|r^k-x^k|\le1.01k\epsilon_p\rho_1^k$. This holds on the tube too.

**Lemma 7.1 (core, PROVED).** Let $\mathrm{Lap}_5\chi'+\lambda^2\chi'=\mathsf P$, $\chi'=0$ on $S$. Then the core norms of $\chi',V,\bar V$ and $\sum m\lVert g_m\rVert\lVert c_m\rVert$ are $\le C_c\lVert\mathsf P\rVert$, $C_c=C^0(1-\frac{12C^0}{Z-\rho_1})^{-1}$,
$$C^0=\rho_1\Big(\frac{\Phi_1}8+\frac{\Phi_1'}{10}\Big)+\frac{\Phi_1^1}8\cdot\frac{\Phi_0+\Phi_0'}{0.0861},\quad\Phi_1=\sum\frac{(\mathsf t\rho_1)^k}{(2)_k(\frac72)_k},\ \Phi_1'=\sum\frac{(\mathsf t\rho_1)^k}{k!(\frac72)_k},\ \Phi_0=\sum\frac{(\mathsf t\rho_1)^k}{k!(\frac52)_k},\ \Phi_0'=\sum\frac{k(\mathsf t\rho_1)^k}{k!(\frac52)_k},$$
and $\Phi_1^1$ is $\Phi_1$ with $\mathsf t$ instead of $\mathsf t\rho_1$.

*Proof.* For $4(\rho g''+(2m+\frac52)g')+\lambda^2g=\rho^i$ a solution is $g_p=\frac{\rho^{i+1}}{4(i+1)(i+2m+5/2)}\sum_k\frac{(-\mathsf t\rho)^k}{(i+2)_k(i+2m+7/2)_k}$. So $\lVert g_p\rVert\le\frac{\rho_1\Phi_1}{4(2m+5/2)}\rho_1^i$, $\lVert\rho g_p'\rVert\le\frac{\rho_1\Phi_1'}{10}\rho_1^i$, and $\frac{\max(m,1)}{4(2m+5/2)}\le\frac18$. Subtract $\frac{g_p(1)}{\varphi_m(1)}\varphi_m$. By (P3) $|\varphi_m(1)|\ge0.0861$. The coupling terms of (4.4) are absorbed as in Lemma 4.3 (C8). QED

Here $\mathsf P=\beta'(s)-\lambda\chi_\Xi(2E'+sE'_s)(s)+(\text{norm}\le1)$. With $n+2\le2(n+1)$, Lemma 5.2 gives
$$\lVert\mathsf P\rVert\le p_c+1,\ p_c=\mathsf B+2\lambda(AC_G+r_0)\mathsf E;\qquad|\hat{\mathsf P}|_{1,1/2}\le p_1+1,\ p_1=1.8\mathsf B+3.6\lambda c_X\mathsf E.$$
Let $c_\chi=C_c(p_c+1)$.

**Lemma 7.2 (path, PROVED).** Let $\mathbf v=|\hat V_{\chi'}|_{\infty,1/2}$, $\mathbf a=|\hat\chi'|_{\infty,3/2}$, $\mathbf b=|\hat{\bar V}_{\chi'}|_{\infty,1/2}$, $C_+=\rho_b^{-3/2}\mathrm e^{2\mathsf t/5}$, $C_-=\mathrm e^{\mathsf t}$. Then
$$\mathbf v\le1.05\big[C_+(1+0.26(p_1+1)+\epsilon_cc_\chi)+C_-(0.26(p_1+1)+\epsilon_c^-c_\chi)\big],\quad\mathbf a\le1.1c_\chi+k_A\mathbf v,\quad\mathbf b\le2.3c_\chi+k_B\mathbf v,$$
$k_A=1.01\,\mathsf l+0.1$, $k_B=2.03\,\mathsf l+1.5$, $\epsilon_c=\frac14(5.5\epsilon_p\lambda^2+2.4e_D)+12\mathsf t\epsilon_p$, $\epsilon_c^-=\epsilon_c+2(1.02+\mathsf t)\epsilon_p$.

*Proof.* By (4.2), (4.3) with $\nu=\frac32$ the coefficients of $\tau^i$ satisfy
$$x\chi_i'-2i\chi_i=\tilde V_i+e_{1,i},\qquad4x^{-3/2}(x^{3/2}\tilde V_i)'=-\lambda^2\chi_i+\mathsf P_i+e_{0,i},\tag{7.1}$$
$|e_1|_{\infty,1/2}\le\epsilon_p(2.7\mathbf v+5\mathbf b)$, $|e_0|_{1,1/2}\le5\epsilon_p(\lambda^2\mathbf a+p_1+1)+1.01e_D(\mathbf v+\mathbf b)$.

$i\ge0$: $\chi_i(1)=0$, so $|\chi_i(t)|\le\int_t^1(|\tilde V_i|+|e_{1,i}|)\frac{ds}s$. Integrate the second equation from $1$. With $u=x^{3/2}|\tilde V_i|$ and $\int_x^st^{3/2}dt\le\frac25s^{5/2}$,
$$u(x)\le|\tilde V_i(1)|+\tfrac14\int(|\mathsf P_i|+|e_{0,i}|)+\tfrac{2\mathsf t}5\sup|e_{1,i}|+\tfrac{2\mathsf t}5\int_x^1u\,ds .$$
Gronwall's lemma gives the factor $\mathrm e^{2\mathsf t/5}$, and $|\tilde V_i|\le\rho_b^{-3/2}u$. Here $|\hat V_{\chi'}(1)|_{1/2}\le1$ is the row (S1).

$i<0$: integrate from $\rho_b$. $|\tilde V_i(x)|\le|V_i(\rho_b)|+\frac14\int(|\mathsf P_i|+|e_{0,i}|)+\mathsf t\int_{\rho_b}^x|\chi_i|dt$ and $|\chi_i(t)|\le|\chi_i(\rho_b)|+\int_{\rho_b}^t(\frac st)^2(|\tilde V_i|+|e_{1,i}|)\frac{ds}s$. As $\int_s^x(\frac st)^2\frac{dt}s\le1$, the last term contributes at most $\mathsf t\int_{\rho_b}^x(|\tilde V_i|+|e_{1,i}|)ds$. Gronwall gives $\mathrm e^{\mathsf t}$. By Lemma 4.4(c) the values at $\rho_b$ for $i<0$ sum up to at most $2\epsilon_pc_\chi$ each.

$\mathbf a$: for $i\ge1$ $\int_x^1(\frac xs)^{2i}\frac{ds}s\le\frac1{2i}$ and $1+i\le2i$; for $i=0$ the integral is $\le\mathsf l$; for $i<0$ add the value at $\rho_b$, which in weight $\frac32$ is $\le c_\chi$. $\mathbf b$: (4.2b). Sum with weights and absorb: the coefficient of $\mathbf v$ from $e_0,e_1$ is $\le0.005$ by (C9), and the terms with $c_\chi$ are $\epsilon_c$, $\epsilon_c^-$. QED

**Lemma 7.3 (the mode block, PROVED).** For $n\ge0$ let $\chi_n,V_n,\alpha_n,V_{\alpha,n}$ be the coefficients of $T^n$ of $\chi',\ldots$ for $x=\rho<\rho_b$ and those of $\tau^n$ of $\hat\chi',\tilde V_{\chi'},\ldots$ for $x>\rho_b$. They satisfy
$$x\chi_n'-2n\chi_n=V_n+e_1,\quad4V_n'+\tfrac6xV_n+\lambda^2\chi_n=\beta_n'm^n-(n+2)\lambda AGE_n'm^n+e_2,\quad4V_{\alpha,n}'+\tfrac6xV_{\alpha,n}=12\lambda\chi_n+12AGE_n'm^n+e_\alpha,$$
with errors $e_1,e_2,e_\alpha$ and jumps $[\cdot]$ at $\rho_b$. Then, with $J_n,I_n,a_1,a_2$ of Section 3,
$$a_2J_n\beta_n'-(n+2)\lambda Aa_1I_nE_n'=4V_n(1)\varphi_n(1)-4\rho_b^{3/2}\varphi_n(\rho_b)[V_n]+4\rho_b^{5/2}\varphi_n'(\rho_b)[\chi_n]-\int_0^1x^{3/2}(\varphi_ne_2-4\varphi_n'e_1)dx,\tag{7.2}$$
$$J_n\beta_n'-(n+1)\lambda AI_nE_n'=4V_n(1)+\tfrac\lambda3V_{\alpha,n}(1)-4\rho_b^{3/2}\big([V_n]+\tfrac\lambda{12}[V_{\alpha,n}]\big)-\int_0^1x^{3/2}\big(e_2+\tfrac\lambda{12}e_\alpha\big)dx.\tag{7.3}$$

*Proof.* (7.2): multiply the second equation by $x^{3/2}\varphi_n$ and integrate. $V_n=x^{2n+1}(x^{-2n}\chi_n)'-e_1$ and $4(x^{2n+5/2}\varphi_n')'=-\lambda^2x^{2n+3/2}\varphi_n$, so two integrations by parts remove $\chi_n$; $\chi_n(1)=0$. At $0$ there is no boundary term, as $\chi_n=O(x^{2n})$, $V_n=O(x^{2n+1})$. (7.3): multiply the second and the third equation by $x^{3/2}$, integrate, and eliminate $\int x^{3/2}\chi_n$. QED TEST T6.

**Lemma 7.4 (PROVED).** Let
$$\mathcal X=\tfrac{\mathsf t}2\Big[4+4|e_1|_{\infty,1/2}+|x^{3/2}e_2|_{1,1/2}+8\rho_b^{3/2}\epsilon_pc_\chi\Big]+\tfrac\lambda{12}\Big[4+|x^{3/2}e_\alpha|_{1,3/2}+4\rho_b^{3/2}\epsilon_pc_\alpha\Big],$$
where the norms of $e_2,e_\alpha$ include the part over $(0,\rho_b)$ and $c_\alpha$ is the core bound of $V_{\alpha'}$. Then $\mathsf E\le\frac{\mathcal X}{\lambda Ai_0c_D}$ and $\mathsf B\le(1+\frac1{c_D})\frac{\mathcal X}{j_0}$.

*Proof.* (7.2) minus $a_2$ times (7.3) has the left side $-\lambda AI_n\mathsf D_nE_n'$. On the right $V_n(1),[V_n],e_2$ have the factor $\varphi_n-a_2$, and $(n+1)|\varphi_n-a_2|\le(n+1)\sup|\varphi_n'|\le\frac{\mathsf t}2$ (for $n=0$, $a_2=0$ and $|\varphi_0|\le1$). $e_1$ has the factor $4x^{3/2}\varphi_n'$ and $[\chi_n]$ the factor $4\rho_b^{5/2}\varphi_n'$, with $(n+1)|\varphi_n'|\le\frac{\mathsf t}2$. $V_{\alpha,n}(1),[V_{\alpha,n}],e_\alpha$ have the factor $a_2$, $|a_2|\le1$, without this gain. That is why they are needed in weight $\frac32$. $\hat V_{\chi'}(1)$ and $\hat V_{\alpha'}(1)$ are data rows, $\le1$ in weights $\frac12$ and $\frac32$. Multiply by $(n+1)^{3/2}R^n$, use $I_n\ge i_0(n+1)^{-1/2}$, Lemma 3.1, Lemma 4.4(b) for the jumps ($\eta(\rho_b)=0$, so $\tilde V=\hat V$ there), and sum: $\sum(n+1)^{3/2}R^n\lambda AI_n|E_n'|\le\mathcal X/c_D$. The first claim follows. The second follows from (7.3), whose right side in weight $\frac12$ is $\le\mathcal X$. QED

*Bounds for the errors* ($\Gamma=1$). Let $\mathsf S_L=12\lambda\mathbf a+21.6c_X\mathsf E+1$ and $\mathsf S_P=12\lambda c_\chi+12(AC_G+r_0)\mathsf E+1$; they bound the source of $\alpha'$ on the path in $|\cdot|_{1,3/2}$ and in the core. By Lemma 4.3 $c_\alpha=1.1(1+\mathsf S_P)$, and by Lemma 4.5 with $f\le1$ $|\hat V_{\alpha'}|_{1,3/2}+|\hat{\bar V}_{\alpha'}|_{1,3/2}\le(3.6+3.2c_V)(1+\mathsf S_L+\mathsf S_P)$. Put $e_B=6.3t_5\rho_b^{-1/2}$. Then
$$\begin{aligned}
|e_1|_{\infty,1/2}&\le\epsilon_p(2.7\mathbf v+5\mathbf b),\\
|x^{3/2}e_2|_{\rm path}&\le1+5\epsilon_p(\lambda^2\mathbf a+p_1+1)+e_B(\mathbf v+\mathbf b)+1.1\epsilon_3\mathsf B+2\lambda\mathsf E(1.8\epsilon_\chi+1.1c_X\epsilon_3),\\
|x^{3/2}e_2|_{\rm core}&\le0.4\rho_b^{5/2}\big[p_c+1+\mathsf B+2\lambda c_X\mathsf E+\tfrac{12c_\chi}{Z-\rho_1}\big],\\
|x^{3/2}e_\alpha|_{\rm path}&\le1+5\epsilon_p\mathsf S_L+e_B(3.6+3.2c_V)(1+\mathsf S_L+\mathsf S_P)+12(1.8\epsilon_\chi+1.1c_X\epsilon_3)\mathsf E,\\
|x^{3/2}e_\alpha|_{\rm core}&\le0.4\rho_b^{5/2}\big[1+12(AC_G+r_0+c_X)\mathsf E+\tfrac{12c_\alpha}{Z-\rho_1}\big].
\end{aligned}$$
*Reasons (PROVED).* Path: $e_2=\mathsf J(\hat S-\frac6r\hat D)-[-\lambda^2\hat\chi'+\sum(\beta_n'-(n+2)\lambda AG(x)E_n')\tau^nm^n]$, $S=\mathrm{Lap}_5\chi'$. The contributions are: the remainder $\le1$ of row (1); $\mathsf J-1$; $\hat D$; the replacement of $\hat m^n$ by $m^n$ (Lemma 5.2); the replacement of $\hat\chi_\Xi$ by $AG(x)$. For $\hat D$ the factor $x^{3/2}$ is kept: $x^{3/2}\,|\mathsf J|\,\frac6{|r|}|(\hat w-1)^{-1}|\le6.3t_5x^{-1/2}\le e_B$. The same for $\alpha'$. Core: on $(0,\rho_b)$ nothing is compared; all terms are bounded one by one. $\int_0^{\rho_b}x^{3/2}dx=0.4\rho_b^{5/2}$, the coefficients of $T^n$ are bounded by Lemma 4.4(b), $(1+n)^{3/2}m^n\le1$ there since $m\le\rho_b^2G(0)/M_\ast<10^{-3}$, and $\frac6\rho D$ is the coupling term of (4.4). $e_1=0$ in the core.

**Conclusion of Section 7 (PROVED).** All bounds are affine with nonnegative coefficients in $(\mathsf E,\mathsf B)$, and these are $\le$ constants times $\mathcal X$. So $\mathcal X\le a_0+b_0\mathcal X$. (C10): $b_0<0.9$. COMPUTED: $b_0\le0.454$ for all $j\in[\frac12,1]$. $\mathcal X$ is finite, hence $\mathcal X\le42.4$. This gives $\mathsf E\le7445$, $\mathsf B\le19374$, and then explicit $c_\chi,\mathbf v,\mathbf a,\mathbf b,\mathsf S_L,\mathsf S_P$. TEST T7: for $j=1$ and four sets of random data in the harmonics $m\le3$ the leading problem was solved with 60 digits. $\mathsf E,\mathsf B,\mathbf v$ stay below these bounds, by factors $10^3$ to $10^{10}$. This is a weak test: bounds with so much room would hide a small error.

## 8. Linear estimate: the other unknowns

Still $\Gamma=1$, so each source is $\le w$ in the core norm and $\le w$ on the path. The chain is triangular.

- $b^{\ast\prime}$: Lemma 4.5 with $f=0$, $\mathsf S\le2$, $a=\frac32$. $|\hat V|,|B^{\ast\prime}|_{3/2}\le7.2$, the other path norms are $\le6.4c_V$, the core norms $\le2.2$.
- $\mathsf H'$: $T\partial_T=(1+\dot g)^{-1}\tau\partial_\tau$. The coefficients satisfy $(1-2i)\mathsf H_i=[(1-T)B^{\ast\prime}]_i+$ a term with $\dot g$. As $\frac{1+|i|}{|1-2i|}\le2$, $|\mathsf H'|_{5/2}\le\mathsf h:=2.05(1+T_3)7.2$.
- $k'$: $|\hat k'(1)|_{1/2}\le f_k:=7.2(1+T_3)+1$, as $|2y|_{3/2}\le1+T_3$. Lemma 4.5 with $a=\frac12$, $\mathsf S\le2$: $|\hat k'|_{1,3/2}\le\mathsf k:=3.2c_N(f_k+2)$, core $\le\mathsf k_c:=1.1(f_k+2)$.
- $\int_0^s\beta'=-\Lambda\sum\frac{\beta_n'}{n+1}(-\frac s\Lambda)^{n+1}$, so by Lemma 5.2 it is $\le3.6\Lambda R_0\mathsf B$ in $|\cdot|_{1,3/2}$ and $\le\frac18\Lambda R_0\mathsf B$ in the core. With $\lambda^2Ay\chi'$ this gives $\mathsf b_1=3.6\Lambda R_0\mathsf B+\lambda^2A\mathsf Y\mathbf a$ and $\mathsf b_2=\frac18\Lambda R_0\mathsf B+\lambda^2A\mathsf Yc_\chi$.
- $v'$: $a=\frac32$, $f\le f_v:=0.51\mathsf h+w_5$ (as $\mathsf H(\frac1T)=\mathsf H/T$ is tiny), $\mathsf S_v=6(\mathsf k+\mathsf k_c)+12(\mathsf b_1+\mathsf b_2)+(7.2+6.4c_V+4.4)+2w_5$. So $|\hat V_{v'}|_{\infty,3/2}\le\mathsf v_1:=3.6(f_v+\mathsf S_v)$, all atoms of $v'$ are $\le3.2c_V(f_v+\mathsf S_v)$, core $\le1.1(f_v+\mathsf S_v)$.
- $H'$: by (S3$'$) $H'(T)+H'(\frac1T)=\mathsf G$ with $|\hat{\mathsf G}|_{3/2}\le\mathsf g:=\frac43[\frac12(1+T_3)7.2+0.76\mathsf h+\mathsf v_1+w_5]$. The coefficients of $H'$ are those of $\mathsf G$ for $T^m$, $m\ge1$, and half of that for $m=0$. By Lemma 4.4(a) $\sum|H_m'|(\frac{R_0}4)^m\le\mathsf g$. Hence $|\hat H'(\frac1T)|\le0.51\mathsf g$ and $|\hat H'(T)|_{3/2}=|\hat{\mathsf G}-\hat H'(\frac1T)|_{3/2}\le1.51\mathsf g$. The field $F=H'(\bar\zeta^2)$ has $V_F=0$, core norm $\le\mathsf g$, and $F=H'(T)$ on $S$. In the proof of Lemma 4.2 this gives $|\hat F|_{\infty,3/2},|\hat F|_{1,5/2}\le1.01(1.51+1)\mathsf g$ and $|\hat{\bar V}_F|_{1,3/2}\le5.3\mathsf g$. Every quantity built from $H'$ in the list of $\mathfrak M$ (increments of $b_H$, $\mathrm{Re}\,h'$, $\mathrm{Re}(\bar\zeta h)$, their $V,\bar V$, the values on $S$, the core norms) is $\le6\mathsf g$: use $b_H=H(\bar\zeta^2)+\frac{H(\bar\zeta^2)-H(\zeta^2)}{w-1}$, $h'(\bar\zeta)=(1+\bar V)H(\bar\zeta^2)$, and in the core $(1+2m)Z^m\le(R_0/4)^m$ and $\lVert\sum_{i=0}^{2m}\zeta^i\bar\zeta^{2m-i}\rVert\le2.01Z^m$.
- $\vartheta'$: row (S5) at $T=1$, where $y=0$. There $2u'=\mathsf G(1)+2v'$, and $\mathsf G(1)=2\sum H_m'$. So $|\vartheta'|\le\mathsf d:=1.01\mathsf g+2f_v+2w_5$, by Lemma 4.4(a). (The row is a symmetric Laurent polynomial in $T$; the factors $\frac1{1-T}$ in `surface` multiply Laurent polynomials that are divisible by $1-T$.)
- $X'$: $\frac1y=-\frac4T(1-\frac1T)^{-2}$ has norm $\le4.04t_5$, and $|X_\Xi-X_0|\le r_0h_X\le\frac{|X_0|}{100}$. On $S$ $2u'=\mathsf G+2v'$. So $|X'|_{1/2}\le\frac{2.06t_5}{|X_0|}(2\mathsf d+w_5)$.
- Law values: the increments of $L_1,L',B',I_2$ are $\le2(\mathsf E+\mathsf B)+4r_0\mathsf u(\mathbf a+c_\chi)$ by Lemma 5.2. For $B$: $\mathsf b_1+\mathsf b_2+\mathsf Y(\mathbf a+c_\chi)$. For $J_1=\int_0^1e^{-2}[(\hat\tau+2e^2B(ts))^{1/2}-\hat\tau^{1/2}]dt$: $|(ts)^n|\le|s|^n$ termwise, so $J_1'$ is $\le1.1$ times the bound for $B$ plus $0.01|\vartheta'|$, by (C12). $I_2=\int_0^1tL_1(ts)dt$ is treated like $L_1$.

Divide each bound by its weight and let $C_{\rm tot}$ be the maximum.

**Theorem 8.1 (a priori inequality, PROVED).** Under the hypotheses of Section 6, if $\epsilon C_{\rm tot}\le\frac12$ (C15), then every solution $d\in\mathcal A\otimes\mathcal K$ of $D\mathcal F(\Xi)d=g$ satisfies $\mathfrak M(d)\le2C_{\rm tot}\,\mathsf b$, and $\Gamma\le2\mathsf b$. So all bounds of Sections 7 and 8 hold for $d$ with the factor $2\mathsf b$. COMPUTED: $C_{\rm tot}\le10^{11.18}$.

*Proof.* $\mathfrak M\le C_{\rm tot}\Gamma=C_{\rm tot}(\mathsf b+\epsilon\mathfrak M)$ and $\mathfrak M<\infty$. QED

## 9. Lower-order terms by majorants

$\mathcal G$ (the row times $e^k$, without its Laplacian) is a composition of sums, products, $\exp$, and $(1+z)^{-1},(1+z)^{1/2},\ln(1+z)$ of quantities $z$ that vanish at $e=0$. Its arguments ("atoms") are $e,\rho,y$, on $S$ also $T,\frac1T,\frac1{1-T}$; the values of fields; $V,\bar V$ of $\chi,\alpha,b,u$; the law values $L_1,L',B,B',J_1,I_2$; $\vartheta,X$, and on $S$ $H,\mathsf H,h',B^\ast$. Let $\mathrm{Maj}_{\mathcal G}(e;p)$ be the number obtained when all coefficients of the power series are replaced by their absolute values and the atoms by the bounds $p$. It is bounded from above by applying the following rules to the formulas of the rows (class `MajOps` in `rows.py`): signs become $+$, $(1+z)^{-1}\to(1-z)^{-1}$, $(1+z)^{1/2}\to2-(1-z)^{1/2}$, $\ln(1+z)\to-\ln(1-z)$, where $z<\frac12$ is required (C13). The value depends slightly on how the terms of a row are arranged. First-order expressions: with $\mathsf p=2Z$, on every path, on $S$ and in the core
$$|\nabla F\cdot\nabla K|\le\mathsf p(|V_F||\bar V_K|+|\bar V_F||V_K|),\qquad|F^\flat|\le\mathsf p(|V_F|+|\bar V_F|).\tag{9.1}$$
On paths this is (1.2) and (C11). In the core $\partial_\zeta$ lowers the exponent $a$ of $\zeta^a\bar\zeta^b$ and changes the weight by at most the factor $Z^{1/2}/\rho_1$, which gives $2Z/\rho_1^2$; and $(\rho^ic_m)^\flat=2i\rho^{i-1}c_m-4m\rho^i\sum_{k=0}^{2m-2}\zeta^k\bar\zeta^{2m-2-k}$ gives a factor $\le4$.

*Bounds for the atoms of $\Xi_0$.* Let $\lVert\cdot\rVert_1$ be the norm $\lVert\cdot\rVert$ with $Z$ replaced by $Z_1=1.02T_5$. Since $|\rho|\le\rho_1$ and $|\zeta^2|,|\bar\zeta^2|\le Z_1$ in weight $\frac52$ on all paths and tubes, and $Z\le Z_1$, $\lVert\cdot\rVert_1$ bounds an entire field on paths, tubes, $S$ and core. Put $\lVert y\rVert_1=\frac12(Z_1+\rho_1)$. The formulas of Lemma 2.2, and for $v_0$ Lemma 4.3 with $Z_1$, give the following bounds.

| atom | bound at $\Xi_0$ | weight $h$ |
|---|---|---|
| $\chi$ | $AC_G$ | $h_\chi$ |
| $V_\chi,\bar V_\chi$ | $AC_{G'}$ | $h_\chi$ |
| $\alpha$ | $12\lambda A\big[\frac{\rho_1+1}{10}+\frac{C_G}{\lambda^2}\big]+2j$ | $h_\alpha$ |
| $V_\alpha,\bar V_\alpha$ | $12\lambda A\big[\frac{\rho_1}{10}+\frac{C_{G'}}{\lambda^2}\big]$ | $h_\alpha$ |
| $b,V_b,\bar V_b$ | $\lvert h_{01}\rvert+\lvert h_{03}\rvert(2Z_1+\rho_1)$ | $h_b$ |
| $\kappa$; on $S$ also $H,h'$ at $\zeta$ and $\bar\zeta$ | $\lvert h_{01}\rvert+3\lvert h_{03}\rvert Z_1$ | $h_b$ |
| $u,V_u,\bar V_u$ | $\bar u:=2\rho_1(\lvert h_{01}\rvert+2\lvert h_{03}\rvert Z_1)+2\bar v$ | $h_u$ |
| $\vartheta$ | $2\bar u$ | $h_u$ |
| $X$ | $\lvert X_0\rvert$ | $h_X$ |
| $B^\ast$; $\mathsf H$ | $0$ | $h_{B^\ast}$; $h_{\mathsf H}$ |
| $L_1,L'$; $I_2$; $B'$ | $\lambda$; $\lambda$; $\lambda^2A$ | $1$ |
| $B(s)$ | $\bar B:=1.1\lambda^2A\Lambda T_5+1$ | $h_B$ |
| $J_1$ | $1.2\bar B$ | $h_B$ |

Here $\bar v=1.1\big[2+2j^2+2j^2Z_1+12\lambda^2A^2\lVert y\rVert_1C_G+5.4+23.4\rho_1+18.1\rho_1^2\big]$ bounds $v_0,V_{v_0},\bar V_{v_0}$.

*Reasons.* $G$ depends on $\rho$ only and $V_G=\bar V_G=\rho G'$. $b_0=h_{01}+h_{03}(\zeta^2+\rho+\bar\zeta^2)$ and $V_{b_0}=h_{03}(2\zeta^2+\rho)$. $\kappa_0=h_{01}+\frac32h_{03}(\zeta^2+\bar\zeta^2)$. $\mathrm{Re}(\bar\zeta h_0)=\rho h_{01}+\frac12\rho h_{03}(\zeta^2+\bar\zeta^2)$, and its $V$ is $\rho h_{01}+\frac12\rho h_{03}(3\zeta^2+\bar\zeta^2)$. In $\bar v$ the terms $2+2j^2+2j^2Z_1$ bound the data $\frac23-\frac{j^2}2+\frac32j^2z^2$ on $S$ in the norm $\lVert\cdot\rVert'$ with $Z_1$. The other terms bound $12\lambda^2A^2yG+g_0$. $\vartheta_0$ is twice a value of $u_0$. $L_1=L'=\lambda$, $I_2=\frac\lambda2$ and $B'=\lambda^2A$ at $\Xi_0$. On paths $s_0=-\Lambda\tau\hat m$, so $|B_0(s_0)|\le1.1\lambda^2A\Lambda T_5$, and in the core it is smaller. $|J_1|\le1.2|B|$ by (C12).

*The numbers $p$.* Let $p$ be these bounds plus $2h$. For the atoms without a field: $e_1$ of Lemma 9.1 for $e$, $\rho_1$ for $\rho$, $\mathsf Y$ for $y$, and on $S$ $T_5,t_5,1.01t_5$ for $T,\frac1T,\frac1{1-T}$. If $p_F'$ is the number $p$ for $V_F,\bar V_F$, then by (9.1) $\nabla F\cdot\nabla K$, $F^\flat$ and $r\partial_rF$ are replaced by $2\mathsf pp_F'p_K'$, $2\mathsf pp_F'$ and $2p_F'$.

**Lemma 9.1 (PROVED).** Put $e_1=10^{-13}$ and $K=\max_i\frac1{w_i}e_1^{-1-k_i}\mathrm{Maj}_{\mathcal G_i}(e_1;p)$. Let $e_0\le e_1$ and let $N_i$ be the difference of row $i$ and its leading part. If all atoms of $\Xi$ are within $h$ of those of $\Xi_0$, then $|N_i(\Xi)|\le e_0Kw_i$, and the increment satisfies $|DN_i(\Xi)[d]|\le e_0Kw_i\,\mathfrak M(d)$ in the norm of row $i$.

*Proof.* By Lemma 2.1 $N_i=\sum_{q\ge1}e^qN_{i,q}$ with $N_{i,q}$ the coefficient of $e^{k_i+q}$ of $\mathcal G_i$. For $e_0\le e_1$ $\sum e_0^q\mathrm{Maj}_{N_{i,q}}\le\frac{e_0}{e_1}e_1^{-k_i}\mathrm{Maj}_{\mathcal G_i}(e_1)$. For power series with nonnegative coefficients $\sum_ah_a\partial_a\mathrm{Maj}(p-h)\le\mathrm{Maj}(p)$. Each term of $DN_i[d]$ contains one increment, measured in the norm of the row (Section 6), and coefficients measured by $\sup_x|\cdot|_{3/2}$ or $\lVert\cdot\rVert$; so the product rule of 4.2 applies. QED COMPUTED: $K\le10^{37.30}$.

## 10. Newton iteration

**10.1 Norms.** For the increment $d_n$ of step $n$ let $\lVert d_n\rVert_{\mathrm s}$ (*strong norm*) be the maximum of the following numbers, each divided by its weight $h$: on the tube of $P_n$ in $\mathcal T_n$ at level $\sigma_{n+1}$ the norms $\sup_x|\cdot|_{5/2}$ of the values of the five fields, of $V,\bar V$ of $\chi,\alpha,b,u$, of $\bar V\bar V\chi$, and of the values on $S$; the core norms; $|\vartheta|$; and for the laws $\sum|E_k|(R_{\sigma_{n+1}}(1+\frac{\delta_n}8))^k(1+k)^4$, the same for $\beta$. *Tube data norm* $\mathsf b_n$: all rows of $\mathcal F(\Xi_n)$, divided by $w$, in $\sup_x|\cdot|_{3/2}$ on the tube of $P_n$ at level $\sigma_n$ and in the core norm. It bounds the data norm of Section 6.

*Bounds on the tube.* With $\mathsf E,\mathsf B,c_\chi,c_\alpha,f_k,\mathsf k_c,f_v,\mathsf g,\mathsf d$ of Sections 7, 8 put $p_t=\mathsf B+2\lambda c_X\mathsf E+1$, let $\mathbf v_t$ be the bound for $\mathbf v$ in Lemma 7.2 with $p_t$ instead of $p_1+1$, $\mathbf a_t=1.1c_\chi+k_A\mathbf v_t$, $\mathbf b_t=2.3c_\chi+k_B\mathbf v_t$, $C_L=\lambda^2\mathbf a_t+p_t$, $\mathsf q(c,f,S)=c_V(2c+f+S)$ and
$$\begin{aligned}&\alpha_t=\mathsf q(c_\alpha,1,12\lambda\mathbf a_t+12c_X\mathsf E+1),\quad b_t=\mathsf q(2.2,0,1),\quad k_t=\mathsf q(\mathsf k_c,f_k,1),\quad B_t=\Lambda R_0\mathsf B+(\lambda^2A+1)\mathsf Y\mathbf a_t,\\&v_t=\mathsf q(1.1(f_v+\mathsf S_v),f_v,6k_t+12B_t+2b_t+w_5).\end{aligned}$$
$C_M$ is the maximum of $C_{\rm tot}$, $\mathbf a_t,\mathbf b_t,\mathbf v_t$, $\alpha_t/h_\alpha$, $(6\mathsf g+b_t)/h_b$, $(6\mathsf g+k_t)/h_b$, $(6\mathsf g+v_t)/h_u$, $2(\mathsf E+\mathsf B)+4r_0\mathsf u\mathbf a_t$ and $(1.1B_t+0.01\mathsf d)/h_B$.

**Lemma 10.1 (PROVED).** Let $D\mathcal F(\Xi_n)d_n=-\mathcal F(\Xi_n)$, let the hypotheses of Section 6 hold for $\Xi_n$, also on the tube of $P_n$, and $\epsilon C_M\le\frac12$ (C15). Then $\lVert d_n\rVert_{\mathrm s}\le C_S\delta_n^{-4}\mathsf b_n$, $C_S=204(8C_M+0.1C_L)$.

*Proof.* (i) *What is known.* By Theorem 8.1 the bounds of Sections 7 and 8 hold with the factor $\Gamma\le2\mathsf b_n$. They cover $E',\beta'$, the core, and all functions on $S$.

(ii) *Tube, weight $0$, level $\sigma'=\sigma_n+\frac12\delta_n$.* The linear equation is an identity between functions, so it also holds on the tube. Functions on $S$ at $T=\tau\mathrm e^{g_n+A_2}$ are $\hat f(\tau\mathrm e^c)$ with $|c|\le1.01\kappa_n$ (solve $c+g_n(\tau\mathrm e^c)-g_n(\tau)=A_2$), so their weight $0$ norm at level $\sigma'$ is $\le$ that of $\hat f$ at level $\sigma_n$. By Lemma 5.1 $\sup_x|\hat m(x)|_0\le1+\frac{\delta_n}{16}$, and $(1-\sigma')(1+\frac{\delta_n}{16})\le1-\sigma_n$. So for a law $f(s)=\sum f_k(-s/\Lambda)^k$
$$\sup_x|f(\hat s)(x)|_0\le\sum|f_k|R_{\sigma_n}^k\quad\text{on the tube at level }\sigma'.\tag{10.1}$$
(The larger norm $|f(\hat s)|_{\infty,0}$ does not obey this bound for large $n$, TEST T8.) Let $\mathsf T$ be the maximum of the following increments on the tube at level $\sigma'$, each divided by its weight.

- The law values $L_1(s),L'(s),B(s),B'(s),J_1,I_2$ in $\sup_x|\cdot|_0$.
- $\kappa'$, and $\bar V_F$ for $F\in\lbrace\alpha',b',u'\rbrace$, in $|\cdot|_{1,0}$.
- $\chi',V_{\chi'},\bar V_{\chi'}$, and $F,V_F$ for $F\in\lbrace\alpha',b',u'\rbrace$, in $|\cdot|_{\infty,0}$. The values on $S$ in $|\cdot|_0$.

Each of these norms is $\ge|\cdot|_{1,0}$. Each small term of an interior row is one increment times coefficients that depend on $\Xi_n$. The coefficients are bounded in $\sup_x|\cdot|_0$, because $\Xi_n$ is within $r_0$ of $\Xi_0$ on the tube; for the factors $yE_{\Xi,s}(\hat s)$ and the like the proof of Lemma 6.1 is used with $(1-\sigma')(1+\frac{\delta_n}{16})\le1-\sigma_n$ in the place of $|\hat m|\le1$. With $|fg|_{1,0}\le\sup_x|f|_0\,|g|_{1,0}$ the proofs of Lemmas 6.1 and 9.1 apply with $\mathsf T$ instead of $\mathfrak M$. So the interior expressions in (6.1) are $\le w\Gamma_t$ in $|\cdot|_{1,0}$ on the tube, $\Gamma_t=\mathsf b_n+\epsilon\mathsf T$. Lemmas 4.2 and 7.2 need the sources in this norm only. Put $\mathsf N=\max(\Gamma,\Gamma_t)$. All bounds that follow are in units of $\mathsf N$.

By (10.1) $\sup_x|\beta'(\hat s)|_0\le\mathsf B$ and $\sup_x|(2E'+sE'_s)(\hat s)|_0\le\sum(k+2)|E'_k|R^k\le2\mathsf E$, so $|\hat{\mathsf P}|_{1,0}\le p_t$. The proof of Lemma 7.2 with weights $0$ and $1$ instead of $\frac12$ and $\frac32$ gives $\mathbf v_t,\mathbf a_t,\mathbf b_t$ for $\chi'$. Lemma 4.2 with known values at $\rho_b$ (core, Lemma 4.4) and at $1$ has $Q\le2c+f+S$ for a field with core bound $c$, boundary bound $f$ and source bound $S$. This gives $\alpha_t,b_t,k_t,v_t$ for $\alpha',b^{\ast\prime},k',v'$, in this order; here $\sup_x|\int_0^{\hat s}\beta'|_0\le\Lambda R_0\mathsf B$ by (10.1). The parts of $b',\kappa',u'$ that come from $H'$ are $\le6\mathsf g$ in the norms of $\mathsf T$, by the argument of Section 8 with weight $0$: values and $V$ of these parts contain $H'(\bar\zeta^2)$ only as a value, which is bounded in $|\cdot|_{\infty,0}$, and $\bar VH'(\bar\zeta^2)$ occurs only in $\bar V_{b'},\bar V_{u'},\kappa'$. The law increments are $\le2(\mathsf E+\mathsf B)+4r_0\mathsf u\mathbf a_t$ for $L_1,L',B',I_2$, $\le B_t$ for $B$ and $\le1.1B_t+0.01\mathsf d$ for $J_1$, all by (10.1) and $\sup_x|y\chi'|_0\le\mathsf Y\mathbf a_t$. So $\mathsf T\le C_M\mathsf N$. If $\mathsf N=\Gamma$, then $\mathsf N\le2\mathsf b_n$. If $\mathsf N=\Gamma_t$, then $\mathsf N\le\mathsf b_n+\epsilon C_M\mathsf N$, so again $\mathsf N\le2\mathsf b_n$.

(iii) *Loss of level.* Between levels $\sigma$ and $\sigma+\delta\le\frac12$ one has $\omega_i^{\sigma+\delta}/\omega_i^\sigma\le\mathrm e^{-2\delta|i|/3}$. Use $\frac16\delta_n$ three times. First, $\tau\partial_\tau$ costs $\frac9{\mathrm e\delta_n}\le3.32/\delta_n$ in $\sup_x|\cdot|_0$, and (4.2b) gives $\sup_x|\hat{\bar V}_F|_0\le\frac7{\delta_n}C_Mh_F\mathsf N$ for $F\in\lbrace\alpha',b',u'\rbrace$. The same bound holds for $\kappa'=k'+\frac12(h''(\zeta)+h''(\bar\zeta))$, where $h''$ is the derivative of the increment of $h$: $\sup_x|\hat k'|_0\le k_t$; $h''(\zeta)=(1+V)H'(\zeta^2)$ depends on $\frac1T$ only and is $\le0.52\mathsf g$; $h''(\bar\zeta)=(1+\bar V)F$ with $F=H'(\bar\zeta^2)$, $V_F=0$, $\sup_x|\hat F|_0\le2.54\mathsf g$, so $\sup_x|\hat{\bar V}_F|_0\le\frac{6.65}{\delta_n}2.54\mathsf g$ by (4.2b). In units of $\mathsf N$ the sum is $\le k_t+\frac{9}{\delta_n}\mathsf g\le\frac7{\delta_n}(6\mathsf g+k_t)$. So every increment in row (1) is $\le\frac7{\delta_n}C_M\mathsf N$ times its weight in $\sup_x|\cdot|_0$. Second, $V$ and $\bar V$ commute, so $V_{\bar V\chi}=\bar V_{V\chi}=\frac\rho4\mathrm{Lap}_5\chi-\frac32(V_\chi+D_\chi)$. Row (1) holds in the sup norm with the data norm $\mathsf b_n$ and with the small terms $\frac7{\delta_n}\epsilon C_M\mathsf N\le\frac{3.5}{\delta_n}\mathsf N$, and its main terms are $\le C_L\mathsf N$ by (10.1), so $\sup_x|\mathrm{Lap}_5\chi'|_0\le(C_L+\frac{3.5}{\delta_n})\mathsf N$. (4.2b) for the function $\bar V_{\chi'}$ gives
$$\sup_x|\bar V\bar V\chi'|_0\le\tfrac1{\delta_n}\big[6.65C_M+0.26(\tfrac14C_L+3.5)+\tfrac{1.6}4C_M\big]\mathsf N\le\tfrac1{\delta_n}(8C_M+0.1C_L)\mathsf N .$$
Third, going to weight $\frac52$ costs $\sup_{i\ge0}(1+i)^{5/2}\mathrm e^{-\delta_ni/9}\le\mathrm e^{\delta_n/9}(\frac{22.5}{\mathrm e\delta_n})^{5/2}\le203\delta_n^{-5/2}$, because $\delta_n\le\frac14$ and $\mathrm e^{1/36}(22.5/\mathrm e)^{5/2}<202.7$. As $\delta_n^{1/2}\le\frac12$ and $\mathsf N\le2\mathsf b_n$, all atoms on the tube are $\le203(8C_M+0.1C_L)\delta_n^{-4}\mathsf b_n$ times their weights. For the laws $(1-\sigma_{n+1})(1+\frac{\delta_n}8)\le(1-\sigma_n)\mathrm e^{-7\delta_n/8}$ and $\sup_k(1+k)^4\mathrm e^{-7\delta_nk/8}\le10\delta_n^{-4}$. The core norms and $\vartheta'$ are $\le2C_{\rm tot}\mathsf b_n$ times their weights. QED COMPUTED: $C_M\le10^{11.18}$, $C_S\le10^{14.43}$.

**Lemma 10.2 (quadratic remainder, PROVED).** Let $c_n=c_0\delta_n$, $\lVert d_n\rVert_{\mathrm s}\le c_n$, $\lVert d_n\rVert_{\mathrm s}\le r_A\kappa_n2^{-n-1}$, and let $\Xi_n$ be within $r_0$ of $\Xi_0$ on the tube of $P_n$ and in the core. Then for $\Xi_{n+1}=\Xi_n+d_n$ and its adapted path $P_{n+1}$
$$\mathsf b_{n+1}\le\mathfrak B\Big(\frac{\lVert d_n\rVert_{\mathrm s}}{c_n}\Big)^2,\qquad\mathfrak B=\max\Big\lbrace(\mathsf s+1)(\lambda+2)^2+\lambda^2A+4,\ 12(\mathsf s+1)(\lambda+2)+1,\ \frac{12(\bar B+2h_B)}{w_5}+1,\ \frac{\mathsf Y(|X_0|+2h_X)^2}{w_5}+1\Big\rbrace,$$
with $\bar B$ of Section 9.

*Proof.* The tube of $P_{n+1}$ of radius $\kappa_{n+1}=\frac12\kappa_n$ lies in the tube of $P_n$, by Lemma 5.1. Let $\mathsf z$ be a formal variable with weight $\mathsf z_n=c_n/\lVert d_n\rVert_{\mathrm s}\ge1$. In $\Xi_n+\mathsf zd_n$ all atoms are within $(r_0+c_0\delta_n)h\le h$ of those of $\Xi_0$, because $\delta_n\le\frac14$ and $r_0+\frac{c_0}4<1$ by (C16). For the atom $B(s)$, which is not listed in the strong norm, this is (C14): the change of $s$ contributes $\le\lambda^2A\mathsf Y(r_0+\frac{c_0}4)$ and $\int_0^s\beta$ contributes $\le3\Lambda R_0(r_0+\frac{c_0}4)$, because $\frac{(k+2)^{3/2}}{k+1}\le2.83$. The atom $J_1$ is not listed either, and its weight is also $h_B$. By (C12) its change is at most $1.1$ times that of $B(s)$ plus $0.01$ times that of $\vartheta$, which is $\le(r_0+\frac{c_0}4)h_u$. The sum is $\le h_B$ by (C14). The argument of the laws is $-\frac1\Lambda(s_n+\mathsf zyd_{n,\chi})=\tau(\hat m-\mathsf z\frac{y\,d_{n,\chi}}{\Lambda\tau})$. As $\frac y\tau=-\frac{\mathrm e^g}4(\rho-\frac1T)^2$ has norm $\le0.27$, the bracket is $\le1+\frac{\delta_n}{16}+\frac{0.27c_n}\Lambda\le1+\frac{\delta_n}8$ in weight $\frac32$. So all law compositions converge at level $\sigma_{n+1}$ and are bounded by strong law norms; the laws of $d_i$, $i<n$, have an even larger radius. In the core $\lVert s_n+\mathsf zyd_{n,\chi}\rVert\le\frac18\Lambda R_0$ by (C1). The coefficients of $\mathsf z^0$ and $\mathsf z^1$ of $\mathcal F(\Xi_n+\mathsf zd_n)$ cancel by the linear equation. The Laplacians are linear and do not contribute to higher powers. So $\mathcal F(\Xi_{n+1})=\sum_{q\ge2}\mathcal F_q$, and its norm is $\le\mathsf z_n^{-2}\sum_{q\ge2}\mathsf z_n^q|\mathcal F_q|\le\mathsf z_n^{-2}\mathfrak Bw$, where $\mathfrak B$ bounds the nonlinear leading terms $\chi L_1L'-B'$, $12\chi L_1$, $12B$, $yX^2$, and $e_0K\le1$ bounds the rest (Lemma 9.1). QED

**Theorem 10.3 (PROVED).** Let
$$b_\ast=\min\Big\lbrace\frac{\min(\frac14r_Ac_\kappa,r_0)}{2^9C_S},\ \frac{c_0^2}{2^{30}\mathfrak BC_S^2},\ \frac{c_0}{2^{10}C_S}\Big\rbrace,\qquad e_0K\le\tfrac12b_\ast,\qquad\nu_0|X_0|\le b_\ast .$$
Then for every $N'$ the solution of Lemma 2.3 satisfies $\Xi-\Xi_0=\sum d_n$ with $\sum\lVert d_n\rVert_{\mathrm s}\le r_0$.

*Proof.* Show $\mathsf b_n\le b_\ast2^{-10n}$ by induction. $n=0$: at $\Xi_0$ the leading parts vanish. The residual consists of the $N_i(\Xi_0)$, bounded by $e_0Kw_i$, and of $-\frac12\mu X_0$ in (S1). Step: by Lemma 10.1 $\lVert d_n\rVert_{\mathrm s}\le C_S2^{4n+8}b_\ast2^{-10n}=C_Sb_\ast2^{8-6n}$. The first term of the minimum makes this $\le r_A\kappa_n2^{-n-1}=r_Ac_\kappa2^{-2n-3}$ and $\le r_02^{-n-1}$. The third makes it $\le c_n=c_02^{-n-2}$. So Lemma 5.1 applies up to $n+1$. $\Xi_{n+1}$ is within $r_0$ of $\Xi_0$ on $P_{n+1}$, on its tube and in the core, because each $d_i$ is evaluated inside its own tube and $\sum_{i\le n}\lVert d_i\rVert_{\mathrm s}\le r_0$. So the hypotheses of Section 6 hold for $\Xi_{n+1}$. By Lemma 10.2 $\mathsf b_{n+1}\le\mathfrak BC_S^2c_0^{-2}b_\ast^22^{20-10n}\le b_\ast2^{-10(n+1)}$, by the second term. The iteration is the one of Lemma 2.3 and stops after finitely many steps. QED

COMPUTED: $b_\ast\ge10^{-45.93}$ and $\nu_0=10^{-50}$ satisfies all conditions for every $j\in[\frac12,1]$. So
$$e_\ast=\nu_0^2=10^{-100}.$$

*The parameter $j$.* The constants are computed with $j$ replaced by an interval. 32 intervals of length $\frac1{64}$ cover $[\frac12,1]$, and all conditions are verified on each of them (`cover` in `consts.py`). The facts of Section 3 do not contain $j$.

## 11. From the series to the body

**11.1 Convergence.** The bounds of Theorem 10.3 do not depend on $N'$. So for the formal solution $\Xi=\Xi_0+\sum_{k\ge1}\mu^k\Xi^{(k)}$ the sums $\sum_k\nu_0^k\lVert\Xi^{(k)}\rVert$ are finite in the core norm (with $V,\bar V$) and in the law norm with radius $R_0/2$. By Lemma 4.4(a), $\mathsf H_{-m}=\mathsf H_{m+1}$ and $X_{-m}=X_m$ they are finite in the norms $\sum_{i\in\mathbb Z}|f_i|(R_0/8)^{|i|}$ for $\mathsf H$ and $X$ and $\sum|H_m|(R_0/4)^m$ for $H$. These norms do not contain the path. Let $0<\mu\le\nu_0$. The fields are analytic for $|\zeta|^2,|\bar\zeta|^2<Z$, $|\zeta\bar\zeta|<1.1$, a neighbourhood of the closed real ball. The laws are analytic for $|s|<\Lambda R_0/2$, and $|s|\le\Lambda R_0/8$ on the ball. 

For a power series $z=\sum z_k\mu^k$ put $|z|_\mu=\sum\nu_0^k|z_k|$. This is submultiplicative. If $|z|_\mu\le\frac12$, then $(1+z)^{-1}$, $(1+z)^{1/2}$, $\ln(1+z)$ are power series in $\mu$ that converge absolutely for $\mu\le\nu_0$. The formal coefficients of each row vanish, so it is enough to show that at each point the row is such a composition.

*Points of the ball, rows (1)-(5).* At a real point $|\cdot|_\mu\le\lVert\cdot\rVert$. The arguments of the inverses, roots and logarithms are $1+z$ with $\lVert z\rVert<\frac12$ by (C13). So the rows vanish.

*Points of $S$.* Here (C13) does not help, because it uses $|T^{-1}|\le t_5$, and now $|T|=1$. Let $|\zeta|=1$, $\zeta^2\ne1$, and $\theta_0=10^4e_0^2$. The estimate (11.1) below bounds the terms one by one, so it holds in the form $|f(\zeta)/\zeta-1|_\mu,\ |f'(\zeta)-1|_\mu\le\theta_0$ on the whole circle. In `surface` $R=\frac{f(\zeta)-f(\bar\zeta)}{\zeta-\bar\zeta}$. The shorter arc of the circle from $\bar\zeta$ to $\zeta$ has length $\le\frac\pi2|\zeta-\bar\zeta|$. Integrating $f'-1$ along it gives $|R-1|_\mu\le\frac\pi2\theta_0$. With $\mathcal R^2=f_1f_2$ (Lemma 2.0) $|\mathcal R^2-1|_\mu\le2.1\theta_0$ and $|z_W^2|_\mu\le1.01$. As $|c_K^2|,a^2\le e_0^2$, the radicand of $X_W$ and its root differ from $1$ by at most $5\theta_0$, $X_W^2$ and $X_W$ by at most $4\theta_0$, and $X_W^2-c_K^2$, $X_W^2-c_K^2y_W^2$, $X_W^2-e^2+a^2y_W^2$ by at most $5\theta_0$. Finally $|(X_W+e)^2+a^2y_W^2-1|_\mu\le3e_0$. These, $R$ and $f'(\zeta),f'(\bar\zeta)$ are all quantities in `surface` whose inverse, root or logarithm is taken. So the arguments are $1+z$ with $|z|_\mu\le10e_0$ (TEST E5), and the rows vanish at $\zeta$. In the rows $\frac1{1-T}$ occurs only in $R$ and in $V_R=\frac{f'(\zeta)-R}{1-T}$, and $R=\mathrm{Im}f/\varpi$ is analytic near $S$. So the rows are continuous on $S$ and vanish at $\zeta=\pm1$ too.

The coefficients are real. So $\Xi(\mu)$ is a real analytic solution of the exact problem.

**11.2 Sizes.** Let $\mathsf Q$ be the largest of the bounds $p$ of Section 9 for the fields, $X$, $\vartheta$, $L_1$, $I_2$, $B(s)$; $\mathsf Q\le10^{22.59}$. It bounds these quantities on the closed ball, and by (C17) $e_0\mathsf Q^2\le10^{-40}$. Since $a\,\rho_1^{-\min(a,b)}Z^{-|a-b|/2}\le8$ for all $a,b$, first derivatives of the fields on the closed ball are $\le40\mathsf Q$. Let now $e\le10^{-100}$. Then $|R-1|,|\nabla R|,|F-1|,|m-1|\le10^{-30}$ on the ball, $\partial_\varpi Y>0$, and $|\hat\tau+2e^2B(s)-1|\le2e+2e^3\mathsf Q+2e^2\mathsf Q\le10^{-30}$ by (C17). On $\frac12\le|\zeta|\le2$ one has $|\zeta^{\pm2}|\le4$, and the sums of 11.1 give
$$|f-\zeta|,\ |f'-1|\le e^2\big(3+2|h_{01}|+24|h_{03}|+2r_0h_b+8r_0h_{\mathsf H}\big)\le10^4e^2 .\tag{11.1}$$
The last inequality is part of (C16).

**11.3 Pressure.** By [B 13.1] $\frac{2p}{\varepsilon_s}=e(1-\rho)+e^2q_1$. The orders $e^0,e^1$ of $\frac{2p}{\varepsilon_s}-e(1-\rho)$ vanish by Lemma 2.1 (`pressure`). The majorant of `pressure` in `rows.py` gives $\lVert q_1\rVert\le K_p\le10^{36.52}$ (as in Lemma 9.1, with two powers of $e$). On $S$ $p=0$ by (S1), (S5) and $\chi=0$, so $q_1=\sum g_m(\rho)c_m$ has $g_m(1)=0$. For $0\le\rho\le1$ $|g_m(\rho)|\le(1-\rho)\sum i|g_m^{(i)}|\le4(1-\rho)\lVert g_m\rVert$, because $i\,1.1^{-i}\le4$, and $|c_m|\le\lVert c_m\rVert$ on the real ball. So $|q_1|\le4K_p(1-\rho)$ and, with $4e_0K_p<0.01$ (C17),
$$\frac{2p}{\varepsilon_s}\ge e(1-\rho)(1-4eK_p)>0\qquad(\rho<1).$$

**11.4 Matching.** The hypotheses of [B Theorem 3.1] hold: rows (1)-(5) are the reduced equations; $w_\varphi=c_0^{\rm B}L(\psi/c_0^{\rm B})$ and $w_t=-\varepsilon_s^{1/2}q$, with $c_0^{\rm B}=(\frac{3e}{4\pi})^{1/2}e$ the constant $c_0$ of [B 4.1], are analytic on an interval that contains the range of $\psi$, $L(0)=0$; the fields are smooth; $\partial_\varpi Y>0$; $f$ is holomorphic and odd with real coefficients on $\frac12<|\zeta|<2$ and within $\frac18$ of $\zeta$, with derivative within $\frac18$ of $1$, by (11.1); $M,|a|\le e<\frac1{20}$; (S1)-(S5) and 2.1 are (B1)-(B4); $p\ge0$.

**11.5 Chart.** This is [B Lemma 13.2] with numbers. Notation as there; $M=e$, $0<a\le e$, $0\le c_K^2=M^2-a^2\le e^2$. The map of [B Section 3] is $\tilde f=\zeta+q(f-\zeta)$ with a cut-off $q$, $|q'|\le3.5$. By (11.1) $|\tilde f-\zeta|\le10^4e^2$ and its differential is $\le5\cdot10^4e^2\le10^{-80}e$.

*Kerr functions.* Let $r\ge0.6$, $W=z_W+iY_W=\tilde f(\zeta)$, $\mathcal R=|W|\ge0.59$. The radicand satisfies $(\mathcal R^2-c_K^2)^2\le(\mathcal R^2+c_K^2)^2-4c_K^2z_W^2\le(\mathcal R^2+c_K^2)^2$, so
$$\mathcal R\le X_W\le\mathcal R+e^2 .\tag{11.2}$$
The gradient of the root of the radicand is $\le2\mathcal R(\mathcal R^2+c_K^2)/(\mathcal R^2-c_K^2)\le2.01\mathcal R$, so $|\nabla X_W|\le1.02$, and $|\nabla y_W|\le2.1/X_W$ as $|z_W|\le X_W$. $r_B=X_W+e>\frac12$. For $r_B\ge\frac12$ put $(r_B+ia)\Delta_B^{-1/2}=1+\epsilon'$. Comparing coefficients in $1/r_B$ with $(1+\frac e{r_B})(1-\frac{2e}{r_B}-\frac{e^2}{r_B^2})^{-1/2}$ gives $|\epsilon'|\le2.1e/r_B$, $|r_B\partial\epsilon'|\le2.2e/r_B$. As $\Delta(r')\ge0.99r'^2$ for $r'\ge\frac12$, $|\Phi-\varphi|\le2.1e$ and $|r_B\partial(\Phi-\varphi)|\le2.1e$. Hence $|q_5|\le10e$, $|r_Bq_5'|\le20e$.

*The map $\Psi$.* $\Psi_1+i\Psi_2=Y_W\mathrm e^{i\varphi}(1+q_5(r_B))$, $\Psi_3=z_W+ey_W$. Since $Y_W\le X_W\le r_B$, the map $(Y_W\mathrm e^{i\varphi},z_W)\mapsto\Psi$ is the identity plus a map with derivative $\le10e+20e\cdot1.02+4e\le40e$. With $\tilde f$ the derivative of $\Psi-\mathrm{id}$ is $\le50e$, and $|\Psi-\mathrm{id}|\le2.1\cdot10e+2e\le25e$ for $0.6\le|x|\le2$. Multiply $\Psi-\mathrm{id}$ by a smooth cut-off, $1$ for $r\ge0.9$, $0$ for $r\le0.7$, with derivative $\le10$. The derivative is then $\le50e+250e<1$ everywhere, so $\Psi$ is a diffeomorphism of $\mathbb R^3$. It commutes with the rotations about the axis.

*Position of the surface.* On $|x|=1$ $\tilde f=f$, so $|\mathcal R-1|\le10^4e^2$, and by (11.2) $|r_B-1-e|\le(10^4+1)e^2$. $|\Psi|^2=(r_B^2+a^2)\sin^2\theta_B+r_B^2\cos^2\theta_B$ lies between $r_B^2$ and $r_B^2+e^2$. So $\big||\Psi|-1-e\big|\le2\cdot10^4e^2\le10^{-80}e$. This is statement 5.

*Time.* $T=t+h_2$, where $h_2=\int_1^{r_B}\frac{2Mr'}{\Delta}dr'$ is $\le10e$ with gradient $\le10e$ for $0.6\le r\le1$. After multiplication by the same cut-off its gradient is $\le200e$. As in the base text $(T,\Psi)$ is a smooth change of coordinates, $g$ is $C^1$ in it, smooth on the closed body, and has the form [B 13.2] outside.

*Signs.* $g(\partial_T,\partial_T)=-F<0$ inside and $-F_K<0$ outside. By [B 2.6] and [B 4.2]
$$|f^t|\le16\pi\frac mY\big(|G^{tt}W_t|+|G^{t\varphi}W_\varphi|\big)\le10^3e^2\mathsf Q^2\varpi$$
in the ball. *First term:* $|W_t|=c_0^{\rm B}\varepsilon_s^{1/2}\varpi^2|\chi|I_1$ with $16\pi c_0^{\rm B}\varepsilon_s^{1/2}\le12e^2$, and $m,I_1,|G^{tt}|,\varpi/Y$ are $\le1.01$, so it is $\le20e^2\mathsf Q\varpi$. *Second term:* $G^{t\varphi}=Fe^2\alpha/R^2$, $|W_\varphi|=(c_0^{\rm B})^2\varpi^4\chi^2|I_2|$ with $16\pi(c_0^{\rm B})^2=12e^3$, so it is $\le100e^5\mathsf Q^4\varpi$, and $e^3\mathsf Q^2\le1$. So $K_{\rm reg}$ and $K_{\rm rad}$ of [B Section 3] are $\le10^3e^2\mathsf Q^2$ (one integration over a length $\le1$, and $|d\theta|\le2$ for $r\ge\frac12$). Then $|d\lambda^t|\le2\cdot10^3e^2\mathsf Q^2$ on the shell, $|\lambda^t|\le10^4e^2\mathsf Q^2$ if $\lambda^t$ is $0$ at one point, and after the cut-off, whose derivative is $\le10$, $|d\lambda^t|\le10^6e^2\mathsf Q^2$. Hence $|K^t|\le10^7e^2\mathsf Q^2\le10^{-30}e$. Hence $g^{-1}(dT,dT)=G^{tt}+m^{-1}|\nabla h_2-K^t|^2\le-0.9$. Further $dT(w^\sharp)=G^{tt}w_t+G^{t\varphi}w_\varphi+m^{-1}v_i(\partial_ih_2-K^t_i)$. Here $w_t=-\varepsilon_s^{1/2}(\hat\tau+2e^2B(s))^{1/2}$ and $-G^{tt}=\frac1F-e^4Fy\alpha^2/R^2$. By 11.2 and (C17) the root and $-G^{tt}$ differ from $1$ by less than $10^{-20}$, so $G^{tt}w_t\ge0.95\,\varepsilon_s^{1/2}$. As $w_\varphi=c_0^{\rm B}\varpi^2\chi L_1$ and $c_0^{\rm B}\le1.01e\varepsilon_s^{1/2}$, $|G^{t\varphi}w_\varphi|\le10e^3\mathsf Q^3\varepsilon_s^{1/2}$. As $v_\varpi=c_0^{\rm B}\varpi\partial_z\chi/R$, $v_z=-c_0^{\rm B}(2\chi+\varpi\partial_\varpi\chi)/R$ and first derivatives are $\le40\mathsf Q$, $|v|\le10^2c_0^{\rm B}\mathsf Q\le200e\mathsf Q\varepsilon_s^{1/2}$. So $dT(w^\sharp)\ge0.9\varepsilon_s^{1/2}>0$. Outside $g^{-1}(dT,dT)=-(1+2Mr_B/\Sigma_K)<0$. $\partial_T$ is timelike and tangent to the surface of the body, so this surface is timelike.

**11.6 End of the proof of Theorem 1.** $\mathcal B=\Psi(\lbrace|x|\le1\rbrace)$. $\varepsilon=p+\varepsilon_s\ge\varepsilon_s>0$. $w_\varphi=c_0^{\rm B}L(s)$ and $\psi=c_0^{\rm B}y\chi$ are not identically $0$, as $\chi$ and $L_1$ differ from $AG$ and $\lambda$ by at most $r_0$ and $G>0$ inside. $r_B>\frac12$ outside, where $\Delta_B>0$ and $\Sigma_K>0$, so there is no horizon and no ring. The argument holds for every $0<e\le\nu_0^2=10^{-100}$. QED

## 12. Constants, conditions, programs

COMPUTED (`consts.out`; bounds for all $j\in[\frac12,1]$, from the 32 intervals; upper bounds, for $c_0,b_\ast$ lower bounds; `second_constants.out` confirms every entry):

| quantity | bound | quantity | $\log_{10}$ of the bound |
|---|---|---|---|
| slope $b_0$ in Section 7 | 0.454 | $C_{\rm tot}=C_M$ | 11.18 |
| $\mathcal X$ | 42.4 | $K$ | 37.30 |
| $\mathsf E$ | 7445 | $C_S$ | 14.43 |
| $\mathsf B$ | 19374 | $\mathfrak B$ | 3.85 |
| $\log_{10}c_\chi$ | 8.85 | $c_0$ | $-2.29$ |
| $\log_{10}\mathbf v$ | 10.03 | $b_\ast$ | $-45.93$ |
| $\log_{10}\mathbf a$ | 10.77 | $K_p$ | 36.52 |
| $\log_{10}\mathbf b$ | 11.12 | $\mathsf Q$ | 22.59 |

Conditions, verified on all of $[\frac12,1]$: (C1) $\lVert s\rVert\le\frac18\Lambda R_0$ in the core, also with $\chi$ changed by $r_0+\frac{c_0}4$, $\rho_b<0.0065$, $Z>10^6$, $\mathsf l>5$. (C2) $\epsilon_p<10^{-6}$, $5\epsilon_p<10^{-3}\rho_b$, $e_D\mathsf l<0.005$. (C3) with $x=500/R_0$ and $q=2\cdot1.02^2t_5/\rho_\ast$: $q/\gamma_0+45x^2<x$, $q+4x^2<x$, $x+\frac12c_\kappa<\epsilon_p$. (C4) $100\epsilon_p+2000/R_0+60c_Ar_A<\frac14$, $\gamma_0>3$. (C5) $c_Ar_A<0.01$. (C6) $\epsilon_3<0.1$. (C7) $c_\kappa(C_N+1)<\frac1{16}$. (C8) $12C^0<\frac Z2$. (C9) the coefficient of $\mathbf v$ in Lemma 7.2 is $<0.005$, $\epsilon_c^-<0.001$. (C10) $b_0<0.9$. (C11) $2Z>2.03/\rho_b$. (C12) with the bounds $p$ of $B(s)$ and $\vartheta$ from Section 9: $8e_1^3p_B<0.01$, $4e_1^2p_B<0.05$, $e_1^3p_\vartheta<0.01$. (C13) the majorants exist. (C14) $\beta_0:=(3\Lambda R_0+\lambda^2A\mathsf Y)(r_0+\frac{c_0}4)<h_B$ and $1.1\beta_0+0.01(r_0+\frac{c_0}4)h_u<h_B$. (C15) $\epsilon C_M\le\frac12$. (C16) $e_0\le e_1$, $r_0h_X<\frac{|X_0|}{100}$, $r_0+\frac{c_0}4<1$, (11.1), and the conditions of Theorem 10.3. (C17) $e_0\mathsf Q^2<10^{-40}$, $4e_0K_p<0.01$.

*Order in which the constants are fixed.* $\rho_b,R_0$; then $r_A,r_0$ and the weights; then $C_{\rm tot},C_M,C_S,K$; then $b_\ast$; then $\nu_0$. Nothing depends on $N'$ or $n$.

*Programs.* They are written in Python with the library python-flint for ball arithmetic. `check.py` also uses mpmath. The output of each program is in the file with the same name and the ending `.out`.

- `prof.py` proves the facts of Section 3 (assertions).
- `rows.py` contains the rows. `exact.py` proves Lemma 2.0(a) and the orders in Lemma 2.1.
- `consts.py` evaluates the constants and conditions.
- `consts2.py` evaluates them a second time with separate code for the profile, the majorants and the formulas of Sections 4 to 8 and 10. It shares with `consts.py` the rows and the bounds for $\Xi_0$ in Section 9, so it does not test these.
- `second_constants.py` uses none of the programs above. It has its own rows (`second_rows.py`) and its own bounds for $\Xi_0$. It also compares about 100 rounding constants of Sections 3 to 11 with the inequalities they come from. It confirms all conditions on $[\frac12,1]$. The rows in `second_rows.py` are derived again from the formulas of the base text and pass an exact test of the leading parts in Lemma 2.1. They are not a blind test of `rows.py`.
- `compare.py` compares `second_constants.py` with `consts.py` at $j=\frac12,\frac58,1$. Of 38 quantities 34 agree to a relative $10^{-9}$. $K$ and $K_p$ differ by 1 percent, $v_0$ by less than $10^{-4}$, and $\mathsf Q$ by a factor between 1.7 and 2.8. The reason is that the two programs use different valid bounds for $y$, $v_0$, $u_0$ and $\vartheta_0$.
- `second_exact.py` tests (4.4) in exact arithmetic for 20 random fields, and two statements of Lemma 3.1.
- `check.py` runs `prof.py`, `consts.py`, `consts2.py`, `exact.py` and the tests named in this text.

*Controls.* With $\nu_0=10^{-45}$, with $R_0=2\cdot10^{16}$ and with $\rho_b=0.007$ the conditions in `consts.py` are violated. Changed formulas in `rows.py` and changed numbers in `prof.py` are detected by the exact identities, the tests and the assertions. For `consts.py` alone this would not be so: a bound that is too small makes the conditions easier. So `check.py` compares all 161 bounds and quotients of `consts.py` with those of `consts2.py`, at $j=\frac12,\frac58,1$. They agree to a relative $10^{-40}$. Four planted errors are noticed. If the 448 numbers in the formulas of `consts.py` are changed one at a time, 432 changes are noticed. The other 16 are numbers without influence at $j=1$: they stand in a branch of a maximum or minimum that is not attained, in the cut of a convergent series and its remainder, in the early exit after (C10), or in the printed largest $e_\ast$. This comparison finds slips between text and program. For the shared formulas of Section 9 it finds only a slip in one of the two files. It cannot find an error in an estimate of the text. The comparison with the bounds in T7 has no control, because none is meaningful there.

*Margin.* With the bounds of `consts.py` the same parameters allow all $e\le10^{-91.77}$ on $[\frac12,1]$. $b_\ast$ is proportional to $C_S^{-2}$, so at $e=10^{-92}$ the constant $C_S$ could grow only by a factor $1.14$. The theorem is therefore stated with $10^{-100}$. COMPUTED, by `consts.py` and by `second_constants.py`: with $\nu_0=10^{-50}$ all conditions hold on $[\frac12,1]$ also if $C_M$ is replaced by $25C_M$ (and $C_S$ with it), and also if $C_S$ is replaced by $100C_S$. With $150C_S$ they fail.

*Where an error would matter most.* The derivation of each bound in Sections 7, 8 and 10; the assignment of weights in Section 6; steps (ii) and (iii) of Lemma 10.1; the points of $S$ in 11.1. The programs test the formulas, the constants and the leading linear problem. They do not test the logic of these estimates.

## 13. The base text, section by section

| base text | here |
|---|---|
| 1 (statement, limits) | Replaced by Theorem 1: the unspecified $e_0(j)$ becomes $10^{-100}$ for $\frac12\le j\le1$. Theorem 1.2 there is replaced by Theorem 10.3 and 11.1. |
| 2 (equations, $\Theta$, Lemmas 2.1, 2.3, Prop. 2.2) | Unchanged, because these are identities for the same law, without constants. |
| 3 (matching, Theorem 3.1) | Unchanged. Its hypotheses contain only the numbers $\frac18$, $\frac1{20}$. They are verified in 11.4 with (11.1). |
| 4 (scaling, Lemmas 4.1, 4.2) | Formulas and leading parts unchanged, because the law and the scaling are the same. "Holomorphic on bounded sets for $\lvert\mu\rvert<\mu_1$" is replaced by the majorants of Section 9. $r\partial_r$ rows are replaced by $V$ rows (2.2). |
| 5 (explicit state) | Unchanged, because the formulas are exact for every $j>0$. Remark 5.3 is not used. |
| 6 (finitely many harmonics) | Unchanged, used only for solvability in Lemma 2.3. The size of the inverse is replaced by Lemmas 3.1, 7.1 to 7.4. |
| 7 (characteristic coordinates, critical curve, level) | Replaced by Section 5 (adapted path). |
| 8 (norms, characteristics, Abel operator) | Replaced by Section 4 and Lemma 5.2. |
| 9 (gauge lemma) | Not needed: the problem is solved as a series, and Newton's step solves the full linear equation exactly. |
| 10 (linear theorem, constants $C,N,K,r_0,\mu_0$) | Replaced by Theorem 8.1 with explicit constants. |
| 11 (Newton iteration) | Replaced by Lemmas 10.1, 10.2 and Theorem 10.3. |
| 12 (regularity) | Replaced by 11.1: the solution is analytic in a neighbourhood of the closed ball. |
| 13.1 (pressure, constant $C$) | Formula (13.1) unchanged; the estimate is replaced by 11.3. |
| 13.2 (chart, constants $C$) | (13.2) unchanged, because it is the Kerr metric; Lemma 13.2 is replaced by 11.5. |
| 13.3 (end of the proof) | Replaced by 11.4 and 11.6. Lemmas 13.3 and 13.4 and Section 13.4 are not used. |
| 14 (textbook facts) | Used here: zeros of Bessel functions, Gronwall, Chebyshev, Schwarz reflection (inside Theorem 3.1). |
| 15, 16 (numerics, summary) | Not used. |

*Not claimed.* Nothing for $|a/M|$ outside $[\frac12,1]$. Nothing on the largest possible $e_0$, on uniqueness of the body, on stability, or on compactness of physical interest.
