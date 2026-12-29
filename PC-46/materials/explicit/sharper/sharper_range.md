# Perfect-fluid bodies with exact Kerr exterior: a larger explicit range of compactness for $a/M=1$

This text has not been refereed by a journal. It is a supplement to `explicit.md` in the folder above, "Perfect-fluid bodies with exact Kerr exterior: an explicit range of compactness", which is called [E] here. [E 7.2] means Section or Lemma 7.2 there. [B ...] is the base text `proof.md`. Notation, norms and labels (PROVED, COMPUTED, TEST) are those of [E]. Everything that is not mentioned below is used as it stands in [E], with $j=a/M=1$.

## 1. Result

[E, Theorem 1] covers $\frac12\le a/M\le1$ and $0<e\le10^{-100}$. For the single value $a/M=1$ the range is larger.

**Theorem C.** Let $a/M=1$ and let $e$ be any number with
$$0<e\le e_\ast:=10^{-16}.$$
There are a set $\mathcal B\subset\mathbb R^3$, the image of the closed unit ball under a smooth diffeomorphism of $\mathbb R^3$ that commutes with the rotations about the axis, and a stationary, axisymmetric Lorentzian metric $g$ of class $C^1$ on $\mathbb R\times\mathbb R^3$ with the following properties.

1. Outside $\mathcal B$, $g$ is exactly the Kerr metric with mass $M=e$ and $a=M$, in one Kerr-Schild chart. There is no horizon and no ring singularity outside $\mathcal B$.
2. On $\mathcal B$, $g$ is smooth up to the boundary from inside and solves $G_{ab}=8\pi T_{ab}$ for a perfect fluid with the law $p=\varepsilon-\varepsilon_s$, $\varepsilon_s=\frac{3e}{4\pi}(1-\frac{16}5e)$.
3. $\varepsilon\ge\varepsilon_s>0$ on $\mathcal B$, $p>0$ inside, $p=0$ on $\partial\mathcal B$.
4. The four-velocity is smooth on $\mathcal B$ up to the boundary and tangent to $\partial\mathcal B$. It has a rotational part and a meridional part, and neither vanishes identically.
5. In the Kerr-Schild chart $\big||X|-1-e\big|\le30e^2$ on $\partial\mathcal B$.

So $M/R$ takes every value $e/(1+e)$, $0<e\le10^{-16}$, up to a relative error $30e^2$, where $R$ is the coordinate radius of any point of the surface. The reflection $\varphi\to-\varphi$ gives the same for $a/M=-1$. The range is still far below the $M/R$ of known bodies (for the Sun $M/R$ is about $2\cdot10^{-6}$), and $10^{-16}$ is not an estimate of the largest possible value.

*What the proof rests on.* The statements of [B] and [E] that are quoted; the changed steps in Sections 3 to 11, which are written out; the inequalities of Section 12 and the profile bounds of Section 3, evaluated in ball arithmetic. There is no machine-checked proof of the estimates. Section 13 says what the programs do not test.

*Margin (COMPUTED).* With the same parameters all conditions hold at $\nu=3.1623\cdot10^{-8}$, that is $e=10^{-15}$, but there a factor $1.4$ in the constant $C_S$ would spoil them. At $e=10^{-16}$ they hold with $100\,C_S$ in the place of $C_S$. If every bound in the list of Section 9 is multiplied by $1.1$, they hold with the parameters $h_\chi=10^6$ on paths and $c_0=10^{-8}$. With the parameters of Section 3 condition (D6) fails in this last test.

## 2. What is changed

| step | in [E] | here | Section |
|---|---|---|---|
| start of Newton's iteration | $\Xi_0$, residual of order $\mu$ | partial sum $\hat\Xi$ of the series to order $\mu^9$ | 4, 10 |
| $\chi'$, coefficients $i\ge0$ | Gronwall, factor about $2\cdot10^4$ | Green functions, factors $S_\beta,S_E,k_V,k_{\mathrm e}$ | 7 |
| $i_0,j_0,c_D$ | $0.0502$, $0.0263$, $0.0907$ | $0.2018$, $0.1022$, $0.4308$ | 3 |
| $y\chi'$ | $\mathsf Y$ times the sup norm | integral norm with the factor $\rho^2$ kept | 7 |
| $1/y$ in $X'$ | $4.04\,t_5$ | $4.05/R_0+2t_5\epsilon_p$ | 8 |
| values at $\rho_b$ in Lemma 4.2 | full core norm | only the coefficients that enter | 6 |
| lower-order terms | $e_1^{-1-k}\mathrm{Maj}(e_1)$ | power series in $e$, orders that vanish identically removed | 9 |
| constants | one maximum over all unknowns | one linear inequality for the vector of all bounds | 9 |

## 3. Parameters and profile bounds

$j=1$, $\Lambda=AM_\ast/4$, $\rho_b=0.005$, $R_0=3\cdot10^{10}$, $Z=4\rho_b^2R_0=3\cdot10^6$, $\nu=10^{-8}$, $e_0=\nu^2$, $\nu_1=10^{-5}$, $c_\kappa=10^{-10}$, $r_A=10^{-4}$, $r_0=10^{-20}$, $c_0=2.5\cdot10^{-7}$. $T_5,T_3,t_5,\mathsf Y,e_w,e_D,e_B,c_N,c_V,\mathsf l$ are the expressions of [E 4.2, 4.3, 7] with the new $R_0$. $Z_1=1.02T_5$, $\mathsf Y_c=\frac12(Z+\rho_1)$. The rings $\mathcal W_a^\sigma$, $\mathcal T_n$, $\mathcal P$ and all norms are those of [E 4.2, 6, 10.1] with $\nu_0$ replaced by $\nu$. In particular an element $\sum_n\mu^nc_n$ of $\mathcal K$ has the norm $\sum_n\nu^n|c_n|$: absolute values are taken order by order.

COMPUTED (`range_prof.py`; it runs `prof.py` of [E] with 700 bits and adds the following):

- $j_0\ge0.102266$, $i_0\ge0.201826$, $c_D\ge0.430854$ in (P2) and Lemma 3.1 of [E]. For $n\le30$ the integrals $J_n,I_n,a_1,a_2$ are evaluated termwise. For $n>30$ restrict to $|x-\rho_\ast|\le0.3(n+1)^{-1/2}$ as in (P2) and use $\mathsf D_n\ge\varphi_n(1)\ge1-\mathsf t/(2n+\frac52)$.
- $F_p=\sup_{[0,1]}|(\rho\partial_\rho)^pm|$: $F_2\le17.45$, $F_3\le95.96$. $s_G:=\sup_{[0,1]}|\rho G'|\le5.341$.
- $K_4=M_\ast^{-1}\sum|G_k|(k+2)^4\rho_1^{k+2}\le1.95\cdot10^5$, $K_{G,2}=\sum|G_k|k^2\rho_1^k\le998.6$, and $K_1=M_\ast^{-1}\sum|G_k|(k+1)^2\rho_1^{k+1}\le4343$, the number $K_1$ of [E 5.1].
- $c_3=\sup_{n\ge1}\sqrt{n+1}\,n\int_0^1\frac12\ln^2\frac x{\rho_\ast}\,(1-2.9(x-\rho_\ast)^2)^{n-1}dx\le1.0453$, and $c_{3G}\le9.168$ with the extra factor $G(x)$ under the integral.
- $S_\beta\le0.558$, $S_E\le6.04$, $k_V\le11.64$, $k_{\mathrm e}\le3.05$, defined in Section 7.

*Reasons.* $c_3$, $c_{3G}$: upper sums for $n\le300$; for $n>300$ use $\ln^2(x/\rho_\ast)\le2c\,(x-\rho_\ast)^2$ on $[\frac14,1]$ and a decreasing bound on $[0,\frac14]$. $S_\beta,S_E$ for $n\le20$: the solution is a power series, evaluated at the midpoints of 1000 cells; on a cell $|V'|\le\frac14|\text{source}|+\frac3{2x}|V|+\mathsf t|\chi|$ and $|\chi|\le\mathsf l\sup|V|$. The part of these series that is left out is below $10^{-150}$, by the ratio $\mathsf t/((k+1)(k+2n+\frac52))$ of consecutive coefficients. $k_V,k_{\mathrm e}$ for $i\le9$: geometric grid with 2500 cells, value at the midpoint plus a derivative bound from the differential equation. Large indices: let $M=\sup_{(0,1)}|V|$. Then $|\chi(x)|\le\int_x^1(\frac xs)^{2i}M\frac{ds}s$, so the term $\lambda^2\chi$ contributes to $V$ at most $\mathsf t\int_0^x(\frac sx)^{3/2}\frac{1-s^{2i}}{2i}M\,ds\le\frac{\mathsf t}{2i+1}M$. This is a contraction for $i\ge4$. It gives $k_V$, $k_{\mathrm e}$ for $i\ge10$ and $S_\beta$, $S_E$ for $n>20$.

## 4. Start state

**4.1 Definition.** `range_start.py` computes for $k=1,\dots,q$, $q=9$, polynomials $\Xi^{(k)}\in\mathcal A$ with dyadic coefficients. They are obtained by solving the linear problem of [E Lemma 2.3] order by order in ball arithmetic and taking midpoints. $\chi^{(k)}=b^{\ast(k)}=0$ on $S$ holds exactly, because the constant coefficient is minus the sum of the others, and $\mathsf H^{(k)}$ is the exact solution of (2.1) for the rounded $B^{\ast(k)}$. Put
$$\hat\Xi=\Xi_0+\sum_{k=1}^q\mu^k\Xi^{(k)}.$$
So $\hat\Xi\in\mathcal A\otimes\mathcal K$ and $\hat\Xi\equiv\Xi_0$ mod $\mu$. [E Lemma 2.3] applies at $\hat\Xi$ and at every later state of Newton's iteration, and by uniqueness the formal solution is $\hat\Xi+\sum d_n$ with the steps $d_n$ of the iteration that starts at $\hat\Xi$. It does not matter how the $\Xi^{(k)}$ were found.

**4.2 Residual, orders $\le q$ (COMPUTED).** Let $W$ be the norm with $W(\rho^kT^i)=\rho_1^kZ_W^{|i|}$, $Z_W=4\cdot10^{11}\ge Z_1$ (D1). It is at least as large as every norm in which rows are measured on paths, on tubes, on $S$ and in the core. All rows are evaluated at $\hat\Xi$ as power series in $\mu$ to order $q$. Each coefficient is a Laurent polynomial in $T$ whose coefficients are polynomials in $\rho$ with ball coefficients, plus a number that bounds the omitted part in $W$. The program keeps this enclosure under sums, products, $\exp$, $\ln$, inverse and root. The order $0$ vanishes by [E Lemma 2.2].

**4.3 Residual, orders $>q$ (PROVED, numbers COMPUTED).** The residual of row $i$ is $\sum_n\mu^nr_n$ with functions $r_n$ of $(\rho,T)$. The Laplacians, $V_\chi$ in (S1), and the fields themselves in (S2) to (S4) have no orders $>q$ at $\hat\Xi$, and in (S1) the only term of order $>q$ is $-\frac12\mu^{q+1}X^{(q)}$. For the rest let $c_n$ be the coefficient of $\mu^n$ in the majorant of $\mathcal G_i=e^{k}\cdot$(row without second-order part), [E Section 9], where $e=\mu^2$ and each atom $\sum\mu^nf_n$ is replaced by $\sum\mu^n|f_n|$. Then the orders $>q$ contribute at most
$$\sum_{n\ge2k+q+1}c_n\nu^{n-2k}.$$
The terms $n\le80$ are summed. For $n>80$ use $c_n\nu^{n-2k}\le(\nu/\nu_1)^{81-2k}c_n\nu_1^{n-2k}$ and the value of the majorant at $\nu_1$, with the atoms of 9.2. At $\nu_1$ the orders $n\ge1$ of $s$ add up to $0.0063\,\Lambda T_5$ on paths, so there the series below for the laws can exceed the atoms of 9.2, by less than one percent. This does not matter: divided by the row weights, the orders $n>80$ contribute less than $10^{-200}$. The atoms that are compositions need their own series:

- Laws. $s=y\hat\chi$ is itself a series in $\mu$. In the core $|s_n|\le\mathsf Y_c\lVert\hat\chi^{(n)}\rVert$. On paths $|s_n|\le\mathsf Y\lVert\hat\chi^{(n)}\rVert_1$ for $n\ge1$, where $\lVert\cdot\rVert_1$ is the norm with $Z_1$ in the place of $Z$, and $|s_0|\le1.1\Lambda T_5$, because $\hat s=-\Lambda\tau\hat m$ with $|\hat m|_{3/2}\le1+\frac1{16}$ on the tube, and the part of $\hat m$ that comes from the orders $n\ge1$ of $\hat\chi$ is below $10^{-4}$. $L_1,L',I_2,B',B(s)$ are bounded by inserting this series into $\sum E_ks^k$ and its relatives.
- $J_1=e^{-2}\int_0^1[(\hat\tau+2e^2B(ts))^{1/2}-\hat\tau^{1/2}]dt$ with $\hat\tau=\mathrm e^{-2e}(1+e^3\vartheta)$ has the majorant
$$e^{-2}\,\mathrm e^{e}\big(2-(1-e^3\bar\vartheta)^{1/2}\big)\Big[1-\Big(1-\frac{2e^2\bar B\,\mathrm e^{2e}}{1-e^3\bar\vartheta}\Big)^{1/2}\Big],$$
with the majorant series $\bar B,\bar\vartheta$ of $B(s)$ and $\vartheta$.

$b_0$ denotes the largest of these bounds (4.2 plus 4.3), each divided by the row weight of Section 9.

## 5. Path

Write $\hat\chi=AG+D$, $D=D_0(\rho)+D_T$, where $D_T$ contains the harmonics $m\ge1$, and $D_0=\sum_{n\ge1}\mu^nD_0^{(n)}$. For real numbers that depend on $D_0$ linearly the norm of $\mathcal K$ is used, for example $|D_0(\rho_\ast)|=\sum_n\nu^n|D_0^{(n)}(\rho_\ast)|$, and $\sup|D_0|=\sum_n\nu^n\sup_{[0,1]}|D_0^{(n)}|$. Let $\lVert D_0\rVert_{(p)}=\sum_n\nu^n\sum_k|D_{0,k}^{(n)}|(k+2)^p\rho_1^{k+2}$, and let $\delta_T=\sum_n\nu^n\sum_{m\ge1,k}|D^{(n)}_{m,k}|\big(1+(k+m)+(k+m)^2\big)\rho_1^k\,2Z_1^m$. Then $\delta_T$ bounds $D_T,V_{D_T},\bar V_{D_T}$, and $2\delta_T$ bounds $\bar V\bar VD_T$, on all paths and tubes.

**Lemma 5.1' (PROVED).** Put
$$h_0=\frac{|D_0(\rho_\ast)|}{AG(\rho_\ast)},\quad h_1=\frac{|\rho D_0'+2D_0|(\rho_\ast)}{AG(\rho_\ast)},\quad H_0=\frac{1.67\sum_n\nu^n\sum_k|D^{(n)}_{0,k}|\rho_1^k}{AG(\rho_\ast)},\quad H_T=\frac{1.67\,\delta_T}{AG(\rho_\ast)} .$$
Let $0<x\le10^{-3}$, $H_0+H_T\le10^{-3}$ and (D2)
$$\tfrac1{\gamma_0}\big[45x^2+2\cdot1.02^2\tfrac{t_5}{\rho_\ast}+1.01(h_1+55H_0x+6H_T)\big]<x,\qquad4x^2+2\cdot1.02^2\tfrac{t_5}{\rho_\ast}+1.01(h_0+1.1h_1x+55H_0x^2+1.1H_T)<x,$$
and put $\epsilon_p=x+c_\kappa$. If also (D3) $100\epsilon_p+\frac{2000}{R_0}+60c_Ar_A+70(H_0+H_T)+2h_1<\frac14$, then [E Lemma 5.1] holds with $\hat\Xi$ in the place of $\Xi_0$, with $|P_0|\le x$, and with $r_0h_\chi$ in the place of $r_0$ as the bound for $\sum D_i$.

*Proof.* Put $h=D/(AG)$ and $\rho=\rho_\ast\mathrm e^\ell$. For complex $|\ell|\le0.2$ one has $|\rho|\le\rho_1$ and $|G(\rho_\ast)/G(\rho)|=|\mathrm e^{-\psi(\ell)}\mathrm e^{2\ell}|\le\mathrm e^{0.112+0.4}\le1.67$. By Cauchy's estimate the Taylor coefficients in $\ell$ of the two parts of $h$ are $\le5^kH_0$ and $\le5^kH_T$. As $\rho G'/G=-2$ at $\rho_\ast$, the coefficient of $\ell$ in the part with $D_0$ is $h_1$ in norm. Insert this in (5.3) of [E]. As $|h|\le10^{-3}$, passing to $\ln(1+h)$ and to its derivative costs a factor $\le1.01$. So by (D2) the right side of (5.3) maps the ball of radius $x$ into itself. The new terms add at most $70(H_0+H_T)+2h_1$ to the Lipschitz constant, because the second derivative of $h$ in $\ell$ is $\le51(H_0+H_T)$, $\gamma_0>3$, and the derivatives of $D_T$ in $g$ are contained in $\delta_T$. In the induction step of [E Lemma 5.1] only the total Lipschitz constant $\frac14$ and the bounds $D_i\le r_A\kappa_i2^{-i-1}$, $\sum D_i\le r_A$ are used. Finally $|P_n|+\kappa_n\le x+\frac18\kappa_0+\kappa_0\le\epsilon_p$. QED

In (C7) the number $C_N$ has the additional term $\frac{4.8}{AM_\ast}\big(\lVert D_0\rVert_{(1)}+\lVert D_0\rVert_{(0)}+3\rho_1^2\delta_T\big)$ for the shift of $D$ on the tube.

**Lemma 5.2' (PROVED).** On an adapted path $|\hat m-m|_{3/2}\le\frac12\ln^2(x/\rho_\ast)\,\epsilon_2$ with
$$\begin{aligned}\epsilon_2={}&1.01(F_3\epsilon_p+\tfrac12K_4\epsilon_p^2)+3.5\epsilon_p(F_2+F_3\epsilon_p+K_4\epsilon_p^2)+3.06\,t_5K_1\\&+\frac{1.05}{AM_\ast}\Big(\sup|(\rho\partial_\rho)^2\rho^2D_0|+\lVert D_0\rVert_{(3)}(\epsilon_p+3t_5)+8\rho_1^2\delta_T\Big)+\frac{10r_0h_\chi}{AM_\ast}.\end{aligned}$$
If $\epsilon_3=\frac12c_{\ln}\epsilon_2\le0.1$ (C6), then for $0\le a\le\frac32$
$$\Big|f(\hat s)-\sum f_n\tau^nm^n\Big|_{1,a}\le c_3\epsilon_2\sum|f_n|R^n(1+n)^{a-1/2},$$
and the same holds with the factor $AG(x)$ on the left and $Ac_{3G}$ in the place of $c_3$.

*Proof.* As in [E 5.1], $\hat m-m$ and its first $\ln x$ derivative vanish at $\rho_\ast$, and $\partial^2_{\ln x}\hat m=\mathrm e^g(1+c\ell)^2(\bar V\bar VN)^\wedge$. Expand $(\rho\partial_\rho)^2m$ at $x$ in powers of the ring element $\eta\ell$. The first coefficient is a real function of $x$ with supremum $F_3$, and the rest is $\le\frac12K_4\epsilon_p^2$. The factor $\mathrm e^g(1+c\ell)^2$ differs from $1$ by $\le3.5\epsilon_p$. The term $-2\rho G/(TM_\ast)$ gives $2t_5K_1$, and $G/(T^2M_\ast)$ is smaller by the factor $t_5$. The part with $D$ is $\frac1{AM_\ast}(\rho-\frac1T)^2D$, differentiated twice; for $D_T$ use $(k+2m+2)^2\le8(1+(k+m)+(k+m)^2)$. For the second claim, (C6) and [E (P1)] give $|\hat m|_{3/2},m\le1-2.9(x-\rho_\ast)^2$, so $|\hat m^n-m^n|_{3/2}\le n|\hat m-m|_{3/2}(1-2.9(x-\rho_\ast)^2)^{n-1}$. Integrate and use the definition of $c_3$, $c_{3G}$. QED

By the same expansion, on paths and tubes $|\hat\chi_\Xi-AG(x)|_{3/2}\le\epsilon_\chi$ and $|\hat\chi_\Xi|_{3/2}\le c_X=AG(0)+\epsilon_\chi$ with
$$\epsilon_\chi=A(1.001s_G\epsilon_p+\tfrac12K_{G,2}\epsilon_p^2)+\sup|D_0|+1.01\epsilon_p\sum_{n,k}\nu^n|D_{0,k}^{(n)}|k\rho_1^k+\delta_T+r_0h_\chi .$$

*Laws of the state.* Write $E=\sum E_k(-s/\Lambda)^k$, $\beta=\sum\beta_k(-s/\Lambda)^k$ for the laws of $\hat\Xi$, with $|E_k|,|\beta_k|$ the norms in $\mathcal K$. Put
$$r_L=\sum_k((k+1)|E_k|+|\beta_k|)R_0^k(1+k)^{3/2}+10r_0h_\chi,\qquad r_s=\frac{\mathsf Y}\Lambda\sum_kk(k+1)(|E_k|+|\beta_k|)R_0^{k-1}(1+k)^{3/2}+\frac{20\mathsf Y}{\Lambda R_0}r_0h_\chi .$$
$r_L$ bounds $L_1-\lambda$, $L'-\lambda$, $B'-\lambda^2A$ and $r_s$ bounds $yE_s$, $y(sE)_{ss}$, $y\beta_s$ in $\sup_x|\cdot|_{3/2}$, at every state within $r_0$ of $\hat\Xi$. In the core let $\mathsf s_c=A\,C_G+\lVert\hat\chi-\chi_0\rVert+r_0h_\chi^{\rm c}$, where $h_\chi^{\rm c}$ is the core weight of Section 10.

COMPUTED (rounded): $\epsilon_p\approx1.46\cdot10^{-8}$, $\epsilon_2\approx4.26\cdot10^{-5}$, $\epsilon_\chi\approx5.61\cdot10^{-8}$, $r_L\approx9.35\cdot10^{-8}$, $r_s\approx4.4\cdot10^{-13}$.

## 6. One field

**Lemma 4.5' (PROVED).** Let $\mathrm{Lap}_nF=S$, $a\in\lbrace0,\frac12,\frac32\rbrace$, $c_F=1.1(\lVert f\rVert'+\lVert S\rVert)$ the core bound of [E Lemma 4.3], and $100/(R_0Z)\le\epsilon_p$ (C2). Put
$$q_b(\lVert S\rVert,c_F)=\frac{\rho_b}4\Big(\lVert S\rVert+\frac{12}{Z-\rho_1}c_F\Big)+3\epsilon_pc_F,\qquad Q'=|\hat F(1)|_a+|\hat S|_{1,a}+q_b .$$
Then $|\hat V_F|_{\infty,a}\le1.1Q'$, $|\hat F|_{\infty,a},|\hat F|_{1,a+1}\le c_NQ'$, $|\hat{\bar V}_F|_{1,a}\le c_VQ'$. The same holds in the tube ring.

*Proof.* In the proof of [E Lemma 4.2] the value $\hat F(\rho_b)$ enters only through its coefficients $i<0$, because for $i\ge0$ the equation is integrated from $x=1$. It is enough to bound these and $\hat V_F(\rho_b)$ by $q_b$.

In $T$ at $\rho=\rho_b$ the coefficients with $i<0$ of $F$ and of $V_F$ sum up to at most $\frac{46.4}{R_0Z}c_F$ each (proof of [E Lemma 4.4(b)]; the number $10^{-20}$ there is $46.4/(R_0Z)$ with the parameters of [E]). For $i\ge0$ the coefficient of $T^i$ in $V_F$ is $\rho^{2i+1}g_i'$, which vanishes at $\rho=0$. Hence by (1.2) of [E]
$$V_{F,i}(\rho_b)=\rho_b^{-\nu}\int_0^{\rho_b}\tfrac14\rho^\nu\big(S-\tfrac{4\nu}\rho D_F\big)_i\,d\rho\qquad(i\ge0).$$
For $i\ge0$ the coefficient of $T^i$ in $\frac{4\nu}\rho D_F$ is the coupling term of (4.4), which has core norm $\le\frac{12}{Z-\rho_1}c_F$. By [E Lemma 4.4(b)] the weighted sum of the coefficients at each $\rho\in(0,\rho_b]$ is bounded by the core norm. This gives the first term of $q_b$. The change from $T$ to $\tau$ costs $\epsilon_pc_F$ for $F$ and for $V_F$. In sum the remaining terms are $\le(2\epsilon_p+\frac{92.8}{R_0Z})c_F\le3\epsilon_pc_F$. QED

## 7. $\chi$, $\alpha$ and the laws

All bounds of Sections 7 to 9 are for data of norm $\mathsf b=1$ and a solution $d$ of $D\mathcal F(\Xi)d=g$ at a state $\Xi$ within $r_0$ of $\hat\Xi$. $g_i^{\rm p},g_i^{\rm c}$ denote bounds for the right sides of the expressions (6.1) of [E] in row $i=1,\dots,5$ on the path and in the core, and $g_{(l)}^S$ the same on $S$. They contain the data and the small terms and are given in Section 9.

Split $\mathsf P=\beta'(s)-\lambda\chi_\Xi(2E'+sE'_s)(s)+(\text{norm}\le g_1^{\rm p})$ into $\mathsf P_{\rm main}+\mathsf P_{\rm err}$ with $\mathsf P_{\rm main}=\sum_n(\beta_n'-(n+2)\lambda AG(x)E_n')\tau^nm(x)^n$. By Section 5
$$|\mathsf P_{\rm err}|_{1,1/2}\le\mathrm{err}+g_1^{\rm p},\qquad\mathrm{err}=2\lambda\mathsf E\big(1.8\epsilon_\chi+(Ac_{3G}+c_3\epsilon_\chi)\epsilon_2\big)+c_3\epsilon_2\mathsf B .$$
$\mathsf P_{\rm main}$ has only coefficients $i\ge0$. Put
$$p_c=\mathsf B+2\lambda\mathsf s_c\mathsf E+g_1^{\rm c},\quad c_\chi=C_cp_c,\quad p_1=1.8\mathsf B+3.6\lambda c_X\mathsf E+g_1^{\rm p},$$
with $C_c$ from [E Lemma 7.1].

**Green functions.** For $i\ge0$ put $\chi_i=x^{2i}g_i$ and $b=2i+\frac52$. Equations (7.1) of [E] without errors are $V=x^{2i+1}g'$, $4x^{-3/2}(x^{3/2}V)'+\lambda^2\chi=\sigma$. The regular solution for $\sigma=0$ is $\varphi_i=\Phi_b(\mathsf tx)$. Let $\psi_i$ be the second solution with $\psi_i(1)=0$. $w_i=x^b(\varphi_i\psi_i'-\varphi_i'\psi_i)$ is constant. The solution that is regular at $0$ with $\chi(1)=0$ has
$$V(x)=\int_0^1K_i(x,s)\tfrac14\sigma(s)ds,\qquad K_i(x,s)=\frac{x^{2i+1}s^{3/2}}{w_i}\cdot\begin{cases}\psi_i'(x)\varphi_i(s)&s<x\\\varphi_i'(x)\psi_i(s)&s>x.\end{cases}$$
$k_V$ is the supremum of $|K_i(x,s)|$ over $i\ge0$ and $x,s\in[\rho_b,1]$. If an error $e_1$ is added in $x\chi'-2i\chi=V+e_1$, one integration by parts gives for $V$ the kernel $-\frac{x^{2i+1}s^{3/2}}{w_i}\psi_i'(x)\varphi_i'(s)$ for $s<x$ and $-\frac{x^{2i+1}s^{3/2}}{w_i}\varphi_i'(x)\psi_i'(s)$ for $s>x$. $k_{\mathrm e}$ is the supremum over $i$ and $x\in[\rho_b,1]$ of the integral of its modulus. $S_\beta$ and $S_E$ are the suprema over $n\ge0$ and $x\in[\rho_b,1]$ of $\sqrt{n+1}\,|V|$ for $\sigma=m^n$ and of $|V|/\sqrt{n+1}$ for $\sigma=(n+2)\lambda AGm^n$, on all of $(0,1)$, with $i=n$.

**Lemma 7.2' (PROVED).** Let $\mathbf v=|\hat V_{\chi'}|_{\infty,1/2}$, $\mathbf a_1=|\hat\chi'|_{1,3/2}$, $\mathbf b_1=|\hat{\bar V}_{\chi'}|_{1,1/2}$, $\mathbf a=|\hat\chi'|_{\infty,3/2}$, $\mathbf b=|\hat{\bar V}_{\chi'}|_{\infty,1/2}$ and
$$\bar e_0=5\epsilon_p(\lambda^2\mathbf a_1+p_1)+1.01e_D(\mathbf v+\mathbf b_1),\qquad\bar e_1=\epsilon_p(2.7\mathbf v+5\mathbf b),\qquad C_-=\sum_{k\ge0}\frac{\mathsf t^k}{(2)_k(\frac52)_k}.$$
Then
$$\begin{aligned}\mathbf v\le1.01\Big\{&S_\beta\mathsf B+S_E\mathsf E+k_V\Big[\tfrac14(\mathrm{err}+g_1^{\rm p}+\bar e_0)+\tfrac{1.02\rho_b}{10}\big(p_c+\mathsf B+2\lambda c_X\mathsf E+\tfrac{12c_\chi}{Z-\rho_1}\big)+2\epsilon_pc_\chi\Big]+k_{\mathrm e}\bar e_1\\&+C_-\Big[2(1+\mathsf t)\epsilon_pc_\chi+\tfrac14(\mathrm{err}+g_1^{\rm p}+\bar e_0)+\tfrac{\mathsf t}5\bar e_1\Big]\Big\},\end{aligned}$$
$$\mathbf a_1\le2\epsilon_pc_\chi+1.01(\mathbf v+\bar e_1),\qquad\mathbf b_1\le(1+5\epsilon_p)(2\mathbf a_1+(1+2\epsilon_p)\mathbf v),$$
$$\mathbf a\le2\epsilon_pc_\chi+1.01\,\mathsf l\,\mathbf v+\mathsf l\,\bar e_1,\qquad\mathbf b\le(1+5\epsilon_p)(2\mathbf a+(1+2\epsilon_p)\mathbf v).$$

*Proof.* *Coefficients $i\ge0$.* The coefficient functions on $(0,1)$, in $T$ for $x<\rho_b$ and in $\tau$ for $x>\rho_b$, solve (7.1), are regular at $0$, satisfy $\chi_i(1)=0$, and have jumps at $\rho_b$ in $V$ and in $\chi$ whose weighted sums are $\le\epsilon_pc_\chi$ each. The errors $e_0,e_1$ of (7.1) live on $(\rho_b,1)$, with $|e_0|_{1,1/2}\le\bar e_0$, $|e_1|_{\infty,1/2}\le\bar e_1$ as in [E 7.2]. Split the source. $\mathsf P_{\rm main}$, continued to $(0,\rho_b)$ by the same formula, gives $S_\beta\mathsf B+S_E\mathsf E$, because $\sum R^n(1+n)^{1/2}|\beta_n'|(n+1)^{-1/2}=\mathsf B$ and $\sum R^n(1+n)^{1/2}|E_n'|(n+1)^{1/2}=\mathsf E$. On $(0,\rho_b)$ what remains is the true source minus this continuation; its weighted sum at each $\rho$ is $\le p_c+\mathsf B+2\lambda c_X\mathsf E+\frac{12c_\chi}{Z-\rho_1}$, the last term from the coupling in (4.4). For $s<\rho_b\le x$, $K_i(x,s)=(s/\rho_b)^{3/2}\frac{\varphi_i(s)}{\varphi_i(\rho_b)}K_i(x,\rho_b)$, the quotient is $\le(1-\frac25\mathsf t\rho_b)^{-1}\le1.02$, and $\int_0^{\rho_b}(s/\rho_b)^{3/2}ds=\frac25\rho_b$. A unit jump of $V$ at $\rho_b$ is the source $4\delta_{\rho_b}$ and has the kernel $K_i(x,\rho_b)$. A unit jump of $\chi$ has for $x>\rho_b$ this kernel times $\rho_b|\varphi_i'/\varphi_i|(\rho_b)\le0.02$.

*Coefficients $i<0$.* Only $\mathsf P_{\rm err}$ and $e_0$ contribute to the source. Integrate from $\rho_b$: $|\chi_i(s)|\le|\chi_i(\rho_b)|+\int_{\rho_b}^s(\frac rs)^2(|\tilde V_i|+|e_{1,i}|)\frac{dr}r$ and $|\tilde V_i(x)|\le|\tilde V_i(\rho_b)|+\frac14\int(|\mathsf P_{{\rm err},i}|+|e_{0,i}|)+\mathsf t\int_{\rho_b}^x(\frac sx)^{3/2}|\chi_i|ds$. The composed operator sends $x^k$ to at most $\frac{\mathsf t\,x^{k+1}}{(k+2)(k+5/2)}$, so its Neumann series applied to $1$ is $\le C_-$. The values at $\rho_b$ sum up to at most $2\epsilon_pc_\chi$ each by [E Lemma 4.4(c)], and $\bar e_1$ enters with $\mathsf t\int_0^x(\frac sx)^{3/2}\frac12ds\le\frac{\mathsf t}5$. The factor $1.01$ covers the change between $\hat V$ and $\tilde V$.

*$\mathbf a_1$.* For $i\ge0$ exchange the integrations: $\int_0^1dx\int_x^1(\frac xs)^{2i}\frac{ds}s=\frac1{2i+1}$, and $1+i\le2i+1$. For $i<0$ the double integral is $\le\frac1{2|i|}$ and $1+|i|\le2|i|$; add the value at $\rho_b$. *$\mathbf a$* as in [E 7.2]. *$\mathbf b,\mathbf b_1$* from (4.2b). QED

**Corollary (PROVED).** $|y\chi'|_{1,3/2}\le\mathbf y:=1.01\frac{T_3}4\big[\frac13(\mathbf v+\bar e_1)+2\epsilon_pc_\chi\big]$, and $\sup_x|y\chi'|_{0}\le\mathsf Y\mathbf a$.

*Proof.* $y=-\frac T4\rho^2(1-\frac1w)^2$. With the additional factor $x^2$ the double integrals above are $\frac1{3(2i+3)}$ and $\le\frac1{6|i|}$. QED

**Mode block.** [E Lemmas 7.3, 7.4] are used unchanged. Write $\mathsf S_L=12\lambda\mathbf a_1+21.6c_X\mathsf E+g_2^{\rm p}$, $\mathsf S_P=12\lambda c_\chi+12\mathsf s_c\mathsf E+g_2^{\rm c}$ for the source of $\alpha'$ on the path and in the core, $c_\alpha=1.1(g_{(S2)}^S+\mathsf S_P)$, $Q_\alpha=g^S_{(S2)}+\mathsf S_L+q_b(\mathsf S_P,c_\alpha)$. By Lemma 4.5' $c_VQ_\alpha$ bounds the path norms of $\alpha',V_{\alpha'},\bar V_{\alpha'}$. The errors of [E 7.4] are bounded by
$$\begin{aligned}\mathsf x_2&=g_1^{\rm p}+5\epsilon_p(\lambda^2\mathbf a_1+p_1)+e_B(\mathbf v+\mathbf b_1)+\mathrm{err}+0.4\rho_b^{5/2}\big[p_c+\mathsf B+2\lambda c_X\mathsf E+\tfrac{12c_\chi}{Z-\rho_1}\big],\\\mathsf x_\alpha&=g_2^{\rm p}+5\epsilon_p\mathsf S_L+e_B(1.1+c_V)Q_\alpha+12\big(1.8\epsilon_\chi+(Ac_{3G}+c_3\epsilon_\chi)\epsilon_2\big)\mathsf E+0.4\rho_b^{5/2}\big[g_2^{\rm c}+12(\mathsf s_c+c_X)\mathsf E+\tfrac{12c_\alpha}{Z-\rho_1}\big],\end{aligned}$$
$$\mathcal X=\tfrac{\mathsf t}2\big[4g_{(S1)}^S+4\bar e_1+\mathsf x_2+8\rho_b^{3/2}\epsilon_pc_\chi\big]+\tfrac\lambda{12}\big[4g_{(S2V)}^S+\mathsf x_\alpha+4\rho_b^{3/2}\epsilon_pc_\alpha\big],\qquad\mathsf E\le\frac{\mathcal X}{\lambda Ai_0c_D},\quad\mathsf B\le\Big(1+\frac1{c_D}\Big)\frac{\mathcal X}{j_0}.$$
In $\mathsf x_2$ and $\mathsf x_\alpha$ the integral norms $\mathbf a_1,\mathbf b_1$ are enough, because $e_2$ and $e_\alpha$ are measured in $|\cdot|_{1,\cdot}$.

## 8. The other unknowns

The chain is that of [E Section 8]. Here (S2V), (S3V) are the $V$ rows.

- $b^{\ast\prime}$: $c_b=1.1g_3^{\rm c}$, $Q_b=g_3^{\rm p}+q_b(g_3^{\rm c},c_b)$, $V_b:=1.1Q_b\ge|\hat V_{b^{\ast\prime}}|_{\infty,3/2},|B^{\ast\prime}|_{3/2}$. The other path norms are $\le c_VQ_b$.
- $\mathsf H'$: $|\mathsf H'|_{5/2}\le\mathsf h=2.05(1+T_3)V_b$.
- $k'$: $f_k=(1+T_3)V_b+g_{(S4)}^S$ on $S$, $c_k=1.1(f_k+g_4^{\rm c})$ in the core, $\mathsf k=c_N(f_k+g_4^{\rm p}+q_b(g_4^{\rm c},c_k))$ on the path.
- $\int_0^s\beta'+\lambda^2Ay\chi'$: $\mathsf b_1=3.6\Lambda R_0\mathsf B+\lambda^2A\mathbf y$ on the path, $\mathsf b_2=\frac18\Lambda R_0\mathsf B+\lambda^2A\mathsf Y_cc_\chi$ in the core.
- $v'$: $f_v=0.51\mathsf h+g_{(S3)}^S$ on $S$, core source $\mathsf S_v=6c_k+12\mathsf b_2+2c_b+g_5^{\rm c}$, $c_v=1.1(f_v+\mathsf S_v)$, $Q_v=f_v+6\mathsf k+12\mathsf b_1+(1.1+c_V)Q_b+g_5^{\rm p}+q_b(\mathsf S_v,c_v)$. Then $|\hat V_{v'}|_{\infty,3/2}\le1.1Q_v$ and all path norms are $\le c_VQ_v$.
- $H'$: $\mathsf g=\frac43\big[\frac12(1+T_3)V_b+0.76\mathsf h+1.1Q_v+g_{(S3V)}^S\big]$, and every quantity built from $H'$ is $\le6\mathsf g$.
- $\vartheta'$: $\mathsf d=1.01\mathsf g+2f_v+2g_{(S5)}^S$.
- $X'$: Lemma 8.0 with $q_0=2\mathsf d+g_{(S5)}^S$. Call the bound $\mathsf x_X$. Then $g_{(S1)}^S=1+\frac12\nu\mathsf x_X$.

**Lemma 8.0 (PROVED).** Let $2yX_\Xi X'=\mathsf q$ on $S$ with a symmetric Laurent polynomial $\mathsf q$, $\mathsf q(1)=0$, $|\hat{\mathsf q}|_{1/2}\le q_0$, and $\lVert X_\Xi-X_0\rVert\le\frac{|X_0|}{100}$ (D9), $R_0\ge10^{10}$. Then
$$|\hat X'|_{1/2}\le\frac{1.03}{|X_0|}\Big(\frac{4.05}{R_0}+2t_5\epsilon_p\Big)q_0 .$$

*Proof.* $p=\mathsf q/X_\Xi$ is symmetric with $p(1)=0$ and $|\hat p|_{1/2}\le1.02q_0/|X_0|$. On $S$ $y=-\frac T4(1-\frac1T)^2$, so $\frac1{2y}=-2\sum_{k\ge1}kT^{-k}$, with norm $\le2.02t_5$. Split $\hat p$ into the coefficients of $\tau^i$ with $i\le0$ and with $i\ge1$.

*$i\le0$.* By [E 4.4(a)] $\sum_{j>0}|p_j|(R_0/4)^j\le|\hat p|_0$ for the coefficients $p_j$ of $T^j$, so $|p_0|=2|\sum_{j>0}p_j|\le\frac8{R_0}|\hat p|_0$. For $j\ge1$ the part of $\tau^j(\mathrm e^{jg}-1)$ with index $\le0$ has norm $\le1.01j\epsilon_pr_\sigma^j$, and $r_\sigma\le0.376\cdot\frac{R_0}4$, $j(0.376)^j\le0.38$. The coefficients $p_j=p_{|j|}$, $j<0$, contribute terms of order $R_0^{-2}$. So this part of $\hat p$ is $\le(\frac8{R_0}+0.5\epsilon_p)|\hat p|_{1/2}$ up to order $R_0^{-2}$, and its product with $\frac1{2\hat y}$ is $\le(\frac{16.2t_5}{R_0}+1.02t_5\epsilon_p)|\hat p|_{1/2}$.

*$i\ge1$.* First replace $T^{-k}$ by $\tau^{-k}$ in $\frac1{2\hat y}$. This costs $\le2\cdot1.01\,|\tau^{-1}|_{1/2}\,\epsilon_p(1+10^{-6})$, and $|\tau^{-1}|_{1/2}=\sqrt2/r_\sigma\le16\sqrt2/R_0\le t_5/4$, so $\le0.51t_5\epsilon_p$. Multiplication by $\tau^{-k}$ maps $\tau^i$, $i\ge k$, with factor $\le R_\sigma^{-k}$, $R_\sigma\ge\frac12R_0$, in sum $\le\frac4{R_0}(1+\frac{10}{R_0})$. For $1\le i<k$ the factor is $\le2k\,r_\sigma^{-(k-i)}R_\sigma^{-i}(1+k)^{1/2}$, in sum $O(R_0^{-2})$.

The terms with $R_0^{-2}$ sum up to at most $2000R_0^{-2}\le0.05/R_0$. The terms with $\epsilon_p$ sum up to $1.53t_5\epsilon_p\le2t_5\epsilon_p$. QED

## 9. A priori inequality

**Lemma 9.1' (rows rearranged, PROVED).** `range_rows.py` differs from `rows.py` of [E] by the following identities, in the notation of the programs, with $\mathsf z_t=e^4Fy\alpha^2R^{-2}$, $\mathsf z_q=1-q^2F^{-1}$, $w_3=12e^4FR^{-2}\alpha\sigma_e^{1/2}qy\chi L_1$, $w_4=6e^3FR^{-2}y\chi^2L_1^2$ and $F_\ast^2$ = `mFS`$/m$:
$$8\pi\langle w,w\rangle+6e\sigma_e=6e\sigma_e(\mathsf z_q+q^2\mathsf z_t)-w_3+w_4,\qquad\mathsf z_q=-\big[(\mathrm e^{-2e-2U}-1)(1+e^3\vartheta)+e^3\vartheta+2e^2BF^{-1}\big],$$
$$-2mF^2_\ast-m\,8\pi\langle w,w\rangle=\mathrm e^{2k}\big[6e\sigma_eF^{-1}(\mathsf z_q-q^2\mathsf z_t)+144e^4\sigma_ey\chi^2I_1^2R^{-2}F^{-2}+F^{-1}(w_3-w_4)\big],$$
$$N_2-N_1=2eX_W+2e^2,\quad\ln\tfrac{N_1}{N_2}=\ln\big(1-\tfrac{N_2-N_1}{N_2}\big),\quad\tfrac{VN_1}{N_1}-\tfrac{VN_2}{N_2}=\tfrac{(N_2-N_1)VN_1}{N_1N_2}-\tfrac{2eVX_W}{N_2}.$$
*Proof.* Insert $q^2=\mathrm e^{-2e}(1+e^3\vartheta)+2e^2B$, $-G^{tt}=F^{-1}-\mathsf z_t$ and $N_1=X_W^2-e^2+a^2y_W^2$, $N_2=(X_W+e)^2+a^2y_W^2$, $V(X_W^2)=2X_WVX_W$. QED TEST: both versions agree to $10^{-60}$ at 20 random arguments; with one argument changed by $10^{-3}$ they differ by $6\cdot10^{-8}$.

*Classes (D14).* The distinction of weights in [E Section 6] still holds: in the rearranged rows (2), (3), (5) the atoms $V_\chi,\bar V_\chi,L',B'$ do not occur, and in (S2), (S2V), (S3), (S3V) $h'(\bar\zeta),\kappa,X$ do not occur. `range_rows.py` evaluates the formulas with sets of names and finds this exactly.

**9.2 Atoms of the state.** On paths, tubes and $S$ every field is bounded by its norm with $Z_1$, in the core by the norm with $Z$, $V$ and $\bar V$ likewise, with these exceptions on paths for the order $0$: $|\chi_0|\le A(G(0)+\epsilon_G)$, $|V_{\chi_0}|\le A(s_G+\epsilon_G')$, $\epsilon_G=1.001s_G\epsilon_p+\frac12K_{G,2}\epsilon_p^2$, $\epsilon_G'=1.01K_{G,2}\epsilon_p$, $|\alpha_0|\le12\lambda A(0.101+\lambda^{-2}(G(0)+\epsilon_G))+2$ and $|V_{\alpha_0}|\le12\lambda A(0.101+\lambda^{-2}(s_G+\epsilon_G'))$. Laws: $\lambda+r_L$, $\lambda^2A+r_L$, and $|B(s)|\le1.1\lambda^2A\Lambda T_5+\sum_k\frac{\Lambda|\beta_k|}{k+1}(1.1T_5)^{k+1}$, $|J_1|\le1.2|B(s)|$ by (C12). For the small terms all sums over orders use $\nu_1$ in the place of $\nu$, which only makes them larger. In (9.1) of [E] the factor $\mathsf p$ is $2.03/\rho_b$ on paths and $2Z$ in the core.

**9.3 Small terms.** Regard the majorant of $\mathcal G_i$ as a power series $\sum c_ne^n$, with the atoms as numbers. By [E Lemma 2.1] all orders $n<k$ of $\mathcal G_i$ vanish identically and the order $k$ is the leading part. So the difference $N_i$ of a row and its leading part, and its derivative, are bounded with $\sum_{n>k}c_ne^{n-k}$. The orders $n\le10$ are computed as series; for $n>10$ use $c_ne^{n-k}\le(e/e_2)^{11-k}c_ne_2^{n-k}$ with $e_2=10^4e_0$ and the majorant at $e_2$. If $M$ is a power series with nonnegative coefficients, then $\sum_ah_a\partial_aM(p)\le\frac1s\big(M(p+sh)-M(p)\big)$ for $s>0$, by convexity along the ray; the programs use $s=10^{-35}$ and $s=10^{-60}$. Let $n_i^{\rm p},n_i^{\rm c},n_{(l)}^S$ be these bounds for $DN_i[d]$ with the following increments.

| atom | increment on the path or on $S$ | increment in the core |
|---|---|---|
| $\chi$; $V_\chi,\bar V_\chi$ | $\mathbf a_1$; $\max(\mathbf v,\mathbf b_1)$ | $c_\chi$ |
| $\alpha,V_\alpha,\bar V_\alpha$ | $c_VQ_\alpha$ | $c_\alpha$ |
| $b,V_b,\bar V_b$ | $6\mathsf g+c_VQ_b$ | $6\mathsf g+c_b$ |
| $\kappa$ | $6\mathsf g+\mathsf k+f_k$ | $6\mathsf g+c_k$ |
| $u,V_u,\bar V_u$ | $6\mathsf g+c_VQ_v$ | $6\mathsf g+c_v$ |
| $\vartheta$ | $\mathsf d$ | $\mathsf d$ |
| $L_1,L',B',I_2$ | $2(\mathsf E+\mathsf B)+4r_s\mathbf a_1$ | $2(\mathsf E+\mathsf B)+4r_sc_\chi$ |
| $B(s),J_1$ | $1.1(\mathsf b_1+r_L\mathbf y)+0.01\mathsf d$ | $1.1(\mathsf b_2+r_L\mathsf Y_cc_\chi)+0.01\mathsf d$ |
| $H,h'$; $\mathsf H$; $B^\ast$; $X$ on $S$ | $6\mathsf g$; $\mathsf h$; $V_b$; $\mathsf x_X$ | |

**9.4 Right sides.** Row weights $w$: on paths $(1,1,3\cdot10^4,10^{12},10^{13})$ for rows (1) to (5), in the core $(10^2,10^2,10^6,10^{12},10^{13})$, on $S$ $1$ for (S1), (S2), (S2V), $R_0$ for (S3), (S3V), (S5), $10^{12}$ for (S4). The laws of the state are not constant, so the main terms (6.1) of [E] leave a remainder from $L_1-\lambda$, $L'-\lambda$, $\beta$ and their derivatives (formula in the proof of [E Lemma 6.1]). With it
$$\begin{aligned}
g_1^{\rm p}&=w_1^{\rm p}+n_1^{\rm p}+(2\lambda r_L+r_L^2)\mathbf a_1+3.6c_Xr_L\mathsf E+(2c_X(\lambda+1)+1)r_s\mathbf a_1,\\
g_2^{\rm p}&=w_2^{\rm p}+n_2^{\rm p}+12(r_L+c_Xr_s)\mathbf a_1,\qquad g_5^{\rm p}=w_5^{\rm p}+n_5^{\rm p}+12r_L\mathbf y,\\
g_1^{\rm c}&=w_1^{\rm c}+n_1^{\rm c}+(2\lambda r_L+r_L^2)c_\chi+2\mathsf s_cr_L\mathsf E+(2\mathsf s_c(\lambda+1)+1)r_sc_\chi,\\
g_2^{\rm c}&=w_2^{\rm c}+n_2^{\rm c}+12(r_L+\mathsf s_cr_s)c_\chi,\qquad g_5^{\rm c}=w_5^{\rm c}+n_5^{\rm c}+12r_L\mathsf Y_cc_\chi,
\end{aligned}$$
and $g_i=w_i+n_i$ for $i=3,4$ and for the rows on $S$ other than (S1).

**Theorem 8.1' (a priori inequality, PROVED, numbers COMPUTED).** Let $x$ be the vector of all bounds in Sections 7, 8 and 9.4 (the true norms of a solution $d$ with data norm $\mathsf b$). These sections say $x\le Mx+\mathsf b\,\mathsf w$ with a matrix $M\ge0$ and a vector $\mathsf w\ge0$ that do not depend on $d$. If some $y>0$ satisfies
$$My+\mathsf w<y\quad\text{in every component},\tag{D4}$$
then $x\le\mathsf b\,y$.

*Proof.* The first claim collects the steps: each bounds one quantity by a combination with nonnegative coefficients of others, and the terms $n_i$ are bounded by the directional derivatives of 9.3, which are linear in the increments. $x$ is finite, because $d\in\mathcal A\otimes\mathcal K$. Let $\mathsf b>0$ and let $\theta$ be the smallest number with $x\le\theta\mathsf by$. If $\theta>1$, then $x\le\theta\mathsf bMy+\mathsf b\mathsf w\le\theta\mathsf b(My+\mathsf w)<\theta\mathsf by$ in all components, against the choice of $\theta$. For $\mathsf b=0$ the same argument with every $\theta>0$ gives $x=0$. QED

The function `step` in `range_check.py` evaluates the formulas above with the difference quotients of 9.3, so $My+\mathsf w\le\texttt{step}(y)$. The program finds $y$ by iteration and then checks $\texttt{step}(y)<y$ in ball arithmetic. (D12): the inequality also holds if all atoms of the state are enlarged by $2r_0h$ with the weights $h$ of Section 10. So it holds at every state of Newton's iteration.

COMPUTED, $\log_{10}$ of components of $y$, rounded: $\mathsf E$ 2.2, $\mathsf B$ 3.1, $\mathbf v$ 3.4, $\mathbf a_1$ 3.4, $\mathbf b_1$ 3.9, $\mathbf a$ 4.1, $\mathbf b$ 4.5, $c_\chi$ 7.5, $c_VQ_\alpha$ 7.6, $c_\alpha$ 9.3, $V_b$ 4.5, $\mathsf h$ 15.8, $\mathsf k$ 16.3, $c_VQ_v$ 18.3, $\mathsf g$ 17.3, $\mathsf d$ 17.3, $\mathsf x_X$ 7.6, $\mathcal X$ 1.5.

## 10. Newton iteration

**Weights.** $h_\chi=4\cdot10^4$ on paths and $h_\chi^{\rm c}=10^8$ in the core for $\chi,V_\chi,\bar V_\chi$; the weight of $L_1,L',B',I_2$ and of the laws in the strong norm is $h_\chi$. For $B(s)$ and $J_1$
$$h_B=\max\Big\lbrace\text{increment in 9.3},\ 1.2\big(\lambda^2A\mathsf Yh_\chi+3\Lambda R_0h_\chi\big)+\mathsf d\Big\rbrace$$
on paths, and in the core the same with $\mathsf Y_ch_\chi^{\rm c}$ in the place of $\mathsf Yh_\chi$. All other weights are the increments of the table in 9.3 at $y$. (D6): $\mathbf a,\mathbf b,\mathbf v,20(\mathsf E+\mathsf B)\le h_\chi$ and $c_\chi\le h_\chi^{\rm c}$. (C14), which [E Lemma 10.2] needs for the atoms $B(s)$, $J_1$ that are not in the strong norm:
$$\big(r_0+\tfrac{c_0}4\big)\big[1.1(\lambda^2A\mathsf Yh_\chi+3\Lambda R_0h_\chi)+0.01\mathsf d\big]<2c_0h_B,$$
and the same in the core.

**10.1 The tube inequality (D5).** Let $d_n$ solve $D\mathcal F(\Xi_n)d_n=-\mathcal F(\Xi_n)$ and let the tube data norm be $\mathsf b_n=1$. By Theorem 8.1' the numbers $\mathsf E,\mathsf B$, all core bounds, all bounds on $S$ and $\mathsf g,\mathsf d,\mathsf x_X$ are known to be $\le y$. As in [E 10.1 (ii)] the linear equation holds on the tube at level $\sigma'=\sigma_n+\frac12\delta_n$ with weight $0$. There $\sup_x|f(\hat s)|_0\le\sum|f_k|R_{\sigma_n}^k$ by (10.1) of [E], so $1.8$, $3.6$ in the law terms become $1$, $2$. The splitting into $\mathsf P_{\rm main}$ and $\mathsf P_{\rm err}$ is not used: the whole source $\mathsf P$, with $|\hat{\mathsf P}|_{1,0}\le p_1^t$, goes through the kernels $K_i$. The unknown numbers are $\mathbf v^t,\mathbf a_1^t,\mathbf b_1^t,\mathbf a^t,\mathbf b^t,\mathbf y^t$ (the norms of Lemma 7.2' with weights $0,1$ in the place of $\frac12,\frac32$), $Q_\alpha^t,Q_b^t,\mathsf k^t,\mathsf b_1^t,Q_v^t$ and $g_i^{{\rm p},t}$. The $g_i^{{\rm p},t}$ are the formulas of 9.4 with $2c_Xr_L\mathsf E$ in the place of $3.6c_Xr_L\mathsf E$ and with the tube increments in the path column of 9.3. The inequality is
$$p_1^t=\mathsf B+2\lambda c_X\mathsf E+g_1^{{\rm p},t},\quad\bar e_0^t=5\epsilon_p(\lambda^2\mathbf a_1^t+p_1^t)+1.01e_D(\mathbf v^t+\mathbf b_1^t),\quad\bar e_1^t=\epsilon_p(2.7\mathbf v^t+5\mathbf b^t),$$
$$\begin{aligned}\mathbf v^t={}&1.01\Big\{k_V\Big[\tfrac14(p_1^t+\bar e_0^t)+\tfrac{1.02\rho_b}{10}\big(p_c+\mathsf B+2\lambda c_X\mathsf E+\tfrac{12c_\chi}{Z-\rho_1}\big)+2\epsilon_pc_\chi\Big]+k_{\mathrm e}\bar e_1^t\\&+C_-\Big[2(1+\mathsf t)\epsilon_pc_\chi+\tfrac14(p_1^t+\bar e_0^t)+\tfrac{\mathsf t}5\bar e_1^t\Big]\Big\},\end{aligned}$$
$\mathbf a_1^t,\mathbf b_1^t,\mathbf a^t,\mathbf b^t,\mathbf y^t$ from $\mathbf v^t,\bar e_1^t$ as in Lemma 7.2' and its Corollary, and
$$\begin{aligned}&Q_\alpha^t=g_{(S2)}^S+12\lambda\mathbf a_1^t+12c_X\mathsf E+g_2^{{\rm p},t}+q_b(\mathsf S_P,c_\alpha),\quad Q_b^t=g_3^{{\rm p},t}+q_b(g_3^{\rm c},c_b),\quad\mathsf k^t=c_N(f_k+g_4^{{\rm p},t}+q_b(g_4^{\rm c},c_k)),\\&\mathsf b_1^t=\Lambda R_0\mathsf B+\lambda^2A\mathbf y^t,\quad Q_v^t=f_v+6\mathsf k^t+12\mathsf b_1^t+(1.1+c_V)Q_b^t+g_5^{{\rm p},t}+q_b(\mathsf S_v,c_v).\end{aligned}$$
*Reasons (PROVED).* The proofs of Lemmas 4.5' and 7.2' use ring operations, [E Lemma 4.4] and $|\hat S|_{1,a}$ only, so they hold in the tube ring with $a=0$. In the small terms of a row one factor is an increment in $|\cdot|_{1,0}$ and the others are coefficients in $\sup_x|\cdot|_0$, so the integral norm $\mathbf y^t$ is enough here. (D5) says that a vector $y^t$ exists that satisfies these relations with $<$ in the place of $=$; $\mathsf E,\mathsf B$, the core and $S$ are data in it. The argument of Theorem 8.1' then gives the bounds $y^t$. COMPUTED: $\log_{10}$ of $\mathbf v^t,\mathbf a^t,\mathbf b^t$ is $4.7$, $5.4$, $5.8$.

**Lemma 10.1' (PROVED).** Let $C_M$ be the maximum of $1$, of the quotients of $y^t$ and $y$ for $\mathbf v,\mathbf a,\mathbf b,\mathbf a_1,\mathbf b_1,\mathbf y,Q_\alpha,Q_b,\mathsf k,Q_v,\mathsf b_1$, of $(2(\mathsf E+\mathsf B)+4r_s\mathbf a^t)/h_\chi$, and of
$$\big[1.1\big(\Lambda R_0\mathsf B+(\lambda^2A+r_L)\mathsf Y\mathbf a^t\big)+0.01\mathsf d\big]/h_B .$$
Let $C_L=\lambda^2\mathbf a^t+p_1^t$, and let $s_1$ be the sum of the terms other than $w_1^{\rm p}$ in $g_1^{{\rm p},t}$ if every increment is replaced by its weight $h$ (and $\mathsf E$, $\mathbf a_1$ by $h_\chi$). If (D13) $1.82\,C_Ms_1\le h_\chi$, then
$$\lVert d_n\rVert_{\mathrm s}\le C_S\delta_n^{-4}\mathsf b_n,\qquad C_S=204\Big(8C_M+\frac{C_L}{10h_\chi}+1\Big).$$

*Proof.* Take $\mathsf b_n=1$. By (D5) and (D6) the values of $\chi',V_{\chi'},\bar V_{\chi'}$ and of $F,V_F$ for $F\in\lbrace\alpha',b',u'\rbrace$ are $\le C_Mh$ in $|\cdot|_{\infty,0}$ on the tube at level $\sigma'$. The increments of $L_1,L',B',I_2$ and of $B(s)$, $J_1$ are $\le C_Mh$ in $\sup_x|\cdot|_0$; for $B(s)$ and $J_1$ this uses $\sup_x|y\chi'|_0\le\mathsf Y\mathbf a^t$ and the last term in the definition of $C_M$. Now follow [E 10.1 (iii)]. After a loss of level $\frac16\delta_n$ also $\bar V_F$, $F\in\lbrace\alpha',b',u'\rbrace$, and $\kappa'$ are $\le\frac7{\delta_n}C_Mh$ in $\sup_x|\cdot|_0$. So every increment in row (1) is $\le\frac7{\delta_n}C_Mh$ in this norm, and row (1) gives $\sup_x|\mathrm{Lap}_5\chi'|_0\le C_L+\frac7{\delta_n}C_Ms_1$. As in [E], from (4.2b) for the function $\bar V_{\chi'}$ and $V_{\bar V\chi}=\frac\rho4\mathrm{Lap}_5\chi-\frac32(V_\chi+D_\chi)$,
$$\sup_x|\bar V\bar V\chi'|_0\le\tfrac{6.65}{\delta_n}C_Mh_\chi+0.26\big(C_L+\tfrac7{\delta_n}C_Ms_1\big)+1.61C_Mh_\chi\le\frac{h_\chi}{\delta_n}\Big(8C_M+\frac{C_L}{10h_\chi}+1\Big),$$
because $\delta_n\le\frac14$ and by (D13). Going to weight $\frac52$ costs $203\delta_n^{-5/2}$. For the laws the factor is $10\delta_n^{-4}$ and $20(\mathsf E+\mathsf B)\le h_\chi$. The core norms and $\vartheta'$ are $\le h$. QED

**Lemma 10.2' (PROVED).** In [E Lemma 10.2] let $c_n=c_0\delta_n$, let $5c_0h_\chi\le\Lambda$ and $r_0\le c_0/8$ (D7), let (C1) hold with $\chi$ enlarged by $(r_0+c_0)h_\chi^{\rm c}$, and let $\mathfrak B$ be the maximum of $1$ and, over all rows, of the majorant of the part of $\mathcal F$ that is not affine, at the atoms of $\hat\Xi$ plus $2c_0h$, divided by the row weight. Then $\mathsf b_{n+1}\le\mathfrak B(\lVert d_n\rVert_{\rm s}/c_n)^2$ if $\lVert d_n\rVert_{\rm s}\le c_n$ and $h_\chi\lVert d_n\rVert_{\rm s}\le r_A\kappa_n2^{-n-1}$.

*Proof.* As in [E]. In $\Xi_n+\mathsf zd_n$, $\mathsf z_n=c_n/\lVert d_n\rVert_{\rm s}$, all atoms are within $(r_0+c_0\delta_n)h\le2c_0h$ of those of $\hat\Xi$; for $B(s),J_1$ this is (C14). The argument of the laws is bounded by $1+\frac{\delta_n}{16}+\frac{0.27c_nh_\chi}\Lambda\le1+\frac{\delta_n}8$, by (D7). The leading parts of (3), (4), (S1) to (S4) are affine ([E Lemma 2.1]), so of these rows only the orders $n>k$ of 9.3 enter $\mathfrak B$. For (1), (2), (5), (S5) all orders $n\ge k$ enter. QED

**Theorem 10.3' (PROVED).** Let (D8)
$$b_0\le b_\ast=\min\Big\{\frac{r_Ac_\kappa}{2^{11}C_Sh_\chi},\ \frac{r_0}{2^9C_S},\ \frac{c_0}{2^{10}C_S},\ \frac{c_0^2}{2^{30}\mathfrak BC_S^2}\Big\}.$$
Then for every $N'$ the solution of [E Lemma 2.3] satisfies $\Xi-\hat\Xi=\sum d_n$ with $\sum\lVert d_n\rVert_{\rm s}\le r_0$.

*Proof.* $\mathsf b_0\le b_0$ by Section 4. Show $\mathsf b_n\le b_\ast2^{-10n}$ by induction as in [E Theorem 10.3]: $\lVert d_n\rVert_{\rm s}\le C_Sb_\ast2^{8-6n}$. The first term of the minimum gives $h_\chi\lVert d_n\rVert_{\rm s}\le r_Ac_\kappa2^{-2n-3}=r_A\kappa_n2^{-n-1}$, which is the hypothesis of Lemma 5.1' for the unnormalised $D_n$; the second gives $\le r_02^{-n-1}$, the third $\le c_n$. By (D12) the bounds hold at $\Xi_{n+1}$, and by the fourth $\mathsf b_{n+1}\le\mathfrak BC_S^2c_0^{-2}b_\ast^22^{20-10n}\le b_\ast2^{-10(n+1)}$. QED

COMPUTED (exponents rounded): $C_M\approx10^{1.3}$, $C_S\approx10^{4.5}$, $\mathfrak B\approx10^{3.6}$, $b_0\le6.4\cdot10^{-41}$, $b_\ast\ge1.2\cdot10^{-35}$.

## 11. From the series to the body

[E Section 11] is used with the following numbers. On the closed ball take the core norms with $Z$ replaced by $Z'=2$. This is allowed, since $|\zeta^2|,|\bar\zeta^2|\le1$ there, $\rho_1\le Z'\le Z$, and the norm grows with $Z$. The factor in (9.1) of [E] is then $4Z'=8$: products need $2Z'/\rho_1^2\le3.4$, and for $F^\flat$ use $\frac2{\rho_1}$ and $4m\lVert\sum_{k=0}^{2m-2}\zeta^k\bar\zeta^{2m-2-k}\rVert\le4.5m\lVert c_m\rVert$. As $(i+2k)1.1^{-i}2^{-k}\le8$, first derivatives on the ball are $\le40\mathsf Q$ as before. Let $\mathsf Q$ be the largest bound of the fields, $X$, $\vartheta$ and the law values at $\hat\Xi$ plus $2r_0h$ in this norm, $K_p$ the majorant of $e^{-2}$ times the part of order $\ge2$ of `pressure`, and
$$C_f=3+\sum_{n\le q}\nu^n\Big(2\sum_m(2m+1)4^m|H_m^{(n)}|+2\sum_i(1+2|i|)4^{|i|}|\mathsf H_i^{(n)}|\Big)+4r_0(6\mathsf g+\mathsf h).$$
By (2.2) of [E] $|f-\zeta|,|f'-1|\le C_fe^2$ on $\frac12\le|\zeta|\le2$. This replaces $10^4e^2$ in (11.1). COMPUTED: $\mathsf Q\le2.76\cdot10^3$, $C_f\le12.9$, $K_p\approx10^{6.3}$.

(D10): $4e_0K_p<0.01$. (D11): $e_0\mathsf Q^2<10^{-6}$, $e_0C_f<10^{-3}$. With them:

- [E 11.1]: the series of the formal solution converge for $0<\mu\le\nu$, by Theorem 10.3'. $\theta_0=C_fe_0^2\le10^{-3}e_0$, so the arguments on $S$ are $1+z$ with $|z|_\mu\le10e_0$.
- [E 11.2]: $|R-1|,|\nabla R|,|F-1|,|m-1|\le10e+40e^2(1+\mathsf Q)\le10^{-5}$, and $|\hat\tau+2e^2B(s)-1|\le2e+2e^3\mathsf Q+2e^2\mathsf Q\le10^{-5}$.
- [E 11.3]: $p>0$ inside, by (D10).
- [E 11.4]: unchanged; $f$ is within $\frac18$ of $\zeta$ and $f'$ within $\frac18$ of $1$.
- [E 11.5]: $|\tilde f-\zeta|\le C_fe^2$ with differential $\le5C_fe^2\le10^{-2}e$, so the map $\Psi$ is a diffeomorphism as before. For $a=M$ one has $c_K=0$ and $X_W=\mathcal R$. So $|r_B-1-e|\le C_fe^2$ on $|x|=1$ and $\big||\Psi|-1-e\big|\le(C_f+1)e^2\le30e^2$. This is statement 5. $|K^t|\le10^7e^2\mathsf Q^2\le10e$. The root and $-G^{tt}$ in $dT(w^\sharp)$ differ from $1$ by less than $10^{-4}$, $g^{-1}(dT,dT)\le-0.9$, $|v|\,|\nabla h_2-K^t|\le200e\mathsf Q\cdot210e\,\varepsilon_s^{1/2}$ and $|G^{t\varphi}w_\varphi|\le10e^3\mathsf Q^3\varepsilon_s^{1/2}$ are both below $10^{-20}\varepsilon_s^{1/2}$. So $dT(w^\sharp)\ge0.9\varepsilon_s^{1/2}>0$.
- [E 11.6]: $\chi$ and $L_1$ differ from $AG$ and $\lambda$ by less than $10^{-4}$ on the ball, and $AG(0)>5$, so neither part of the velocity vanishes identically.

The argument holds for every $0<e\le e_0=10^{-16}$: all conditions are used with norms at $\nu$, which bound the sums for every $0<\mu\le\nu$, and the coefficients of the series do not depend on $\nu$. QED

## 12. The inequalities with their values

COMPUTED by `range_check.py` (`range_check.out`), at the parameters of Section 3. Left sides are upper bounds, right sides lower bounds, both rounded here to three digits; the comparison is made in ball arithmetic.

| condition | left side | right side |
|---|---|---|
| (D1) $Z_1\le Z_W$; $\nu<\nu_1$ | $1.74\cdot10^{11}$; $10^{-8}$ | $4\cdot10^{11}$; $10^{-5}$ |
| (D2) Section 5, two inequalities with $x=1.45338\cdot10^{-8}$ | $6.62\cdot10^{-9}$; $1.45337\cdot10^{-8}$ | $x$; $x$ |
| $x$; $H_0+H_T$ in Lemma 5.1' | $1.46\cdot10^{-8}$; $9.22\cdot10^{-7}$ | $10^{-3}$; $10^{-3}$ |
| (D3) contraction; $3<\gamma_0$; $c_Ar_A$ | $5.61\cdot10^{-3}$; $3$; $9.24\cdot10^{-5}$ | $0.25$; $3.18$; $0.01$ |
| (C2) $\epsilon_p$; $5\epsilon_p/\rho_b$; $e_D\mathsf l$ | $1.47\cdot10^{-8}$; $1.47\cdot10^{-5}$; $3.99\cdot10^{-3}$ | $10^{-6}$; $10^{-3}$; $5\cdot10^{-3}$ |
| (C2) $100/(R_0Z)$; $10^6$; $5$; $\rho_b$ | $1.12\cdot10^{-15}$; $10^6$; $5$; $0.005$ | $\epsilon_p$; $Z=3\cdot10^6$; $\mathsf l=5.29$; $0.0065$ |
| (C1) core argument of the laws, over $\Lambda$ | $2.86\cdot10^9$ | $R_0/8=3.75\cdot10^9$ |
| (C6) $\epsilon_3$ | $2.33\cdot10^{-3}$ | $0.1$ |
| (C7) $c_\kappa(C_N+1)$ | $1.06\cdot10^{-6}$ | $0.0625$ |
| (C8) $12C^0$ | $2.60\cdot10^3$ | $Z/2=1.5\cdot10^6$ |
| (C12) $8e_1'^3p_B$; $4e_1'^2p_B$; $e_1'^3p_\vartheta$, $e_1'=\nu_1^2$ | $2.19\cdot10^{-18}$; $1.10\cdot10^{-8}$; $1.05\cdot10^{-19}$ | $0.01$; $0.05$; $0.01$ |
| (C13) the majorants exist: arguments of inverse, root, logarithm minus $1$ (value of `second_range.py`) | $5.0\cdot10^{-9}$ | $\frac12$ |
| (C14) path; core | $3.55\cdot10^9$; $2.92\cdot10^8$ | $1.33\cdot10^{11}$; $1.05\cdot10^{11}$ |
| (D4) largest quotient of `step`$(y)$ and $y$ | $0.99999$ | $1$ |
| (D5) the same on the tube | $0.99999$ | $1$ |
| (D6) $\max(\mathbf a,\mathbf b,\mathbf v)$; $c_\chi$; $20(\mathsf E+\mathsf B)$ | $3.03\cdot10^4$; $2.95\cdot10^7$; $2.58\cdot10^4$ | $4\cdot10^4$; $10^8$; $4\cdot10^4$ |
| (D7) $5c_0h_\chi$; $r_0$ | $0.05$; $10^{-20}$ | $\Lambda=0.0516$; $3.12\cdot10^{-8}$ |
| (D8) $b_0$ | $6.36\cdot10^{-41}$ | $b_\ast=1.23\cdot10^{-35}$ |
| (D9) $\lVert X_\Xi-X_0\rVert$ | $4.31\cdot10^{-9}$ | $\lvert X_0\rvert/100=0.0146$ |
| (D10) $4e_0K_p$ | $8.05\cdot10^{-10}$ | $0.01$ |
| (D11) $e_0\mathsf Q^2$; $e_0C_f$ | $7.60\cdot10^{-10}$; $1.29\cdot10^{-15}$ | $10^{-6}$; $10^{-3}$ |
| (D12) quotients of (D4), (D5) at enlarged atoms | $0.99999$ | $1$ |
| (D13) $1.82C_Ms_1$ | $2.86$ | $4\cdot10^4$ |
| (D14) classes of the atoms, Section 9 | exact | |

The quotients in (D4), (D5) are close to $1$ because $y$ is computed as a fixed point with the factor $1.00001$. The room is in the growth of $y$ under larger constants, see the margin in Section 1. (D2) is a definition of $x$ in the same sense.

## 13. Programs and tests

Python with python-flint; the test in `range_rows.py` also needs mpmath, `range_start.py` also numpy. `rows.py` and `prof.py` are the files of [E], unchanged. The output of each program has the same name with the ending `.out`.

| program | does |
|---|---|
| `range_prof.py` | profile bounds of Section 3, `facts.json` |
| `range_start.py 9 5 54 start9` | start state and residual (4.2); norms in `start9.json`, exact dyadic coefficients in `start9_coefficients.json` |
| `range_rows.py` | rearranged rows, their TEST, and the classes (D14) |
| `range_check.py start9.json R0=3e10 nu=1e-8 c0=2.5e-7` | all conditions of Section 12 |
| `range_controls.py` | controls and margins |
| `second_state.py 9` | second start state and residual, `second_state9.json` |
| `second_range.py` | second evaluation of the conditions |

*Second evaluation.* `second_state.py` solves the formal problem to order $9$ with its own series arithmetic, its own linear solver and its own rows on $S$, and evaluates the residual. `second_range.py` evaluates the conditions from the formulas of this text with its own majorants, order by order, for this second start state. On the tube it uses the cruder bound $\sup_x|y\chi'|_0$ everywhere. All conditions hold there too. The two start states agree to a relative $2\cdot10^{-12}$ in the norms of $\vartheta,X,\chi,\alpha,E,\beta$ at every order. The 25 components of $y$ that were compared agree to $0.001$ in $\log_{10}$, $C_S$ to $0.01$. $b_0$ is $10^{-40.75}$ there and $10^{-40.20}$ in `range_check.py`, because `range_check.py` bounds $T^{-k}$ in the interior rows by $Z_1^k$ and `second_range.py` by $t_5^k$; with the first bound in both programs the values agree.

*What the second evaluation shares with the first:* the interior rows (`rows.py`, `range_rows.py`) and the printed bounds of the profile constants. These constants are compared with values on grids (TEST); all of them are on the safe side.

*Controls.* Each of the following makes at least one condition fail, in both evaluations: $\nu=10^{-6}$; $R_0=10^9$; $c_0=10^{-5}$; $h_\chi^{\rm c}=10^6$; $c_\kappa=10^{-5}$; $j_0/50$; $3000F_3$; a residual $10^{-15}$ in row (1) at order $\mu^2$. A relative change of $10^{-9}$ in one coefficient of $\chi^{(1)}$ raises the largest residual of the orders $\mu,\mu^2$ from below $10^{-28}$ to above $10^5$, and a change of $10^{-9}$ in $H_0^{(2)}$ raises it to $2\cdot10^{-9}$. Without the enlargement of $h_B$ in Section 10 condition (C14) fails.

*What is not tested.* The programs test the formulas, the constants and the conditions. They do not test the logic of the estimates in Sections 5 to 10. The bounds of `range_prof.py` have no second proof, only the comparison on grids. The parts of [E] and [B] that are quoted are taken from there; an error in them would affect this text.

*Not claimed.* Nothing for $|a/M|\ne1$ beyond [E]. Nothing on the largest possible $e$, on uniqueness of the body, on stability, or on compactness of physical interest.
