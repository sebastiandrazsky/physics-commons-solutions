# Weakly gravitating stiff perfect-fluid bodies with meridional circulation and an exact Kerr exterior

**Status.** This text proves that for every $a/M\ne0$ and all sufficiently small $M/R$ there is a perfect-fluid body with rotation and meridional circulation whose exterior is exactly the Kerr metric. It has not been refereed by a journal. The existence of a body with rotation, meridional circulation and an exactly Kerr exterior is also proved in Lean, without a hypothesis and with the three standard axioms only (Section 13.4): the folder `lean` has a proof of the registered formal statement of PC-46, with $a=M$, and the folder `lean_every_spin` treats every $a/M\ne0$. The official checker program accepted the proof of the registered statement; its run was longer than the outer time limit of the task (Section 13.4). The text itself has not been formalised. Rigid or purely azimuthal rotation is not addressed by the existence theorem. The supplements `general/general.md` and `general/every_exterior.md` prove the same with other vacuum fields in the place of Kerr. Section 1.2 has a table of all results of the package. The argument is written out in full, apart from the textbook facts listed with their hypotheses in Section 14. The numerical results in Section 15 are evidence only, and no step of the proof uses them. The set-up (Sections 2 to 6) has one written proof. The existence step (Sections 7 to 11) has two: `second_proof.md` proves it again by a different method. The Lean proof uses another argument for this step.

## 1. Result, limits, overview

Units $G=c=1$, signature $(-,+,+,+)$. The Kerr metric has mass $M$ and angular momentum $J=aM$.

### 1.1 Statement

**Theorem 1.1.** For every real $j\ne0$ there is $e_0(j)>0$ such that for every $0<e<e_0(j)$ there are a set $\mathcal B\subset\mathbb R^3$, the image of the closed unit ball under a smooth diffeomorphism of $\mathbb R^3$ that commutes with the rotations about the axis, and a stationary, axisymmetric Lorentzian metric $g$ of class $C^1$ on $\mathbb R\times\mathbb R^3$ with the following properties.

1. Outside $\mathcal B$, $g$ is exactly the Kerr metric with $M=e$ and $a/M=j$, in one global Kerr-Schild chart. There is no horizon and no ring singularity outside $\mathcal B$.
2. On $\mathcal B$, $g$ is smooth up to the boundary from inside, regular on the axis, and solves $G_{ab}=8\pi T_{ab}$ with a perfect fluid $T_{ab}=(\varepsilon+p)u_au_b+p\,g_{ab}$. Here $\varepsilon$ is the energy density, $p$ the pressure and $u$ the four-velocity.
3. The law is barotropic, $p=\varepsilon-\varepsilon_s$ with a constant $\varepsilon_s>0$. So $dp/d\varepsilon=1$: the sound speed equals the speed of light.
4. $\varepsilon\ge\varepsilon_s>0$ on $\mathcal B$, $p>0$ inside $\mathcal B$, and $p=0$ on $\partial\mathcal B$.
5. $u$ is smooth on $\mathcal B$ up to the boundary and tangent to $\partial\mathcal B$. $u_\varphi$ is not identically $0$. The flow is not a pure rotation: $u$ also has a component in the planes through the axis.

$\mathcal B$ is a ball in the topological sense. No claim is made that $\partial\mathcal B$ is a round sphere in the Kerr-Schild coordinates. The number $e$ is the mass in units in which the radius $R$ of $\mathcal B$ is $1+O(e)$, so $M/R=e(1+O(e))$. Multiplying $g$ by a constant gives every mass. The ratio $a/M=j$ is arbitrary; $|j|<1$ is not needed. The density constant is $\varepsilon_s=\frac{3e}{4\pi}(1-\frac{16}5e)$.

### 1.2 What is new and what is not

**New, as far as the search in `prior_work.md` shows:** the existence of such a body. The fluid is perfect everywhere, it obeys one law $p(\varepsilon)$, and the exterior is Kerr exactly, not to some order. The method for the overdetermined free-boundary problem (Sections 7 to 11) is also new to our knowledge. The same search and a second one on circular flow showed no earlier theorem on exact solutions like Theorems B and D of `converse/converse.md`. For Theorem A there, which is Newtonian, no novelty is claimed.

**Not new:** the use of a meridional circulation to balance the rotational flattening, the law $p=\varepsilon-\varepsilon_s$ together with formal series that agree with Kerr at every order, and the leading flow. All three are in the public work log of submission #8853 to Physics Commons [PC2, PC3]. The log was public before this proof was completed, and no independence from it is claimed. The leading flow is a classical vortex [Hi, Mo]. Local perfect-fluid layers below a surface in Kerr are due to Roos [Ro1]. Section 1.4 has more.

**All results of the package and their status.** None of the texts has been refereed by a journal.

| result | status | file |
|---|---|---|
| For every $a/M\ne0$ and all sufficiently small $M/R$ there is a perfect-fluid body with an exactly Kerr exterior (Theorem 1.1). Its flow has a meridional circulation. | proved in writing; the existence step has two proofs, the set-up (Sections 2 to 6) has one | `proof.md`, `second_proof.md` |
| For $\frac12\le\lvert a/M\rvert\le1$ "sufficiently small" can be read as $0<e\le10^{-100}$, where $e=M$ and the coordinate radius is $1+e$ up to $10^{-80}e$. | proved in writing with computer assistance (ball arithmetic), given Sections 2 to 6 and formulas (13.1), (13.2) of this text | `explicit/explicit.md` |
| Every stationary, axisymmetric, reflection-symmetric vacuum field with convergent axis data and $M>0$ is the exact exterior of a perfect-fluid body with this law and with meridional circulation, for every sufficiently large radius. The flow has two cells in general; one cell and a smooth flow are enough if $J\ne0$ and $-MM_2/J^2<2.066$. Kerr has $-MM_2/J^2=1$. | proved in writing, given Sections 2 to 13 of this text; no value for the radius | `general/every_exterior.md`, `general/general.md` |
| For $a=M$ the range is larger: $0<e\le10^{-16}$. | proved in writing with computer assistance, given `explicit/explicit.md` | `explicit/sharper/sharper_range.md` |
| Two classes of weakly gravitating bodies with circular flow contain no body with an exactly Kerr exterior of given $a/M\ne0$, if $M/R$ is below a bound that depends on the class and on $a/M$. | proved in writing | `converse/converse.md` |
| For every $j\ne0$ there is $M_0>0$ such that for every $0<M<M_0$ there is a body of this kind with $a=jM$, with rotation and a meridional flow, in units in which it lies in $\lvert x\rvert^2\le\frac65$. The registered formal statement of PC-46 is proved with $j=1$. | proved in Lean, with the axioms `propext`, `Classical.choice` and `Quot.sound` only; no value of $M_0$ | `lean/` ($j=1$), `lean_every_spin/` |
| Approximate bodies with an exactly Kerr exterior up to $M/R=0.30$, and with lower accuracy up to $0.32$. | computed in floating point, no error bounds, not proved | `range/range.md` |

### 1.3 Limits

- **Small $M/R$ only.** The proof in this text gives no value of $e_0(j)$, the Lean proof gives none either, and the largest possible value is not known. For $\frac12\le|j|\le1$ the supplement `explicit/explicit.md` proves that $e_0=10^{-100}$ can be taken, and for $|j|=1$ `explicit/sharper/sharper_range.md` proves it for $e_0=10^{-16}$. That number comes from crude estimates and has no physical meaning by itself. For all other $j$ no value is known. Nothing is proved about bodies as compact as a neutron star. Approximate solutions of that kind were computed (`range/range.md`). For large $|j|$ the central pressure in this family is positive at leading order only if $e$ is below about $1/(120j^2)$ (Section 13.1).
- **Meridional circulation.** The fluid is a swirling vortex ring that fills the ball. Rotation and circulation have the same order of magnitude, $e$ times the speed of light. Such a flow is possible only in an ideal fluid: a stationary star of viscous, heat-conducting fluid has purely circular flow (Lindblom [Li], as reported in [Sch]).
- **Circular flow.** This text does not treat purely circular flow, rigid or differential. `converse/converse.md` proves for two classes of weakly gravitating barotropic bodies with circular flow that none of them has a Kerr exterior of given $a/M\ne0$ if $M/R$ is small enough. A circular body outside both classes is not excluded, and no rotating member of either class is exhibited there. So it is not proved that every perfect-fluid source of Kerr needs a circulation. In a leading-order calculation for small $M/R$ a nearly uniform, slowly rotating body with circular flow is too oblate for Kerr by a factor of at least $25R/(8M)$ (Remark 5.3).
- **Stiff law.** The law is the causal limit, an idealisation and not a description of known matter. The proof is carried out only for sound speed $1$. Exact bodies with a smaller sound speed are an open point. The density jumps from $\varepsilon_s$ to $0$ at the surface, so the scalar curvature jumps from $8\pi\varepsilon_s$ to $0$, and no choice of coordinates makes the metric $C^2$ there.
- **No claim about stability,** uniqueness, or how such a body could form.
- **No closed formula.** The solution is the limit of a convergent iteration that starts from an explicit flow.

### 1.4 Earlier work

Kerr's letter of 1963 raised the question which body could produce his metric, and the search for a perfect-fluid interior began soon after [Ke, Bo]. Roos [Ro1] proved that such a fluid exists in a neighbourhood of a suitable boundary surface. Interiors of Kerr that fill the whole body were found for anisotropic or other matter [HM, Ha, HPH]. Makino [Ma2, Ma3] still describes the perfect-fluid problem as open.

For rigid rotation a negative answer is expected. In weak fields the star is too oblate [MMR, BF]. For the family of linear laws that contains $p=\varepsilon-\varepsilon_s$ this was shown for slow rigid rotation in a post-Minkowskian approximation [CGMR]. Numerical work supports the conjecture that no rigidly rotating fluid body has a Kerr exterior [FK]. For a family of differentially rotating bodies the multipole moments are known at leading order [MR]. These are leading-order or numerical results. Theorems on exact solutions, for two classes of bodies with circular flow, are in `converse/converse.md`, whose Section 1.8 describes the earlier work on that side.

A meridional circulation changes this, because it can make a star prolate [FE]. It is usually excluded by assumption when interior and exterior metrics are matched [MS]. Vera [Ve] proved that such motions have no direct influence on the exterior problem, so they are compatible with a Kerr exterior. Relativistic stars with a circulation have been computed [BSM].

That circulation can remove the quadrupole obstruction was shown at the level of formal series in the public work log of Physics Commons issue #8853 [PC2, PC3]. The log contains expansions in the spin that agree with Kerr at every order, among others for the law used here, and bodies with an exact Kerr exterior in which the fluid is perfect except in a thin shell. It leaves convergence open. For laws $p=\alpha(\varepsilon-\varepsilon_s)$ on weak stars it finds the threshold $\alpha>0.1048$. The flow from which we start is also known. It is a spherical vortex with swirl, due to Hicks [Hi] and Moffatt [Mo], and it appears in the same log, with the same value of the constant $\lambda$ and the same ratio of circulation to rotation (Section 5).

The contribution of the present text is the existence of the solution. For every $a/M\ne0$ and all sufficiently small $M/R$ there is a body in which the fluid is perfect everywhere and obeys $p=\varepsilon-\varepsilon_s$, and whose exterior is exactly Kerr. We found no earlier proof of this for any barotropic law. "No earlier proof was found" is a statement about a search, whose extent and gaps are described in `prior_work.md`.

### 1.5 Overview of the proof

**Why a circulation helps.** A slowly rotating, weakly gravitating ball is flattened by its rotation. The modulus of its quadrupole moment is then of order $J^2R/M^2$, while Kerr has $J^2/M$. The former is larger by a factor of order $R/M$. A meridional circulation of the same speed acts in the opposite direction and makes the body prolate. The two effects can cancel at leading order. Kerr's own quadrupole is smaller by a factor of order $e$ and enters only at the next order. The task is to match it, and all higher multipoles, exactly.

**Step 1. Reduction (Section 2).** With the law $p=\varepsilon-\varepsilon_s$ the fluid is described by the one-form $w_a=n_bu_a$, with $n_b=(\varepsilon+p)^{1/2}$, and Einstein's equations become $R_{ab}=8\pi w_aw_b+4\pi\varepsilon_sg_{ab}$, which is quadratic in $w$. A stream function $\psi$ describes the meridional flow. The components $w_t$ and $w_\varphi$ are functions of $\psi$. These two functions are free: they are the *laws* of the flow. The field equations become a scalar elliptic system for $U,\omega,Y,k,\psi$ in the half plane, plus one complex condition $\Theta=0$. The Bianchi identity shows that $\Theta$ is holomorphic.

**Step 2. Matching (Section 3).** The Kerr metric is pulled back by a conformal map $f$. If the fields and the listed normal derivatives agree on the unit circle, then $\Theta$ vanishes. The reason is that $\zeta\Theta$, after division by a nowhere vanishing holomorphic function, is real on the circle, hence constant, and it is zero at the centre. This also removes a possible conical defect on the axis and gives continuity of $\partial_rk$. So the metric is $C^1$ across the surface.

**Step 3. Scaling (Section 4).** With $\mu=e^{1/2}$ the unknown fields and laws form a state $\Xi$, and the whole problem reads $\mathcal F(\Xi;\mu)=0$ with 13 components: 5 interior equations and 8 boundary conditions. $\mathcal F$ is regular at $\mu=0$.

**Step 4. The limit (Section 5).** At $\mu=0$ the problem has an explicit solution $\Xi_0$. The stream function is a combination of $1$ and the spherical Bessel function $j_1(\lambda r)/r$, where $\lambda=5.763\ldots$ is the first positive zero of $j_2$. The surface slip velocity $X_0$ satisfies $X_0^2=\text{const}\cdot j^2$ with a positive constant. Because this constant is positive, the balance described above can be reached with a real velocity.

**Step 5. Counting conditions (Section 6).** An elliptic equation of second order takes one boundary condition. Here $\chi$ and $\alpha$ (stream function and dragging) each carry two. So there are two conditions too many for every angular mode. The two free laws $L(s)$ and $B(s)$ have one Taylor coefficient each per order $n$. For finitely many modes the linearised conditions are block triangular with $2\times2$ blocks, and each block has a nonzero determinant.

**Step 6. The analytic difficulty (Sections 7 and 8).** For infinitely many modes the laws are evaluated at the unknown stream function $s$. In the variables $(\zeta,\bar\zeta)$, taken as independent complex numbers, solving the elliptic equations means integrating along the two families of characteristics. High powers of $s$ concentrate at the critical point of $s$ along a characteristic. We therefore build a complex domain from the *critical curve* $\rho_c(T)$ and the critical value $\Sigma(T)$ of $s$ itself. A *level function* measures the distance to its boundary. Two facts make this work: along both kinds of characteristics the level does not decrease, and at a point of level $t$ the value $s$ stays a distance at least $t$ inside the disc on which $L$ and $B$ are holomorphic, with an additional quadratic gain away from the critical point. Integrals over the critical point become an Abel operator, which is inverted explicitly. Each operation costs or gains a definite power of the level.

**Step 7. A gauge direction (Section 9).** One boundary condition contains a derivative of the conformal map and would cost one power too many. Infinitesimal conformal changes of coordinates produce exact variations of the state, and splitting them off removes the loss.

**Step 8. The linear theorem (Section 10).** For every state near $\Xi_0$ the linearised problem has a right inverse with a bound that does not depend on $\mu$, on the state, or on the domain parameter $\sigma$. High modes are treated by an explicit approximate inverse from Step 6, low modes by Step 5. The error has a small factor $\delta^{1/2}$, and the constant in front of it does not depend on the number of modes. This fixes the order in which all constants are chosen.

**Step 9. Iteration (Section 11).** Newton's method on slowly shrinking domains converges. The loss in each step is a fixed power of the shrinkage, and the error is squared.

**Step 10. Conclusion (Sections 12 and 13).** The solution is smooth at the centre by elliptic regularity. The pressure is positive because it equals $\frac{3e^2}{8\pi}(1-r^2)$ plus a term that is of higher order in $e$ and vanishes on the surface. The interior and exterior charts are joined to one global Kerr-Schild chart.

The analytic core, Steps 5 to 9, is the following statement.

**Theorem 1.2.** For every $j>0$ there are $\mu_0>0$ and $C$ such that for $0<\mu<\mu_0$ the exact problem $\mathcal F(\Xi;\mu)=0$ of Section 4 has a solution $\Xi=(\chi,\alpha,b,\kappa,u;X;L,B;\tau)$ whose fields and laws differ from those of $\Xi_0$, with their derivatives of order $\le3$, by at most $C\mu$ (near the centre in the weighted sense of Section 7.3). The fields $\chi,\alpha,b,\kappa,u$ are smooth functions of $(\varpi^2,z)$ on the closed ball, even in $z$, and real analytic for $r>0$. $L$ and $B$ are real analytic on an interval that contains the range of $s$.

Theorem 1.1 follows from Theorems 1.2 and 3.1 and Section 13. For $j<0$ replace $\varphi$ by $-\varphi$.

### 1.6 Conventions and symbols

$\mathrm e^{x}$ is the exponential function; the italic letter $e$ is always the small parameter. $(\varpi,\varphi,z)$ are cylindrical coordinates, $r^2=\varpi^2+z^2$, $z=r\cos\theta$, $\varpi=r\sin\theta$, $S=\lbrace r=1\rbrace$. Dots, $|\cdot|$, $\nabla$ and $\Delta$ refer to the flat metric $d\varpi^2+dz^2$. Further
$$\mathrm{Lap}_nf=\partial_z^2f+\partial_\varpi^2f+(n-2)\varpi^{-1}\partial_\varpi f,\qquad f^\flat:=\varpi^{-1}\partial_\varpi f,\qquad y:=\varpi^2,\qquad \rho:=r^2 .$$
$\mathrm{Lap}_n$ is the Laplacian of $\mathbb R^n$ on functions of $\varpi$ and $z$, where $\varpi$ is the distance from an axis; $\Delta=\mathrm{Lap}_2$. A function on the half disc or ball is called *smooth* if it is a smooth function of $(\varpi^2,z)$ up to the boundary. Indices $A,B$ run over $t,\varphi$, indices $i,j$ over $\varpi,z$, and $\epsilon_{ij}$ is antisymmetric with $\epsilon_{\varpi z}=1$. $C,c>0$ are constants that may change from line to line; what they depend on is said where it matters.

| symbol | meaning | place |
|---|---|---|
| $j$, $e=M$, $\mu=e^{1/2}$ | $a/M$; mass in units of the radius; expansion parameter | 1.1, 4 |
| $n_b$, $w_a=n_bu_a$, $\varepsilon_s$ | particle density, fluid one-form, density at zero pressure | 2.1 |
| $U,\omega,Y,k$; $F=\mathrm e^{2U}$, $m=\mathrm e^{2k}/F$ | metric functions | (2.2) |
| $K^A$, $f^A$ | one-forms of the meridional flow part of the metric; their curl | (2.2) |
| $\psi$; $W_A=\int w_A\,d\psi$ | stream function; integrated laws | (2.4) |
| $\Theta$, $\mathrm{Res}$, $\mathrm{Eq}_U,\dots$ | the holomorphic constraint; residuals of the equations | 2.3 |
| $\zeta=z+i\varpi$ | complex coordinate in the half plane | 2.3 |
| $f$, $\tilde f$ | conformal map near $S$; its cut-off extension | 3 |
| $\Xi=(\chi,\alpha,b,\kappa,u;X;L,B;\tau)$ | state (scaled unknowns) | 4 |
| $s=y\chi$ | scaled stream function, argument of the laws $L,B$ | 4 |
| $\mathcal F_1,\dots,\mathcal F_{13}$ | the exact problem | (4.4), (4.8) |
| $\mathrm{ph}[b]$ | holomorphic function that corrects $f$ | (4.7) |
| $\Xi_0$, $\lambda$, $G$, $A=5j/(2\lambda)$, $X_0$ | explicit solution at $\mu=0$ and its constants | 5 |
| $w=\bar\zeta/\zeta$, $T=\zeta^{-2}$, $\varrho=\lvert\rho\rvert$ | characteristic coordinates, Sections 7 to 11 only | 7.1 |
| $V_F,\bar V_F$ | $\zeta\partial_\zeta F$, $\bar\zeta\partial_{\bar\zeta}F$ | (7.1) |
| $\rho_c(T),\Sigma(T)$; $\rho_\ast,\Sigma_\ast$ | critical point and value of $s$ at fixed $T$; the same for the leading part of $s_0$ | 7.2, 7.3 |
| $K$, $R_2$, $\sigma$ | size of the disc of the laws, core radius, domain parameter | 7.2 |
| $d(T)$, $\mathrm{off}$, $\mathrm{Lev}$, $\mathrm{cen}(\rho)$, $\hat T$ | level on $S$, offset, level function, weight at the centre | (7.8) |
| $\mathsf m,\mathsf m_\ast,\mathsf n,\mathsf w,\mathsf f$; $\lVert\cdot\rVert_k$ | level profiles; "level $k$" | (8.1) |
| $I_n,J,\mathsf Q,\mathcal A$ | integrations along characteristics, moment operator, Abel operator | 8.2, 8.3 |
| $h,H,\mathcal X_h,\mathrm{Lie}_h$ | gauge function, its trace, vector field, gauge variation | 9 |
| $\mathcal Y,\mathcal X,P_\Xi,P^{\mathrm{pr}}_\Xi,P^0$ | data space, solution space, linearised operators | 10 |
| $N$, $\delta$, $\varepsilon_1$, $r_0$ | mode cut-off, small level, size of perturbation of $\rho_c,\Sigma$, radius of states | 7.3, 10 |

Some letters are used twice, always in separate sections. $w$ is the fluid one-form in Sections 2 to 6, 12, 13 and the coordinate $\bar\zeta/\zeta$ in Sections 7 to 11. $T$ is $\zeta^{-2}$ in Sections 7 to 11 and the Kerr-Schild time in Section 13. $K^A$ with an index are one-forms, $K$ without index is a large number. An index $k$ on a norm in Sections 8 to 11 is a positive number, not the metric function.

## 2. The exact equations

### 2.1 The fluid

Let $n_b>0$ be the particle density, $\varepsilon=(n_b^2+\varepsilon_s)/2$, $p=(n_b^2-\varepsilon_s)/2$. Then $\varepsilon=p+\varepsilon_s$ and $\varepsilon+p=n_b^2$. Put $w_a=n_bu_a$. Then $w^2=-n_b^2$ and
$$p=\tfrac12(-w^2-\varepsilon_s),\qquad G_{ab}=8\pi T_{ab}\iff R_{ab}=8\pi w_aw_b+4\pi\varepsilon_sg_{ab}.\tag{2.1}$$
Indeed $R_{ab}=8\pi(T_{ab}-\frac12T^c{}_cg_{ab})$, $T^c{}_c=3p-\varepsilon$ and $p-\frac12(3p-\varepsilon)=\frac12(\varepsilon-p)=\frac12\varepsilon_s$.

### 2.2 The metric and its Ricci tensor

Consider
$$g=G_{AB}\theta^A\theta^B+m(d\varpi^2+dz^2),\quad\theta^A=dx^A+K^A_idx^i,\tag{2.2}$$
$$G_{tt}=-F,\quad G_{t\varphi}=F\omega,\quad G_{\varphi\varphi}=Y^2/F-F\omega^2,\qquad F=\mathrm e^{2U},\quad m=\mathrm e^{2k}/F,$$
all functions of $(\varpi,z)$. Then $\det G=-Y^2$, $G^{tt}=-1/F+F\omega^2/Y^2$, $G^{t\varphi}=F\omega/Y^2$, $G^{\varphi\varphi}=F/Y^2$ and $|\det g|^{1/2}=Ym$. The frame dual to $(\theta^A,dx^i)$ is $(\partial_A,\ e_i=\partial_i-K^A_i\partial_A)$. Put $f^A=\partial_\varpi K^A_z-\partial_zK^A_\varpi$, so that $d\theta^A=f^A\,d\varpi\wedge dz$, and $f_A=G_{AB}f^B$.

**Lemma 2.1.** With $l=\ln Y$ and lower indices $i,j$ on functions denoting derivatives,

- $R_{AB}=-\frac1{2Ym}\big[\partial_j(Y\,\partial_jG\,G^{-1})\,G\big]_{AB}+\frac{1}{2m^2}f_Af_B$,
- $R(\partial_A,e_i)=\frac1{2Y}\epsilon_{ij}\partial_j(Yf_A/m)$,
- $R(e_i,e_j)=-Q_{ij}+l_i(k-U)_j+l_j(k-U)_i-\delta_{ij}\big[\Delta(k-U)+\nabla l\cdot\nabla(k-U)+f_Af^A/(2m)\big]$, where $Q_{ij}=Y^{-1}\partial_i\partial_jY-l_iU_j-l_jU_i+2U_iU_j-F^2\omega_i\omega_j/(2Y^2)$.

*Proof.* *The first two formulas.* A Killing field $\xi$ satisfies $\nabla_a(d\xi)^{ab}=2\nabla_a\nabla^a\xi^b=-2R^b{}_a\xi^a$. The one-form of $\partial_A$ is $G_{AB}\theta^B$, with differential $\partial_iG_{AB}\,dx^i\wedge\theta^B+f_A\,d\varpi\wedge dz$. With raised indices this is the bivector
$$\beta=m^{-1}\partial_iG_{AB}G^{BC}(e_i\otimes\partial_C-\partial_C\otimes e_i)+m^{-2}f_A\epsilon_{jk}e_j\otimes e_k .$$
The divergence of a bivector is $|g|^{-1/2}\partial_a(|g|^{1/2}\beta^{ab})$ in coordinates, and only $a=j$ contributes. There $\beta^{jb}\partial_b=m^{-1}\partial_jG_{AB}G^{BC}\partial_C+m^{-2}f_A\epsilon_{jk}e_k$. Differentiating the components of $e_k$ gives $-\epsilon_{jk}\partial_jK^C_k\partial_C=-f^C\partial_C$. So
$$-2R(\partial_A)^\sharp=\frac1{Ym}\big[\partial_j(Y\partial_jG_{AB}G^{BC})-m^{-1}Yf_Af^C\big]\partial_C+\frac1{Ym}\epsilon_{jk}\partial_j(m^{-1}Yf_A)\,e_k,$$
which is the first two formulas.

*The third formula.* The brackets are $[e_i,e_j]=-f^A\epsilon_{ij}\partial_A$ and $[\partial_A,e_i]=0$. Koszul's formula gives, with the Christoffel symbols $\Gamma$ of $h=m(d\varpi^2+dz^2)$,
$$\nabla_{e_i}e_j=\Gamma^k_{ij}e_k-\tfrac12f^A\epsilon_{ij}\partial_A,\qquad \nabla_{\partial_A}e_i=\nabla_{e_i}\partial_A=\tfrac12(\partial_iG\,G^{-1})_A{}^B\partial_B+\tfrac1{2m}f_A\epsilon_{ij}e_j,\qquad \nabla_{\partial_A}\partial_C=-\tfrac1{2m}\partial_kG_{AC}\,e_k .$$
Now compute $g(R(\partial_A,e_i)e_j,\partial_B)=g(\nabla_{\partial_A}\nabla_{e_i}e_j-\nabla_{e_i}\nabla_{\partial_A}e_j,\partial_B)$. The first term is $\frac12\Gamma^k_{ij}\partial_kG_{AB}$, since $\nabla_{\partial_A}\partial_C$ is horizontal. The second is
$$-\tfrac12(\partial_i\partial_jG-\partial_jG\,G^{-1}\partial_iG)_{AB}-\tfrac14(\partial_jG\,G^{-1}\partial_iG)_{AB}+\tfrac1{4m}f_Af_B\epsilon_{jk}\epsilon_{ik}.$$
Together $-\frac12(\nabla^h_i\partial_jG)_{AB}+\frac14(\partial_jG\,G^{-1}\partial_iG)_{AB}+\frac1{4m}f_Af_B\delta_{ij}$. The horizontal part of the trace needs one number:
$$g(R(e_\varpi,e_z)e_z,e_\varpi)=g(R^h(e_\varpi,e_z)e_z,e_\varpi)-\tfrac14f_Af^A-\tfrac12f_Af^A,$$
where $-\frac14$ comes from $-\nabla_{e_z}(-\frac12f^A\partial_A)$ and $-\frac12$ from $-\nabla_{[e_\varpi,e_z]}e_z=f^A\nabla_{\partial_A}e_z$. In two horizontal dimensions this contributes $R^h_{ij}-\frac3{4m}f_Af^A\delta_{ij}$. Hence
$$R(e_i,e_j)=R^h_{ij}-\tfrac12\mathrm{tr}(G^{-1}\nabla^h_i\partial_jG)+\tfrac14\mathrm{tr}(G^{-1}\partial_iG\,G^{-1}\partial_jG)-\tfrac1{2m}f_Af^A\delta_{ij}.$$
With $m=\mathrm e^{2(k-U)}$ one has $R^h_{ij}=-\delta_{ij}\Delta(k-U)$, $\Gamma^l_{ij}=\delta_{li}(k-U)_j+\delta_{lj}(k-U)_i-\delta_{ij}(k-U)_l$ and $\mathrm{tr}(G^{-1}\partial_lG)=2l_l$. This gives the third formula with $Q_{ij}=\frac12\mathrm{tr}(G^{-1}\partial_i\partial_jG)-\frac14\mathrm{tr}(J_iJ_j)=\partial_i\partial_jl+\frac14\mathrm{tr}(J_iJ_j)$, $J_i:=\partial_iG\,G^{-1}$. From (2.2), with $a_i:=F^2\omega_i/Y^2$,
$$(J_i)_t{}^\varphi=a_i,\quad(J_i)_t{}^t=2U_i+\omega a_i,\quad(J_i)_\varphi{}^\varphi=2l_i-2U_i-\omega a_i,\quad(J_i)_\varphi{}^t=-\omega(4U_i-2l_i)-\omega^2a_i-a_iY^2/F^2,\tag{2.3}$$
so $\frac14\mathrm{tr}(J_iJ_j)=U_iU_j+(l-U)_i(l-U)_j-F^2\omega_i\omega_j/(2Y^2)$, and $\partial_i\partial_jl+l_il_j=Y^{-1}\partial_i\partial_jY$. QED

### 2.3 Fluid ansatz and reduced equations

Let $\psi(\varpi,z)$ be a stream function and let $w_t,w_\varphi$ be functions of $\psi$ with $w_\varphi(0)=0$. Put
$$w=w_A(\psi)\theta^A+v_idx^i,\qquad v_i=Y^{-1}\epsilon_{ij}\partial_j\psi,\qquad W_A(\psi)=\int_0^\psi w_A.\tag{2.4}$$
Then $\mathrm{div}\,w=\frac1{Ym}\partial_i(Yv_i)=0$ identically. By (2.1), with $\langle v,v'\rangle:=G^{AB}v_Av'_B$,
$$p=-\tfrac12\Big(\langle w,w\rangle+\frac{|\nabla\psi|^2}{mY^2}+\varepsilon_s\Big).\tag{2.5}$$
By Lemma 2.1 the mixed components of (2.1) say $\epsilon_{ij}\partial_j(Yf_A/m-16\pi W_A)=0$. We take
$$f_A=16\pi\frac mYW_A(\psi),\qquad\text{that is}\qquad f^A=16\pi\frac mYG^{AB}W_B.\tag{2.6}$$
Put $S_{AB}=8\pi w_Aw_B+4\pi\varepsilon_sG_{AB}-128\pi^2W_AW_B/Y^2$, so $S_{tt}=8\pi w_t^2-4\pi\varepsilon_sF-128\pi^2W_t^2/Y^2$, and consider

- (U) $\ Y^{-1}\partial_i(Y\partial_iU)=-\frac12F^2Y^{-2}|\nabla\omega|^2+\frac mFS_{tt}$,
- ($\omega$) $\ \partial_i(F^2Y^{-1}\partial_i\omega)=-\frac{16\pi mF}Y\Big[w_t(w_\varphi+\omega w_t)-16\pi W_t(W_\varphi+\omega W_t)/Y^2\Big]$,
- (Y) $\ \Delta Y=-8\pi mY(\langle w,w\rangle+\varepsilon_s)+128\pi^2m\langle W,W\rangle/Y=16\pi mYp+8\pi|\nabla\psi|^2/Y+128\pi^2m\langle W,W\rangle/Y$,
- (k) $\ 2\Delta k=2\frac mFS_{tt}-\frac12F^2|\nabla\omega|^2/Y^2-2|\nabla U|^2-\Delta Y/Y-256\pi^2m\langle W,W\rangle/Y^2-8\pi|\nabla\psi|^2/Y^2-8\pi m\varepsilon_s$,
- ($\psi$) $\ \mathrm{Res}:=\partial_i(Y^{-1}\partial_i\psi)+mY\langle w,w'\rangle-16\pi mY^{-1}\langle w,W\rangle=0$, where $'=d/d\psi$.

Let $\mathrm{Eq}_U,\mathrm{Eq}_\omega,\mathrm{Eq}_Y,\mathrm{Eq}_k$ be left side minus right side of (U), ($\omega$), (Y), (k). Write $\zeta=z+i\varpi$, $\partial_\zeta=\frac12(\partial_z-i\partial_\varpi)$, $\partial_{\bar\zeta}=\frac12(\partial_z+i\partial_\varpi)$, and
$$\Theta:=2\,\partial_\zeta k\,\partial_\zeta Y-\partial_\zeta^2Y-2Y(\partial_\zeta U)^2+\frac{F^2(\partial_\zeta\omega)^2}{2Y}+\frac{8\pi(\partial_\zeta\psi)^2}Y.\tag{2.7}$$

**Proposition 2.2.** With (2.4) and (2.6), the equation $R_{ab}=8\pi w_aw_b+4\pi\varepsilon_sg_{ab}$ holds if and only if (U), ($\omega$), (Y), (k) and $\Theta=0$ hold. More precisely, if (U), ($\omega$), (Y), (k) hold, then $E_{ab}:=R_{ab}-8\pi w_aw_b-4\pi\varepsilon_sg_{ab}$ has only the components $E_{ij}=E(e_i,e_j)$, these are trace free, and $\Theta=Y\,E(\partial_\zeta,\partial_\zeta)$.

*Proof.* The $AB$ components are the matrix equation $\partial_j(YJ_j)=-2mY\,SG^{-1}$. Its trace is $2\Delta Y=-2mY\,\mathrm{tr}(SG^{-1})$, which is (Y). By (2.3) its $(t,\varphi)$ entry is $\partial_j(F^2\omega_j/Y)=-\frac{2mF}Y(\omega S_{tt}+S_{t\varphi})$, which is ($\omega$), because $\omega G_{tt}+G_{t\varphi}=0$. Its $(t,t)$ entry is
$$2\partial_j(YU_j)+\partial_j(\omega F^2\omega_j/Y)=\frac{2mY}FS_{tt}-\frac{2mF\omega}Y(\omega S_{tt}+S_{t\varphi});$$
subtracting $\omega$ times ($\omega$) gives (U). The remaining entry follows: let $D$ be the difference of the two sides. $DG$ is symmetric, and $D_t{}^t=D_t{}^\varphi=D_\varphi{}^\varphi=0$, so $0=(DG)_{t\varphi}=(DG)_{\varphi t}=-FD_\varphi{}^t$.

The trace of the $ij$ components is $-2\Delta(k-U)-Q_{ii}-f_Af^A/m=8\pi|\nabla\psi|^2/Y^2+8\pi m\varepsilon_s$. Here $Q_{ii}=\Delta Y/Y-2\nabla l\cdot\nabla U+2|\nabla U|^2-F^2|\nabla\omega|^2/(2Y^2)$. With $2\Delta U+2\nabla l\cdot\nabla U$ from (U) and with (2.6) this is (k). The trace-free part is the trace-free part of $-Q_{ij}+l_i(k-U)_j+l_j(k-U)_i-8\pi v_iv_j$. As $v_iv_j$ has the trace-free part of $-Y^{-2}\psi_i\psi_j$, evaluation on $(\partial_\zeta,\partial_\zeta)$ and multiplication by $Y$ give $\Theta$. QED

**Lemma 2.3.** If (U), ($\omega$), (Y), (k) hold, then $\partial_{\bar\zeta}\Theta=4\pi(\partial_\zeta\psi)\,\mathrm{Res}$. So if ($\psi$) holds as well, $\Theta$ is holomorphic in $\zeta$.

*Proof.* By Proposition 2.2 the trace of $E$ is $0$, so the scalar curvature is $8\pi w^2+16\pi\varepsilon_s$ and $G_{ab}=8\pi w_aw_b-4\pi w^2g_{ab}-4\pi\varepsilon_sg_{ab}+E_{ab}$. The Bianchi identity and $\mathrm{div}\,w=0$ give
$$\nabla^aE_{ab}=-8\pi w^a(\nabla_aw_b-\nabla_bw_a)=-8\pi w^a(dw)_{ab}.\tag{2.8}$$

*Right side.* $dw=w_A'd\psi\wedge\theta^A+w_Af^A\,d\varpi\wedge dz+(\mathrm{curl}\,v)\,d\varpi\wedge dz$, $w^\sharp=G^{AB}w_B\partial_A+m^{-1}v_ie_i$, and $\mathrm{curl}\,v=\partial_\varpi v_z-\partial_zv_\varpi=-\partial_i(Y^{-1}\partial_i\psi)$. Since $v_j\epsilon_{ji}=Y^{-1}\partial_i\psi$,
$$w^a(dw)(e_a,e_i)=-(mY)^{-1}\partial_i\psi\,\big[mY\langle w,w'\rangle-w_Af^A-\mathrm{curl}\,v\big]=-(mY)^{-1}\partial_i\psi\,\mathrm{Res}.\tag{2.9}$$

*Left side.* For a symmetric tensor that has only the components $E_{ij}$ and is trace free, $\nabla^aE_{ab}$ evaluated on $e_i$ is $\frac1{Ym}\partial_j(YE_{ij})$. In coordinates $\nabla_aE^a{}_i=|g|^{-1/2}\partial_a(|g|^{1/2}E^a{}_i)-\frac12E^{cd}\partial_ig_{cd}$, and $E^{cd}\partial_ig_{cd}=m^{-2}E_{jk}\,\partial_im\,\delta_{jk}=0$, since the terms with $\partial_iG_{AB}$ and $\partial_iK^A$ contain $\theta^A(e_k)=0$. So $D_i:=\partial_j(YE_{ij})=8\pi\,\partial_i\psi\,\mathrm{Res}$. As $\Theta=\frac12Y(E_{zz}-iE_{\varpi z})$, $\partial_{\bar\zeta}\Theta=\frac14(D_z-iD_\varpi)=4\pi(\partial_\zeta\psi)\mathrm{Res}$. QED

**Conformal covariance.** Let $\Phi$ be holomorphic. If $U,\omega,Y,\psi$ are replaced by their compositions with $\Phi$ and $k$ by $k\circ\Phi+\ln|\Phi'|$, then $m$ is replaced by $|\Phi'|^2\,m\circ\Phi$, each of $\mathrm{Eq}_U,\mathrm{Eq}_\omega,\mathrm{Eq}_Y,\mathrm{Eq}_k,\mathrm{Res}$ is composed with $\Phi$ and multiplied by $|\Phi'|^2$, and
$$\Theta\ \text{is replaced by}\ (\Phi')^2\,\Theta\circ\Phi.\tag{2.10}$$
For (k) use $\Delta\ln|\Phi'|=0$. For $\Theta$: $\partial_\zeta^2(Y\circ\Phi)=\Phi'^2(\partial_\zeta^2Y)\circ\Phi+\Phi''(\partial_\zeta Y)\circ\Phi$ and $2\partial_\zeta\ln|\Phi'|=\Phi''/\Phi'$.

**An identity without equations.** The lemma has a second, purely algebraic proof. For arbitrary fields
$$\partial_{\bar\zeta}\Theta=4\pi(\partial_\zeta\psi)\mathrm{Res}+\tfrac14(\partial_\zeta Y)\Big(\mathrm{Eq}_k-\frac{\mathrm{Eq}_Y}Y\Big)+\tfrac12(\partial_\zeta k)\mathrm{Eq}_Y-\tfrac14\partial_\zeta\mathrm{Eq}_Y-Y(\partial_\zeta U)\mathrm{Eq}_U+\tfrac14(\partial_\zeta\omega)\mathrm{Eq}_\omega.\tag{2.11}$$

*Proof.* Write $1$ and $2$ for $\partial_\zeta$ and $\partial_{\bar\zeta}$; $\Delta=4\partial_1\partial_2$ and $\nabla F\cdot\nabla G=2(F_1G_2+F_2G_1)$. Insert the definitions on the right. The terms with $\Delta k$, $\Delta Y$, $\partial_\zeta\Delta Y$, $\Delta U$ give exactly the terms of $\partial_{\bar\zeta}\Theta$ with second and third derivatives of $k,Y,U$. The remaining terms cancel in groups.

(i) $U$: $-2Y_1U_1U_2-2Y_2U_1^2$ from $\nabla l\cdot\nabla U$ in $\mathrm{Eq}_U$, and $+2Y_1U_1U_2$ from $2|\nabla U|^2$ in $\mathrm{Eq}_k$; what is left is $-2Y_2U_1^2$, as in $\partial_{\bar\zeta}\Theta$.

(ii) $\omega$: with $A'=F^2/Y$, $\frac14\omega_1\mathrm{Eq}_\omega$ gives $\frac12A'_1\omega_1\omega_2+\frac12A'_2\omega_1^2+A'\omega_1\omega_{12}$, and $A'_1=4U_1F^2/Y-F^2Y_1/Y^2$ is cancelled by $\frac12Y_1F^2\omega_1\omega_2/Y^2-2U_1F^2\omega_1\omega_2/Y$ from $\mathrm{Eq}_k$ and $\mathrm{Eq}_U$.

(iii) $\psi$: $4\pi\psi_1\partial_i(Y^{-1}\partial_i\psi)=8\pi\partial_2(\psi_1^2/Y)-8\pi\psi_1\psi_2Y_1/Y^2$, and the last term is cancelled by $8\pi|\nabla\psi|^2/Y^2$ in $\mathrm{Eq}_k$.

(iv) Algebraic terms: put $w_\ast=w_\varphi+\omega w_t$, so $\langle w,w\rangle=-w_t^2/F+Fw_\ast^2/Y^2$ and
$$\partial_1\langle w,w\rangle=2\langle w,w'\rangle\psi_1+2U_1\Big(\frac{w_t^2}F+\frac{Fw_\ast^2}{Y^2}\Big)+\frac{2Fw_\ast w_t}{Y^2}\omega_1-\frac{2Fw_\ast^2}{Y^3}Y_1,$$
the same for $W$ with $W'=w$. With $\partial_1m=2m(k_1-U_1)$ the coefficients of $k_1$, $\psi_1$, $\omega_1$, $U_1$ and $Y_1$ vanish one by one. QED

## 3. The matching theorem

**Kerr in Weyl coordinates.** For $(Y_W,z_W)$ in the half plane put $c_K^2=M^2-a^2$ (of either sign), $\mathcal R^2=Y_W^2+z_W^2$,
$$X_W=2^{-1/2}\Big[\mathcal R^2+c_K^2+\big((\mathcal R^2+c_K^2)^2-4c_K^2z_W^2\big)^{1/2}\Big]^{1/2},\qquad y_W=z_W/X_W,$$
$$F_K=\frac{X_W^2-M^2+a^2y_W^2}{(X_W+M)^2+a^2y_W^2},\quad \omega_K=-\frac{2Ma(X_W+M)(1-y_W^2)}{X_W^2-M^2+a^2y_W^2},\quad \mathrm e^{2k_K}=\frac{X_W^2-M^2+a^2y_W^2}{X_W^2-c_K^2y_W^2},\quad Y=Y_W,\ K^A=0,\tag{3.1}$$
and $U_K=\frac12\ln F_K$. By definition $X_W^4-(\mathcal R^2+c_K^2)X_W^2+c_K^2z_W^2=0$, hence $Y_W^2=(X_W^2-c_K^2)(1-y_W^2)$. With $X_W=r_B-M$ and $y_W=\cos\theta_B$ this is the Kerr metric in Boyer-Lindquist coordinates: $X_W^2-M^2+a^2y_W^2=\Sigma_K-2Mr_B$ and $(X_W+M)^2+a^2y_W^2=\Sigma_K:=r_B^2+a^2\cos^2\theta_B$, $Y_W^2=(r_B^2-2Mr_B+a^2)\sin^2\theta_B$, and
$$dY_W^2+dz_W^2=(X_W^2-c_K^2y_W^2)\Big(\frac{dX_W^2}{X_W^2-c_K^2}+\frac{dy_W^2}{1-y_W^2}\Big).$$
On the axis $k_K=0$. As the Kerr metric is a vacuum metric, Proposition 2.2 with $w=0$, $\varepsilon_s=0$, $\psi=0$ shows that the fields (3.1) satisfy all equations of Section 2; in particular $\Theta=0$.

*Regularity.* Let $M,|a|<\frac1{20}$, so $|c_K^2|\le\frac1{400}$, and $\mathcal R\ge\frac12$. The inner radicand $D$ satisfies $D=(\mathcal R^2-c_K^2)^2+4c_K^2Y_W^2$ if $c_K^2\ge0$ and $D=(\mathcal R^2-|c_K^2|)^2+4|c_K^2|z_W^2$ if $c_K^2<0$, so $D\ge(\mathcal R^2-|c_K^2|)^2>0$. Then $X_W^2\ge\mathcal R^2-|c_K^2|\ge0.2475$, hence $X_W^2-c_K^2>0$, $|y_W|\le1$, $X_W^2-M^2+a^2y_W^2>0$ and $X_W^2-c_K^2y_W^2>0$. So (3.1) is analytic in $(Y_W^2,z_W)$ there, and $\omega_K$ is $Y_W^2$ times an analytic function.

**Setting.** $\mathbf D$ is the closed half disc $r\le1$, $\varpi\ge0$. Let $f$ be holomorphic on $\frac12<|\zeta|<2$ with $f(\bar\zeta)=\overline{f(\zeta)}$, $f(-\zeta)=-f(\zeta)$, $|f(\zeta)-\zeta|<\frac18$, $|f'(\zeta)-1|<\frac18$, and let $M,|a|<\frac1{20}$. The *exterior fields* near $S$ are
$$U_e=U_K\circ f,\quad\omega_e=\omega_K\circ f,\quad Y_e=\mathrm{Im}\,f,\quad k_e=k_K\circ f+\ln|f'|.\tag{3.2}$$
By (2.10) they are the Kerr metric in the isothermal coordinates $(\varpi,z)$.

*The map $\tilde f$.* Let $q(r)$ be a smooth cut-off, $1$ for $0.9\le r\le1.2$, $0$ for $r\le0.55$ and $r\ge1.95$, with $|q'|\le3.5$. Put $\tilde f=\zeta+q\,(f-\zeta)$ on the whole plane. The differential of $q(f-\zeta)$ has norm $\le3.5/8+1/8<1$ everywhere. The plane is convex, so $\tilde f$ is the identity plus a contraction. Hence $\tilde f$ is a diffeomorphism of the plane. It commutes with $\zeta\to\bar\zeta$, maps the real axis onto itself, and therefore maps the upper half plane onto itself. $\mathrm{Im}\tilde f$ is odd in $\varpi$ with $\partial_\varpi\mathrm{Im}\tilde f>0$ on the axis, so $\mathrm{Im}\tilde f/\varpi$ is a positive smooth function of $(\varpi^2,z)$. Consequently $\tilde f$ defines a diffeomorphism of $\mathbb R^3$ that commutes with rotations about the axis. For $r\ge1$ one has $|\tilde f|\ge\frac78$, so the Kerr fields (3.1) are regular on the image of $r\ge1$.

**Theorem 3.1.** Let $w_t,w_\varphi$ be smooth on an open interval that contains $\psi(\mathbf D)$, $w_\varphi(0)=0$. Let $U$, $\omega=\varpi^2\alpha$, $Y=\varpi(1+\beta)$, $k$, $\psi=\varpi^2\chi$ with $U,\alpha,\beta,k,\chi$ smooth on the closed ball. Suppose (U), ($\omega$), (Y), (k), ($\psi$) hold in $\mathbf D$, $\partial_\varpi Y>0$ on $\mathbf D$, $f$ is as above, and on $S$

- (B1) $U=U_e$, $\partial_rU=\partial_rU_e$, $\omega=\omega_e$, $\partial_r\omega=\partial_r\omega_e$, $Y=Y_e$, $\partial_rY=\partial_rY_e$,
- (B2) $k=k_e$, (B3) $\psi=0$, (B4) $p=0$ with $p$ from (2.5).

Suppose $p\ge0$ on $\mathbf D$. Then there are coordinates $(t,x,y,z)$ on $\mathbb R\times\mathbb R^3$ in which the metric (2.2), (2.6) on the unit ball and the Kerr metric, pulled back by $\tilde f$, on its complement form a $C^1$ metric. The metric is smooth on the closed ball and on the closed exterior. Inside, $G_{ab}=8\pi T_{ab}$ with the fluid of 2.1, $\varepsilon=p+\varepsilon_s$, and $u$ is smooth on the closed ball and tangent to $S$.

*Proof.* *Step 0: regularity inside.* $Y=0$ on the axis and $\partial_\varpi Y>0$, so $Y>0$ for $\varpi>0$ and $g$ is Lorentzian. As $w_\varphi(0)=0$ and the laws are smooth, $w_\varphi$ and $W_t$ are $\psi$ times a smooth function of $\psi$, and $W_\varphi$ is $\psi^2$ times one. Hence $w_\varphi/\varpi^2$, $W_t/\varpi^2$, $W_\varphi/\varpi^4$ are smooth. In (2.6) $G^{t\varphi}=F\alpha/(1+\beta)^2$ and $G^{\varphi\varphi}=F\varpi^{-2}(1+\beta)^{-2}$, so $f^A$ is $\varpi$ times a smooth function. By (B3) $f^A=0$ on $S$.

*Step 1: $\Theta$ on $S$.* Let $\nu$ be the jump (inside minus outside) of $\partial_rk$ across $S$. The other first derivatives of all fields, except of $\psi$, are continuous by (B1), (B2). $\Theta$ contains no second derivative except $\partial_\zeta^2Y$, and $\Theta=0$ outside. On $S$, $\partial_\zeta r=1/(2\zeta)$. Among the second derivatives of $Y$ only $\partial_r^2Y$ can jump, and its jump is that of $\Delta Y$. Outside $\Delta Y_e=0$. Inside, by (Y), (B3), (B4) and $W_A(0)=0$, $\Delta Y=8\pi(\partial_r\psi)^2/Y$ on $S$. Hence the jump of $\partial_\zeta^2Y$ is $8\pi(\partial_r\psi)^2(\partial_\zeta r)^2/Y=8\pi(\partial_\zeta\psi)^2/Y$. It cancels the last term of (2.7). So
$$\Theta|_S=2\nu\,\partial_\zeta r\,\partial_\zeta Y=\nu\,\partial_\zeta Y/\zeta\qquad\text{(limit from inside)}.\tag{3.3}$$
(All quotients by $Y$ are smooth up to the poles, since $\omega$ and $\psi$ contain $\varpi^2$.)

*Step 2: $\Theta$ on the axis.* There $\partial_\zeta Y=-\frac i2(1+\beta)$, $\partial_\zeta^2Y=-\frac i2\partial_z\beta$, $\partial_\zeta k=\frac12\partial_zk$, and the last three terms of (2.7) vanish, being $\varpi$ times smooth functions. So
$$\Theta=-\tfrac i2\big[(1+\beta)\partial_zk-\partial_z\beta\big]\quad\text{on }\varpi=0.\tag{3.4}$$
So $i\Theta$ is real on the axis, and $\Theta(\bar\zeta):=-\overline{\Theta(\zeta)}$ extends $\Theta$ to a function that is continuous on $|\zeta|\le1$ and, by Lemma 2.3 and Schwarz' reflection principle, holomorphic in $|\zeta|<1$.

*Step 3: $\Theta=0$.* On $S$ put $g_1:=2i\,\partial_\zeta Y=\partial_\varpi Y+i\partial_zY$. Extend $Y$ to $\varpi<0$ as an odd function; this extension is smooth, since $Y/\varpi$ is a smooth function of $(\varpi^2,z)$. Then $g_1(\bar\zeta)=\overline{g_1(\zeta)}$, $g_1$ is smooth on $|\zeta|=1$ and $\mathrm{Re}\,g_1>0$, so $g_1=|g_1|\mathrm e^{i\vartheta}$ with a smooth $\vartheta$, $|\vartheta|<\pi/2$. Let $\vartheta=\sum_mc_m\mathrm e^{im\theta}$ be its Fourier series, which converges absolutely, and $g_2(\zeta)=c_0+2\sum_{m\ge1}c_m\zeta^m$. Then $g_2$ is holomorphic in the disc, continuous on the closed disc, and $\mathrm{Re}\,g_2=\vartheta$ on $|\zeta|=1$. By (3.3) $2i\zeta\Theta=\nu g_1$ on the circle, also on its lower half by the two reflection rules. So $q_0:=2i\zeta\Theta\,\mathrm e^{-ig_2}$ is continuous on the closed disc, holomorphic inside, and on the circle it equals $\nu|g_1|\mathrm e^{\mathrm{Im}\,g_2}$, which is real. Hence $q_0$ is a real constant, and $q_0(0)=0$. So $\Theta=0$.

*Step 4: consequences.* By (3.3) $\nu=0$, so $\partial_rk$ is continuous. By (3.4), $\ln(1+\beta)-k$ is constant on the axis. At $\zeta=1$, $k=k_K+\ln|f'|=\ln f'(1)$, and $f'(1)=\partial_\varpi\mathrm{Im}f=\partial_\varpi Y=1+\beta$, because $\partial_\varpi$ is tangent to $S$ at the pole. So $k=\ln(1+\beta)$ on the whole axis. This makes the axis regular: $\omega/\varpi^2$ and $F$ are smooth, and
$$G_{\varphi\varphi}-\varpi^2m=\varpi^2F^{-1}\big[(1+\beta)^2-\mathrm e^{2k}\big]-F\varpi^4\alpha^2$$
is $\varpi^4$ times a smooth function, because the bracket is a smooth function of $(\varpi^2,z)$ that vanishes at $\varpi=0$. Since $\varpi^2d\varphi=x\,dy-y\,dx$, the form $G_{AB}dx^Adx^B+m(d\varpi^2+dz^2)$ is smooth in $(t,x,y,z)$, $x+iy=\varpi\mathrm e^{i\varphi}$. The same holds outside. The coefficients in Cartesian coordinates contain the quotients of $\omega$ and of $G_{\varphi\varphi}-\varpi^2m$ by $\varpi^2$ and $\varpi^4$. These are smooth on each closed side. They agree on $S$ together with their first derivatives where $\varpi>0$, and by continuity also at the poles.

*Step 5: the one-forms $K^A$.* Let $K_{\mathrm{reg}}=\big(\int_0^\varpi f^A\,d\varpi'\big)dz$ for each $A$. It is smooth on the ball and $dK_{\mathrm{reg}}=f^Ad\varpi\wedge dz$. In $r>\frac12$ let $K_{\mathrm{rad}}=q_1d\theta$, $q_1=\int_r^1f^A\,r'dr'$ at fixed $\theta$. As $d\varpi\wedge dz=-r\,dr\wedge d\theta$, $dK_{\mathrm{rad}}=f^Ad\varpi\wedge dz$. Since $f^A/\varpi$ is smooth, $q_1/\varpi$ is smooth, and with $d\theta=(z\,d\varpi-\varpi\,dz)/r^2$ so is $K_{\mathrm{rad}}$. Since $f^A=0$ on $S$, $q_1=O((1-r)^2)$. So $K_{\mathrm{rad}}$, extended by $0$ to $r>1$, is $C^1$. $K_{\mathrm{reg}}-K_{\mathrm{rad}}$ is a closed invariant one-form on the simply connected shell $\frac12<r\le1$, hence $d\lambda^A$ with an invariant smooth $\lambda^A$. Multiply $\lambda^A$ by a cut-off that is $1$ for $r\ge0.9$ and $0$ for $r\le0.6$, and call the result $\lambda^A$ again; it is smooth on the ball. The change of coordinates $x^A\to x^A+\lambda^A$ on the ball replaces $K_{\mathrm{reg}}$ by $K_{\mathrm{reg}}-d\lambda^A$, which equals $K_{\mathrm{rad}}$ near $S$.

In these coordinates all metric coefficients are $C^1$ across $S$. By Proposition 2.2, (2.1) holds inside. Since $p\ge0$, $w^2=-(2p+\varepsilon_s)<0$. The vector field $w^\sharp=G^{AB}w_B\partial_A+m^{-1}v_ie_i$ is smooth: $G^{\varphi\varphi}w_\varphi=Fw_\varphi/Y^2$ and $G^{t\varphi}$ are smooth, $v_\varpi=\varpi\partial_z\chi/(1+\beta)$, $v_z=-(2\chi+\varpi\partial_\varpi\chi)/(1+\beta)$. So $u=w^\sharp/|w^2|^{1/2}$ is smooth on the closed ball. On $S$, $v_r=0$ because $\psi=0$ there. QED

## 4. Scaling. The exact problem $\mathcal F(\Xi;\mu)=0$

Fix $j>0$. Put $e=\mu^2$, $M=e$, $a=je$, and
$$\varepsilon_s=\frac{3e}{4\pi}\sigma_e,\quad\sigma_e=1-\tfrac{16}5e,\quad c_0=\Big(\frac{3e}{4\pi}\Big)^{1/2}e,\quad\hat\tau=\mathrm e^{-2e}(1+e^3\tau),$$
$$U_0=\tfrac12(\rho-3),\quad U_1=\tfrac9{10}\rho-\tfrac9{20}\rho^2-\tfrac9{20},\quad\beta_1=\tfrac34\rho-\tfrac14\rho^2\qquad(\rho=r^2).$$
A *state* is $\Xi=(\chi,\alpha,b,\kappa,u;X;L,B;\tau)$: five functions on the ball, a function $X$ on $S$, two functions $L(s),B(s)$ with $L(0)=B(0)=0$, and a number $\tau$. It defines $s=y\chi$, $q(s)=(\hat\tau+2e^2B(s))^{1/2}$ and
$$U=eU_0+e^2U_1+e^3u,\quad\omega=e^2y\alpha,\quad Y=\varpi R,\quad R=1+e^2(\beta_1+b),\quad k=e^2(\beta_1+\kappa),\quad\psi=c_0s,$$
$$w_\varphi=c_0L(s),\qquad w_t=-\varepsilon_s^{1/2}q(s).\tag{4.1}$$
With $L_1=L(s)/s$, $I_1=s^{-1}\int_0^sq$, $I_2=s^{-2}\int_0^sL$ (values at $s$) one has
$$w_\varphi=c_0y\chi L_1,\quad W_t=-c_0\varepsilon_s^{1/2}y\chi I_1,\quad W_\varphi=c_0^2y^2\chi^2I_2,\qquad c_0^2=e^2\varepsilon_s/\sigma_e,\quad c_0\varepsilon_s^{1/2}=\tfrac{3e^2}{4\pi}\sigma_e^{1/2}.\tag{4.2}$$
Only integer powers of $e$ occur in products of two of these quantities.

### 4.1 Interior equations

Put
$$\mathcal F_1=\frac{R\,\mathrm{Res}}{c_0\varpi},\quad\mathcal F_2=\frac{R\,\mathrm{Eq}_\omega}{e^2F^2\varpi},\quad\mathcal F_3=\frac{\mathrm{Eq}_Y}{e^2\varpi},\quad\mathcal F_4=e^{-2}\Big(\mathrm{Eq}_k-\frac{\mathrm{Eq}_Y}Y\Big),\quad\mathcal F_5=e^{-3}\mathrm{Eq}_U.\tag{4.3}$$
From $\varpi^{-1}\partial_i(\varpi^{-1}\partial_i(yf))=\mathrm{Lap}_5f$ and $\mathrm{Lap}_2(\varpi R)=\varpi\,\mathrm{Lap}_4R$ one gets, with $g=4U-\ln R$ (in this section $g$ is this function),
$$\begin{aligned}
\mathcal F_1&=\mathrm{Lap}_5\chi-\nabla\chi\cdot\nabla\ln R-2\chi(\ln R)^\flat+(c_0y)^{-1}\big[myR^2\langle w,w'\rangle-16\pi m\langle w,W\rangle\big],\\
\mathcal F_2&=\mathrm{Lap}_5\alpha+\nabla\alpha\cdot\nabla g+2\alpha g^\flat+\frac{16\pi m}{e^2Fy}\big[w_t(w_\varphi+\omega w_t)-16\pi W_t(W_\varphi+\omega W_t)/Y^2\big],\\
\mathcal F_3&=e^{-2}\big[\mathrm{Lap}_4R+8\pi mR(\langle w,w\rangle+\varepsilon_s)-128\pi^2m\langle W,W\rangle/(yR)\big],\\
\mathcal F_4&=e^{-2}\big[2\mathrm{Lap}_2k-2\tfrac mFS_{tt}+\tfrac{F^2|\nabla\omega|^2}{2Y^2}+2|\nabla U|^2+8\pi\tfrac{|\nabla\psi|^2}{Y^2}-8\pi m\langle w,w\rangle+384\pi^2m\tfrac{\langle W,W\rangle}{Y^2}\big],\\
\mathcal F_5&=e^{-3}\big[\mathrm{Lap}_3U+\nabla\ln R\cdot\nabla U+\tfrac{F^2|\nabla\omega|^2}{2Y^2}-\tfrac mFS_{tt}\big].
\end{aligned}\tag{4.4}$$

**Lemma 4.1.** $\mathcal F_i=\mathcal F_i^0+\mu N_i$ with
$$\mathcal F_1^0=\mathrm{Lap}_5\chi+y^{-1}LL'(s)-B'(s),\quad\mathcal F_2^0=\mathrm{Lap}_5\alpha-12y^{-1}L(s),\quad\mathcal F_3^0=\mathrm{Lap}_4b,\quad\mathcal F_4^0=2\mathrm{Lap}_2\kappa,$$
$$\mathcal F_5^0=\mathrm{Lap}_3u-6\kappa-12B(s)+r\partial_rb-g_0,\qquad g_0=-\tfrac{27}5-\tfrac{117}5\rho+\tfrac{181}{10}\rho^2.\tag{4.5}$$
$N_i$ is a holomorphic function of $\mu,\rho,y,\tau$ and of the arguments listed now, as long as these stay in a bounded set and $|\mu|<\mu_1$, where $\mu_1$ depends on the bounded set.

- *Class II, $i=2,3,5$:* the values $\chi,\alpha,b,\kappa,u$; the first-order expressions $\nabla f\cdot\nabla g$, $f^\flat$, $yf^\flat$, $r\partial_rf$ with $f,g\in\lbrace\alpha,b,u\rbrace$ or explicit polynomials; $L_1,B(s),I_1,I_2$.
- *Class I, $i=1,4$:* the same, and also first-order expressions that contain $\chi$, and $L'(s),B'(s)$.

No $N_i$ contains a second derivative or a derivative of $\kappa$. Each $N_i$ is affine in the first-order expressions.

*Proof.* *Structure.* In (4.4) a derivative of $k$ occurs only in $2\mathrm{Lap}_2k$, and derivatives of $\psi$ occur only in $\mathcal F_1$ and $\mathcal F_4$. The quantities $w_A,W_A,S_{tt},m,F,R$ are algebraic in the fields. Further $|\nabla(yf)|^2/y=y|\nabla f|^2+4yff^\flat+4f^2$, which applies to $|\nabla\omega|^2/Y^2$ and $|\nabla\psi|^2/Y^2$. By (4.2) no negative power of $y$ is left. Indeed, with $\omega^2/Y^2=e^4y\alpha^2/R^2$ and $F\omega/Y^2=e^2F\alpha/R^2$,
$$\begin{aligned}
\langle w,w\rangle&=-\varepsilon_sq^2\Big(\frac1F-\frac{e^4Fy\alpha^2}{R^2}\Big)-\frac{2e^2F\alpha}{R^2}c_0\varepsilon_s^{1/2}q\,y\chi L_1+\frac F{R^2}c_0^2y\chi^2L_1^2,\\
\frac{\langle w,w'\rangle}{c_0}&=-\Big(\frac1F-\frac{e^4Fy\alpha^2}{R^2}\Big)\sigma_eB'-e\sigma_e^{1/2}\frac{F\alpha}{R^2}\Big(qL'+\frac{e^2LB'}q\Big)+\frac F{R^2}\chi L_1L',\\
\frac{\langle w,W\rangle}{c_0y}&=-\Big(\frac1F-\frac{e^4Fy\alpha^2}{R^2}\Big)\varepsilon_sq\chi I_1-\frac{e^2F\alpha}{R^2}c_0\varepsilon_s^{1/2}y\chi^2(qI_2+L_1I_1)+\frac F{R^2}c_0^2y\chi^3L_1I_2,\\
\frac{w_t(w_\varphi+\omega w_t)}{e^2y}&=-e^{-2}c_0\varepsilon_s^{1/2}q\chi L_1+\varepsilon_sq^2\alpha,\\
\frac{W_t(W_\varphi+\omega W_t)}{e^2yY^2}&=-e^{-2}c_0\varepsilon_s^{1/2}\frac{\chi I_1}{R^2}\big(c_0^2\chi^2I_2-e^2\alpha c_0\varepsilon_s^{1/2}\chi I_1\big)y .
\end{aligned}$$
$\langle W,W\rangle/y$ and $\langle W,W\rangle/Y^2$ are regular because $W_t^2=c_0^2\varepsilon_sy^2\chi^2I_1^2$ and $W_\varphi^2/y=c_0^4y^3\chi^4I_2^2$. (In the first term of $\langle w,W\rangle$ both $w_t$ and $W_t$ are negative and $G^{tt}<0$ to leading order, which gives the minus sign. For $\langle w,w'\rangle$: $w_tw_t'=\frac12(\varepsilon_sq^2)'=\varepsilon_se^2B'/c_0$ and $\varepsilon_se^2/c_0^2=\sigma_e$.) $B'$ and $L'$ occur only in $\langle w,w'\rangle$, that is, only in $\mathcal F_1$. This gives the classes and the affine dependence. Each $\mathcal F_i$ is a negative power of $e$ times a function that is holomorphic in $e$, so it remains to compute the low orders. The coefficients depend on $\mu$ only through $e=\mu^2$, so in fact $\mathcal F_i-\mathcal F_i^0=O(\mu^2)$; the weaker form $\mu N_i$ is enough.

*Orders of $\mathcal F_1,\mathcal F_2,\mathcal F_3$.* From the formulas, $(c_0y)^{-1}myR^2\langle w,w'\rangle=\chi L_1L'-B'+O(e)=y^{-1}LL'-B'+O(e)$, and all other lower order terms of $\mathcal F_1$ are $O(e)$. In $\mathcal F_2$, $\frac{16\pi m}F$ times $-e^{-2}c_0\varepsilon_s^{1/2}q\chi L_1$ is $-12\chi L_1+O(e)=-12y^{-1}L+O(e)$, $g=O(e)$, and the rest is $O(e)$. For $\mathcal F_3$: $q^2/F=1-2e-2eU_0+O(e^2)$, so $\langle w,w\rangle+\varepsilon_s=2e\varepsilon_s(1+U_0)+O(e^3)=\frac{3e^2}{4\pi}(\rho-1)+O(e^3)$, and $\mathrm{Lap}_4\beta_1=6-6\rho$. So $\mathcal F_3=\mathrm{Lap}_4b+6(1-\rho)+6(\rho-1)+O(e)$.

*Orders of $\mathcal F_5$.* As $\frac mFS_{tt}=\mathrm e^{2k}\cdot4\pi\varepsilon_s(2q^2F^{-2}-F^{-1})-128\pi^2mW_t^2/(FY^2)$ and $4\pi\varepsilon_s=3e\sigma_e$, one needs
$$2q^2F^{-2}-F^{-1}=1-e(4+6U_0)+e^2(4+4B+16U_0-6U_1+14U_0^2)+O(e^3).$$
This follows by inserting $q^2=1-2e+2e^2+2e^2B+O(e^3)$, $F^{-1}=1-2eU_0-2e^2U_1+2e^2U_0^2+O(e^3)$ and $F^{-2}=1-4eU_0-4e^2U_1+8e^2U_0^2+O(e^3)$. Hence
$$\frac mFS_{tt}=3e\big(1-\tfrac{16}5e\big)\big(1+2e^2(\beta_1+\kappa)\big)\big[1-e(4+6U_0)+e^2(4+4B+16U_0-6U_1+14U_0^2)\big]+O(e^4).\tag{4.6}$$
The terms with $|\nabla\omega|^2/Y^2$ and $W_t^2/Y^2$ are $O(e^4)$. Order $e$ of $\mathrm{Eq}_U$: $\mathrm{Lap}_3U_0=3$. Order $e^2$: $\mathrm{Lap}_3U_1=-3(\frac{36}5+6U_0)=\frac{27}5-9\rho$, true for $U_1$. Order $e^3$, using $\nabla f\cdot\nabla U_0=r\partial_rf$:
$$\mathrm{Lap}_3u+r\partial_r(\beta_1+b)=6\kappa+12B+6\beta_1+12+48U_0-18U_1+42U_0^2+\tfrac{48}5(4+6U_0).$$
The polynomial terms are $g_0=6\beta_1+12+48U_0-18U_1+42U_0^2+\frac{48}5(4+6U_0)-r\partial_r\beta_1$. Its constant term is $12-72+8.1+94.5-48=-\frac{27}5$, the coefficient of $\rho$ is $4.5+24-16.2-63+28.8-1.5=-\frac{117}5$, that of $\rho^2$ is $-1.5+8.1+10.5+1=\frac{181}{10}$. This is (4.5).

*Orders of $\mathcal F_4$.* $-8\pi m\langle w,w\rangle=6e\sigma_e\mathrm e^{2k-4U}q^2+O(e^3)$. Order $e$ of the bracket: $-6+6=0$. Order $e^2$: $2\mathrm{Lap}_2(\beta_1+\kappa)+6(\frac{36}5+6U_0)+2|\nabla U_0|^2-6(\frac{16}5+2+4U_0)=2\mathrm{Lap}_2\kappa+(6-8\rho)+12+12U_0+2\rho=2\mathrm{Lap}_2\kappa$. QED

### 4.2 Boundary conditions

For $b$ let $\mathrm{ph}=\mathrm{ph}[b]$ be the function holomorphic near $S$ with $\mathrm{Im\,ph}=\varpi b$, $\partial_r\mathrm{Im\,ph}=\partial_r(\varpi b)$ on $S$ and $\mathrm{Re\,ph}$ odd in $z$. By the Cauchy-Riemann equations $\partial_\theta\mathrm{Re\,ph}=-\partial_r\mathrm{Im\,ph}$ on $S$, so
$$\mathrm{Re\,ph}=\int_\theta^{\pi/2}\partial_r(\varpi b)\,d\theta'\quad\text{on }S.\tag{4.7}$$
Then $f=\zeta+e^2(\frac34\zeta+\frac14\zeta^{-1}+\mathrm{ph}[b])$ satisfies $\mathrm{Im}f=Y$, $\partial_r\mathrm{Im}f=\partial_rY$ on $S$: the first two terms in the bracket have the imaginary part $\varpi(\frac34-\frac14r^{-2})$, whose value and $r$-derivative on $S$ are those of $\varpi\beta_1$. Let $U_K,\omega_K,k_K$ be as in (3.1) with $M=e$, $a=je$. On $S$ put
$$\begin{gathered}
\mathcal F_6=\chi,\quad\mathcal F_7=e^{-2}(k-k_K\circ f-\ln|f'|),\quad\mathcal F_8=e^{-2}(\omega-\omega_K\circ f)/y,\quad\mathcal F_9=e^{-2}\partial_r\big((\omega-\omega_K\circ f)/y\big),\\
\mathcal F_{10}=e^{-3}(U-U_K\circ f),\quad\mathcal F_{11}=e^{-3}\partial_r(U-U_K\circ f),\quad\mathcal F_{12}=\frac{8\pi}{3e^4}p_S,\quad\mathcal F_{13}=\partial_r\chi-\mu X,
\end{gathered}\tag{4.8}$$
where $p_S$ is the expression (2.5) on $S$ with $s=0$ and $\partial_r\chi=\mu X$ inserted, that is, with $w_\varphi=0$, $w_t^2=\varepsilon_s\hat\tau$, $|\nabla\psi|^2=c_0^2y^2\mu^2X^2$. Explicitly
$$\mathcal F_{12}=e^{-3}\sigma_e\Big[\frac{\hat\tau}F-1-\frac{e^4Fy\alpha^2\hat\tau}{R^2}\Big]-\frac{yX^2}{mR^2}\quad\text{on }S .$$
If $\mathcal F_6=\mathcal F_{13}=0$ then $p_S=p|_S$. The definition with $s=0$ matters. The literal expression $\frac{8\pi}{3e^4}p|_S$ contains $2B(y\chi|_S)/e$, so its derivative with respect to $\chi|_S$ is $2B'(0)y/e$ to leading order. This is unbounded as $e\to0$, and the linear theorem of Section 10 would be false for it.

**The exact problem is $\mathcal F(\Xi;\mu)=(\mathcal F_1,\dots,\mathcal F_{13})=0$.** For smooth fields it implies (U), ($\omega$), (Y), (k), ($\psi$) and (B1)-(B4) with this $f$.

**Lemma 4.2.** At $\mu=0$, with $P_2=\frac12(3\cos^2\theta-1)$,
$$\begin{gathered}
\mathcal F_6=\chi,\quad\mathcal F_7=\kappa-\mathrm{Re\,ph}',\quad\mathcal F_8=\alpha+2j,\quad\mathcal F_9=\partial_r\alpha-6j,\quad
\mathcal F_{10}=u-\mathrm{Re}(\bar\zeta\mathrm{ph})-\big(\tfrac23-\tfrac{j^2}2+\tfrac32j^2z^2\big),\\
\mathcal F_{11}=\partial_ru-\partial_r\big(r^{-3}\mathrm{Re}(\bar\zeta\mathrm{ph})\big)+3j^2P_2+\tfrac12,\quad\mathcal F_{12}=\tau-2u-yX^2,\quad\mathcal F_{13}=\partial_r\chi.
\end{gathered}\tag{4.9}$$
For $\mu\ne0$ the difference is $\mu$ times a holomorphic function of $\mu$, $\zeta$ and of the following arguments, all taken on $S$:

- $\mathcal F_7$: $\kappa$; $\mathrm{ph}(\zeta),\mathrm{ph}(\bar\zeta)$; $\mathrm{ph}'(\zeta),\mathrm{ph}'(\bar\zeta)$.
- $\mathcal F_8$: $\alpha$, $b$, $\mathrm{ph}(\zeta),\mathrm{ph}(\bar\zeta)$. $\mathcal F_{10}$: $u$, $\mathrm{ph}(\zeta),\mathrm{ph}(\bar\zeta)$. No derivative of $\mathrm{ph}$ and no $\kappa$ or $X$ occurs in these two.
- $\mathcal F_9$: $\alpha,\partial_r\alpha$, $b,\partial_rb$, $\mathrm{ph}$ and $\mathrm{ph}'$ at $\zeta,\bar\zeta$. $\mathcal F_{11}$: $u,\partial_ru$, $\mathrm{ph}$ and $\mathrm{ph}'$ at $\zeta,\bar\zeta$.
- $\mathcal F_{12}$: $\alpha,b,\kappa,u,X,\tau$. $\mathcal F_{13}$: $X$.

*Proof.* *Arguments.* Regard $a_1=f(\zeta)$, $b_1=f(\bar\zeta)$ as independent variables, $Y_W=(a_1-b_1)/2i$, $z_W=(a_1+b_1)/2$, $\mathcal R^2=a_1b_1$, $\mathsf C=z_W^2/\mathcal R^2$. For $a_1,b_1$ bounded and $a_1b_1$ near $1$ the functions $U_K,k_K$ of (3.1) are holomorphic in $e,a_1,b_1$ for small $e$. For $\omega_K$ use $1-y_W^2=Y_W^2/(X_W^2-c_K^2)$:
$$\omega_K=Y_W^2\,\Omega_K(a_1,b_1),\qquad\Omega_K=-\frac{2Ma(X_W+M)}{(X_W^2-c_K^2)(X_W^2-M^2+a^2y_W^2)},$$
and $\Omega_K$ is holomorphic. So near $S$
$$\frac{\omega_K\circ f}y=\Big(\frac{\mathrm{Im}f}\varpi\Big)^2\Omega_K\big(f(\zeta),f(\bar\zeta)\big).$$
On $S$, $\mathrm{Im}f/\varpi=R=1+e^2(\beta_1+b)$ and $\partial_r(\mathrm{Im}f/\varpi)=\partial_rR=e^2\partial_r(\beta_1+b)$ by the choice of $f$. This gives the lists for $\mathcal F_8$ and $\mathcal F_9$. For the others note that $r\partial_r$ acts on functions of $a_1,b_1$ through $\zeta f'(\zeta)$ and $\bar\zeta f'(\bar\zeta)$, that $\ln|f'|=\frac12(\ln f'(\zeta)+\ln f'(\bar\zeta))$, and that $\mathcal F_{12}$ is explicit with $F$ from $u$, $m$ from $\kappa,u$ and $R$ from $b$.

*Leading terms of Kerr.* $X_W^2=\mathcal R^2+c_K^2(1-\mathsf C)+O(e^4)$. With $U_K=\frac12\ln\dfrac{1-M^2/X^2+a^2y^2/X^2}{(1+M/X)^2+a^2y^2/X^2}$ ($X=X_W$, $y=y_W$ in this line) one finds $U_K=-\frac MX-\frac{M^3}{3X^3}+\frac{a^2M\mathsf C}{X^3}+O(e^4)$, and with $X^{-1}=\mathcal R^{-1}(1-\frac12c_K^2(1-\mathsf C)\mathcal R^{-2})+O(e^4)$
$$U_K=-\frac e{\mathcal R}+\frac{e^3}{\mathcal R^3}\Big(\frac16-\frac{j^2}2-\frac{\mathsf C}2+\frac32j^2\mathsf C\Big)+O(e^4),\quad\omega_K=-2e^2j\frac{Y_W^2}{\mathcal R^3}(1+O(e)),\quad k_K=-\frac{e^2(1-\mathsf C)}{2\mathcal R^2}+O(e^3).\tag{4.10}$$

*Values on $S$.* Near $S$, $|f|^{-1}=r^{-1}\big(1-e^2(\frac34+\frac14r^{-2}\cos2\theta+r^{-2}\mathrm{Re}(\bar\zeta\mathrm{ph}))\big)+O(e^4)$, and $\mathsf C=\cos^2\theta+O(e^2)$, $\cos2\theta=2\mathsf C-1$. Also $U_0(1)=-1$, $U_1(1)=0$, $U_0'(1)=1$, $U_1'(1)=0$ (derivatives in $r$).

$\mathcal F_{10}$: $u-\big[\frac34+\frac14\cos2\theta+\mathrm{Re}(\bar\zeta\mathrm{ph})+\frac16-\frac{j^2}2-\frac{\mathsf C}2+\frac32j^2\mathsf C\big]$, and the bracket is $\mathrm{Re}(\bar\zeta\mathrm{ph})+\frac23-\frac{j^2}2+\frac32j^2\mathsf C$.

$\mathcal F_{11}$: the $r$-derivative at $r=1$ of $r^{-1}(\frac34+\frac14r^{-2}\cos2\theta)+r^{-3}(\frac16-\frac{j^2}2-\frac{\mathsf C}2+\frac32j^2\mathsf C)$ is $-\frac12-3j^2P_2$.
$\mathcal F_8,\mathcal F_9$: to leading order $\omega_K\circ f/(e^2y)=-2jr^{-3}$.

$\mathcal F_7$: on $S$, $\ln|f'|=e^2(\frac34-\frac14\cos2\theta+\mathrm{Re\,ph}')=e^2(1-\frac12\mathsf C+\mathrm{Re\,ph}')$ up to $O(e^4)$ and $k=e^2(\frac12+\kappa)$, so $\mathcal F_7=\frac12+\kappa+\frac12(1-\mathsf C)-1+\frac12\mathsf C-\mathrm{Re\,ph}'$.

$\mathcal F_{12}$: with $s=0$, $w_\varphi=0$, $q^2=\hat\tau$, (2.5) and (4.2) give
$$\frac{2p_S}{\varepsilon_s}=\frac{\hat\tau}F-1-\frac{e^4Fy\alpha^2\hat\tau}{R^2}-\frac{e^3}{\sigma_e}\frac{yX^2}{mR^2}.$$
Here $\hat\tau/F=\mathrm e^{-2e}(1+e^3\tau)\mathrm e^{2e-2e^3u}=1+e^3(\tau-2u)+O(e^6)$. So $2p_S/\varepsilon_s=e^3(\tau-2u-yX^2)+O(e^4)$, and $\mathcal F_{12}=e^{-3}\sigma_e(2p_S/\varepsilon_s)$. QED

## 5. The explicit solution at $\mu=0$

Let $j_l$ be the spherical Bessel functions and $\lambda=5.76345919689\ldots$ the first positive zero of $j_2$. The following facts are used. They follow from the interlacing of the zeros of $J_\nu$ and $J_{\nu+1}$ (Section 14, no. 11), since $j_l(x)=(\pi/2x)^{1/2}J_{l+1/2}(x)$. The first positive zeros of $j_1,j_2,j_3,\dots$ increase with $l$, and $\lambda$ lies strictly between the first two zeros of $j_1$. So $j_1(\lambda)<0$, and $j_l>0$ on $(0,\lambda]$ for $l\ge3$. The first zero of $j_1$ is the solution of $\tan x=x$ in $(\pi,\frac32\pi)$. There $\tan x-x$ is increasing, and it is negative at $x=4.41$. So this zero, and hence $\lambda$, exceeds $4.41$, and $\lambda^2>19.448>\frac{175}9$.

Put
$$G(\rho)=1-\frac{j_1(\lambda r)}{r\,j_1(\lambda)},\qquad A=\frac{5j}{2\lambda}.$$
$G$ is an entire function of $\rho=r^2$.

**Lemma 5.1.** $G(1)=G'(1)=0$, and $G'<0$, $G>0$ on $[0,1)$. $\int_0^1Gr^4dr=\frac15$ and $\int_0^1Gr^6dr=\frac17-\frac2{\lambda^2}$.

*Proof.* $(x^{-1}j_1)'=-x^{-1}j_2$ gives $r\,dG/dr=\lambda j_2(\lambda r)/j_1(\lambda)<0$ on $(0,1)$, and $0$ at $r=1$. At $\rho=0$ use $j_2(x)\sim x^2/15$. $(x^3j_2)'=x^3j_1$ gives $\int_0^1r^3j_1(\lambda r)dr=j_2(\lambda)/\lambda=0$, and with one integration by parts $\int_0^1r^5j_1(\lambda r)dr=-\frac2\lambda\int_0^1r^4j_2(\lambda r)dr=-2j_3(\lambda)/\lambda^2$, where $j_3(\lambda)=5j_2(\lambda)/\lambda-j_1(\lambda)=-j_1(\lambda)$. QED

**Theorem 5.2.** The following state $\Xi_0$ satisfies $\mathcal F(\Xi_0;0)=0$:
$$\chi_0=AG(\rho),\quad L_0(s)=\lambda s,\quad B_0(s)=\lambda^2As,\quad\alpha_0=12\lambda A\Big[\frac{\rho-1}{10}+\frac{1-G(\rho)}{\lambda^2}-\frac1{\lambda^2}\Big]-2j;$$
$v_0$ is the solution of $\mathrm{Lap}_3v_0=12\lambda^2A\,y\chi_0+g_0$ in the ball with $v_0=\frac23-\frac{j^2}2+\frac32j^2z^2$ on $S$; $h_0(\zeta)=h_{01}\zeta+h_{03}\zeta^3$ is defined by $\mathrm{Re}(\bar\zeta h_0)=-\frac13(\partial_rv_0+3j^2P_2+\frac12)$ on $S$; $b_0=\mathrm{Im}\,h_0/\varpi$, $\kappa_0=\mathrm{Re}\,h_0'$, $u_0=\mathrm{Re}(\bar\zeta h_0)+v_0$, $\tau_0=2u_0(\text{pole of }S)$; and $X_0$ is the constant with
$$X_0^2=A^2\Big(\frac{144\lambda^2}{175}-16\Big)=11.3332\ldots A^2\ne0,\qquad X_0<0 .$$
All fields of $\Xi_0$ are polynomials in $y$ whose coefficients are entire functions of $\rho$.

*Proof.* *$\mathcal F_1^0,\mathcal F_6,\mathcal F_{13}$.* $\mathrm{Lap}_5(j_1(\lambda r)/r)=-\lambda^2j_1(\lambda r)/r$, so $\mathrm{Lap}_5\chi_0+\lambda^2\chi_0=\lambda^2A$. This is $\mathcal F_1^0=0$, because $y^{-1}L_0L_0'=\lambda^2\chi_0$. $\chi_0=\partial_r\chi_0=0$ on $S$ by Lemma 5.1.

*$\mathcal F_2^0,\mathcal F_8,\mathcal F_9$.* $\mathrm{Lap}_5\rho=10$ and $\mathrm{Lap}_5(1-G)=-\lambda^2(1-G)$ give $\mathrm{Lap}_5\alpha_0=12\lambda AG=12y^{-1}L_0(s_0)$. On $S$, $\alpha_0=-2j$, and $\partial_r\alpha_0=\frac{12}5\lambda A=6j$ because $G'(1)=0$.

*$\mathcal F_3^0,\mathcal F_4^0,\mathcal F_7$.* $\mathrm{Lap}_4b_0=0$ and $\mathrm{Lap}_2\kappa_0=0$. As $h_0$ is odd with real coefficients, $\mathrm{ph}[b_0]=h_0$, so $\mathcal F_7=0$.

*$\mathcal F_5^0,\mathcal F_{10}$.* For holomorphic $h$
$$\mathrm{Lap}_3\mathrm{Re}(\bar\zeta h)=6\,\mathrm{Re}\,h'-r\partial_r(\mathrm{Im}\,h/\varpi),\tag{5.1}$$
because $\mathrm{Lap}_2\mathrm{Re}(\bar\zeta h)=4\mathrm{Re}\,h'$, $\varpi^{-1}\partial_\varpi\mathrm{Re}(\bar\zeta h)=\varpi^{-1}(\mathrm{Im}\,h-\mathrm{Im}(\bar\zeta h'))$, $r\partial_r(\mathrm{Im}\,h/\varpi)=\varpi^{-1}(\mathrm{Im}(\zeta h')-\mathrm{Im}\,h)$, and the sum of the last two is $\varpi^{-1}\mathrm{Im}((\zeta-\bar\zeta)h')=2\mathrm{Re}\,h'$. So $\mathrm{Lap}_3u_0=6\kappa_0-r\partial_rb_0+12B_0(s_0)+g_0$, which is $\mathcal F_5^0=0$. $\mathcal F_{10}=0$ is the boundary value of $v_0$.

*$\mathcal F_{11}$.* On $S$ it reads $\partial_rv_0+3\mathrm{Re}(\bar\zeta h_0)+3j^2P_2+\frac12=0$. The source of $v_0$ and its boundary value have angular parts $1$ and $P_2$ only, so $\partial_rv_0$ on $S$ is a combination of $1$ and $\cos2\theta$. As $\mathrm{Re}(\bar\zeta h_0)=h_{01}+h_{03}\cos2\theta$ on $S$, $h_0$ exists.

*$\mathcal F_{12}$.* Let $v_{02}(r)P_2$ be the $P_2$ part of $v_0$. As $y=\frac23r^2(1-P_2)$, $r^{-2}(r^2v_{02}')'-6r^{-2}v_{02}=-8\lambda^2A^2r^2G$ and $v_{02}(1)=j^2$. Multiply by $r^4$ and integrate: $v_{02}'(1)-2v_{02}(1)=-8\lambda^2A^2\mathcal I_4$ with $\mathcal I_4=\int_0^1Gr^6dr$. So the $P_2$ part of $u_0$ on $S$ is
$$u_{02}=j^2-\tfrac13\big(v_{02}'(1)+3j^2\big)=\tfrac13\big(8\lambda^2A^2\mathcal I_4-2j^2\big).$$
So $\tau_0-2u_0=2u_{02}(1-P_2)=3u_{02}y$ on $S$, and $\mathcal F_{12}=0$ requires $X_0^2=3u_{02}=\frac87\lambda^2A^2-16A^2-2j^2$. With $j=\frac25\lambda A$ this is the stated value. It is positive because $\lambda^2>\frac{175}9$.

*Entire coefficients.* For harmonics $r^lZ_l$ the radial equation for the coefficient has a right side that is entire in $\rho$, because $y=\frac23\rho(1-P_2)$ and $r^2P_2=\rho-\frac32y$. A power series in $\rho$ solves it, and its coefficients satisfy a two-term recursion that keeps the infinite radius of convergence. Finally $b_0=h_{01}+h_{03}(3\rho-4y)$ and $\kappa_0=h_{01}+3h_{03}(\rho-2y)$. QED

Physically $s_0=AyG$ is the stream function of a vortex ring that fills the ball. This flow is known: it is one of the spherical vortices with swirl of Hicks [Hi], in the special case, pointed out by Moffatt [Mo], in which it is at rest on the surface. The log of #8853 uses the same function with the same $\lambda$, and its ratio $X_0^2/(2j^2)=\frac{18}7-\frac{50}{\lambda^2}=1.0661962$ for this law agrees with the formula above. The meridional circulation makes the body prolate, the rotation makes it oblate, and Kerr's own quadrupole is of higher order. $X_0$ is the slip velocity on the surface in units of $\mu$. The other sign of $X_0$ is equally possible and gives a solution in the same way. In numbers, $|X_0|=1.4603\,|j|$.

**Remark 5.3 (circular flow at leading order).** This is a formal leading-order calculation, not a theorem, and nothing below uses it. Take a body of nearly uniform density, radius $R$ and mass $M$, with small $M/R$, that rotates slowly about the axis without circulation. In Newtonian order Euler's equation for a barotropic fluid makes the angular velocity a function $\Omega(\varpi)$ of the distance from the axis. Put $c=\cos\theta$ and let $\Omega$ be evaluated at $\varpi=R(1-c^2)^{1/2}$. The centrifugal potential $\Psi=\int\Omega^2\varpi\,d\varpi$ has on the sphere the $P_2$ part
$$\Psi_2=5\int_0^1\Psi P_2\,dc=-\frac{5R^2}2\int_0^1c^2(1-c^2)\,\Omega^2\,dc,\qquad J=3MR^2\int_0^1c^2(1-c^2)\,\Omega\,dc .$$
The first formula is an integration by parts with $P_2=-\frac12\frac d{dc}\big(c(1-c^2)\big)$, the second an integration over cylinders. The condition that the pressure vanishes on the deformed surface gives the quadrupole moment $Q=\frac32R^3\Psi_2$. Since $\int_0^1c^2(1-c^2)dc=\frac2{15}$, the Cauchy-Schwarz inequality yields
$$\frac{-MQ}{J^2}\ \ge\ \frac{25}8\,\frac RM ,\tag{5.2}$$
with equality exactly for rigid rotation. Kerr has $-MQ/J^2=1$. So at this order no rotation law without circulation brings a weakly gravitating, nearly uniform body closer to Kerr than rigid rotation does. The constant $\frac{25}8$ belongs to slow rotation and is not a lower bound for fast rotation. `converse/converse.md` has theorems on exact solutions with circular flow.

## 6. Finitely many harmonics

For $n\ge2$ and even $l\ge0$ let $Z_l(\theta)$ be the polynomial in $\cos^2\theta$ such that $r^lZ_l$ is annihilated by $\mathrm{Lap}_n$ (the zonal harmonic of $\mathbb R^n$); for $n=2$, $Z_l=\cos l\theta$, and for $n=5$, $Z_{l-1}=P_l'(\cos\theta)$ with $l$ odd. Let $\mathcal Q$ be the set of finite sums $\sum q_l(r)Z_l(\theta)$, $q_l$ continuous on $(0,1]$ with $|q_l|\le Cr^{-1/2}$. A *finite even cosine polynomial* is a polynomial in $\cos^2\theta$. For each $n$ it is a finite combination of the $Z_l$.

**Lemma 6.1.** Let $n\in\lbrace2,3,4,5\rbrace$ and $\Lambda_1=0$, or $n=5$ and $\Lambda_1=\lambda^2$. For $q\in\mathcal Q$ and $d$ a finite even cosine polynomial there is exactly one $f$ with $\mathrm{Lap}_nf+\Lambda_1f=q$ in the ball without its centre, $f=d$ on $S$, which is a finite sum of harmonics with radial coefficients bounded at $r=0$. Then $\partial_rf=O(r^{1/2})$ at $r=0$.

*Proof.* There is one radial equation $f_l''+(n-1)r^{-1}f_l'-l(l+n-2)r^{-2}f_l+\Lambda_1f_l=q_l$ for each $l$. Its homogeneous solutions behave at $0$ like $r^l$ and like $r^{-(l+n-2)}$ (or $\ln r$ if $l=0$, $n=2$). Variation of constants gives a solution that is bounded at $0$, with $r$-derivative $O(r^{1/2})$, and it is unique up to a multiple of the regular homogeneous solution. The latter is $r^l$ for $\Lambda_1=0$ and $r^{-1}j_{l+1}(\lambda r)$ for $n=5$, $\Lambda_1=\lambda^2$. Neither vanishes at $r=1$: $j_1(\lambda)\ne0$, and $j_{l+1}(\lambda)>0$ for $l\ge2$. QED

**Lemma 6.2.** Let $q_1,q_2\in\mathcal Q$ and let $d_0,\dots,d_3$ be finite even cosine polynomials. There are polynomials $L_\ast,B_\ast$ without constant term and finite sums of harmonics $\chi_\ast,\alpha_\ast$ such that, with $s_0=y\chi_0$,
$$\mathrm{Lap}_5\chi_\ast+\lambda^2\chi_\ast=B_\ast'(s_0)-\lambda y^{-1}(sL_\ast)'(s_0)+q_1,\qquad\mathrm{Lap}_5\alpha_\ast=12\big(\lambda\chi_\ast+y^{-1}L_\ast(s_0)\big)+q_2,\tag{6.1}$$
$$\chi_\ast=d_0,\quad\partial_r\chi_\ast=d_1,\quad\alpha_\ast=d_2,\quad\partial_r\alpha_\ast=d_3\quad\text{on }S.$$
They can be chosen linear in $(q_1,q_2,d_0,\dots,d_3)$, and $L_\ast,B_\ast$ depend only on finitely many integrals of the data.

*Proof.* Write $c=\cos\theta$ and $\langle f,g\rangle=\int_0^1\int_{-1}^1fg\,r^4(1-c^2)\,dc\,dr$, the volume integral of $\mathbb R^5$ up to a factor. The functions $P_l'(c)$ are orthogonal with weight $1-c^2$ for different $l$, because $((1-c^2)P_l')'=-l(l+1)P_l$ and $\int(1-c^2)P_l'P_m'=l(l+1)\int P_lP_m$. For odd $l$ let
$$y_l=r^{-1}j_l(\lambda r)P_l'(c),\quad h_l=r^{l-1}P_l'(c);\qquad(\mathrm{Lap}_5+\lambda^2)y_l=0,\quad\mathrm{Lap}_5h_l=0 .$$
For given polynomials $L_\ast,B_\ast$ define $\chi_\ast$ and then $\alpha_\ast$ by (6.1) and their boundary values $d_0,d_2$ (Lemma 6.1). It remains to satisfy $\partial_r\chi_\ast=d_1$ and $\partial_r\alpha_\ast=d_3$.

*The conditions.* Green's formula reads $\langle\mathrm{Lap}_5f,v\rangle-\langle f,\mathrm{Lap}_5v\rangle=\int_{-1}^1(v\,\partial_rf-f\,\partial_rv)|_{r=1}(1-c^2)dc$; there is no contribution from $r=0$, since all functions and their derivatives are bounded. With $v=y_l$ and $f=\chi_\ast$ the right side is $j_l(\lambda)\int P_l'\partial_r\chi_\ast(1-c^2)dc$ minus a number that depends on $d_0$. Both $\partial_r\chi_\ast|_S$ and $d_1$ are finite combinations of the $P_l'$, and $j_l(\lambda)\ne0$. So $\partial_r\chi_\ast=d_1$ holds if and only if for all odd $l$ the number $\langle\text{right side of (6.1a)},y_l\rangle$ has a certain value determined by $d_0,d_1$. In the same way $\partial_r\alpha_\ast=d_3$ holds if and only if for all odd $l$ $\langle\text{right side of (6.1b)},h_l\rangle$ has a value determined by $d_2,d_3$. If $\partial_r\chi_\ast=d_1$, then (6.1a) and Green's formula with $h_l$ give $\lambda^2\langle\chi_\ast,h_l\rangle=\langle\text{right side of (6.1a)},h_l\rangle$ minus a number determined by $d_0,d_1$. Since $(sL_\ast)'-L_\ast=sL_\ast'$, the conditions become
$$\big\langle B_\ast'(s_0)-\lambda y^{-1}(sL_\ast)'(s_0),y_l\big\rangle=\text{known}_l,\qquad\big\langle B_\ast'(s_0)-\lambda y^{-1}s_0L_\ast'(s_0),h_l\big\rangle=\text{known}_l',\qquad l=1,3,5,\dots,\tag{6.2}$$
and the known numbers vanish for large $l$, say for $l>2N_1-1$.

*Triangular structure.* Put $L_\ast=\sum_1^{N_1}l_ns^n$, $B_\ast=\sum_1^{N_1}b_ns^n$. We have $s_0^{n-1}=A^{n-1}G^{n-1}r^{2n-2}(1-c^2)^{n-1}$ and $y^{-1}s_0^n=A^nG^nr^{2n-2}(1-c^2)^{n-1}$. So the terms with index $n$ have the angular factor $(1-c^2)^{n-1}$, a polynomial of degree $2n-2$ in $c$. They contribute only for $l\le2n-1$, and for $l=2n-1$ with one common nonzero factor. So (6.2) is block triangular. It is solved from $n=N_1$ downwards if the $2\times2$ systems at $l=2n-1$ are solvable. Let $g(r)=r^{-l}j_l(\lambda r)$, $l=2n-1$, and
$$I=\int_0^1G^nr^{4n}dr,\qquad J=\int_0^1G^{n-1}r^{4n}dr,$$
and let $\langle g\rangle_1,\langle g\rangle_2$ be the means of $g$ with the weights $G^nr^{4n}$ and $G^{n-1}r^{4n}$. In the unknowns $(nb_nA^{n-1},\lambda l_nA^n)$ the matrix is, up to the common factor,
$$\begin{pmatrix}J\langle g\rangle_2&-(n+1)I\langle g\rangle_1\\J&-nI\end{pmatrix},\qquad\det=IJ\big((n+1)\langle g\rangle_1-n\langle g\rangle_2\big).\tag{6.3}$$

*The case $n\ge2$.* $g>0$ and $g'=-\lambda r^{-l}j_{l+1}(\lambda r)<0$ on $(0,1]$, because $l\ge3$. The quotient of the two weights is $G$, which is decreasing. Let $dm$ be the probability measure with density proportional to $G^{n-1}r^{4n}$. From $\iint(g(r)-g(r'))(G(r)-G(r'))dm\,dm'\ge0$ one gets $\langle gG\rangle_2\ge\langle g\rangle_2\langle G\rangle_2$, that is $\langle g\rangle_1\ge\langle g\rangle_2>0$. So the determinant is $\ge IJ\langle g\rangle_1>0$.

*The case $n=1$.* $J\langle g\rangle_2=\int_0^1r^3j_1(\lambda r)dr=0$, and
$$I\langle g\rangle_1=\int_0^1\Big(1-\frac{j_1(\lambda r)}{r\,j_1(\lambda)}\Big)r^3j_1(\lambda r)dr=-\frac1{j_1(\lambda)}\int_0^1r^2j_1(\lambda r)^2dr>0 .$$
The determinant is $2J\cdot I\langle g\rangle_1>0$. QED

## 7. Characteristic coordinates, critical curve, level function

From here to the end of Section 11 the letter $w$ no longer denotes the fluid one-form. It is the coordinate $w=\bar\zeta/\zeta$. $C,c>0$ depend only on $j$ and on the auxiliary numbers $a_0,\rho_a,C_1$ fixed in 7.2. Every other dependence is written out: $C(K)$, $C(N,K)$, $C(\delta)$.

### 7.1 Coordinates

$\zeta=z+i\varpi$ and $\bar\zeta=z-i\varpi$ are now treated as independent complex variables. Put
$$\rho=\zeta\bar\zeta,\quad w=\bar\zeta/\zeta\ (=\mathrm e^{-2i\theta}\text{ at real points}),\quad T=\zeta^{-2}=w/\rho,\quad T^\ast=\bar\zeta^{-2}=\frac1{\rho^2T},\qquad\varrho:=|\rho| .$$
Functions even in $\varpi$ and in $z$ are the functions of $(\rho,w)$ with $F(\rho,w)=F(\rho,1/w)$. We call them *symmetric*. For any $F$ put $F^\ast(\rho,w)=F(\rho,1/w)$, that is, $T$ is replaced by $T^\ast$. Re and Im of functions on $S$ or in the ball are continued by $\mathrm{Re}f=\frac12(f(\zeta)+f(\bar\zeta))$, $\mathrm{Im}f=\frac1{2i}(f(\zeta)-f(\bar\zeta))$. For any $F$ let $V_F=\zeta\partial_\zeta F$, $\bar V_F=\bar\zeta\partial_{\bar\zeta}F$. At fixed $\zeta$, that is at fixed $T$, $\bar\zeta\partial_{\bar\zeta}=\rho\partial_\rho$. At fixed $\bar\zeta$, $\zeta\partial_\zeta$ maps $\rho$ to $\rho$ and $T$ to $-2T$. So
$$\bar V_F=\rho\partial_\rho F|_T,\quad V_F=\bar V_F-2T\partial_TF|_\rho,\quad r\partial_rF=V_F+\bar V_F,\quad-i\partial_\theta F=V_F-\bar V_F,\quad V_{F^\ast}=(\bar V_F)^\ast,\tag{7.1}$$
$$\nabla F\cdot\nabla G=\frac2\rho(V_F\bar V_G+\bar V_FV_G),\qquad F^\flat=\frac2\rho\,\frac{wV_F-\bar V_F}{w-1},\tag{7.2}$$
$$\mathrm{Lap}_nF=4\partial_\rho|_TV_F+\frac{4\nu}\rho V_F+\frac{4\nu}\rho\,\frac{V_F-\bar V_F}{w-1},\qquad\nu=\frac{n-2}2,\tag{7.3}$$
$$y=-\frac{(\zeta-\bar\zeta)^2}4=-\frac\rho4\,\frac{(w-1)^2}w=-\frac{\rho^2T}4\Big(1-\frac1{\rho T}\Big)^2.\tag{7.4}$$
For (7.2) use $\partial_\varpi=i(\partial_\zeta-\partial_{\bar\zeta})$, $\varpi=(\zeta-\bar\zeta)/2i$, $V_F/\zeta=wV_F/\bar\zeta$ and $\zeta-\bar\zeta=\zeta(1-w)$. For (7.3): $\mathrm{Lap}_2F=4\partial_\zeta\partial_{\bar\zeta}F$, $\partial_{\bar\zeta}|_\zeta=\zeta\,\partial_\rho|_T$, and $(n-2)F^\flat=2\nu F^\flat$.

On $S$, $T=w$. The characteristic $\zeta=\text{const}$ is $T=\text{const}$. The characteristic $\bar\zeta=\text{const}$ is $\rho^2T=\text{const}$, and it meets $S$ at the point with parameter $\rho^2T$.

A *one-sided* function is a function $\sum_{m\ge1}F_m(\rho)T^m$. A symmetric function that is holomorphic in an annulus $1/W<|w|<W$ is, by its Laurent series, $F=F_0(\rho)+F^++(F^+)^\ast$ with $F^+$ one-sided. We write $[F]_0=F_0$, $[F]^+=F^+$, and $F^{\mathrm s}:=F+F^\ast$ for one-sided $F$.

### 7.2 The critical curve of $s_0$

Let $\mathcal M(\rho):=\rho^2G(\rho)$. By (7.4), $s_0=AyG=-\frac A4T\mathcal M(\rho)\big(1-\frac1{\rho T}\big)^2$.

**Lemma 7.1.** On $(0,1)$, $\mathcal M$ has exactly one critical point $\rho_\ast$. It is a maximum and $\mathcal M''(\rho_\ast)<0$.

*Proof.* Let $x=\lambda r$. By the proof of Lemma 5.1, $-\rho G'(\rho)=-\frac r2\frac{dG}{dr}=\frac\lambda{2|j_1(\lambda)|}j_2(x)$ and $G=\frac\lambda{|j_1(\lambda)|}\int_x^\lambda j_2(x')\frac{dx'}{x'}$. So
$$g_1(\rho):=-\frac{\rho G'}G=\frac{j_2(x)}{2\int_x^\lambda j_2(x')dx'/x'}.$$
Put $t=\ln x$, $\mathcal J(t)=j_2(\mathrm e^t)>0$ for $t<\ln\lambda$, $\mathcal I(t)=\int_t^{\ln\lambda}\mathcal J$. Then $(\mathcal J/\mathcal I)'=(\mathcal J'\mathcal I+\mathcal J^2)/\mathcal I^2$. The product formula for $j_2$ gives $\mathcal J'/\mathcal J=2-\sum_k2x^2/(\lambda_k^2-x^2)$, where $\lambda_k$ are the positive zeros of $j_2$ and $\lambda_1=\lambda$. This is strictly decreasing in $t$. Where $\mathcal J'\ge0$, $(\mathcal J/\mathcal I)'>0$. Where $\mathcal J'<0$, the function $\mathcal J/|\mathcal J'|$ is decreasing, so $\mathcal I=\int_t^{\ln\lambda}\frac{\mathcal J}{|\mathcal J'|}|\mathcal J'|<\frac{\mathcal J(t)}{|\mathcal J'(t)|}\mathcal J(t)$, and again $\mathcal J'\mathcal I+\mathcal J^2>0$. So $g_1$ increases with positive derivative. It is $0$ at $\rho=0$ and tends to infinity as $\rho\to1$, because $\mathcal J$ vanishes there to first and $\mathcal I$ to second order. As $\rho\mathcal M'/\mathcal M=2-g_1$, $\mathcal M'$ has exactly one zero, and there $\mathcal M''=-\mathcal Mg_1'/\rho<0$. QED

Numerically $\rho_\ast=0.432375$ and $\mathcal M_\ast:=\mathcal M(\rho_\ast)=0.476010$; these values are not used. Put $\Lambda=\frac A4\mathcal M_\ast$ and
$$s_\ast(\rho,T):=-\Lambda T\,\mathcal M(\rho)/\mathcal M_\ast,\qquad\Sigma_\ast(T):=-\Lambda T.\tag{7.5}$$
At fixed $T$, $s_\ast$ has the critical value $\Sigma_\ast(T)$ at $\rho=\rho_\ast$. By (7.4), $s_0-s_\ast=\frac A4G(\rho)(2\rho-1/T)$.

**Fixed auxiliary numbers.** $a_0>0$ is small (Lemma 7.2(e)), with $\mathrm e^{4a_0}\rho_\ast<1$. $\rho_a>0$ satisfies $\rho_a<\min(\frac14,\mathrm e^{-4a_0}\rho_\ast)$ and $\rho_a^2\max_{|\rho|\le1/2}|G(\rho)|\le\mathcal M_\ast/16$. $C_1\ge4$ is large (Lemma 7.2). They depend on $j$ at most. $\eta_c:(0,\infty)\to[0,1]$ is smooth, $1$ for $|\ln(a/\rho_\ast)|\le2a_0$ and $0$ for $|\ln(a/\rho_\ast)|\ge3a_0$. $h_c:[0,\infty)\to[0,1]$ is smooth, $0$ on $[0,\frac18]$ and $1$ on $[\frac14,\infty)$. So $\eta_c(\varrho)=0$ for $\varrho\le\rho_a$ and for $\varrho\ge1$.

$K$ is a large parameter, $R_2:=K/(40\Lambda)$, $\sigma\in[\frac34,1]$, and
$$\mathrm{cen}(\rho):=\min(1,\varrho/\rho_a),\qquad\hat T:=\mathrm{cen}(\rho)\,T.$$
$K$ is always so large that $\rho_aR_2\ge4$.

### 7.3 Admissible states, level, domain

Let $\varepsilon_1>0$ be a small number, one and the same for all states; its value is fixed in (7.12). A state $\Xi$ is *admissible at $\sigma$* if the following holds.

(i) There are an open set $\mathcal T\subset\lbrace|T|>\frac12R_2\rbrace$ that contains $\lbrace\frac12R_2<|T|\le R_2\rbrace$, and holomorphic functions $\rho_c,\Sigma$ on $\mathcal T$, such that $s=y\chi$ is holomorphic near the points $(\rho_c(T),T)$ and
$$\partial_\rho s|_T=0,\quad s=\Sigma(T)\qquad\text{at }\rho=\rho_c(T),\tag{7.6}$$
$$\Big|\ln\frac{\rho_c}{\rho_\ast}\Big|,\ |T\partial_T\ln\rho_c|,\ \Big|\ln\frac\Sigma{\Sigma_\ast}\Big|,\ \Big|T\partial_T\ln\frac\Sigma{\Sigma_\ast}\Big|\le\varepsilon_1.\tag{7.7}$$

(ii) $\mathcal T_\sigma:=\lbrace T\in\mathcal T:|\Sigma(T)|<\sigma K\rbrace\cup\lbrace|T|\le R_2\rbrace$ is open, bounded and star-shaped about $0$, and $|\Sigma(T)|\to\sigma K$ when $T\in\mathcal T_\sigma$ tends to a boundary point.

(iii) $\chi,\alpha,b,\kappa,u$ are symmetric and holomorphic on the domain $\Omega$ defined in (7.9), $X$ is symmetric and holomorphic where $d(T)>0$ on $S$, and $L,B$ are holomorphic in $|x|<\sigma K$.

The state is *real* if all its functions are real at real points. Then $\Sigma(\bar T)=\overline{\Sigma(T)}$, and the same for $\rho_c$.

For $T\in\mathcal T_\sigma$ put, with $\varphi_c:=\arg\rho_c$, $h(T):=h_c(|\Sigma(T)|/K)$ and $h=0$ for $|T|\le R_2$,
$$\begin{aligned}
d(T)&:=1-\sigma^{-1}\max\big(|\Sigma(T)|/K,\tfrac1{16}\big)\qquad\big(:=1-\tfrac1{16\sigma}\text{ for }|T|\le R_2\big),\\
\mathrm{off}(\rho,T)&:=\arg\rho-\eta_c(\varrho)h(T)\varphi_c(T)\quad\text{(the offset)},\\
\mathrm{Lev}(\rho,T)&:=d(\hat T)-C_1|\mathrm{off}(\rho,T)|-C_1(\varrho-1)_+ .
\end{aligned}\tag{7.8}$$
$\mathrm{Lev}:=-\infty$ if $\hat T\notin\mathcal T_\sigma$. Where $\eta_c(\varrho)\ne0$ one has $\hat T=T$, so $h(T)\varphi_c(T)$ is needed only for $T\in\mathcal T_\sigma$. The two definitions of $d$ agree on $\frac12R_2<|T|\le R_2$, since there $|\Sigma|\le\mathrm e^{\varepsilon_1}\Lambda R_2=\mathrm e^{\varepsilon_1}K/40<K/16$.

These formulas are used for $|w|\ge1$. The level of $(\rho,w)$ with $|w|<1$ is that of $(\rho,1/w)$. For $|\hat T|\le2R_2$ one has $|\Sigma(\hat T)|\le\mathrm e^{\varepsilon_1}K/20<K/16$. So the level there is
$$\mathrm{Lev}_0(\rho):=1-\tfrac1{16\sigma}-C_1|\arg\rho|-C_1(\varrho-1)_+,$$
which does not depend on $T$. If $|w|=1$ then $|\hat T|=\mathrm{cen}/\varrho\le1/\rho_a\le R_2$, so the definition is consistent across $|w|=1$. The domain is
$$\Omega=\Omega_{\Xi,\sigma}:=\lbrace(\rho,w):\rho\ne0,\ \mathrm{Lev}>0\rbrace.\tag{7.9}$$
For one-sided functions (7.8) is used for all $T$ with $\hat T\in\mathcal T_\sigma$, also for $|w|<1$. On $S$ the offset is $0$ and the level is $d(T)$. The real points of the ball other than the centre ($0<\rho\le1$, $|w|=1$) have level $1-\frac1{16\sigma}\ge\frac{11}{12}$. The set $\lbrace|\hat T|\le2R_2\rbrace$ is called the *core*. Always
$$\mathrm{Lev}(\rho,T)\le\mathrm{Lev}_0(\rho),\qquad\text{if }C_1\varepsilon_1<\tfrac1{16}.\tag{7.10}$$
Indeed, if $|\Sigma(\hat T)|\le K/8$ then $h=0$ and $d(\hat T)\le1-\frac1{16\sigma}$. Otherwise $d(\hat T)\le1-\frac1{8\sigma}$, and the two offsets differ by at most $\varepsilon_1$.

The *norm* $|\Xi-\Xi_0|_\sigma$ is the sum of: the suprema over $\Omega$ of $\chi-\chi_0$ and of its derivatives by $\rho\partial_\rho|_T$ and $T\partial_T|_\rho$ of total order $1$ to $3$, the latter divided by $\mathrm{cen}(\rho)^{3/4}$; the same for $\alpha,b,\kappa,u$; the suprema over $|x|<\sigma K$ of the derivatives of order $\le3$ of $L-L_0$, $B-B_0$; the suprema over $d(T)>0$ of $(T\partial_T)^i(X-X_0)$, $i\le3$; and $|\tau-\tau_0|$.

**Size of $\varepsilon_1$.** For $|w|\ge1$ (7.4) gives $|y|\le\varrho|w|$. Hence $|y|\le C\,\mathrm{cen}|\hat T|\le CK$ for $|\hat T|\ge R_2$ in $\Omega$, and $|y|\le CK$ in the core. As $s-s_0=y(\chi-\chi_0)$ and $|1/T|=\varrho/|w|\le\varrho$, for $\varrho\ge\frac12\rho_a$ and $|w|\ge1$
$$|s-s_\ast|\le C(1+K|\Xi-\Xi_0|_\sigma),\tag{7.11}$$
with the same bound for the derivatives of order $\le3$ by $\rho\partial_\rho,T\partial_T$ if $|T|\ge\frac12R_2$. There $|\Sigma_\ast|\ge K/80$, so $s/\Sigma_\ast$ differs from $\mathcal M(\rho)/\mathcal M_\ast$ by at most $C\eta$, $\eta:=K^{-1}+|\Xi-\Xi_0|_\sigma$, with derivatives of order $\le3$. This holds at each single point of the domain, and only single points are needed in what follows.

Fix $a_1>0$ such that $|\mathcal M'(\rho)|\ge c|\ln(\rho/\rho_\ast)|$ and $|\mathcal M''(\rho)|\ge c$ for $|\ln(\rho/\rho_\ast)|\le a_1$; this is possible because $\mathcal M''(\rho_\ast)\ne0$. Let $\rho_c(T)$ be a holomorphic function with $|\ln(\rho_c/\rho_\ast)|\le a_1$ and $\partial_\rho s|_T=0$ at $(\rho_c(T),T)$, and let these points belong to the set on which $|\Xi-\Xi_0|_\sigma$ is taken. At such a point $|\mathcal M'(\rho_c)|\le C\eta$, so $|\ln(\rho_c/\rho_\ast)|\le C\eta$. Next, $\Sigma/\Sigma_\ast=\mathcal M(\rho_c)/\mathcal M_\ast+O(\eta)=1+O(\eta)$. As $\partial_\rho s=0$ there, $T\partial_T\Sigma=(T\partial_T|_\rho s)(\rho_c,T)$. For $s_\ast$ in place of $s$ this expression is $s_\ast$ itself, so $T\partial_T\ln(\Sigma/\Sigma_\ast)=O(\eta)$. Finally
$$T\partial_T\ln\rho_c=-\frac{T\partial_T\,\rho\partial_\rho s}{(\rho\partial_\rho)^2s}\Big|_{(\rho_c,T)} .$$
Divided by $\Sigma_\ast$, the numerator is $\rho\mathcal M'(\rho_c)/\mathcal M_\ast+O(\eta)=O(\eta)$, and the denominator is bounded away from $0$. Together this is (7.7) with the right side $C_2\eta$. The constant $C_2$ depends on $j$ only. It is the same for every state, and nothing accumulates when the state is changed several times. For $\Xi_0$ the function $\rho_c$ exists by the implicit function theorem; for the states of Section 11 it is found in Lemma 11.1. From now on
$$|\Xi-\Xi_0|_\sigma\le r_0\le1\ \text{ for all states considered, and}\qquad\varepsilon_1:=C_2(K^{-1}+r_0).\tag{7.12}$$
In particular $\Xi_0$, which is entire, is admissible at $\sigma=1$ for $K$ large. **Standing assumption:** $\varepsilon_1\le c_\ast/(C_1N)$ with a small constant $c_\ast$, which depends on $a_0,\rho_a,C_1$ only, and an integer $N\ge2$ that is chosen in Section 10.

### 7.4 Geometry

An *admissible curve* is a curve $\rho(a)=a\,\mathrm e^{i\phi(a)}$, $a$ in an interval in $[\rho_a,1+1/C_1]$, $|d\phi/d\ln a|\le1$.

**Lemma 7.2.** Let $(\rho,T)$ have level $t>0$.

- (a) $\mathrm{Lev}$ is Lipschitz in $(\ln\rho,\ln T)$ with constant $C$ where it is finite.
- (b) There is $C_3$, depending on $C_1$, such that $0<l\le1$, $|\phi|\le\pi$ and $1-l\ge C_3\varepsilon_1|\phi|$ imply $\mathrm{Lev}(\rho,lT\mathrm e^{i\phi})\ge t$. On $S$ also $d(lT)\ge\min(\frac12,d(T)+c(1-l))$.
- (c) *Fixed $T$.* On the curve $|\rho'|=a'\le\varrho$ with $\mathrm{off}(\rho',T)=\mathrm{off}(\rho,T)$, $\mathrm{Lev}(\rho',T)\ge t$. For $a'\ge\rho_a$ it is an admissible curve.
- (d) *Fixed $\rho^2T$.* There is a piecewise smooth path $\rho'(x)$, $0\le x\le x_e$, from $\rho$ to $1$ with $|d\ln\rho'/dx|\le C$, along which $T':=\rho^2T/\rho'^2$ satisfies
$$\mathrm{Lev}(\rho'(x),T'(x))\ge\min\big(\tfrac12,t+c\min(x,1)\big),\quad|\hat T'|\le C|\hat T|\mathrm e^{-x},\quad\mathrm{cen}(\rho')\le C\,\mathrm{cen}(\rho)\mathrm e^x.\tag{7.13}$$
Hence $d(\rho^2T)\ge\min(\frac12,t+c(1-\varrho)_+)$.

- (e) *Level of $s$.* Let $|w|\ge1$. If $\varrho\ge\rho_a$ and $|\Sigma(T)|\ge K/4$ then
$$1-\frac{|s|}{\sigma K}\ge\min\big(\tfrac12,\ t+c(\varrho-|\rho_c(T)|)^2\big).\tag{7.14}$$
In all other cases, in particular in the whole core, $1-|s|/(\sigma K)\ge\frac12$.

*Proof.* (a) This follows from (7.7) and (7.8): $\ln\mathrm{cen}(\rho)$ is Lipschitz in $\ln\varrho$, $|\Sigma|/(\sigma K)\le1$ has logarithmic derivative $\le1+\varepsilon_1$, and $h\varphi_c$ has bounded derivatives.

(b) First shrink $\hat T$, then rotate it. By (7.7) $\Sigma(T)=-\Lambda T\mathrm e^{h_1(T)}$ with $|T\partial_Th_1|\le\varepsilon_1$. So as long as the path stays in $\mathcal T$
$$|\Sigma(l\hat T\mathrm e^{i\phi})|\le l^{1-\varepsilon_1}\mathrm e^{\varepsilon_1|\phi|}|\Sigma(\hat T)|,\qquad l^{1-\varepsilon_1}\le1-(1-\varepsilon_1)(1-l),$$
the second by concavity of $l\mapsto l^{1-\varepsilon_1}$. With $\varepsilon_1|\phi|\le(1-l)/C_3$ the factor is $\le1-\frac12(1-l)$ if $C_3\ge8$. So $|\Sigma|$ does not grow beyond its initial value at any point of the path, the path cannot reach the boundary of $\mathcal T_\sigma$, and $d$ does not decrease. If the path enters $|T|\le\frac12R_2$, then $d=1-\frac1{16\sigma}$ there and nothing is to be shown.

*Offset.* If $\varrho<\rho_a$ or $|\Sigma(\hat T)|\le K/8$, the offset is $\arg\rho$ at both points and the claim is proved. Let $|\Sigma(\hat T)|\ge K/8$ and $\varrho\ge\rho_a$. Then $d$ increases by at least $\sigma^{-1}\min\big(\frac12(1-l)\frac18,\frac18-\frac1{16}\big)\ge\frac1{16}(1-l)$. The offset changes by at most $C_4\varepsilon_1((1-l)+|\phi|)$: for $l\ge\frac12$ because $T\partial_T(h\varphi_c)=O(\varepsilon_1)$ and $|\ln l|\le2(1-l)$, for $l<\frac12$ because $|h\varphi_c|\le\varepsilon_1$. Now $C_1C_4\varepsilon_1(1-l)\le\frac1{32}(1-l)$ by the standing assumption with small $c_\ast$, and $C_1C_4\varepsilon_1|\phi|\le C_1C_4(1-l)/C_3\le\frac1{32}(1-l)$ if $C_3\ge32C_1C_4$. This proves the first claim. On $S$ there is no offset. There $d(lT)\ge d(T)+\frac1{16}(1-l)$ if $|\Sigma(T)|\ge K/8$, and $d(lT)\ge1-\frac1{8\sigma}\ge\frac56$ otherwise.

(c) $\hat T'=\mathrm{cen}(\rho')T$ lies on the ray of $\hat T$ and is not longer. So $d$ does not decrease, by (b) with $\phi=0$. $(a'-1)_+$ does not increase. $\arg\rho'=\mathrm{off}+\eta_c(a')h(T)\varphi_c(T)$ has a derivative with respect to $\ln a'$ of size $\le C\varepsilon_1\le1$.

(d) *Case $a:=\varrho\le1$.* Let $o_0=\mathrm{off}(\rho,T)$; $C_1|o_0|<1$ because $t>0$. For $0\le x\le x_1:=\ln(1/a)$ put $|\rho'|=a'=a\mathrm e^x$ and $\arg\rho'=\phi'$, where $\phi'$ solves
$$\phi'=\eta_c(a')(h\varphi_c)(T')+o(x),\qquad o(x):=o_0\big(1-\tfrac12\min(x,1)\big),\qquad T'=\rho^2T/\rho'^2 .$$
The right side depends on $\phi'$ only through $\arg T'=\arg T+2\arg\rho-2\phi'$, with derivative $O(\varepsilon_1)$. So it is a contraction, there is exactly one solution, it is Lipschitz in $x$, and $\phi'=\arg\rho$ at $x=0$. By construction $\mathrm{off}(\rho',T')=o(x)$.

*Modulus of $\hat T'$.* $|T'|=a^2|T|/a'^2$. The three cases $a'\le\rho_a$; $a\le\rho_a\le a'$; $\rho_a\le a$ give $|\hat T'|=\mathrm e^{-x}|\hat T|$; $|\hat T'|=(a\rho_a/a'^2)|\hat T|\le\mathrm e^{-x}|\hat T|$; $|\hat T'|=\mathrm e^{-2x}|\hat T|$. Further $\arg T'-\arg T=2(\arg\rho-\phi')=o_0\min(x,1)+O(\varepsilon_1x)$. So by (7.7) $|\Sigma(\hat T')|\le|\Sigma(\hat T)|\mathrm e^{-(1-\varepsilon_1)x+\varepsilon_1Cx}\le|\Sigma(\hat T)|\mathrm e^{-x/2}$, as long as $|\hat T'|>\frac12R_2$; the path stays in $\mathcal T_\sigma$.

*Gain while $|\Sigma(\hat T')|\ge K/16$.* Here $d$ has increased by at least $\sigma^{-1}K^{-1}|\Sigma(\hat T')|(\mathrm e^{x/2}-1)\ge\frac x{32}$, and $|o(x)|\le|o_0|$.

*Gain when $|\Sigma(\hat T')|<K/16$ or $|\hat T'|\le R_2$.* The level is $1-\frac1{16\sigma}-C_1|o_0|+\frac12C_1|o_0|\min(x,1)$. If this is $<\frac12$, then $C_1|o_0|>\frac12-\frac1{16\sigma}\ge\frac5{12}$, and since $t\le1-\frac1{16\sigma}-C_1|o_0|$ the level is $\ge t+\frac5{24}\min(x,1)$.

*End of the path.* At $a'=1$ there may remain $\phi'\ne0$, $|\phi'|=|o(x_1)|\le1/C_1$. Then follow the circle $|\rho'|=1$ with unit speed to $\phi'=0$. There $\eta_c=0$, $C_1|\mathrm{off}|$ decreases at the rate $C_1$, and $d$ changes at a rate $\le3\varepsilon_1$, since $|T'|$ is constant and $\arg T'$ changes at the rate $2$. So the level increases at a rate $\ge1$. This piece has length $\le\frac14$, so the bounds on $|\hat T'|$ and $\mathrm{cen}(\rho')$ hold with a constant $C$. This proves (7.13).

*Case $a>1$.* Here $a\le1+1/C_1$. First let $a'$ decrease from $a$ to $1$ at fixed argument, $\eta_c=0$, $x=\ln(a/a')$. $|T'|$ grows at the rate $2$, so $d$ decreases at a rate $\le2(1+\varepsilon_1)(1-d)\le3$, while $C_1(a'-1)$ decreases at a rate $C_1a'\ge4$. So the level increases at a rate $\ge1$. Then follow the circle as before.

*Last claim.* It is (7.13) at the end point $\rho'=1$, $T'=\rho^2T$, where $x_e\ge\ln(1/\varrho)\ge1-\varrho$ if $\varrho\le1$.

(e) Let $\varrho\ge\rho_a$ and $|\Sigma(T)|\ge K/4$, so $h=1$ and $\hat T=T$.

*Near $\rho_c$:* let $|\ln(\varrho/\rho_\ast)|\le2a_0$, so $\eta_c=1$, and put $\ln(\rho/\rho_c(T))=\xi+io$, $\xi=\ln(\varrho/|\rho_c|)$, $o=\mathrm{off}(\rho,T)$. At fixed $T$ these points fill a rectangle in the variable $\xi+io$, which contains $0$. So Taylor's formula with (7.6) and the third derivatives in (7.11) gives
$$\frac s\Sigma=1-g(\xi+io)^2+O(|\xi+io|^3),\qquad g=-\frac{(\rho\partial_\rho)^2s}{2\Sigma}\Big|_{\rho_c}=g_\ast+O(\varepsilon_1),\quad g_\ast=-\frac{\rho_\ast^2\mathcal M''(\rho_\ast)}{2\mathcal M_\ast}>0.$$
Since $|1-z|\le1-\mathrm{Re}\,z+(\mathrm{Im}\,z)^2$ for $|z|\le\frac12$, and $|\xi|\le3a_0$, $|o|\le1/C_1$ are small, $|s/\Sigma|\le1-\frac12g_\ast\xi^2+Co^2$. Now $|\Sigma|/(\sigma K)=1-d(T)=1-\mathrm{Lev}-C_1|o|-C_1(\varrho-1)_+\in[\frac14,1)$ and $\mathrm{Lev}=t$. So
$$\frac{|s|}{\sigma K}\le1-t-C_1|o|-\tfrac18g_\ast\xi^2+C\frac{|o|}{C_1}\le1-t-c\,\xi^2$$
if $C_1^2\ge C$.

*Away from $\rho_c$:* $|\mathcal M(\rho)|\le(1-3c)\mathcal M_\ast$ for real $\rho\in[\rho_a,1]$ with $|\ln(\rho/\rho_\ast)|\ge2a_0$, by Lemma 7.1. So $|\mathcal M(\rho)|\le(1-2c)\mathcal M_\ast$ for $|\arg\rho|,(\varrho-1)_+\le2/C_1$ if $C_1$ is large. By (7.11) and (7.7) $|s|\le(1-2c)\mathrm e^{\varepsilon_1}|\Sigma|+C(1+Kr_0)\le(1-c)|\Sigma(T)|$, because $1+Kr_0\le C\varepsilon_1K\le4C\varepsilon_1|\Sigma|$. Hence $|s|/(\sigma K)\le1-d(T)-\frac c4\le1-t-\frac c4$, and $(\varrho-|\rho_c|)^2$ is bounded.

*Other cases.* If $\varrho\ge\rho_a$ and $|\Sigma(T)|<K/4$ or $|T|\le R_2$, then in the same way $|s|\le(1+C/C_1+C\varepsilon_1)K/4\le\frac12\sigma K$. If $\varrho<\rho_a$, then $|y|\le\varrho|w|=\varrho^2|T|=\varrho\rho_a|\hat T|\le\rho_a^2|\hat T|$, and $|\hat T|\le1.1\,\sigma K/\Lambda=4.4\,\sigma K/(A\mathcal M_\ast)$ by (7.7). So
$$|s|\le|y||\chi|\le4.4\,\sigma K\Big(\frac{\rho_a^2\max_{|\rho|\le1/2}|G|}{\mathcal M_\ast}+Cr_0\Big)\le4.4\,\sigma K\big(\tfrac1{16}+C\varepsilon_1\big)\le\tfrac12\sigma K .\qquad\text{QED}$$

By (e), $f\circ s$ is defined on $\Omega$ for every $f$ holomorphic in $|x|<\sigma K$. So the definition of $\Omega$ is consistent with the arguments of $L$ and $B$.

*Remark on the order of the small numbers.* $a_0$ is chosen first (Taylor's formula in (e)), then $\rho_a$, then $C_1$ (large, depending on $a_0,\rho_a$), then $C_3$ and $c_\ast$ (depending on $C_1$). None of them depends on $N$, $K$ or $\sigma$.

## 8. Norms and operators

### 8.1 Norms

For a non-increasing function $h:(0,\frac12]\to[0,\infty]$ put $h(t):=h(\frac12)$ for $t>\frac12$, and for $k>0$
$$\lVert h\rVert_k:=\sup_{0<t\le1/2}t^kh(t).$$
"$h$ has level $k$" means $\lVert h\rVert_k<\infty$. For $F$ symmetric on $\Omega$ or one-sided, $g$ on $S$, $f$ holomorphic in $|x|<\sigma K$ put
$$\begin{aligned}
\mathsf m[F](t)&=\sup\lbrace|F(\rho,T)|:|\hat T|\ge R_2,\ \mathrm{Lev}(\rho,T)\ge t\rbrace,\qquad\mathsf m_\ast[F](t)=\text{the same supremum of }\mathrm{cen}(\rho)^{-3/4}|F|,\\
\mathsf n[F](t)&=\sup_{\gamma,T}\int_\gamma|F(\rho,T)||d\rho|+\sup\lbrace\mathrm{cen}(\rho)^{1/4}|F(\rho,T)|:\varrho\le\rho_a,\ |\hat T|\ge R_2,\ \mathrm{Lev}\ge t\rbrace,\\
\mathsf w[g](t)&=\sup\lbrace|g(T)|:|T|\ge R_2,\ d(T)\ge t\rbrace,\qquad\mathsf f[f](t)=\sup\lbrace|f(x)|:|x|\le\sigma K(1-t)\rbrace .
\end{aligned}\tag{8.1}$$
The first supremum in $\mathsf n$ is over $|T|\ge R_2$ and all admissible curves $\gamma$ with $\mathrm{Lev}(\cdot,T)\ge t$ on $\gamma$. (Recall that $\hat T=T$ for $\varrho\ge\rho_a$.) Points with $|\hat T|\ge R_2$ have $|w|=\varrho|T|\ge\rho_aR_2\ge4$. The core is not listed in (8.1), because it is controlled at the same $\rho$:

**Lemma 8.1 (core).** Let $|\hat T|\le2R_2$.

- (a) If $F$ is symmetric and $|w|\ge1$, then $|F(\rho,T)|\le\max_{|\hat T'|=2R_2}|F(\rho,T')|$. If $F$ is one-sided, then $|F(\rho,T)|\le\frac{|\hat T|}{2R_2}\max_{|\hat T'|=2R_2}|F(\rho,T')|$. For $|\hat T|\le R_2$ these maxima may be replaced by $C$ times the mean over the circle $|\hat T'|=2R_2$. The level at $(\rho,T')$ is $\mathrm{Lev}_0(\rho)=\mathrm{Lev}(\rho,T)$. So at $|\hat T|\le2R_2$ the profiles $\mathsf m,\mathsf m_\ast,\mathsf n,\mathsf w$ control $F$ as they do for $|\hat T|\ge R_2$, up to a factor $C$.
- (b) For symmetric $F$ each of the four profiles of $F^+$ and of $[F]_0$ is $\le C$ times that of $F$.
- (c) For one-sided $F$ each of the four profiles of $F^\ast$ is $\le CK^{-2}$ times that of $F$. So $F^{\mathrm s}$ is bounded by $F$.

*Proof.* (a) For symmetric $F$ at fixed $\rho$, $\lbrace|\hat T|\le2R_2,|w|\ge1\rbrace$ together with its mirror image under $w\to1/w$ is an annulus in $w$, and $F$ takes the same values on its two boundary circles. This is the maximum principle, or for $|\hat T|\le R_2$ Cauchy's formula in the annulus. There $|w|$ is at most half the outer radius and at least twice the inner one, so the kernels are bounded. For one-sided $F$ use Schwarz' lemma, or Cauchy's formula $F(\rho,T)=\frac T{2\pi i}\oint\frac{F(\rho,T')dT'}{T'(T'-T)}$. For $\mathsf n$ exchange the mean over the circle with the integral over $\gamma$. This is allowed, since on $\gamma$ one has $\mathrm{Lev}(\cdot,T')=\mathrm{Lev}_0=\mathrm{Lev}(\cdot,T)$.

(b) For $|\hat T|\ge R_2$, $F-F^+=\sum_{m\le0}F_mT^m=\frac1{2\pi i}\oint\frac{F(\rho,T')\,T\,dT'}{T'(T-T')}$ over $|\hat T'|=\frac12R_2$, with bounded kernel, and $[F]_0$ is the mean over this circle. On it $|w'|\ge\frac12\rho_aR_2\ge1$ and (a) applies, and the level $\mathrm{Lev}_0(\rho)$ is $\ge\mathrm{Lev}(\rho,T)$ by (7.10).

(c) $|\hat T^\ast|=\mathrm{cen}^2/(\varrho^2|\hat T|)\le\rho_a^{-2}/|\hat T|\le C/K$ for $|\hat T|\ge R_2$. Use (a) for one-sided $F$ at $T^\ast$, which gives the factor $\frac{C/K}{2R_2}$, and (7.10). QED

**Lemma 8.2.** Let $h$ be non-increasing, $c,c'>0$. With $C$ depending on $c,c',k$ only:

- (i) $\lVert\int_0^1h(t+cx)dx\rVert_k\le C\lVert h\rVert_{k+1}$; (ii) $\lVert\int_0^1h(t+cx^2)dx\rVert_k\le C\lVert h\rVert_{k+1/2}$; (iii) $\lVert\int_0^1x\,h(t+cx^2)dx\rVert_k\le C\lVert h\rVert_{k+1}$, each for $k>0$;
- (iv) $\lVert\int_0^1v^{-1/2}(1-v)^{-1/2}(t+1-v)^{-1}h(c'(t+1-v))dv\rVert_{k+1/2}\le C\lVert h\rVert_k$ for $k>0$;
- (v) $\lVert h\rVert_{k'}\le\delta^{k'-k}\lVert h\rVert_k+h(\delta)$ for $k'>k$, $0<\delta\le\frac12$; $\lVert h(c'\cdot)\rVert_k\le C\lVert h\rVert_k$.

*Proof.* $h(t)\le4^k\lVert h\rVert_kt^{-k}$ for $0<t\le2$. Insert this.

(i) $\int_0^1(t+cx)^{-k-1}dx\le\frac1{ck}t^{-k}$.

(ii) $\int_0^1(t+cx^2)^{-k-1/2}dx\le t^{-k}\int_0^\infty(1+cx^2)^{-k-1/2}dx$, which converges for $k>0$.

(iii) $\int_0^1x(t+cx^2)^{-k-1}dx\le\frac1{2ck}t^{-k}$.

(iv) The part $v\le\frac12$ is bounded by $C\lVert h\rVert_k$. For $v\ge\frac12$, $u=1-v$, $\int_0^\infty u^{-1/2}(t+u)^{-1-k}du=C_kt^{-k-1/2}$.

(v) For $t\le\delta$, $t^{k'}h(t)\le\delta^{k'-k}t^kh(t)$. For $t>\delta$, $t^{k'}h(t)\le h(\delta)$. The last claim follows from the first line. QED

**Lemma 8.3.**

- (a) $\mathsf n[FG]\le\mathsf m[F]\,\mathsf n[G]$, $\mathsf n[F]\le C\mathsf m[F]$, $\mathsf n[F/\rho]\le C\mathsf m_\ast[F]$.
- (b) (Cauchy) For $D=T\partial_T|_\rho$ or $\rho\partial_\rho|_T$: $\mathsf m[DF](t)\le\frac Ct\mathsf m[F](\frac t2)$, the same for $\mathsf m_\ast$; $\mathsf w[T\partial_Tg](t)\le\frac Ct\mathsf w[g](\frac t2)$; $\mathsf f[xf'](t)\le\frac Ct\mathsf f[f](\frac t2)$.
- (c) $\mathsf m[f(s)](t)\le\mathsf f[f](t)$, $\mathsf n[f(s)](t)\le C\int_0^1\mathsf f[f](t+cx^2)dx$. So $\lVert\mathsf n[f(s)]\rVert_k\le C\lVert\mathsf f[f]\rVert_{k+1/2}$ for $k>0$. In the core, and for $\varrho\le\rho_a$, $|w|\ge1$, one has $|f(s)|\le\mathsf f[f](\frac12)$, whatever the level is.
- (d) For symmetric $F$, $\mathsf n[F^\flat]\le C(\mathsf m_\ast[V_F]+\mathsf m_\ast[\bar V_F])$. If $F$ is symmetric and $F=0$ at $w=1$, then $y^{-1}F$ is symmetric and holomorphic, and $|y^{-1}F|\le\frac CK\mathrm{cen}^{-1}|F|$ for $|\hat T|\ge R_2$.

*Proof.* (a) An admissible curve has length $\le C$. For $\varrho\le\rho_a$, $\mathrm{cen}^{1/4}|F/\rho|=\rho_a^{-1}\mathrm{cen}^{-3/4}|F|$.

(b) By Lemma 7.2(a) a polydisc of radius $ct$ in $(\ln\rho,\ln T)$ about a point of level $t$ has level $\ge t/2$ everywhere; if it reaches $|\hat T|<R_2$ use Lemma 8.1(a). $\mathrm{cen}$ changes by a bounded factor on it. For $\mathsf f$ use a disc of radius $c\,\sigma Kt$ about $x$.

(c) This is Lemma 7.2(e). On an admissible curve at the parameter $T$ either $1-|s|/(\sigma K)\ge\min(\frac12,t+c(a-|\rho_c|)^2)$, or it is $\ge\frac12$; $|d\rho|\le2da$. Then use Lemma 8.2(ii).

(d) For $|\hat T|\ge R_2$, $|w|\ge4$. Use (7.2) and (a), and $|y|\ge c\varrho|w|=c\varrho^2|\hat T|/\mathrm{cen}\ge c'\mathrm{cen}|\hat T|$. A symmetric function that vanishes at $w=1$ is even in $\ln w$, so it has a double zero there, like $y$, and $y$ has no other zero. QED

### 8.2 Integration along characteristics

For one-sided functions $S',V$, a one-sided $g$ on $S$, and $\nu=(n-2)/2$ put
$$(I_nS')(\rho,T)=\tfrac14\rho^{-\nu}\int_0^\rho\rho'^\nu S'(\rho',T)d\rho',\qquad(JV)(\rho,T)=-\int_\rho^1V(\rho',\rho^2T/\rho'^2)\frac{d\rho'}{\rho'},\tag{8.2}$$
the first along the curve of Lemma 7.2(c), the second along the path of Lemma 7.2(d). In powers of $T$, $(JV)_m=-\rho^{2m}\int_\rho^1\rho'^{-2m-1}V_md\rho'$. $V_F$ is the derivative of $F$ with respect to $\ln\rho$ at fixed $\bar\zeta$, that is at fixed $\rho^2T$. So $F=JV+g(\rho^2T)$ solves $V_F=V$, $F=g$ on $S$. By (7.3), $V=I_nS'$ solves $4\partial_\rho|_TV+\frac{4\nu}\rho V=S'$.

**Lemma 8.4.**

- (a) $\mathsf m_\ast[I_nS']\le C\mathsf n[S']$.
- (b) For $k>1$: $\lVert\mathsf m_\ast[JV]\rVert_{k-1}+\lVert\mathsf m_\ast[\bar V_{JV}]\rVert_k\le C\lVert\mathsf m_\ast[V]\rVert_k$.
- (c) For $F=g(\rho^2T)$: $V_F=0$, $\mathsf m_\ast[F]\le C\mathsf w[g]$, and $\lVert\mathsf m_\ast[\bar V_F]\rVert_k\le C\lVert\mathsf w[g]\rVert_{k-1}$ for $k>1$.
- (d) Let $F=JI_nS'+g(\rho^2T)$. Then $F^{\mathrm s}=g+g^\ast$ on $S$, $\mathrm{Lap}_nF^{\mathrm s}=S'+S'^\ast+\mathrm{Gr}$ with $\mathsf n[\mathrm{Gr}]\le\frac CK(\mathsf m_\ast[V_F]+\mathsf m_\ast[\bar V_F])$, and $\mathrm{Gr}=0$ for $n=2$.

*Proof.* (a) All points of the curve have level $\ge t$ (Lemma 7.2(c)). For $\varrho\le\rho_a$, by the second term of $\mathsf n$ and Lemma 8.1(a), $|S'(\rho',T)|\le C\,\mathrm{cen}(\rho')^{-1/4}\mathsf n[S'](t)$, so
$$|I_nS'|\le C\varrho^{-\nu}\int_0^\varrho a^{\nu-1/4}da\;\mathsf n[S'](t)\le C\,\mathrm{cen}^{3/4}\mathsf n[S'](t).$$
For $\varrho\ge\rho_a$ add the integral over the admissible part of the curve.

(b) By Lemma 8.1(a), $|V(\rho',T')|\le C\mathrm{cen}(\rho')^{3/4}\min(1,|\hat T'|/R_2)\,\mathsf m_\ast[V](\mathrm{Lev}')$, $\mathrm{Lev}'$ the level at $(\rho',T')$. On $\mathcal T_\sigma$, $|\hat T|\le CR_2$. So (7.13) gives $\mathrm{cen}(\rho')^{3/4}\min(1,|\hat T'|/R_2)\le C\mathrm{cen}(\rho)^{3/4}\mathrm e^{3x/4}\mathrm e^{-x}$, and
$$|JV|\le C\mathrm{cen}^{3/4}\Big[\int_0^1\mathsf m_\ast[V]\big(\min(\tfrac12,t+cx)\big)dx+\int_1^\infty\mathrm e^{-x/4}dx\;\mathsf m_\ast[V]\big(\min(\tfrac12,t+c)\big)\Big].$$
The second term is bounded by the first, and Lemma 8.2(i) applies with $k-1>0$. $\bar V_{JV}=V+2T\partial_T(JV)$; use Lemma 8.3(b).

(c) $d(\rho^2T)\ge\min(\frac12,t)$ by Lemma 7.2(d). For $\varrho\le\rho_a$, $|\rho^2T|=\varrho\rho_a|\hat T|\le C\mathrm{cen}R_2$. So Lemma 8.1(a) on $S$ gives the factor $\mathrm{cen}\le\mathrm{cen}^{3/4}$. For $\bar V_F=2T\partial_TF$ use Lemma 8.3(b).

(d) By (7.3), $\mathrm{Lap}_nF=S'+G'$, $G'=\frac{4\nu}\rho\frac{V_F-\bar V_F}{w-1}$, $\mathrm{Lap}_nF^\ast=S'^\ast+G'^\ast$ and $\mathrm{Gr}=G'+G'^\ast=\mathrm{Lap}_nF^{\mathrm s}-S'^{\mathrm s}$, which is symmetric and holomorphic. By Lemma 8.1(a) it is enough to consider $|\hat T|\ge R_2$. There $|w-1|\ge cK$, so $|G'|\le\frac CK\varrho^{-1}(|V_F|+|\bar V_F|)$. In $G'^\ast$ one has $|1/w-1|\ge\frac12$ and the factor $CK^{-2}$ of Lemma 8.1(c). Use Lemma 8.3(a). QED

**Moments.** Let $S'$ be one-sided, $V=I_5S'$, $F=JV+g(\rho^2T)$. With integrals over $\rho$ from $0$ to $1$ at fixed $T$ along the curve with offset $0$,
$$V(1,T)=\tfrac14\int_0^1\rho^{3/2}S'd\rho,\qquad\int_0^1\rho^{3/2}F\,d\rho=\mathsf Q\Big[g-V(1,\cdot)+\tfrac14\int_0^1\rho^{5/2}S'd\rho\Big],\qquad(\mathsf Qg')(T):=\int_0^1l^{3/2}g'(l^2T)dl.\tag{8.3}$$

*Proof.* $V=\rho\partial_\rho|_TF-2T\partial_TF$. So $\int\rho^{3/2}V=g-(\frac52+2T\partial_T)\int\rho^{3/2}F$. As $(\rho^{3/2}V)'=\frac14\rho^{3/2}S'$, $\int\rho^{3/2}V=V(1,T)-\frac14\int\rho^{5/2}S'$. And $\mathsf Q=(\frac52+2T\partial_T)^{-1}$ on powers $T^m$, $m\ge1$. QED

By Lemma 7.2(b) on $S$ and Lemma 8.2(i), $\lVert\mathsf w[\mathsf Qg']\rVert_{k-1}\le C\lVert\mathsf w[g']\rVert_k$ for $k>1$; also $\mathsf w[\mathsf Qg']\le C\mathsf w[g']$.

These integrals are holomorphic functions of $T$: the integrands are holomorphic on $\Omega$, the end points are fixed, and the path may be moved within the strip $|\mathrm{off}|<d/C_1$ when $T$ varies.

### 8.3 The Abel operator

For $f$ holomorphic in $|x|<\sigma K$ let $(\mathcal Af)(x):=\int_{-1}^1f(x(1-v^2))dv$. Then $\mathcal Ax^m=a_mx^m$, $a_m=\pi^{1/2}\Gamma(m+1)/\Gamma(m+\frac32)$, and
$$(\mathcal A^{-1}g)(x)=\frac1\pi\big(x\partial_x+\tfrac12\big)\int_0^1v^{-1/2}(1-v)^{-1/2}g(xv)\,dv,\tag{8.4}$$
because the right side maps $x^m$ to $\pi^{-1}(m+\frac12)\Gamma(m+\frac12)\Gamma(\frac12)/\Gamma(m+1)\,x^m=x^m/a_m$. For $k>0$
$$\lVert\mathsf f[\mathcal Af]\rVert_k\le C\lVert\mathsf f[f]\rVert_{k+1/2},\qquad\lVert\mathsf f[\mathcal A^{-1}g]\rVert_{k+1/2}\le C\lVert\mathsf f[g]\rVert_k.\tag{8.5}$$

*Proof.* Let $|x|=\sigma K(1-t)$, $t\le\frac12$; for smaller $|x|$ use the maximum principle. $1-|x|(1-v^2)/(\sigma K)=t+(1-t)v^2\ge t+\frac12v^2$, and Lemma 8.2(ii) gives the first bound. With $t_v=1-|xv|/(\sigma K)=1-v+tv\ge\frac13(t+1-v)$, Lemma 8.3(b) gives $|xv\,g'(xv)|\le Ct_v^{-1}\mathsf f[g](\frac12t_v)$, and Lemma 8.2(iv) gives the second. QED

**Lemma 8.5.** Let $f$ be holomorphic in $|x|<\sigma K$, $|\Sigma(T)|\ge K/4$, $\gamma_T:=\lbrace\mathrm{off}(\rho,T)=0,\ \rho_a\le\varrho\le1\rbrace$. Let the weight $\Upsilon$ satisfy $|\Upsilon|\le1$ on $\gamma_T$ and $|\Upsilon-\Upsilon(\rho_c(T))|\le C|\rho-\rho_c(T)|$ on $\gamma_T$ near $\rho_c(T)$. Then
$$\int_{\gamma_T}\Upsilon f(s)d\rho=\Upsilon(\rho_c(T))\,g_c(T)\,(\mathcal Af)(\Sigma(T))+\mathrm{Err},\qquad g_c:=\Big(-\frac{\partial_\rho^2s}{2\Sigma}\Big)^{-1/2}\text{ at }(\rho_c(T),T),$$
$$|\mathrm{Err}|\le C\int_0^1x\,\mathsf f[f]\big(d(T)+cx^2\big)dx+C\,\mathsf f[f](c).\tag{8.6}$$

*Proof.* On $\gamma_T$ the level is $d(T)$. By (7.14) the part of $\gamma_T$ at distance $\ge c$ from $\rho_c$ contributes $O(\mathsf f[f](c))$. Near $\rho_c$ put $\rho=\rho_c\mathrm e^{\hat x}$. The points of $\Omega$ at this $T$ near $\rho_c$ form the rectangle $|\mathrm{Re}\,\hat x|\le c$, $|\mathrm{Im}\,\hat x|<d(T)/C_1$, and $\gamma_T$ is $\mathrm{Im}\,\hat x=0$.

*The new variable.* On the rectangle $s/\Sigma$ is holomorphic with three bounded derivatives. By Taylor's formula $1-s/\Sigma=\hat x^2\tilde g(\hat x)$, $\tilde g(0)=g:=(\rho_c/g_c)^2=g_\ast+O(\varepsilon_1)$, and $\tilde g$ has a bounded derivative. So $x:=(1-s/\Sigma)^{1/2}=\hat x\,\tilde g^{1/2}$ satisfies $x=g^{1/2}\hat x+O(|\hat x|^2)$, $dx/d\hat x=g^{1/2}+O(|\hat x|)$, and is an injective function of $\hat x$ if $c$ is small. By (7.11), (7.7), $s/\Sigma$ differs from $\mathcal M(\rho_\ast\mathrm e^{\hat x})/\mathcal M_\ast$ by $O(\varepsilon_1)$ with three derivatives, and the latter is real for real $\hat x$. So $\tilde g$ differs by $O(\varepsilon_1)$ from a positive function on $\gamma_T$, and $|\mathrm{Im}\,x|\le C\varepsilon_1|\mathrm{Re}\,x|$ there.

*The main term.* Along $\gamma_T$, $s=\Sigma(1-x^2)$. In the sectors $|\mathrm{Im}\,x|\le C\varepsilon_1|\mathrm{Re}\,x|$, $|x|\le c$, one has $|1-x^2|\le1-\frac12|x|^2$, hence $1-|s|/(\sigma K)\ge d(T)+c|x|^2$, because $|\Sigma|/(\sigma K)=1-d(T)\ge\frac14$. Now $\Upsilon\,d\rho/dx=\Upsilon(\rho_c)g_c+O(|x|)$, since $d\rho/dx=\rho_cg^{-1/2}=g_c$ at $\rho_c$. The error $O(|x|)$ contributes the integral in (8.6). The main term is $\Upsilon(\rho_c)g_c\int f(\Sigma(1-x^2))dx$ over a curve in the thin sectors that passes through $0$. The integrand is holomorphic there, so the curve can be replaced by a real segment $[-x_1,x_1]$, $x_1>0$ fixed, up to end pieces on which $|x|\ge c$; these are $O(\mathsf f[f](c))$. Extending the segment to $[-1,1]$ costs $O(\mathsf f[f](c))$ as well. QED

$g_c$ equals the positive constant $\big(-\mathcal M''(\rho_\ast)/(2\mathcal M_\ast)\big)^{-1/2}$ up to $O(\varepsilon_1)$.

**Functions of $T$ as functions of $x=\Sigma(T)$.** By (7.7) $\Sigma=-\Lambda T\mathrm e^{h_1}$, $|h_1|,|T\partial_Th_1|\le\varepsilon_1$, and in the variable $\ln T$ the set $\mathcal T_\sigma$ is bounded by a Lipschitz graph with constant $C\varepsilon_1$. In this set two points are joined by a path of at most twice their distance, and $\ln\Sigma-\ln(-\Lambda T)$ has derivative $\le\varepsilon_1$. So $\Sigma$ is injective on $\mathcal T\cap\mathcal T_\sigma$. Its image contains $\lbrace\frac K{20}\le|x|<\sigma K\rbrace$, because $|\Sigma|<K/20$ on $|T|=R_2$ and $|\Sigma|\to\sigma K$ at the outer boundary. For $g$ on $S$ let $[g\circ\Sigma^{-1}]_{\ge0}$ be the part of the Laurent series of $g\circ\Sigma^{-1}$ with powers $x^i$, $i\ge0$. It is holomorphic in $|x|<\sigma K$. The other part is a Cauchy integral over $|x'|=K/16$. So
$$\Big|[g\circ\Sigma^{-1}]_{\ge0}(\Sigma(T))-g(T)\Big|\le C\max_{|\Sigma(T')|=K/16}|g(T')|\ \text{ for }|\Sigma(T)|\ge\tfrac K8,\qquad\mathsf f\big[[g\circ\Sigma^{-1}]_{\ge0}\big]\le C\mathsf w[g].\tag{8.7}$$
The second bound uses $1-|\Sigma(T)|/(\sigma K)=d(T)$ for $|\Sigma(T)|\ge K/16$.

## 9. The gauge lemma

In the norms used here the linearised problem would lose a derivative without this lemma: $\kappa=\mathrm{Re}\,h'$ on $S$ has one derivative more than $h$, and $h$ has the level of $\partial_ru$.

Let $h(\zeta)=\zeta(H_0+2\sum_{m\ge1}H_m\zeta^{2m})$ with real coefficients, holomorphic near the closed disc, and
$$H:=\mathrm{Re}(\bar\zeta h)|_S=H_0+\sum_{m\ge1}H_m(w^m+w^{-m}).$$
Every real symmetric function $H$ on $S$ that is holomorphic near $|w|=1$ arises in this way, and $h(\bar\zeta)/\bar\zeta=H_0+2H^+(\rho^2T)$, $h(\zeta)/\zeta=(h(\bar\zeta)/\bar\zeta)^\ast$. Let $\mathcal X_h:=e^2(h(\zeta)\partial_\zeta+h(\bar\zeta)\partial_{\bar\zeta})$. On $S$, $\mathcal X_h=e^2(H\partial_r+\mathrm{Im}(\bar\zeta h)\partial_\theta)$. For a state $\Xi$ with full fields (4.1) define the variation $\mathrm{Lie}_h\Xi$ by
$$dU=\mathcal X_hU,\ d\omega=\mathcal X_h\omega,\ dY=\mathcal X_hY,\ d\psi=\mathcal X_h\psi,\ dk=\mathcal X_hk+e^2\mathrm{Re}\,h',\ dL=dB=0,\ d\tau=0,\ dX=\mu^{-1}\partial_r(y^{-1}\mathcal X_hs)|_S .$$
In the scaled fields it is bounded, uniformly in $\mu$. With $\bar h=h(\bar\zeta)$,
$$du=(h\partial_\zeta+\bar h\partial_{\bar\zeta})(U_0+eU_1+e^2u),\quad db=R\,\tfrac{\mathrm{Im}\,h}\varpi+\mathcal X_h(\beta_1+b),\quad d\kappa=\mathrm{Re}\,h'+\mathcal X_h(\beta_1+\kappa),\quad d\chi=\mathcal X_h\chi+2e^2\tfrac{\mathrm{Im}\,h}\varpi\chi,$$
the same formula as for $\chi$ holds for $\alpha$, and $dX=O(e^2/\mu)=O(\mu^3)$. For the last bound only $\chi=0$ on $S$ is needed, not $\partial_r\chi=\mu X$. Indeed, with $a_r:=\mathrm{Re}(\bar\zeta h)/r$ one has $\mathcal X_h=e^2\big(a_r\partial_r+r^{-2}\mathrm{Im}(\bar\zeta h)\partial_\theta\big)$, and $\chi=0$ on $S$ gives
$$\mu\,dX=\partial_r(d\chi)|_S=e^2\Big[H\partial_r^2\chi+(\partial_ra_r)\,\partial_r\chi+\mathrm{Im}(\bar\zeta h)\,\partial_\theta\partial_r\chi+2\,\frac{\mathrm{Im}\,h}\varpi\,\partial_r\chi\Big]_S .\tag{9.0}$$
So $|dX|\le C(K)\mu^3$ times the size of $(h/\zeta,h')$, by the derivatives of $\chi$ of order $\le2$ in the state norm, also if $\mathcal F_{13}(\Xi)\ne0$.

For a state let $f$ be the function of 4.2, and put near $S$
$$[U]=U-U_K\circ f,\quad[\omega]=\omega-\omega_K\circ f,\quad[Y]=Y-\mathrm{Im}f,\quad[k]=k-k_K\circ f-\ln|f'| .$$

**Lemma 9.1.** Let $\mathcal F_6(\Xi)=0$. Then $D\mathcal F(\Xi)[\mathrm{Lie}_h\Xi]=B_\Xi H+E_\Xi[H]$. Here $E_\Xi[H]$ is bilinear in $(h/\zeta,h')$, taken at $\zeta$ and $\bar\zeta$, and in ($\mathcal F(\Xi)$, first derivatives of $\mathcal F(\Xi)$). Its coefficients are smooth functions of the state and are bounded by $C(K)e$. $B_\Xi H$ has only the boundary components
$$\begin{aligned}
6:&\ e^2H\partial_r\chi;\qquad 7:\ H\partial_r[k]-e^{-2}\big(dk_K(f_2)+\mathrm{Re}(f_2'/f')\big);\qquad 8:\ -e^{-2}y^{-1}d\omega_K(f_2);\\
9:&\ H\partial_r^2([\omega]/y)-e^{-2}\partial_r\big(y^{-1}d\omega_K(f_2)\big);\qquad10:\ -e^{-3}dU_K(f_2);\\
11:&\ e^{-1}H\partial_r^2[U]-e^{-3}\partial_r\big(dU_K(f_2)\big);\qquad12:\ \frac{8\pi}{3e^2}H\big(\partial_rp-p_\chi\partial_r\chi\big)\qquad\text{(all on }S),
\end{aligned}\tag{9.1}$$
where $p_\chi$ is the derivative of $p|_S$ with respect to the value $\chi|_S$, at $\chi|_S=0$. Further $f_2$ is the function holomorphic near $S$ with $\mathrm{Im}f_2=0$ and $\partial_r\mathrm{Im}f_2=e^2H\partial_r^2[Y]$ on $S$ and $\mathrm{Re}f_2=0$ at $\theta=\frac\pi2$, and $dU_K(f_2)$ is the derivative of $U_K$ at $f$ in the direction $f_2$.

($f_2$ exists: on $S$ its real part has the $\theta$-derivative $-e^2H\partial_r^2[Y]$, which is odd in $\varpi$ and even in $z$, so its integral over the circle is $0$ and $\mathrm{Re}f_2$ is odd in $z$.)

*Proof.* *Interior.* Let $\Phi_t$ be the flow of $e^2h\partial_\zeta$. By (2.10), if $U,\omega,Y,\psi$ are composed with $\Phi_t$ and $k$ is replaced by $k\circ\Phi_t+\ln|\Phi_t'|$, then $\mathrm{Eq}_U,\mathrm{Eq}_\omega,\mathrm{Eq}_Y,\mathrm{Eq}_k,\mathrm{Res}$ are composed with $\Phi_t$ and multiplied by $|\Phi_t'|^2=1+2te^2\mathrm{Re}\,h'+O(t^2)$. With the factors in (4.3), where $R/\varpi=Y/\varpi^2$ and $\mathcal X_h\varpi=e^2\mathrm{Im}\,h$, differentiation at $t=0$ gives
$$D\mathcal F_i[\mathrm{Lie}_h\Xi]=\mathcal X_h\mathcal F_i+e^2\Big(2\mathrm{Re}\,h'+p_i\frac{\mathrm{Im}\,h}\varpi\Big)\mathcal F_i,\qquad(p_1,\dots,p_5)=(2,2,1,0,0).\tag{9.2}$$
This is part of $E_\Xi[H]$, with a factor $e^2$.

*The function $f$ of the transformed state.* Let $f_t$ belong to the transformed state. $[Y]=\partial_r[Y]=0$ on $S$ by the choice of $f$. The transformed $Y$ minus $\mathrm{Im}(f\circ\Phi_t)$ is $[Y]\circ\Phi_t$. On $S$ it is $O(t^2)$, and its $r$-derivative is $t\,\partial_r(\mathcal X_h[Y])+O(t^2)=te^2H\partial_r^2[Y]+O(t^2)$. Hence $f_t=f\circ\Phi_t+tf_2+O(t^2)$, and
$$d[U]=\mathcal X_h[U]-dU_K(f_2),\quad d[\omega]=\mathcal X_h[\omega]-d\omega_K(f_2),\quad d[k]=\mathcal X_h[k]-dk_K(f_2)-\mathrm{Re}(f_2'/f').$$

*Components 7 to 11.* On $S$
$$[U]=e^3\mathcal F_{10},\quad\partial_r[U]=e^3\mathcal F_{11},\quad[\omega]/y=e^2\mathcal F_8,\quad\partial_r([\omega]/y)=e^2\mathcal F_9,\quad[k]=e^2\mathcal F_7 .$$
So on $S$ $\mathcal X_h[U]$ and $\partial_r(\mathcal X_h[U])-e^2H\partial_r^2[U]$ are $e^2\cdot e^3$ times combinations of $\mathcal F_{10},\mathcal F_{11}$ and their $\theta$-derivatives with coefficients from $h/\zeta$ and $h'$. The same holds for $[\omega]/y$ with $e^2\cdot e^2$, as $y^{-1}\mathcal X_hy=2e^2\mathrm{Im}\,h/\varpi$ is regular. After division by $e^3$ and $e^2$ the contribution to $E_\Xi$ is $O(e^2)$. The terms that remain are 8 to 11 in (9.1). For $k$ only the value $[k]$ on $S$ is a component of $\mathcal F$, not $\partial_r[k]$. So $H\partial_r[k]$ stays in component 7.

*Components 6 and 13.* On $S$, $\chi=0$, so $d\chi=e^2H\partial_r\chi$. $d(\partial_r\chi)-\mu\,dX=0$ by the choice of $dX$.

*Component 12.* $p$ of (2.5) is a scalar under the transformation, so its variation is $\mathcal X_hp$. Near a state with $\chi|_S=0$, on $S$
$$p_S=p+\frac{c_0^2y^2}{2mY^2}\big((\partial_r\chi)^2-\mu^2X^2\big)-p_\chi\chi+(\text{terms quadratic in }\chi|_S,\partial_\theta\chi|_S),$$
and $(\partial_r\chi)^2-\mu^2X^2=\mathcal F_{13}(\mathcal F_{13}+2\mu X)$. The variation of the third term is $-p_\chi e^2H\partial_r\chi$. The first term gives $\mathcal X_hp=e^2(H\partial_rp+\mathrm{Im}(\bar\zeta h)\partial_\theta p)$. Together these are component 12 of (9.1), after multiplication by $8\pi/(3e^4)$, plus the following terms, which belong to $E_\Xi$. (i) $\partial_\theta p$ on $S$: at the state itself $p|_S=\frac{3e^4}{8\pi}\mathcal F_{12}-\frac{c_0^2y^2}{2mY^2}\mathcal F_{13}(\mathcal F_{13}+2\mu X)$. (ii) The variation of the second term. As $d\mathcal F_{13}=0$, it is $\mathcal F_{13}$ times a combination of $\mu\,dX=O(e^2)$, see (9.0), and of the variations of $m,Y$, which are $O(e^2)$. As $c_0^2/e^4=O(1/e)$, the terms (i) and (ii) contribute $e^2\cdot O(1)\cdot\partial_\theta\mathcal F_{12}$ and $O(e^{-1}\cdot e^2)=O(e)$ times $\mathcal F_{13}$ or $\partial_\theta\mathcal F_{13}$. QED

**Size of $B_\Xi$.** $[k]=O(e^2)$, $[Y]=O(e^2)$, $[\omega]/y=O(e^2)$, with the derivatives that occur. By (4.10), $e^{-1}[U]=U_0+1/r+O(e)$, so $e^{-1}\partial_r^2[U]=1+2+O(e)$ on $S$. By (2.5), (4.1), $p=\frac{3e^2}{8\pi}(1-\rho+O(e))$, so $\frac{8\pi}{3e^2}\partial_rp=-2+O(e)$. In $p_\chi$ there are the term $\varepsilon_se^2B'(0)y/F=O(e^3)$ from $q^2$, a term $O(c_0^2)=O(e^3)$ from $|\nabla\psi|^2$, and a term $O(e^4)$ from $w_tw_\varphi$. So $p_\chi=O(e^3)$ and $\frac{8\pi}{3e^2}p_\chi\partial_r\chi=O(e)$. Put $f_2=e^4\hat f_2$; on $S$ $\partial_\theta\mathrm{Re}\hat f_2=-H\,\partial_r^2[Y]/e^2$, with bounded $\partial_r^2[Y]/e^2$. The factors of $\hat f_2$ in (9.1) are then $e^2$ in 7, $O(e^4)$ in 8 and 9, and $e^{-3}\cdot e\cdot e^4=e^2$ in 10 and 11. So
$$B_\Xi H=\big(\text{component }11:3H;\ \text{component }12:-2H\big)+O(C(K)\mu)\times\begin{cases}H\text{ in }6,7,9,11,12;\\ \hat f_2(\zeta),\hat f_2(\bar\zeta)\text{ in }7\text{ to }11;\\ \hat f_2'(\zeta),\hat f_2'(\bar\zeta)\text{ in }7,9,11.\end{cases}\tag{9.3}$$
($d\omega_K(f_2)/y$ is regular and contains no derivative of $f_2$, since $\omega_K=Y_W^2\Omega_K$ and $\mathrm{Im}f_2=0$ on $S$.)

## 10. The linear theorem

### 10.1 Unknowns, principal part, norms

A variation of $\Xi$ is written as
$$d\Xi=(\chi,\alpha,b,\kappa,u;X;dL,dB;d\tau)+\mathrm{Lie}_h\Xi\ \text{ with }b=0\text{ on }S,\qquad\mathfrak v:=(\chi,\alpha,b,\kappa,u;X;dL,dB;d\tau;H).\tag{10.1}$$
In this section $\chi,\dots,u,X$ denote variations; the fields of the state carry an index, for example $\chi_\Xi$, and $s=y\chi_\Xi$. By Lemma 9.1, $D\mathcal F(\Xi)[d\Xi]=P_\Xi\mathfrak v+E_\Xi[H]$ with $P_\Xi\mathfrak v:=D\mathcal F(\Xi)[\mathfrak v\text{ without }H]+B_\Xi H$.

For $b$ with $b=0$ on $S$ let $\mathrm{ph}$ be as in (4.7). $\mathrm{Im\,ph}=0$ on $S$, so $\mathrm{ph}(\bar\zeta)=\mathrm{ph}(\zeta)$ there, and $\partial_\theta\mathrm{ph}=-\varpi\partial_rb$. Write $dL(x)=xE(x)$, $E$ holomorphic in $|x|<\sigma K$, and
$$P_1:=dB'(s)-\lambda\chi_\Xi\big(sE'(s)+2E(s)\big).$$
The *principal operator* $P^{\mathrm{pr}}_\Xi$ is
$$\begin{aligned}
&1:\ \mathrm{Lap}_5\chi+\lambda^2\chi-P_1;\quad2:\ \mathrm{Lap}_5\alpha-12\lambda\chi-12\chi_\Xi E(s);\quad3:\ \mathrm{Lap}_4b;\quad4:\ 2\mathrm{Lap}_2\kappa;\\
&5:\ \mathrm{Lap}_3u-6\kappa-12\,dB(s)-12\lambda^2Ay\chi+r\partial_rb;\\
&\text{on }S:\ 6:\ \chi;\quad13:\ \partial_r\chi;\quad8:\ \alpha;\quad9:\ \partial_r\alpha;\quad7:\ \kappa-\mathrm{Re\,ph}';\quad10:\ u-z\,\mathrm{ph};\\
&11:\ \partial_ru-\mathrm{ph}^\dagger+3H,\quad\mathrm{ph}^\dagger:=\partial_r\big(r^{-3}\mathrm{Re}(\bar\zeta\mathrm{ph})\big);\quad12:\ d\tau-2u-2H-2yX_0X.
\end{aligned}\tag{10.2}$$
It is the linearisation at $\mu=0$ and $\Xi_0$ of (4.5), (4.9), with (9.3), except that $E,dB$ are evaluated at the $s$ of the state and $\chi_0$ is replaced by $\chi_\Xi$. ($y^{-1}(LL')'$ at $L_0=\lambda s$ gives $\lambda^2\chi$; $y^{-1}\lambda(x\,dL)'(s)=\lambda\chi_\Xi(xE'+2E)(s)$; $y^{-1}s=\chi_\Xi$; $B_0'=\lambda^2A$.) $P^0:=P^{\mathrm{pr}}_{\Xi_0}$.

Data are $g=(g_1,\dots,g_{13})$, $g_1,\dots,g_5$ symmetric on $\Omega$, $g_6,\dots,g_{13}$ symmetric on $S$. The norms are
$$\begin{aligned}
\lVert g\rVert_{\mathcal Y}=&\ \lVert\mathsf ng_1\rVert_{5/2}+\lVert\mathsf ng_2\rVert_{3/2}+\lVert\mathsf ng_3\rVert_{3/2}+K^{-1}\lVert\mathsf ng_4\rVert_{5/2}+K^{-1}\lVert\mathsf ng_5\rVert_{3/2}+\lVert\mathsf wg_6\rVert_{3/2}+\lVert\mathsf wg_{13}\rVert_{5/2}\\
&+\lVert\mathsf wg_8\rVert_{1/2}+\lVert\mathsf wg_9\rVert_{3/2}+K^{-1}\big(\lVert\mathsf wg_7\rVert_{3/2}+\lVert\mathsf wg_{10}\rVert_{1/2}+\lVert\mathsf wg_{11}\rVert_{3/2}+\lVert\mathsf wg_{12}\rVert_{3/2}\big),\\
\lVert\mathfrak v\rVert_{\mathcal X}=&\ \lVert\mathsf m\chi\rVert_{3/2}+\lVert\mathsf m_\ast(V_\chi,\bar V_\chi)\rVert_{5/2}+\sum_{F=\alpha,b,u/K}\big(\lVert\mathsf mF\rVert_{1/2}+\lVert\mathsf m_\ast(V_F,\bar V_F)\rVert_{3/2}\big)\\
&+K^{-1}\big(\lVert\mathsf m\kappa\rVert_{3/2}+\lVert\mathsf m_\ast(V_\kappa,\bar V_\kappa)\rVert_{5/2}\big)+\lVert\mathsf fE\rVert_2+K^{-1}\lVert\mathsf f\,dB\rVert_2+\lVert\mathsf f\,dL'\rVert_3+\lVert\mathsf f\,dB'\rVert_3\\
&+\lVert\mathsf wX\rVert_{3/2}+K^{-1}\big(\lVert\mathsf wH\rVert_{3/2}+|d\tau|\big).
\end{aligned}$$
$\mathcal Y$ is complete. Indeed, at points with $\varrho\ge\rho_a$ the mean value property over a small bidisc in $(\ln\rho,\ln T)$, foliated by the radial segments $\arg\rho=\text{const}$, $T=\text{const}$, which are admissible curves, bounds $|g_i(\rho,T)|$ locally by $\mathsf n[g_i]$. At points with $\varrho\le\rho_a$ the second part of $\mathsf n$ does it directly. So a Cauchy sequence converges locally uniformly to holomorphic functions, and the norm of the limit of the differences is bounded by Fatou's lemma.

**Theorem 10.1.** There are $C,N,K,r_0,\mu_0$ depending on $j$ such that for every $\sigma\in[\frac34,1]$, $0\le\mu\le\mu_0$ and every real state $\Xi$, admissible at $\sigma$, with $\mathcal F_6(\Xi)=0$ and $|\Xi-\Xi_0|_\sigma\le r_0$, there is a linear map $R_\Xi:\mathcal Y\to\mathcal X$ with $P_\Xi R_\Xi g=g$ and $\lVert R_\Xi g\rVert_{\mathcal X}\le C\lVert g\rVert_{\mathcal Y}$. It maps real data to real $\mathfrak v$.

**Lemma 10.2.** $\lVert(P_\Xi-P^{\mathrm{pr}}_\Xi)\mathfrak v\rVert_{\mathcal Y}\le C(K)(\mu+|\Xi-\Xi_0|_\sigma)\lVert\mathfrak v\rVert_{\mathcal X}$.

*Proof.* *Size of the coefficients.* By (4.5), (4.9) the difference at $\mu=0$ consists of
$$\begin{aligned}
\text{row 1:}&\ \big[(LL')'(s)-\lambda^2\big]\chi-B''(s)y\chi+\chi_\Xi\Big\lbrace\frac{L-\lambda x}x\,dL'+(L'-\lambda)\frac{dL}x\Big\rbrace(s);\qquad\text{row 2:}\ -12(L'(s)-\lambda)\chi;\\
\text{row 5:}&\ -12(B'(s)-\lambda^2A)y\chi;\qquad\text{row 12:}\ -2y(X_\Xi-X_0)X .
\end{aligned}$$
As $B_0''=0$, every coefficient is bounded by $C(K)|\Xi-\Xi_0|_\sigma$. The rest is $\mu$ times the derivative of the $N_i$ and (9.3), with coefficients $\le C(K)\mu$. No second derivative occurs.

*Behaviour at $\rho=0$.* The derivatives $V_f,\bar V_f$ of the state carry the factor $\mathrm{cen}^{3/4}$. So $\nabla f\cdot\nabla g$, $yf^\flat$ and $r\partial_rf$ are bounded for the state, and $f^\flat=O(\mathrm{cen}^{-1/4})$. By the affine dependence of $N_i$ on the first-order expressions, a term of the variation is either (first-order expression of the state)·(value of a variation), or (bounded)·(first-order expression of a variation). In the first case $\mathsf n$ allows the weight $\mathrm{cen}^{-1/4}$, in the second case use Lemma 8.3(a), (d).

*Reduction.* All rows are symmetric functions, so by Lemma 8.1(a) it is enough to estimate them for $|\hat T|\ge R_2$, where $|w-1|\ge cK$ and the divisions by $y$ and $\zeta-\bar\zeta$ do no harm. So it is enough to list the terms with their levels and to compare with the level that $\mathcal Y$ requires. The levels are those in the norm of $\mathcal X$; a smaller level is better.

*Rows 2, 3, 5; required $\frac32$ in $\mathsf n$.* By Lemma 4.1 (class II) there occur:

- values $\alpha,b,u$ (level $\frac12$) and $\chi,\kappa$ (level $\frac32$);
- $V_F/\rho,\bar V_F/\rho,F^\flat$ for $F=\alpha,b,u$ (level $\frac32$ in $\mathsf n$, by Lemma 8.3(a), (d));
- $E(s)$ and $dB(s)$ (level $2$ in $\mathsf f$, so $\frac32$ in $\mathsf n$ by Lemma 8.3(c)), and their means $\int_0^1E(vs)v\,dv$, $\int_0^1dB(vs)dv$, which are not worse because $\mathsf f$ is monotone;
- $\frac d{ds}(L_1,B,I_1,I_2)\cdot y\chi$ (level $\frac32$); $d\tau$ (a constant).

*No derivative of $\chi$ or $\kappa$ and no $dL'(s),dB'(s)$ occurs in these rows.* These would have the level $\frac52$.

*Rows 1, 4; required $\frac52$.* In addition there occur $V_\chi/\rho,\bar V_\chi/\rho,\chi^\flat$ (level $\frac52$) and $dL'(s),dB'(s)$ (level $3$ in $\mathsf f$, $\frac52$ in $\mathsf n$).

*On $S$: the function $\mathrm{ph}$.* $\partial_rb=V_b+\bar V_b$ has level $\frac32$. On $S$, $|T|=|\zeta|^{-2}$, and $\zeta\,\mathrm{ph}'=-i\partial_\theta\mathrm{ph}=i\varpi\partial_rb$. Along the ray $T'=lT$ from $|T'|=1$ outwards, $d\zeta/\zeta=-\frac12dl/l$, so with $|\varpi|\le C|T'|^{1/2}$ for $|T'|\ge1$
$$|\mathrm{ph}(T)|\le C\sup_{|T'|=1}|\partial_rb|+C\int_{1/|T|}^1(l|T|)^{1/2}|\partial_rb(lT)|\frac{dl}l\le C|T|^{1/2}\Big[\int_0^1\mathsf w[\partial_rb]\big(\min(\tfrac12,t+c(1-l))\big)\frac{dl}{l^{1/2}}\Big],\quad t=d(T),$$
by Lemma 7.2(b) on $S$. By Lemma 8.2(i) $K^{-1/2}\mathrm{ph}$ has level $\frac12$, with a constant that does not depend on $K$. The same holds for $\mathrm{ph}(\bar\zeta)=\mathrm{ph}(\zeta)$ on $S$. As $|\varpi/\zeta|\le C|T|\le CK$, $K^{-1}\mathrm{ph}'(\zeta)$ has level $\frac32$, and so has $K^{-1}\mathrm{ph}'(\bar\zeta)=-K^{-1}\zeta^2\mathrm{ph}'(\zeta)$. In the same way $\hat f_2$ has level $\frac12$ and $\hat f_2'$ level $\frac32$, as $H$ has level $\frac32$ (constants $C(K)$).

*Boundary rows.* By Lemma 4.2 and (9.3), and since $b=0$ on $S$ for the variation: in rows 8, 10 (required $\frac12$) there occur only $\alpha,u,\mathrm{ph}$ and $\hat f_2$, all of level $\frac12$. In rows 7, 9, 11, 12 (required $\frac32$) there occur $\alpha,u,\kappa,X,H,d\tau,\mathrm{ph},\mathrm{ph}',\hat f_2,\hat f_2'$, and in rows 9, 11 also $\partial_r\alpha,\partial_ru$ and $\partial_rb$, all of level $\le\frac32$. Row 6 (required $\frac32$) contains $e^2H\partial_r\chi_\Xi$, row 13 (required $\frac52$) contains $\mu X$. QED

### 10.2 Splitting into low and high modes

Let $\mathsf q$ be smooth on $[0,\infty)$, $1$ on $[0,1]$, $0$ on $[2,\infty)$. For $g\in\mathcal Y$ let $g^L$ have the Laurent coefficients $\mathsf q(|m|/N)g_m$ (in $w$ at fixed $\rho$), and $g^H=g-g^L$. So $g^H$ has only powers $|m|>N$ and $g^L$ only $|m|<2N$.

**Lemma 10.3.** Let $\varepsilon_1\le c_\ast/(C_1N)$. (a) $\lVert g^H\rVert_{\mathcal Y}\le C\lVert g\rVert_{\mathcal Y}$ with $C$ independent of $N,K$. (b) For $0<\delta\le\frac12$, $\mathsf n[(g_i^H)^+](\delta)\le C(\delta)\mathrm e^{-c(\delta)N}\mathsf n[g_i](\delta/2)$, and the same for $\mathsf w$.

*Proof.* By Lemma 8.1 it is enough to consider one-sided $g$.

(a) $g^L(\rho,T)=\int_{-\pi}^\pi k_N(x)g(\rho,lT\mathrm e^{ix})dx$ with $l=\mathrm e^{-1/N}$, where $k_N$ has the Fourier coefficients $\mathsf q_1(m/N)$ (up to $2\pi$), $\mathsf q_1\in C_c^\infty(\mathbb R)$, $\mathsf q_1(x)=\mathsf q(x)\mathrm e^x$ for $x\ge0$. By Poisson's formula $k_N$ is the periodisation of $N\hat{\mathsf q}_1(Nx)$, so its $L^1$ norm is bounded independently of $N$. Since $1-l\ge\frac1{2N}\ge C_3\varepsilon_1\pi$ for small $c_\ast$, $\mathrm{Lev}(\rho,lT\mathrm e^{ix})\ge\mathrm{Lev}(\rho,T)$ by Lemma 7.2(b). The curve $\gamma$ in $\mathsf n$ is kept.

(b) $(g^H)^+(\rho,T)=\int k'(x)g^+(\rho,\mathrm e^{\delta'}T\mathrm e^{ix})dx$, $\delta'=c'\delta$, where $k'$ has the coefficients $(1-\mathsf q(m/N))\mathrm e^{-\delta'm}$, so $|k'|\le\sum_{m>N}\mathrm e^{-\delta'm}\le C(\delta)\mathrm e^{-\delta'N}$. The point $(\rho,\mathrm e^{\delta'}T\mathrm e^{ix})$, $|x|\le\pi$: by (7.7) $|\Sigma|$ changes by a factor $\le\mathrm e^{2\delta'+\pi\varepsilon_1}$ and the offset by $\le C\varepsilon_1$. So the level drops by at most $C\delta'+CC_1\varepsilon_1$. The first term is $\le\frac\delta4$ if $c'$ is small. The second is $\le Cc_\ast/N\le\frac\delta4$ if $N\ge C/\delta$. For smaller $N$ the claim follows from (a) by enlarging $C(\delta)$. QED

### 10.3 High modes: an explicit approximate inverse

Let $g=g^H$, $N\ge2$. Integrals $\int_0^1\dots d\rho$ are taken at fixed $T$ along offset $0$. Put $\chi_c(T):=\chi_\Xi(\rho_c(T),T)$, $\chi_\ast:=AG(\rho_\ast)$, $W_0(T):=\rho_c^{3/2}g_c(T)$ with $g_c$ from (8.6). $W_0,\chi_c,\chi_\ast$ are bounded and bounded away from $0$, and $|\chi_c-\chi_\ast|\le C\varepsilon_1$. Put
$$\begin{aligned}
v_1&:=\tfrac12\big(g_{13}^+-2T\partial_Tg_6^+\big),\qquad v_2:=\tfrac12\big(g_9^+-2T\partial_Tg_8^+\big),\qquad D_1:=4v_1-\int_0^1\rho^{3/2}g_1^+d\rho,\\
D_2&:=4v_2-\int_0^1\rho^{3/2}g_2^+d\rho-12\lambda\,\mathsf Q\Big[g_6^++(\rho_\ast-1)v_1+\tfrac14\int_0^1(\rho-\rho_\ast)\rho^{3/2}g_1^+d\rho\Big].
\end{aligned}\tag{10.3}$$
Define in this order:

1. $b=b^{\mathrm s}$, $b^+=JI_4g_3^+$ (so $b=0$ on $S$), and $\mathrm{ph}$ from $\partial_rb$.
2. $\kappa=\kappa^{\mathrm s}$, $\kappa^+=\frac12JI_2g_4^++(\mathrm{Re\,ph}'+g_7)^+(\rho^2T)$.
3. The laws:
$$E:=\mathcal A^{-1}\Big[\frac{D_2}{12W_0\chi_c}\circ\Sigma^{-1}\Big]_{\ge0},\quad dL:=xE;\qquad dB':=\mathcal A^{-1}\Big[\frac{D_1}{W_0}\circ\Sigma^{-1}\Big]_{\ge0}+\lambda\chi_\ast(xE'+2E),\quad dB(0)=0.\tag{10.4}$$
4. $\chi=\chi^{\mathrm s}$, $\chi^+=JI_5S_1+g_6^+(\rho^2T)$, $S_1:=g_1^++[P_1]^+$.
5. $\alpha=\alpha^{\mathrm s}$, $\alpha^+=JI_5S_2+g_8^+(\rho^2T)$, $S_2:=g_2^++12\lambda\chi^++12[\chi_\Xi E(s)]^+$.
6. $u=u^{\mathrm s}$, $u^+=JI_3S_5+(z\,\mathrm{ph}+g_{10})^+(\rho^2T)$, $S_5:=g_5^++[6\kappa+12dB(s)+12\lambda^2Ay\chi-r\partial_rb]^+$.
7. $H:=\frac13(g_{11}+\mathrm{ph}^\dagger-\partial_ru)$ on $S$. $d\tau:=$ the value of $g_{12}+2u+2H$ at $w=1$. $X:=(d\tau-2u-2H-g_{12})/(2yX_0)$.

In step 7 the numerator of $X$ is symmetric and vanishes at $w=1$, so $X$ is holomorphic (Lemma 8.3(d)). All steps are linear and commute with complex conjugation. Call the result $Q_Hg$.

*Where (10.3) comes from.* On $S$, $(\partial_r\chi)^+=(V+\bar V)_{\chi^+}=2V_{\chi^+}+2T\partial_T\chi^+$. So row 13 asks for $V_{\chi^+}(1,T)=v_1$, that is $\int_0^1\rho^{3/2}S_1d\rho=4v_1$ by (8.3), hence $\int_0^1\rho^{3/2}[P_1]^+d\rho=D_1$. In the same way row 9 asks for $\int_0^1\rho^{3/2}S_2d\rho=4v_2$, and (8.3) expresses $\int\rho^{3/2}\chi^+$ by the data. Lemma 8.5 turns the integrals of $P_1$ and $\chi_\Xi E(s)$ into $\mathcal A$ at the point $\Sigma(T)$, and (10.4) solves the resulting equations.

**Proposition 10.4.** $\lVert Q_Hg^H\rVert_{\mathcal X}\le C\lVert g\rVert_{\mathcal Y}$, and for every $\delta\in(0,\frac12]$
$$\lVert P^{\mathrm{pr}}_\Xi Q_Hg^H-g^H\rVert_{\mathcal Y}\le\big(C\delta^{1/2}+C(\delta)\mathrm e^{-c(\delta)N}+C(K^{-1}+\varepsilon_1)\big)\lVert g\rVert_{\mathcal Y}.\tag{10.5}$$
$C$ does not depend on $N,K,\delta$.

*Proof.* **Bounds.** By Lemma 10.3(a) $\lVert g^H\rVert_{\mathcal Y}$ may be replaced by $\lVert g\rVert_{\mathcal Y}$. The bound of $F^{\mathrm s}$ follows from that of $F^+$ by Lemma 8.1(c), that of $F^+$ from that of $F$ by Lemma 8.1(b). All constants below are independent of $N$ and $K$.

*Steps 1, 2.* By Lemma 8.4 $V_b,\bar V_b$ have level $\frac32$ and $b$ has level $\frac12$. By the estimate of $\mathrm{ph}$ in the proof of Lemma 10.2, $K^{-1/2}\mathrm{ph}$ has level $\frac12$ and $K^{-1}\mathrm{ph}'(\zeta)$, $K^{-1}\mathrm{ph}'(\bar\zeta)$ have level $\frac32$. As $|z|,|\zeta|,|\bar\zeta|\le CK^{1/2}$ on $S$, $K^{-1}z\,\mathrm{ph}$ and $K^{-1}\bar\zeta\,\mathrm{ph}$ have level $\frac12$. So $K^{-1}\kappa$ has level $\frac32$ and $K^{-1}(V_\kappa,\bar V_\kappa)$ level $\frac52$, by Lemma 8.4(a)-(c).

*Step 3.* $v_1$ has level $\frac52$ (Lemma 8.3(b) for $T\partial_Tg_6^+$). The integrals along offset $0$ have all points at level $d(T)$ (Lemma 7.2(c)). Their part in $\varrho\ge\rho_a$ is bounded by $\mathsf n$, and their part in $\varrho\le\rho_a$ by the second term of $\mathsf n$, since $\int_0a^{3/2-1/4}da$ converges. So $D_1$ has level $\frac52$. $v_2$ has level $\frac32$, $\mathsf Q$ turns level $\frac52$ into $\frac32$, so $D_2$ has level $\frac32$. By (8.7), (8.5) $E$ has level $2$. So $xE'$ and $dL'=E+xE'$ have level $3$, and $\mathcal A^{-1}$ of a function of level $\frac52$ has level $3$. So $dB'$ has level $3$. $|dB(x)|\le|x|\int_0^1|dB'(vx)|dv$ with $|x|\le K$ and $1-|vx|/(\sigma K)\ge\min(\frac12,t+\frac12(1-v))$, so $K^{-1}dB$ has level $2$ by Lemma 8.2(i).

*Step 4.* $|\chi_\Xi|\le C$. So $\mathsf n[P_1]$ has level $\frac52$ (Lemma 8.3(c)), and so has $S_1$. By Lemma 8.4, $V_\chi,\bar V_\chi$ have level $\frac52$ and $\chi$ has level $\frac32$; the part $g_6^+(\rho^2T)$ is covered by Lemma 8.4(c).

*Step 5.* $\chi_\Xi E(s)$ has level $\frac32$ in $\mathsf n$. So $V_\alpha,\bar V_\alpha$ have level $\frac32$ and $\alpha$ has level $\frac12$.

*Step 6.* $|y|\le CK$. So $K^{-1}(\kappa,dB(s),y\chi,r\partial_rb)$ have level $\frac32$ in $\mathsf n$, $K^{-1}(V_u,\bar V_u)$ has level $\frac32$ and $K^{-1}u$ level $\frac12$.

*Step 7.* $r\partial_r(\bar\zeta\mathrm{ph})=\bar\zeta\mathrm{ph}+\mathrm{ph}'$ on $S$, so $K^{-1}(\mathrm{ph}^\dagger,\partial_ru,H)$ have level $\frac32$. $K^{-1}|d\tau|\le C\lVert g\rVert_{\mathcal Y}$ by Lemma 8.1(a) on $S$. $|y|\ge cK$ for $|T|\ge R_2$ on $S$, so $X$ has level $\frac32$ without a factor $K$.

**Interior data.** Each estimate above bounds a quantity at level $t$ by the preceding quantities at levels $\ge ct$. There are finitely many steps. So there is a fixed $c_5>0$ such that at levels $\ge\delta$ all components of $Q_Hg^H$ (with their weights $K^{-1}$), the functions in (10.4) and their first derivatives are bounded by $C(\delta)$ times the profiles of $(g^H)^+$ at the level $c_5\delta$. By Lemma 10.3(b) this is at most
$$\mathrm{Del}:=C(\delta)\mathrm e^{-c(\delta)N}\lVert g\rVert_{\mathcal Y}.\tag{10.6}$$
Below, profiles are also needed at levels that are fixed numbers $c$, as in (8.6). Profiles do not increase with the level, so for $\delta\le c$ the bound $\mathrm{Del}$ holds there too. For $\delta>c$ use (10.6) with $\min(\delta,c)$ in place of $\delta$. This only enlarges $C(\delta)$ and lowers $c(\delta)$, by amounts that do not depend on $N$ and $K$. In this sense $h(c)\le\mathrm{Del}$ and $h(\delta)\le\mathrm{Del}$ in rows 13 and 9.
In particular $\mathsf f[f](\frac12)\le\mathrm{Del}$ for $f=E,xE',dB',K^{-1}dB$. By the last claim of Lemma 8.3(c), $|f(s)|\le\mathrm{Del}$ in the whole core and for all $\varrho\le\rho_a$, $|w|\ge1$, *also at small level*.

**Rows 3, 4.** By Lemma 8.4(d) the residual of row 3 is $\mathrm{Gr}$, which is $\le\frac CK\lVert g\rVert_{\mathcal Y}$ in $\mathcal Y$. Row 4 has residual $0$.

**Rows 6, 8, 7, 10, 11, 12.** On $S$, $J(\cdot)=0$ and $F=g'+g'^\ast$ for $F^+=J(\cdot)+g'(\rho^2T)$. $g^H$ has no zeroth coefficient, so rows 6, 8 have residual $0$. The same holds for rows 7, 10 if $\mathrm{Re\,ph}'$ and $z\,\mathrm{ph}$ have no zeroth coefficient. On $S$, $\mathrm{ph}$ is real, even in $\varpi$ and odd in $z$, so $\mathrm{ph}=\sum_{k\text{ odd}>0}c_k(\zeta^k+\zeta^{-k})$. The zeroth coefficient of $\mathrm{Re\,ph}'$ and that of $z\,\mathrm{ph}$ is $c_1$ in both cases. $\partial_rb$ has only powers $|m|>N$ of $w=\zeta^{-2}$. So $\varpi\partial_rb=-\partial_\theta\mathrm{ph}$ has only powers $\zeta^{\pm k}$ with $k\ge2N+1$, and $c_1=0$. Rows 11, 12 hold by step 7.

**Row 2.** $S_2+S_2^\ast=g_2+12\lambda\chi+12\chi_\Xi E(s)-12[\chi_\Xi E(s)]_0$, so the residual is $\mathrm{Gr}-12[\chi_\Xi E(s)]_0$. The first part is $O(K^{-1})\lVert g\rVert_{\mathcal Y}$. $[\cdot]_0$ is a mean over $|\hat T'|=R_2$ at fixed $\rho$, so the second is $\le C\,\mathrm{Del}$.

**Row 5.** The residual is $\mathrm{Gr}-12[dB(s)]_0-12\lambda^2A[y\chi]_0$; $\kappa$ and $r\partial_rb$ have no zeroth coefficient. The first two parts are as in row 2, with the weight $K^{-1}$. By (7.4), $[y\chi]_0=-\frac12\chi_1(\rho)$, where $\chi_1$ is the coefficient of $T$ in $\chi^+$. As $g^H$ has no power $T^1$, only $[P_1]^+$ contributes to $\chi_1$. Its first coefficient is $\le C\mathrm{cen}R_2^{-1}\mathrm{Del}$ by Cauchy's formula on $|\hat T'|=2R_2$, where $|P_1|\le C\,\mathrm{Del}$. $I_5$ and $J$ act on it by the scalar kernels in (8.2) with $m=1$: $|(I_5\cdot)_1|\le C\varrho\,\mathrm{cen}R_2^{-1}\mathrm{Del}$ and $|(J\cdot)_1|\le C\varrho^2(1+|\ln\varrho|)R_2^{-1}\mathrm{Del}$. So $|\chi_1|\le C\,\mathrm{Del}$.

**Row 1.** The residual is $\mathrm{Gr}+\lambda^2\chi-[P_1]_0$. The first and last parts are as before. By Lemma 8.2(v)
$$\lVert\mathsf n[\lambda^2\chi]\rVert_{5/2}\le C\delta\lVert\mathsf m\chi\rVert_{3/2}+C\mathsf m[\chi](\delta)\le C\delta\lVert g\rVert_{\mathcal Y}+C\,\mathrm{Del}.$$

**Row 13.** $(\partial_r\chi)^+-g_{13}^+=2\big(V_{\chi^+}(1,T)-v_1\big)=:2r_1(T)$, and by (8.3)
$$4r_1=\int_0^1\rho^{3/2}[P_1]^+d\rho-D_1 .$$
For $|\Sigma(T)|\le K/4$, $d(T)\ge1-\frac1{4\sigma}\ge\frac23$ and $|r_1|\le C\,\mathrm{Del}$. Let $|\Sigma(T)|\ge K/4$. The part $\varrho\le\rho_a$ of the integral is $\le C\,\mathrm{Del}$, by the remark after (10.6) and the proof of Lemma 8.1(b), which bounds $F^+$ by $F$ at the same $\rho$. For $\varrho\ge\rho_a$ replace $[P_1]^+$ by $P_1$. This costs the powers $T^m$, $m\le0$, that is a Cauchy integral over $|\hat T'|=\frac12R_2$, which is $O(\mathrm{Del})$. Lemma 8.5 with $f=dB'$, $\Upsilon=c\rho^{3/2}$ and with $f=xE'+2E$, $\Upsilon=c\rho^{3/2}\chi_\Xi$, then (10.4) and (8.7), give
$$\int_{\gamma_T}\rho^{3/2}P_1d\rho=W_0\big[\mathcal AdB'-\lambda\chi_c\mathcal A(xE'+2E)\big](\Sigma(T))+\mathrm{Err}=D_1+\lambda W_0(\chi_\ast-\chi_c)\mathcal A(xE'+2E)(\Sigma(T))+\mathrm{Err}+O(\mathrm{Del}).$$
By (8.5) the second term is $O(\varepsilon_1)\lVert g\rVert_{\mathcal Y}$ at level $\frac52$. With $h=\mathsf f[dB']+\mathsf f[xE']+\mathsf f[E]$, which has level $3$, (8.6) and Lemma 8.2(iii), (v) give
$$\lVert\mathrm{Err}\rVert_{5/2}\le C\lVert h\rVert_{7/2}+Ch(c)\le C\delta^{1/2}\lVert h\rVert_3+Ch(\delta)\le C\delta^{1/2}\lVert g\rVert_{\mathcal Y}+C\,\mathrm{Del}.$$

**Row 9.** In the same way $(\partial_r\alpha)^+-g_9^+=2(V_{\alpha^+}(1,T)-v_2)=:2r_2$, $4r_2=\int\rho^{3/2}S_2d\rho-4v_2$. By (8.3), $V_{\chi^+}(1,\cdot)=v_1+r_1=\frac14\int\rho^{3/2}S_1d\rho$, and with $\rho-1=(\rho_\ast-1)+(\rho-\rho_\ast)$
$$\int_0^1\rho^{3/2}\chi^+d\rho=\mathsf Q\Big[g_6^++\tfrac14\int(\rho-1)\rho^{3/2}S_1d\rho\Big]=\mathsf Q\Big[g_6^++(\rho_\ast-1)v_1+\tfrac14\int(\rho-\rho_\ast)\rho^{3/2}g_1^+d\rho+\mathcal E\Big],$$
$$\mathcal E:=(\rho_\ast-1)r_1+\tfrac14\int_0^1(\rho-\rho_\ast)\rho^{3/2}[P_1]^+d\rho .$$
$r_1$ was just estimated at level $\frac52$. In the last integral use Lemma 8.5 with weights that contain the factor $\rho-\rho_\ast$, which is $O(\varepsilon_1)$ at $\rho_c$: the integral is $O(\varepsilon_1)\mathcal A(\dots)(\Sigma(T))+\mathrm{Err}+O(\mathrm{Del})$, and $O(\mathrm{Del})$ for $|\Sigma(T)|\le K/4$. So $\mathcal E$ at level $\frac52$, and $\mathsf Q[\mathcal E]$ at level $\frac32$, are bounded as in (10.5). Inserting (10.3),
$$4r_2=12\lambda\mathsf Q[\mathcal E]+12\int_0^1\rho^{3/2}[\chi_\Xi E(s)]^+d\rho-D_2 .$$
By Lemma 8.5 with $f=E$, $\Upsilon=c\rho^{3/2}\chi_\Xi$ (and the parts $\varrho\le\rho_a$, $m\le0$ as in row 13) the integral is $W_0\chi_c(\mathcal AE)(\Sigma(T))+\mathrm{Err}+O(\mathrm{Del})$, and $12W_0\chi_c(\mathcal AE)(\Sigma(T))=D_2+O(\mathrm{Del})$ by (10.4), (8.7). Here $\lVert\mathrm{Err}\rVert_{3/2}\le C\lVert\mathsf fE\rVert_{5/2}+C\mathsf f[E](c)\le C\delta^{1/2}\lVert\mathsf fE\rVert_2+C\,\mathrm{Del}$. QED

### 10.4 Low modes

**Lemma 10.5.** For $g\in\mathcal Y$ the equation $P^0\mathfrak v=g^L$ has a solution $\mathfrak v=G_0g^L$ that is linear in $g$, has only finitely many powers of $w$, polynomials $E,dB$ of degree $\le C(N)$, is real for real $g$, and satisfies $\lVert G_0g^L\rVert_{\mathcal X}\le C(N,K)\lVert g\rVert_{\mathcal Y}$.

*Proof.* **The data.** The coefficients $g_{i,m}(\rho)$, $|m|<2N$, $i\le5$, are holomorphic on $\mathcal Z:=\lbrace\rho\ne0:\mathrm{Lev}_0(\rho)>0\rbrace$. By Cauchy's formula on $|\hat T|=2R_2$, on which $|w|\ge1$, $|g_{i,m}(\rho)|$ is at most a mean of $|g_i(\rho,\cdot)|$ over this circle. So the integrals of $|g_{i,m}|$ along admissible curves with $\mathrm{Lev}_0\ge t$ are $\le C\mathsf n[g_i](t)$, and $\mathrm{cen}^{1/4}|g_{i,m}|\le C\mathsf n[g_i](t)$ where $\varrho\le\rho_a$, $\mathrm{Lev}_0\ge t$. The functions $w^m+w^{-m}$, $0\le m<2N$, are combinations of the zonal harmonics $Z_l$ of $\mathbb R^n$ with even $l<4N$. So at real points $g_i^L\in\mathcal Q$ (Section 6; $\rho^{-1/4}=r^{-1/2}$), and $g_i^L|_S$, $i\ge6$, is a finite even cosine polynomial.

**Solution at real points.** The order of steps is as follows.

(1) $b$ from row 3 with $b=0$ on $S$ (Lemma 6.1, $n=4$), $\mathrm{ph}$ from (4.7).

(2) $\kappa$ from rows 4, 7 (Lemma 6.1, $n=2$).

(3) With $L_\ast=dL$, $B_\ast=dB$ one has $P_1=B_\ast'(s_0)-\lambda y^{-1}(sL_\ast)'(s_0)$ at $\Xi_0$. So rows 1, 2, 6, 13, 8, 9 are exactly problem (6.1) with $q_1=g_1$, $q_2=g_2$, $d_0=g_6$, $d_1=g_{13}$, $d_2=g_8$, $d_3=g_9$, and Lemma 6.2 gives $\chi,\alpha,dL,dB$. The value $d_0=g_6\ne0$ is allowed there.

(4) $u$ from rows 5, 10 (Lemma 6.1, $n=3$); $y$ and $s_0$ are polynomials in $y$ with coefficients entire in $\rho$, so all sources are finite sums of harmonics.

(5) $H,d\tau,X$ as in step 7 of 10.3.
Everything is linear in $g$ and bounded at real points by $C(N,K)\lVert g\rVert_{\mathcal Y}$, by variation of constants.

**Bounds at complex points.** Let $f(\rho)$ be the coefficient of $Z_l$ in one of the fields and $q(\rho)$ that of its source, including the terms with fields found before. With $D=\rho\,d/d\rho$ ($r\partial_r=2D$) the equation is
$$4D^2f+2(n-2)Df-l(l+n-2)f+\Lambda_1\rho f=\rho q,\qquad\Lambda_1\in\lbrace0,\lambda^2\rbrace.\tag{10.7}$$
This is a linear equation with holomorphic coefficients in $\ln\rho$, so $f$ continues holomorphically along every path in $\mathcal Z$, and $\mathcal Z$ is simply connected in $\ln\rho$ with $|\arg\rho|<1/C_1$.

*Near $\rho=0$ on the real axis.* The exponents of (10.7) are $l/2$ and $-(l+n-2)/2$. For the bounded solution only $l/2$ occurs, which is $0$ or $\ge1$. The source $\rho q$ is $O(\varrho^{3/4})$, and $\frac34$ is not an exponent. So at real points $|Df|\le C\mathrm{cen}^{3/4}$, and $|f|\le C\mathrm{cen}^{3/4}$ if $l\ge2$, $|f-f(0)|\le C\mathrm{cen}^{3/4}$ if $l=0$, times the profile of $q$ at level $\frac{11}{12}$ and the norm of the data.

*From real to complex points.* Let $\rho\in\mathcal Z$, $t=\mathrm{Lev}_0(\rho)$, $\phi=\arg\rho$. Join $\rho$ to the real point $\varrho\,\mathrm e^{-1}$ by $\rho'(x)=\varrho\,\mathrm e^{-x}\mathrm e^{i\phi(1-x)}$, $0\le x\le1$. As $|\phi|\le1/C_1$, the part in $|\rho'|\ge\rho_a$ is an admissible curve. If $t<\frac12$, then $C_1|\phi|+C_1(\varrho-1)_+=1-\frac1{16\sigma}-t\ge\frac5{12}$, so one of the two terms is $\ge\frac5{24}$. The first is multiplied by $1-x$ along the path. The second becomes $C_1(\varrho\mathrm e^{-x}-1)_+$ and decreases at a rate $\ge C_1\ge1$ until it is $0$. Hence
$$\mathrm{Lev}_0(\rho'(x))\ge\min\big(\tfrac12,t+cx\big),\qquad c=\tfrac5{24}.\tag{10.8}$$
(10.7) is a linear system for $(f,Df)$, for $l=0$ for $(f-f(0),Df)$ with the additional source $-\Lambda_1\rho f(0)$, with bounded coefficients in the variable $\ln\rho'$ and with source $O(\rho'q)$. The integral of $|\rho'q|$ along the curve with respect to $|d\ln\rho'|$ is $\le C\mathrm{cen}^{3/4}\mathsf n[q](t)$. Gronwall's inequality bounds $\mathrm{cen}^{-3/4}|Df|$, and $\mathrm{cen}^{-3/4}|f|$ for $l\ge2$, at level $t$ by $C(N,K)$ times the profile $\mathsf n$ of the source at level $t$. Then $f(\rho)=f(\rho'(1))-\int Df\,d\ln\rho'$ along the curve, (10.8) and Lemma 8.2(i) give for $f$ itself a level that is lower by one. This is the step that gives $\chi,\alpha,b,u,\kappa$ one level less than their derivatives.

*Conclusion.* A finite sum $F=\sum f_lZ_l$ is, for $|\hat T|\ge R_2$, bounded by $C(N,K)\max_l|f_l(\rho)|$, and $\mathrm{Lev}_0(\rho)\ge\mathrm{Lev}(\rho,T)$ by (7.10). $V_F,\bar V_F$ are $\rho\partial_\rho|_wF\mp w\partial_wF$, and $w\partial_w$ kills the term $l=0$. So the fields have the levels that $\mathcal X$ requires: from data of level $\frac52$, $\chi$ and $\kappa$ have level $\frac32$ and their derivatives $\frac52$; from data of level $\frac32$, $\alpha,b,u$ have level $\frac12$ and their derivatives $\frac32$. The sources $\kappa,y\chi,r\partial_rb,\chi$ of the later equations have the level $\frac32$ found before, and terms with $E,dB$ are bounded. On $S$ everything is a Laurent polynomial in $T$ with coefficients bounded by $C(N,K)\lVert g\rVert_{\mathcal Y}$. QED

### 10.5 Proof of Theorem 10.1

Let $Qg:=G_0g^L+Q_Hg^H$. Then
$$P_\Xi Qg-g=(P_\Xi-P^{\mathrm{pr}}_\Xi)Qg+(P^{\mathrm{pr}}_\Xi-P^0)G_0g^L+(P^{\mathrm{pr}}_\Xi Q_Hg^H-g^H).$$
The first term is $\le C(N,K)(\mu+|\Xi-\Xi_0|_\sigma)\lVert g\rVert_{\mathcal Y}$ by Lemma 10.2. $P^{\mathrm{pr}}_\Xi-P^0$ consists of the differences of $P_1$, $\chi_\Xi E(s)$, $dB(s)$ between $\Xi$ and $\Xi_0$, with polynomials $E,dB$, so the second term is $\le C(N,K)|\Xi-\Xi_0|_\sigma\lVert g\rVert_{\mathcal Y}$. The third is (10.5).

*Order of the constants.* Given $j$, the numbers $a_0,\rho_a,C_1,C_3,c_\ast,C_2$ are fixed. Choose, in this order:

1. $\delta$ with $C\delta^{1/2}\le\frac18$;
2. $N\ge2$ with $C(\delta)\mathrm e^{-c(\delta)N}\le\frac18$;
3. $K$ with $C/K\le\frac1{16}$, $\rho_aR_2\ge4$ and $C_2/K\le c_\ast/(2C_1N)$;
4. $r_0$ and $\mu_0$ so small that all remaining terms, including the part $C_2r_0$ of $\varepsilon_1$, add up to at most $\frac18$, and $C_2r_0\le c_\ast/(2C_1N)$.

None of these choices depends on $\sigma\in[\frac34,1]$ or on the state. Then $\lVert P_\Xi Q-1\rVert_{\mathcal Y\to\mathcal Y}\le\frac12$ and $R_\Xi:=Q(P_\Xi Q)^{-1}$, by the Neumann series in the complete space $\mathcal Y$. QED

The order is possible because $C$ in front of $\delta^{1/2}$ in (10.5) does not depend on $N$ and $K$. This is the reason for the weights $K^{-1}$ in the norms. From now on $N,K,r_0$ are fixed and $C$ may depend on them. All bounds are uniform in $\mu\in[0,\mu_0]$.

## 11. Newton iteration. Existence

Levels, domains and norms now carry the state as an index: $d_{\Xi,\sigma}$, $\mathrm{Lev}_{\Xi,\sigma}$, $\Omega_{\Xi,\sigma}$.

**Lemma 11.1.** (a) If $\sigma'<\sigma$ then $\mathrm{Lev}_{\Xi,\sigma'}\le\mathrm{Lev}_{\Xi,\sigma}-\frac1{16}(\sigma-\sigma')$, and the same for $d$.

(b) There is $c_7>0$ with the following property. Let $\Xi$ be real and admissible at $\sigma$, $\sigma-\sigma'=\delta'>0$, $k':=\delta'/64$. Let $d\Xi$ be a real variation defined where $\mathrm{Lev}_{\Xi,\sigma}>k'$ ($dL,dB$ on $|x|<\sigma K(1-k')$), with all quantities of the state norm bounded there by $\varepsilon'\le c_7k'$, and let $\Xi'=\Xi+d\Xi$ satisfy $|\Xi'-\Xi_0|\le r_0$ in the state norm taken over this set. Then $\Xi'$ is admissible at $\sigma'$, and $\lbrace\mathrm{Lev}_{\Xi',\sigma'}>0\rbrace$ is contained in $\lbrace\mathrm{Lev}_{\Xi,\sigma}>3k'\rbrace$.

*Proof.* (a) $1/\sigma'-1/\sigma\ge\sigma-\sigma'$, $\max(|\Sigma|/K,\frac1{16})\ge\frac1{16}$, and the offset does not depend on $\sigma$.

(b) *The new critical curve.* Let $\mathcal T'$ be the set of $T\in\mathcal T_\sigma$, $|T|>\frac12R_2$, with $d_{\Xi,\sigma}(T)>2k'$. By Lemma 7.2(a), for $T\in\mathcal T'$ the points with $|\ln(\rho/\rho_c(T))|\le c'k'$ have level $>k'$. On this disc $s'=s+y\,d\chi$, and $y\,d\chi$ with its derivatives of order $\le3$ is bounded by $CK\varepsilon'$. On the other hand $|\rho\partial_\rho s|\ge c|\Sigma||\ln(\rho/\rho_c)|$ there, with $|\Sigma|\ge cK$. So if $c_7$ is small, Rouché's theorem gives exactly one zero $\rho_c'(T)$ of $\partial_\rho s'$ in the disc. It is holomorphic in $T$, $|\ln(\rho_c'/\rho_c)|\le C\varepsilon'$, and $\Sigma'(T):=s'(\rho_c'(T),T)$ satisfies $|\ln(\Sigma'/\Sigma)|\le C\varepsilon'$, with the same bounds for $T\partial_T$ of these logarithms. The points $(\rho_c'(T),T)$ lie in $\lbrace\mathrm{Lev}_{\Xi,\sigma}>k'\rbrace$, where the state norm of $\Xi'-\Xi_0$ is taken and is $\le r_0$. Moreover $|\ln(\rho_c'/\rho_\ast)|\le\varepsilon_1+C\varepsilon'\le a_1$. So the pointwise argument before (7.12) applies to $\Xi'$ and $\rho_c'$. It gives (7.7) for $\Xi'$ with the right side $C_2(K^{-1}+r_0)=\varepsilon_1$, the same $\varepsilon_1$ as before. This holds in every step of the iteration below, because the hypothesis $|\Xi'-\Xi_0|\le r_0$ refers to $\Xi_0$ and not to the previous state. Therefore $|d_{\Xi',\sigma'}-d_{\Xi,\sigma'}|\le C\varepsilon'\le k'$ and $|\mathrm{Lev}_{\Xi',\sigma'}-\mathrm{Lev}_{\Xi,\sigma'}|\le C\varepsilon'\le k'$ where both are defined.

*The new domain.* If $T\in\mathcal T'$ and $d_{\Xi',\sigma'}(T)>0$, then by (a) $d_{\Xi,\sigma}(T)\ge d_{\Xi,\sigma'}(T)+4k'\ge d_{\Xi',\sigma'}(T)+3k'>3k'$. So $\lbrace d_{\Xi',\sigma'}>0\rbrace$ is a relatively compact part of $\mathcal T'\cup\lbrace|T|\le R_2\rbrace$. Hence at its boundary $|\Sigma'|=\sigma'K$. It is star-shaped: if $T$ belongs to it and $0<l<1$, then $lT$ is in $\mathcal T'$ or in $|T|\le R_2$, since $d_{\Xi,\sigma}(lT)\ge d_{\Xi,\sigma}(T)$, and $|\Sigma'(lT)|\le l^{1-\varepsilon_1}|\Sigma'(T)|$. So (i) and (ii) of 7.3 hold. In the same way $\mathrm{Lev}_{\Xi',\sigma'}\le\mathrm{Lev}_{\Xi,\sigma'}+k'\le\mathrm{Lev}_{\Xi,\sigma}-3k'$, which is the last claim and implies (iii). QED

**Proof of Theorem 1.2, existence.** Let $\sigma_n=\frac34+2^{-n-2}$, $\delta_n=\sigma_n-\sigma_{n+1}=2^{-n-3}$, $k_n=\delta_n/64=2^{-n-9}$. We construct real states $\Xi_n$, admissible at $\sigma_n$, with $\mathcal F_6(\Xi_n)=0$ and $|\Xi_n-\Xi_0|_{\sigma_n}\le\frac12r_0$, starting with $\Xi_0$. Let
$$e_n:=\max\Big\lbrace\sup_{\Omega_{\Xi_n,\sigma_n}}\mathrm{cen}^{1/4}|\mathcal F_i(\Xi_n;\mu)|,\ i\le5;\ \sup_{d_{\Xi_n,\sigma_n}(T)>0}|\mathcal F_i(\Xi_n;\mu)|,\ i\ge6\Big\rbrace .$$
$\mathcal F(\Xi_0;0)=0$, the fields of $\Xi_0$ are polynomials in $y$ with coefficients entire in $\rho$, and $\mathcal F$ is holomorphic in $\mu$ (Lemmas 4.1, 4.2; the bounded set there depends on $K$, which is fixed). So $e_0\le C\mu$.

*One step.* Let $g=-\mathcal F(\Xi_n;\mu)$. Then $g_6=0$ and $\lVert g\rVert_{\mathcal Y}\le Ce_n$, since bounded functions have every level. Let $\mathfrak v=R_{\Xi_n}g$, $d\Xi_n$ the variation (10.1), $\Xi_{n+1}=\Xi_n+d\Xi_n$. By the definition of $\mathcal X$ and Lemma 8.3(b), where $\mathrm{Lev}_{\Xi_n,\sigma_n}>k_n$ all fields in $\mathfrak v$, $E,dL,dB,X,H$ and their derivatives of order $\le4$ are bounded by $Ck_n^{-q}e_n$. Counting the highest level, $3$, the derivatives, and two more factors $k_n^{-1}$ for the derivatives of the state of order $4$ and $5$ that occur in $\mathrm{Lie}_h\Xi_n$, $q=8$ is enough. Derivatives of fields carry the weight $\mathrm{cen}^{3/4}$: this is part of $\mathcal X$ for $V,\bar V$, and it passes to higher derivatives by Cauchy's formula, which is scale invariant at $\rho=0$. As $h(\bar\zeta)/\bar\zeta=H_0+2H^+(\rho^2T)$ and $d(\rho^2T)\ge\min(\frac12,\mathrm{Lev}(\rho,T))$ (Lemma 7.2(d)), the same bounds hold for $h(\bar\zeta)/\bar\zeta$, for $h(\zeta)/\zeta=(h(\bar\zeta)/\bar\zeta)^\ast$, for $h'$ and for $\mathrm{Lie}_h\Xi_n$. So
$$\text{the quantities of the state norm of }d\Xi_n\text{ are }\le Ck_n^{-8}e_n\text{ on }\lbrace\mathrm{Lev}_{\Xi_n,\sigma_n}>k_n\rbrace.\tag{11.1}$$
If the right side is $\le c_7k_n$ and the sum of these bounds up to $n$ is $\le\frac12r_0$, Lemma 11.1 applies: $\Xi_{n+1}$ is admissible at $\sigma_{n+1}$ and $\Omega_{\Xi_{n+1},\sigma_{n+1}}\subset\lbrace\mathrm{Lev}_{\Xi_n,\sigma_n}>3k_n\rbrace$. $\mathcal F_6(\Xi_{n+1})=0$, because $\mathcal F_6(\Xi)=\chi|_S$ is linear and the variation of $\chi$ on $S$ is $\chi+e^2H\partial_r\chi_{\Xi_n}$, component 6 of $P_{\Xi_n}\mathfrak v$, which is $g_6=0$. On the new domain
$$\mathcal F(\Xi_{n+1})=\mathcal F(\Xi_n)+D\mathcal F(\Xi_n)[d\Xi_n]+\mathrm{Rem}=E_{\Xi_n}[H]+\mathrm{Rem}.\tag{11.2}$$

*The term $E_{\Xi_n}[H]$.* It is bilinear in $(h/\zeta,h')$ and in ($\mathcal F(\Xi_n)$, first derivatives of $\mathcal F(\Xi_n)$), with coefficients that are bounded uniformly in $\mu$ (Lemma 9.1). First derivatives of $\mathcal F(\Xi_n)$ at level $>3k_n$ cost a factor $Ck_n^{-1}$. So it is $\le Ck_n^{-9}e_n^2$, in the weight $\mathrm{cen}^{1/4}$, because $\mathcal X_h=e^2\big(\frac{h(\zeta)}\zeta V+\frac{h(\bar\zeta)}{\bar\zeta}\bar V\big)$ is scale invariant.

*The remainder.* $\mathrm{Rem}$ is the second order Taylor remainder. By Lemmas 4.1 and 4.2, $\mathcal F$ is a holomorphic function of $\mu,\rho,w$, of the fields and their first derivatives, of $L,B,L',B'$ and their means composed with $s$, and on $S$ of $\mathrm{ph},\mathrm{ph}'$; the second derivatives occur only in the linear terms $\mathrm{Lap}_n$. For the compositions
$$(L+dL)(s+ds)-L(s)-dL(s)-L'(s)ds=[dL(s+ds)-dL(s)]+[L(s+ds)-L(s)-L'(s)ds].$$
By Lemma 7.2(e), $|s|\le\sigma_nK(1-3k_n)$ on the new domain, and $|ds|\le CKk_n^{-8}e_n$ is much smaller than $Kk_n$. So the segment from $s$ to $s+ds$ stays in $|x|<\sigma_nK(1-2k_n)$. Both brackets are at most $C$ times the product of two quantities of size $k_n^{-8}e_n$, times one factor $k_n^{-1}$ if a derivative of $dL$ or $L$ beyond the third is needed. The same holds for $B$ and for the derivatives. Products of two first derivatives of variations, divided by $\rho$, are $O(\mathrm{cen}^{1/2})$. So with $q'=17$
$$e_{n+1}\le C2^{q'n}e_n^2.\tag{11.3}$$
Put $C_8:=C2^{2q'}$ with the $C$ of (11.3), and $l_0:=C_8e_0$. By induction
$$e_n\le C_8^{-1}2^{-q'n}l_0^{2^n}:\qquad e_{n+1}\le C2^{q'n}C_8^{-2}2^{-2q'n}l_0^{2^{n+1}}=2^{-2q'}C_8^{-1}2^{-q'n}l_0^{2^{n+1}}\le C_8^{-1}2^{-q'(n+1)}l_0^{2^{n+1}}.$$
For small $\mu$, $l_0\le C\mu<\frac12$. Then $k_n^{-9}e_n\le C2^{9n}2^{-17n}l_0$ is as small as needed for all $n$, so the condition for (11.1) holds for all $n$, and the sum of the right sides of (11.1) over $n$ is $\le C\mu\le\frac12r_0$.

*Limit.* The critical data $\rho_c,\Sigma$ of $\Xi_n$ differ from those of $\Xi_0$ by $C\mu$. So $\mathrm{Lev}_{\Xi_n,\sigma_n}\ge\mathrm{Lev}_{\Xi_n,3/4}\ge\mathrm{Lev}_{\Xi_0,3/4}-C\mu$. For small $\mu$ all $\Xi_n$ are defined where $\mathrm{Lev}_{\Xi_0,3/4}>\frac1{10}$, on $|x|<\frac34K$ and where $d_{\Xi_0,3/4}(T)>\frac1{10}$. These sets contain a neighbourhood of all real points $0<\rho\le1$, $|w|=1$, whose level is $\ge\frac{11}{12}$. There the $\Xi_n$ converge, with derivatives of order $\le3$, to a real state $\Xi$ with $\mathcal F(\Xi;\mu)=0$ at distance $\le C\mu$ from $\Xi_0$. QED

## 12. Regularity

**End of the proof of Theorem 1.2.** For $0<\rho\le1$ the fields are holomorphic in $(\rho,w)$ near $|w|=1$ and symmetric under $w\to1/w$. So they are real analytic functions of $\rho$ and $w+1/w=2-4y/\rho$, that is of $(\rho,y)$, up to $S$ and up to the axis. It remains to consider $r=0$.

*Behaviour at $r=0$.* At real points near $r=0$ the state norm gives $|V_F|+|\bar V_F|\le C\rho^{3/4}=Cr^{3/2}$ for each field $F$, and the same bound for the derivatives of $V_F,\bar V_F$ by $r\partial_r,\partial_\theta$. So $|\nabla F|\le Cr^{1/2}$ and $|\nabla^2F|\le Cr^{-1/2}$. Hence $F$ is of class $C^{1,1/2}$ near $0$ with $\nabla F=0$ at $0$: for two points $x,x'$ with $|x-x'|\le\frac12|x|$ use the mean value theorem, otherwise $|\nabla F(x)|+|\nabla F(x')|\le C|x-x'|^{1/2}$.

*The equations across $r=0$.* Regard $\chi,\alpha$ as functions on the ball of $\mathbb R^5$, $b$ on $\mathbb R^4$, $u$ on $\mathbb R^3$, $\kappa$ on $\mathbb R^2$, by the lift $\hat F(x',z)=F(|x'|,z)$, $x'\in\mathbb R^{n-1}$; for $n=2$ this is the even extension in $\varpi$. They solve their equations in the sense of distributions across the point $r=0$, since the flux of $\nabla F$ through a sphere of radius $\epsilon$ is $O(\epsilon^{n-1+1/2})\to0$. By Lemma 4.1 the lower order terms are smooth functions of $\rho,y$, of the fields, of the expressions $\nabla f\cdot\nabla g,f^\flat,yf^\flat,r\partial_rf$, and of smooth functions of $s$.

**Lift lemma.** Let $n\ge3$, let $F(\varpi,z)$ be even in $\varpi$ on a disc about $0$, and let $k\ge0$ be an integer. $F$ is of class $C^{k,1/2}$ near $0$ on the disc if and only if $\hat F$ is of class $C^{k,1/2}$ near $0$ in $\mathbb R^n$. If $k\ge2$, then $F^\flat$ is of class $C^{k-2,1/2}$.

*Proof.* Restriction to the plane $x'=(\varpi,0,\dots,0)$ gives one direction. For the other direction use induction on $k$. For $k=0$ use $||x'|-|x''||\le|x'-x''|$. For $k=1$, $\partial_{x'_i}\hat F=\frac{x'_i}{|x'|}F_\varpi(|x'|,z)$, where $F_\varpi$ is odd in $\varpi$, so it vanishes at $\varpi=0$, and is of class $C^{0,1/2}$; such a product is of class $C^{0,1/2}$. Let $k\ge2$. As $F_\varpi$ is odd, $F^\flat=\int_0^1F_{\varpi\varpi}(t\varpi,z)dt$, which is even and of class $C^{k-2,1/2}$. Off the axis $\Delta\hat F$ is, in the classical sense, the lift of $F_{\varpi\varpi}+(n-2)F^\flat+F_{zz}$. This function is even and of class $C^{k-2,1/2}$, so by induction its lift is of class $C^{k-2,1/2}$. The equation holds in the weak sense across the axis as well: $\hat F$ is of class $C^1$ by the case $k=1$, and the flux of its gradient through the tube $|x'|=\epsilon$ is $O(\epsilon^{n-2})$, which tends to $0$ because $n\ge3$. By the interior Schauder estimates $\hat F$ is of class $C^{k,1/2}$. QED

*Bootstrap.* In $\mathcal F_3=0$ all terms except $\mathrm{Lap}_4b$ contain no derivative, see (4.4). So $b\in C^{2,1/2}$ near $0$ by the interior Schauder estimates for the lift. Then $\mathcal F_5=0$ gives $u\in C^{2,1/2}$: the terms $\nabla\ln R\cdot\nabla U$ and $|\nabla\omega|^2/Y^2$ contain only $\nabla b,\nabla u,y|\nabla\alpha|^2,y\alpha^\flat=\varpi\partial_\varpi\alpha,\alpha^2$, which are of class $C^{0,1/2}$. Then $g=4U-\ln R\in C^{2,1/2}$, so $g^\flat\in C^{0,1/2}$, and $\mathcal F_2=0$ gives $\alpha$, $\mathcal F_1=0$ gives $\chi$, $\mathcal F_4=0$ gives $\kappa$, all in $C^{2,1/2}$.
If all fields are of class $C^{k,1/2}$, $k\ge2$, the same order of steps gives the following.

| equation | class of the lower order terms | result |
|---|---|---|
| $\mathcal F_3=0$ | $C^{k,1/2}$ | $b\in C^{k+2,1/2}$ |
| $\mathcal F_5=0$ | $C^{k-1,1/2}$ | $u\in C^{k+1,1/2}$, so $g\in C^{k+1,1/2}$, $g^\flat\in C^{k-1,1/2}$ |
| $\mathcal F_2=0$ | $C^{k-1,1/2}$ | $\alpha\in C^{k+1,1/2}$ |
| $\mathcal F_1=0$ | $C^{k-1,1/2}$, as $(\ln R)^\flat\in C^{k,1/2}$ | $\chi\in C^{k+1,1/2}$ |
| $\mathcal F_4=0$ | $C^{k-1,1/2}$ | $\kappa\in C^{k+1,1/2}$ |

So each round gains one derivative, although $f^\flat$ costs two. Hence all fields are $C^\infty$ on the closed ball as even functions of $\varpi$.

*Smooth functions of $\varpi^2$.* An even $C^\infty$ function $F(\varpi,z)$ is a $C^\infty$ function of $(\varpi^2,z)$ up to $\varpi=0$. Indeed, for $v\ge0$ let $F_1(v,z)=F(\sqrt v,z)$. Then $\partial_vF_1=\frac12F^\flat(\sqrt v,z)$, where $F^\flat=\int_0^1F_{\varpi\varpi}(t\varpi,z)dt$ is again even and $C^\infty$. Iterate.

$L$ and $B$ are holomorphic in $|x|<\frac34K$, and $|s|\le C$ on the real ball with $C$ independent of $K$. QED

**Uniform bounds.** There is $C$ such that for all $\mu<\mu_0$
$$\lVert\chi\rVert_{C^2}+\lVert\alpha\rVert_{C^2}+\lVert b\rVert_{C^2}+\lVert\kappa\rVert_{C^2}+\lVert u\rVert_{C^2}\le C\ \text{ on the closed ball},\qquad\lVert L\rVert_{C^3}+\lVert B\rVert_{C^3}\le C\ \text{ on the range of }s.\tag{12.1}$$
For $r\ge\frac14$ this is the bound of the state norm. For $r\le\frac12$ it follows from the Schauder estimates just used, whose constants do not depend on $\mu$.

## 13. Pressure, global chart, proof of Theorem 1.1

### 13.1 Positive pressure

**Lemma 13.1.** For the solution of Theorem 1.2 and small $\mu$, $0<p\le Ce^2$ for $r<1$, and $p=0$ on $S$.

*Proof.* On $S$, $\mathcal F_6=\mathcal F_{13}=\mathcal F_{12}=0$ give $p=0$. By (2.5), (4.1), (4.2), with $q^2=\hat\tau+2e^2B(s)$,
$$\frac{2p}{\varepsilon_s}=\frac{q^2}F-1-\frac{e^4Fy\alpha^2q^2}{R^2}+\frac{2e^3}{\sigma_e^{1/2}}\frac{F\alpha q\,y\chi L_1}{R^2}-\frac{e^2}{\sigma_eR^2}\Big[Fy\chi^2L_1^2+\frac{y|\nabla\chi|^2+4y\chi\chi^\flat+4\chi^2}m\Big].\tag{13.1}$$
$q^2/F-1=-2e-2eU_0+O(e^2)=e(1-\rho)+O(e^2)$. So $2p/\varepsilon_s=e(1-\rho)+e^2q_1$, where $q_1$ and $\nabla q_1$ are bounded uniformly in $\mu$ by (12.1) ($y\chi^\flat=\varpi\partial_\varpi\chi$). As $p=0$ and $\rho=1$ on $S$, $q_1=0$ on $S$, so $|q_1|\le C(1-r)$. Hence
$$\frac{2p}{\varepsilon_s}\ge e(1-r)(1+r-Ce)>0\qquad\text{for }r<1\text{ and }e<1/C.\qquad\text{QED}$$

The smallness needed here is not only technical. At the centre (13.1) gives
$$\frac{2p}{\varepsilon_s}=e+e^2\big(\tfrac75-4\chi_0(0)^2\big)+O(e^2\mu),\qquad4\chi_0(0)^2=4A^2G(0)^2=119.6\,j^2 .$$
So on this family of solutions $p>0$ requires $e$ below about $1/(120j^2)$ for large $j$; see also Section 15.

### 13.2 One global chart

**Kerr-Schild form.** In the exterior put $r_B=X_W+M$, $\cos\theta_B=y_W$, $\Delta(r')=r'^2-2Mr'+a^2$, $\Delta_B=\Delta(r_B)$, $\Sigma_K=r_B^2+a^2\cos^2\theta_B$ and
$$T=t+\int_1^{r_B}\frac{2Mr'}{\Delta(r')}dr',\quad\Phi=\varphi+\int_1^{r_B}\frac a{\Delta(r')}dr',\quad X_1+iX_2=(r_B+ia)\mathrm e^{i\Phi}\sin\theta_B,\quad X_3=r_B\cos\theta_B .$$
$\Delta(r')>0$ for $r'\ge\frac12$, because $M<\frac1{20}$. The Kerr metric becomes
$$-dT^2+dX^2+\frac{2Mr_B^3}{r_B^4+a^2X_3^2}\Big(dT+\frac{(r_BX_1+aX_2)dX_1+(r_BX_2-aX_1)dX_2}{r_B^2+a^2}+\frac{X_3dX_3}{r_B}\Big)^2.\tag{13.2}$$
This is standard; the signs are checked as follows. Write $\mathsf s=\sin\theta_B$. A direct computation gives $dX^2=dr_B^2+\Sigma_Kd\theta_B^2+(r_B^2+a^2)\mathsf s^2d\Phi^2-2a\mathsf s^2dr_Bd\Phi$, and the bracket in (13.2) is $\ell=dT+dr_B-a\mathsf s^2d\Phi$. In Boyer-Lindquist form the metric is
$$-dt^2+\frac{\Sigma_K}{\Delta_B}dr_B^2+\Sigma_Kd\theta_B^2+(r_B^2+a^2)\mathsf s^2d\varphi^2+\frac{2Mr_B}{\Sigma_K}(dt-a\mathsf s^2d\varphi)^2,\qquad dt-a\mathsf s^2d\varphi=\ell-\frac{\Sigma_K}{\Delta_B}dr_B .$$
Insert $dt=dT-\frac{2Mr_B}{\Delta_B}dr_B$, $d\varphi=d\Phi-\frac a{\Delta_B}dr_B$. The terms with $dT\,dr_B$ cancel. The coefficient of $dr_Bd\Phi$ is $-2a\mathsf s^2(r_B^2+a^2-2Mr_B)/\Delta_B=-2a\mathsf s^2$, and that of $dr_B^2$ is $\Delta_B^{-2}\big[(r_B^2+a^2)^2-4Mr_B(r_B^2+a^2)+4M^2r_B^2\big]=1$, both apart from $\frac{2Mr_B}{\Sigma_K}\ell^2$. This is (13.2).

**Lemma 13.2.** Let $g$ be the metric of Theorem 3.1 for the solution of Theorem 1.2, $\mu$ small. There is a chart $(T,X)$ on $\mathbb R\times\mathbb R^3$ in which $g$ is $C^1$ with stationary and axially symmetric components, smooth on the closed body, and equal outside the body to (13.2). In the chart $(t,x)$ of Theorem 3.1 one has $X=\Psi(x)$ with a diffeomorphism $\Psi$ of $\mathbb R^3$ that commutes with rotations about the axis, and the body is $\Psi(\lbrace|x|\le1\rbrace)$. Moreover $g(\partial_T,\partial_T)<0$ and $g^{-1}(dT,dT)<0$ everywhere, the surface $\mathbb R\times\partial\mathcal B$ of the body is timelike, and $u^T>0$ on the body for one choice of the sign of $u$.

*Proof.* *The map $\Psi$ outside.* On $r\ge0.6$ compose $\tilde f$ of Section 3 with the map above. Write $W=z_W+iY_W=\tilde f(\zeta)$; for small $e$, $|W|\ge\frac12$ there and $r_B\ge|W|-Ce$. Since $\sin\theta_B=Y_W\Delta_B^{-1/2}$ and $r_B\cos\theta_B=z_W+M\cos\theta_B$,
$$\Psi_1+i\Psi_2=Y_W\mathrm e^{i\varphi}\big(1+q_5(r_B)\big),\quad q_5=(r_B+ia)\mathrm e^{i(\Phi-\varphi)}\Delta_B^{-1/2}-1,\qquad\Psi_3=z_W+M\cos\theta_B .$$
Here $|q_5|\le Ce$ and $|r_Bq_5'(r_B)|\le Ce$ for all $r_B\ge\frac12$: $(r_B+ia)\Delta_B^{-1/2}=1+O(e/r_B)$ with derivative $O(e/r_B^2)$, and $\Phi-\varphi$ is $O(e)$ with derivative $a/\Delta_B$. As $Y_W\le Cr_B$, $|\nabla r_B|\le C$ and $|\nabla y_W|\le C/|W|$, the map $(Y_W\mathrm e^{i\varphi},z_W)\mapsto\Psi$ is the identity plus a map with derivative $\le Ce$. Further $\tilde f-\zeta=q(f-\zeta)$ is $O(e^2)$ with its derivative. So $\Psi-\mathrm{id}$, as a function of $x$, has derivative $\le Ce$ on $|x|\ge0.6$, and $|\Psi-\mathrm{id}|\le Ce$ on $0.6\le|x|\le2$.

*Inside.* Multiply $\Psi-\mathrm{id}$ and $h_2:=\int_1^{r_B}2Mr'/\Delta(r')dr'$ by a smooth cut-off that is $1$ for $r\ge0.9$ and $0$ for $r\le0.7$. The results are smooth on $\mathbb R^3$, equivariant and invariant under rotations about the axis, and equal to the old functions on $r\ge0.9$. $\Psi-\mathrm{id}$ has derivative $\le Ce$ on all of $\mathbb R^3$, so for small $e$ it is a contraction, and $\Psi$ is a diffeomorphism of $\mathbb R^3$ onto itself. $h_2$ is $O(e)$ in $C^1$ on $|x|\le1$.

*The chart.* $T=t+h_2(x)$, $X=\Psi(x)$ is a smooth change of coordinates on $\mathbb R\times\mathbb R^3$. So in the chart $(T,X)$ $g$ is $C^1$, it is smooth on the closed body, and it has the form (13.2) outside.

*Signs.* $\partial_T=\partial_t$. $g(\partial_t,\partial_t)$ is $-F<0$ inside and $-F_K\circ\tilde f<0$ outside. Outside $g^{-1}(dT,dT)=-(1+2Mr_B/\Sigma_K)$. Inside, in the coordinates of Theorem 3.1, $dt=\theta^t-K^t_idx^i$ and
$$g^{-1}(dT,dT)=G^{tt}+m^{-1}|\nabla h_2-K^t|^2=-1+O(e),$$
because $G^{tt}=-1/F+e^4Fy\alpha^2/R^2$, $K^A=K_{\mathrm{reg}}-d\lambda^A=O(e^2)$ by (2.6), (4.2), and $\nabla h_2=O(e)$. With $w_t=-\varepsilon_s^{1/2}q<0$ and $v_i=O(c_0)=O(e\,\varepsilon_s^{1/2})$, $dT(w^\sharp)=G^{tB}w_B+m^{-1}v_i(\partial_ih_2-K^t_i)=\varepsilon_s^{1/2}(1+O(e))>0$.

*The surface.* The body does not depend on $T$, so $\partial_T$ is tangent to $\mathbb R\times\partial\mathcal B$. A hypersurface with a timelike tangent vector at each point is timelike. QED

### 13.3 Proof of Theorem 1.1

Let $j>0$ and let $\Xi$ be the solution of Theorem 1.2, $\mu=e^{1/2}$ small. The hypotheses of Theorem 3.1 hold:

- $\mathcal F_1=\dots=\mathcal F_5=0$ are ($\psi$), ($\omega$), (Y), (k), (U), by (4.3).
- Laws: $w_\varphi=c_0L(\psi/c_0)$ and $w_t=-\varepsilon_s^{1/2}(\hat\tau+2e^2B(\psi/c_0))^{1/2}$ are analytic on an open interval that contains the closed range of $\psi$, also at $\psi=0$, and $L(0)=0$.
- Fields: Section 12. $Y=\varpi R$ gives $\partial_\varpi Y=1+O(e^2)>0$.
- $f=\zeta+e^2(\frac34\zeta+\frac14\zeta^{-1}+\mathrm{ph}[b])$. The traces of $b$ and $\partial_rb$ on $S$ are holomorphic for $|T|<cK$, $|T|\ge1$, and symmetric. So $\mathrm{ph}[b]$ is holomorphic and bounded for $\frac12<|\zeta|<2$, $K$ being large. It is odd and has real Laurent coefficients. So $|f-\zeta|,|f'-1|\le Ce^2<\frac18$.
- (B1) is $\mathcal F_8=\mathcal F_9=\mathcal F_{10}=\mathcal F_{11}=0$ with the choice of $f$. (B2) is $\mathcal F_7=0$, (B3) is $\mathcal F_6=0$. By $\mathcal F_6=\mathcal F_{13}=0$, $p|_S=p_S$, and $\mathcal F_{12}=0$ is (B4).
- $p\ge0$: Lemma 13.1.

So Theorem 3.1 applies and Lemma 13.2 gives one chart, with $\mathcal B=\Psi(\lbrace|x|\le1\rbrace)$. $\varepsilon=p+\varepsilon_s\ge\varepsilon_s>0$. $w_\varphi=c_0L(s)=c_0(\lambda s+O(\mu))$ is not identically $0$, and $w_\varphi=n_bu_\varphi$. The meridional part $v_i=Y^{-1}\epsilon_{ij}\partial_j\psi$ of the flow does not vanish identically either: $\psi=c_0y\chi$, $\chi=\chi_0+O(\mu)$, and $\chi_0>0$ inside the ball by Lemma 5.1. The exterior is Kerr with $M=e$, $a=je\ne0$, where $r_B>\frac12$, so it contains no horizon and no ring. For $j<0$ replace $\varphi$ by $-\varphi$. QED

**Further properties.** The next two lemmas are not part of Theorem 1.1.

**Lemma 13.3 (angular momentum).** The fluid carries the whole angular momentum of the Kerr metric outside. In the chart of Lemma 13.2
$$aM=\int_{\mathcal B}(\varepsilon+p)\,u^Tu_\varphi\,|\det g|^{1/2}d^3X .\tag{13.3}$$

*Proof.* Let $\xi=\partial_\varphi$ and $F^{ab}=\nabla^a\xi^b$, which is antisymmetric because $\xi$ is a Killing field. Then $\nabla_aF^{ab}=-R^b{}_a\xi^a$. As $\xi^T=0$, Einstein's equation gives inside $\partial_i(|\det g|^{1/2}F^{iT})=-8\pi|\det g|^{1/2}(\varepsilon+p)u^Tu_\varphi$, and outside the right side is $0$. $F^{ab}$ contains only first derivatives of $g$, so it is continuous across $\partial\mathcal B$. By Stokes' theorem $-8\pi$ times the integral in (13.3) is the flux of $|\det g|^{1/2}F^{iT}$ through a sphere of any large radius $r$ outside. From (13.2), $g_{T\varphi}=-2aM\sin^2\theta/r$ and $g^{T\varphi}=-2aM/r^3$ up to terms that are smaller by a factor $O(1/r)$, and $F_{rT}=\frac12\partial_rg_{T\varphi}$, $F_{r\varphi}=\frac12\partial_rg_{\varphi\varphi}$. So $F^{rT}=-3aM\sin^2\theta/r^2+O(r^{-3})$, and the flux tends to $-3aM\cdot2\pi\cdot\frac43=-8\pi aM$. QED

As a check, at leading order the integrand in (13.3) is $\varepsilon_s^{1/2}c_0\lambda s_0$, and with Lemma 5.1 the integral is $\frac{3e^2}{4\pi}\cdot\frac{5j}2\cdot2\pi\cdot\frac43\int_0^1Gr^4dr=je^2$, as it must be.

**Lemma 13.4 (flow on the surface).** On $\partial\mathcal B$, $u_\varphi=0$. The fluid moves there along the surface from one pole towards the other. In the frame of the observers whose four-velocity is orthogonal to $\partial_\varphi$ and to the meridional directions $e_i$, its velocity in the meridional direction is $|X_0|\,e^{3/2}\sin\theta\,(1+O(e^{1/2}))$, where $\theta$ is the polar angle on the unit sphere and $|X_0|=1.4603\ldots|j|$.

*Proof.* On $S$, $s=0$, so $w_\varphi=c_0L(0)=0$. There $\partial_r\psi=c_0y\,\partial_r\chi=c_0y\mu X$ and $\partial_\theta\psi=0$. So $v_r=0$ and $|v|=c_0\varpi\mu|X|/R$. The unit length in the meridional plane is measured with $m^{1/2}$, and $n_b=\varepsilon_s^{1/2}$ on $S$. As $c_0\varepsilon_s^{-1/2}=e\,\sigma_e^{-1/2}$, the meridional part of $u$ has the length $\mu e|X|\varpi(1+O(e))$, and dividing by the Lorentz factor $1+O(e^3)$ gives the velocity. $X=X_0+O(\mu)$ has a fixed sign. QED

### 13.4 The registered formal statement

The registered formal statement of PC-46 is a list of conditions on a mass, a spin, a surface function on $\mathbb R^3$, a metric, density, pressure, velocity and a law. It says that some choice of these data satisfies all of them. The table below was written for a copy of the statement put together from public material. On 28 December 2026 the definitions were compared with the official file of the task package and then taken over from it word for word. The copy differed only in the name of one local variable and the order of two local definitions, so the table holds without change. For the solution of Theorem 1.1 in the chart of Lemma 13.2 take the surface function
$$\mathrm{surface}(X)=|\Psi^{-1}(X)|^2-1,$$
which is smooth on $\mathbb R^3$, negative inside and positive outside.

| condition | why it holds |
|---|---|
| `positiveMass`, `nonzeroSpin` | $M=e$, $a=je$ |
| `smoothSurface`, `regularSurface`, `invariantSurface` | $\Psi$ is a diffeomorphism of $\mathbb R^3$ that commutes with rotations; the gradient of $\lvert x\rvert^2-1$ is not $0$ on the unit sphere |
| `connectedInterior`, `compactBody`, `connectedExterior` | images of the open ball, the closed ball and the outside of the unit ball |
| `lorentzSignature`, `metricAxial` | Theorem 3.1, Lemma 13.2 |
| `stationaryFieldTimelike`, `spacelikeTimeSlices` | $g_{TT}<0$ and $g^{TT}<0$ everywhere, Lemma 13.2 |
| `globalC1`, `interiorSmooth`, `bodyC2` | $C^1$ on $\mathbb R^3$, smooth on the closed body |
| `exteriorKerr` | (13.2) outside and on the surface; the required bound is $r_B>M+(M^2-a^2)^{1/2}$ if $a^2\le M^2$ and $r_B>0$ otherwise, and $r_B>\frac12$ |
| `densityC1`, `pressureC1`, `velocityC1`, `matterAxial` | smooth invariant fields on the closed ball |
| `positiveDensity`, `nonnegativePressure`, `pressureFreeBoundary` | $\varepsilon\ge\varepsilon_s>0$, Lemma 13.1 |
| `futureUnitVelocity` | $u\cdot u=-1$, $u^T>0$, Lemma 13.2 |
| `noBoundaryFlow` | $\psi=0$ on $S$, so $u$ is tangent to $S$ |
| timelike surface (named in the public description of the checker) | Lemma 13.2 |
| `fluidRotation` | $u_\varphi\ne0$ somewhere inside |
| `eosC1`, `causalEos`, `pressureLaw` | the law is $x\mapsto x-\varepsilon_s$, with slope $1$, and the condition is $0\le\text{slope}\le1$ |
| `einsteinEquation` | Theorem 3.1 |

Three features should be stated openly. The conditions allow slope exactly $1$, the causal limit, and this is the case used here. They allow a density that jumps at the surface. They allow a flow that is not circular; the solution uses this. A version of the question that asks for a circular flow, for sound speed below $1$, or for a density that vanishes at the surface is not answered by this text.

**The proof in Lean.** The folder `lean` proves the registered theorem `exists_regularKerrSource`: there are data that satisfy all these conditions. The theorem has no hypothesis, and the proof uses the axioms `propext`, `Classical.choice` and `Quot.sound` only. A second theorem there, `kerrSource_family`, describes the bodies. There is $M_0>0$ such that for every $0<M<M_0$ there is a source with mass $M$ and $a=M$. It has the law $p=\varepsilon-\varepsilon_s$ with $\varepsilon_s=\frac{3M}{4\pi}(1-\frac{16}5M)$, positive pressure in the interior, and a velocity that has a component in the plane through the axis at some interior point. The body contains the ball $|x|^2\le\frac12$ and lies in the ball $|x|^2\le\frac65$. Lean gives no value of $M_0$. The folder `lean_every_spin` proves the same for every ratio: for each real $j\ne0$ there is $M_0>0$ such that for every $0<M<M_0$ there is a source with mass $M$ and $a=jM$ and the properties just listed (`kerrSource_every_spin`, `kerrSource_every_spin_clauses`), with the same definitions, without a hypothesis and with the same three axioms.

The reduction in the Lean proof follows Sections 2 to 5. For the existence step it does not use Newton's method: it solves the equations as power series in $\mu$ and bounds the truncated series independently of the order.

The project was rebuilt from source (155 modules, with the compiled Mathlib). Two further kernels, nanoda and con-ron, accepted both theorems, and leanchecker passed all modules. The official checker program, unchanged and called directly, accepted this proof (level A). The run took 756 s on our machine. That is within the limit of the program itself, but the outer script of the task package stops after 600 s, so on this machine the proof would not pass through that script. The record is in the folder `solution`. Lean checks the proof. Whether the conditions express the physical question has to be judged by reading them. The file `lean/README.md` has an exact description of the project.

## 14. Textbook facts used, with their hypotheses

Where a source is named, the statement was compared with that source. The other facts are standard. They are stated in the form in which they are used, and no source is given.

1. **Koszul's formula, the contracted Bianchi identity, the Killing identity.** For a smooth metric: the Levi-Civita connection is determined by inner products and brackets; $\nabla^aG_{ab}=0$; a Killing field satisfies $\nabla_a\nabla^a\xi^b=-R^b{}_a\xi^a$. Used in Section 2 on the open interior and in 13.3.
2. **The Kerr metric** in Boyer-Lindquist form is a vacuum metric for all real $M,a$ where it is regular. Source for the Boyer-Lindquist and the Kerr-Schild Cartesian line elements: Visser (2007), Sections 4 and 5. The transformation between them is derived in 13.2 and not quoted: in version 3 of that text the one-form in (32) and the map in (34) belong to opposite signs of $a$.
3. **Schwarz' reflection principle.** A function holomorphic in the open upper half disc, continuous up to the diameter and real there extends holomorphically by $F(\bar\zeta)=\overline{F(\zeta)}$. Used for $i\Theta$.
4. **Fourier series.** The Fourier series of a $C^\infty$ function on the circle converges absolutely with all derivatives. A function harmonic in the disc, continuous on the closed disc and zero on the circle is zero.
5. **Cauchy's formula, Cauchy estimates, Laurent series, maximum principle, Schwarz' lemma** (if $F$ is holomorphic for $|T|<R$, continuous up to $|T|=R$ and $F(0)=0$, then $|F(T)|\le\frac{|T|}R\max_{|T'|=R}|F|$), **Rouché's theorem** ($|F_2|<|F_1|$ on a circle implies that $F_1$ and $F_1+F_2$ have the same number of zeros inside).
6. **Implicit and inverse function theorem** in the $C^\infty$ and in the holomorphic category. **Identity plus contraction:** if $\Psi_1:\mathbb R^m\to\mathbb R^m$ is Lipschitz with constant $<1$, then $\mathrm{id}+\Psi_1$ is a homeomorphism of $\mathbb R^m$; if $\Psi_1$ is smooth, it is a diffeomorphism.
7. **Neumann series.** If $\mathsf T$ is a bounded operator on a Banach space and $\lVert\mathsf T-1\rVert<1$, then $\mathsf T$ has a bounded inverse.
8. **Fatou's lemma** for non-negative measurable functions.
9. **Linear ordinary differential equations:** variation of constants; analytic coefficients give solutions that continue along every path in the domain of the coefficients; exponents at a regular singular point; **Gronwall's inequality** for linear systems with bounded coefficients.
10. **Green's formula** in the ball of $\mathbb R^5$ for functions that are smooth away from the centre and bounded with their first derivatives.
11. **Bessel functions.** $j_l(x)=(\pi/2x)^{1/2}J_{l+1/2}(x)$; $(x^{-l}j_l)'=-x^{-l}j_{l+1}$; $(x^{l+1}j_l)'=x^{l+1}j_{l-1}$; $j_{l-1}+j_{l+1}=\frac{2l+1}xj_l$. For $\nu\ge0$ the positive zeros of $J_\nu$ are simple and interlace: $j_{\nu,1}<j_{\nu+1,1}<j_{\nu,2}<j_{\nu+1,2}<\dots$. For $\nu\ge0$, $J_\nu(x)=\frac{(x/2)^\nu}{\Gamma(\nu+1)}\prod_k(1-x^2/j_{\nu,k}^2)$. Source: DLMF, 10.47, 10.51, 10.21(i) with (10.21.2), and (10.21.15). Used with $\nu=l+\frac12$.
12. **Legendre polynomials.** $((1-c^2)P_l')'+l(l+1)P_l=0$ and orthogonality on $[-1,1]$.
13. **Interior Schauder estimates.** Let $B_1$ be the unit ball of $\mathbb R^n$ and $\beta\in(0,1)$. If $u$ is a bounded weak solution of $\Delta u=f$ in $B_1$ and $f\in C^{k,\beta}(B_1)$, $k\ge0$, then $u\in C^{k+2,\beta}$ inside, and $\lVert u\rVert_{C^{2,\beta}(B_{1/2})}\le C(\lVert u\rVert_{L^\infty(B_1)}+\lVert f\rVert_{C^{0,\beta}(B_1)})$ with $C$ depending on $n,\beta$ only. Source: Fernández-Real and Ros-Oton (2022), Theorem 2.14, Corollaries 2.16 and 2.17. Used with $\beta=\frac12$.
14. **Stokes' theorem** in Lemma 13.3, which is not used for Theorem 1.1.
15. **Poisson's summation formula** for $C_c^\infty$ functions, in Lemma 10.3(a).
16. **Poincaré's lemma.** A smooth closed one-form on a simply connected domain is exact. Used for the shell in Theorem 3.1, Step 5.

## 15. Numerical evidence

This section is separate from the proof. Nothing in it is used above, and the numbers have no rigorous error bounds.

**Tests of the identities.** `verify.py` tests the formulas of the text at random points. It needs only Python and the package mpmath; see its header. The recorded output is `verify.out`. Each of the 48 tests has a control in which one sign, factor or term is changed on purpose, and the control has to fail. The tests cover: (2.2), Lemma 2.1, Proposition 2.2, (2.6), (2.7), (2.9), (2.10), (2.11) in exact rational arithmetic; (3.1), (3.3), (13.2) against the Boyer-Lindquist form; (4.4) against (4.3), the products in the proof of Lemma 4.1, (4.5), (4.9), (13.1) against (2.5); Lemma 5.1, Theorem 5.2, (5.1), the numbers for $X_0$, and Remark 5.3 with (5.2) for 40 rotation laws; the matrix and the determinant (6.3) for $n\le12$; (7.2) to (7.4), (8.2) to (8.4), and the leading behaviour in (8.6); the gauge formulas (9.0), (9.1), (9.2) at a state that is not a solution; the linearisation (10.2); and, for a perturbed state, the inequalities (7.13) on 800 paths and (7.14) at 4000 points.

**Solutions of the exact problem.** The folder `numerics` contains a program that solves the full nonlinear problem for given $(\mu,j)$ by least-squares collocation with polynomials in 113-bit arithmetic. It takes $k$ from the radial part of $\Theta=0$. So equation (k), the angular part of $\Theta=0$, the values of $k$ and $\partial_rk$ on $S$ and the axis condition away from the centre are never imposed, and they are a test of Theorem 3.1. A second program does not import the first and reads only the coefficients of the solution. It builds the four-dimensional metric in Cartesian coordinates, differentiates it numerically, and compares its Einstein tensor with the fluid inside, and its values and first derivatives on the surface with exact Kerr. There are two branches, with $X_0>0$ and with $X_0<0$; the proof uses $X_0<0$. The equations in the program contain only $e=\mu^2$. The sign of $\mu$ on the command line selects the starting value of $\partial_r\chi=|\mu|X_0$ on $S$, and so the branch. The files with a negative $\mu$ in the name belong to $X_0<0$. The body exists on both branches in these computations. Results at the finest resolution (radial degree up to 22, even harmonics up to order 14, nine coefficients for each law):

| $\lvert\mu\rvert$ | sign of $X_0$ | $j$ | $e$ | $\max\lvert G-8\pi T\rvert/(8\pi\varepsilon_s)$ | jump of $g$ | jump of $\partial g$ | $p/(\varepsilon_se)$ at the centre | the same from (13.1) to order $e$ |
|---|---|---|---|---|---|---|---|---|
| 0.05 | $-$ | 1 | 0.0025 | $5.0\cdot10^{-20}$ | $2.5\cdot10^{-28}$ | $2.9\cdot10^{-25}$ | $0.35962$ | $0.3523$ |
| 0.03 | $-$ | 2 | 0.0009 | $3.6\cdot10^{-20}$ | $1.4\cdot10^{-29}$ | $1.5\cdot10^{-26}$ | $0.29130$ | $0.2854$ |
| 0.05 | $+$ | 1 | 0.0025 | $5.0\cdot10^{-20}$ | $4.3\cdot10^{-28}$ | $5.1\cdot10^{-25}$ | $0.34763$ | $0.3523$ |
| 0.1 | $+$ | 0.5 | 0.01 | $1.0\cdot10^{-19}$ | $8.0\cdot10^{-26}$ | $7.1\cdot10^{-23}$ | $0.35127$ | $0.3575$ |
| 0.08 | $+$ | 1 | 0.0064 | $9.3\cdot10^{-19}$ | $2.0\cdot10^{-25}$ | $1.6\cdot10^{-22}$ | $0.10629$ | $0.1218$ |
| 0.1 | $+$ | 1 | 0.01 | $3.5\cdot10^{-17}$ | $5.2\cdot10^{-24}$ | $8.7\cdot10^{-21}$ | $-0.11683$ | $-0.0909$ |

In all rows except the last the pressure is positive at all interior test points.

The errors decrease rapidly with the resolution. For $\mu=0.05$, $j=1$, $X_0>0$ the residual is $1.2\cdot10^{-12}$, $4.2\cdot10^{-17}$, $5.0\cdot10^{-20}$ at three resolutions, and the jump of the first derivatives is $1.2\cdot10^{-16}$, $2.8\cdot10^{-21}$, $5.1\cdot10^{-25}$. The Komar integrals over the fluid volume reproduce $M=e$ and $J=je^2$ to a relative accuracy better than $10^{-25}$ in all cases of the table.

**Tests of the estimates.** The main estimates of Sections 7 to 11 and of `second_proof.md` were also tested on truncated problems, in double precision, at $\Xi_0$ and at a finite list of perturbed states. The programs belong to earlier versions of the two texts and are not part of this package. No estimate was violated where its hypotheses hold. Examples:

- The inverse of the map from the two laws to the two surplus boundary conditions (`second_proof.md`, Theorem 4.1) has a norm between $107$ and $125$, measured with weighted square integrals, for truncations with $50$ to $300$ coefficients, also at perturbed states, if the domain moves with $s$. On a fixed disc the norm grows from $205$ to $34010$ for one of the same states. So the moving domain is needed.
- The error of the explicit approximate inverse of Proposition 10.4 at $\Xi_0$ falls like $1/N$: $0.67$, $0.24$, $0.12$, $0.075$, $0.038$ for $N=10,30,60,100,200$. At perturbed states it stops at a floor that shrinks with the perturbation. The perturbation must be small together with its derivatives.
- The norm of a right inverse of the full linearised problem rises slowly, from $59$ to $80$ between $40$ and $160$ harmonics. The rise comes from one entry. In the limit $K\to\infty$ this entry was computed up to $40000$ harmonics, and there it settles.
- The inequalities for the level of $s$ (Lemma 7.2) held for small perturbations. They failed when the perturbation was not small, which the proof excludes.
- Newton's method on shrinking, moving domains was run for the block $(\chi,\alpha,L,B)$ with model terms in place of $\mu N_i$. With the factor $0.001$ in front of these terms the residual falls as $0.94$, $2.3\cdot10^{-2}$, $1.2\cdot10^{-6}$, $1.8\cdot10^{-13}$. With $0.01$ it still converges. With $0.05$ the iteration breaks down. These factors belong to the model terms and say nothing about $\mu_0$.

Such tests see finitely many cases and do not replace the proof.

**Central pressure.** The sign of the central pressure agrees with (13.1). For $j=1$ the pressure at the centre is negative at $e=0.01$, which is above $1/120$, and positive at $e=0.0064$ and below. The last row of the table therefore approximates a solution of the equations with Kerr exterior that is not a fluid body in the sense of Theorem 1.1. For $j=1$ the computed central pressure changes sign between $e=0.0064$ and $e=0.01$. This is not proved.

## 16. What is proved, what is computed, what is missing

**Proved in this text,** given the facts of Section 14: Theorems 1.1, 1.2, 3.1, 5.2, 10.1 and Lemmas 13.3, 13.4. The existence step, Theorem 1.2, has a second proof in `second_proof.md`. Both proofs rest on Sections 2 to 6, so an error there would affect both.

**Proved in Lean:** the registered formal statement of PC-46 and the families with $a=jM$, for every $j\ne0$, described in Section 13.4.

**A formal calculation, not a theorem about exact solutions:** Remark 5.3.

**Only computed:** everything in Section 15, and the decimal values of $\rho_\ast,\mathcal M_\ast,G(0)$, $1.4603$ and $119.6\,j^2$.

**Missing:**

- A value of $e_0(j)$ from this proof. The constants $K$ and $N$ are large and $\mu_0$ is small depending on them. For $\frac12\le|j|\le1$ the value $10^{-100}$ is proved in `explicit/explicit.md` by another argument, which uses Sections 2 to 6 and formulas (13.1), (13.2) of this text. A value of physical interest is missing for every $j$.
- Stability, uniqueness, and a proof for larger $M/R$. Computed solutions for larger $M/R$ are in `range/range.md`.
- A body with sound speed below $1$, or with a density that vanishes on the surface.
- An answer for every body with circular flow. Two classes with weak gravity are excluded in `converse/converse.md`; for other bodies with circular flow the question stays open.
- A review of the text by a journal.
- A machine-checked proof for ratios $a/M$ other than $1$.
- A run of the official checker within the 600 s of its outer script. The accepted run took 756 s (Section 13.4).

**Where a referee should look first.** (1) Lemma 4.1, class II: the equations for $\alpha,b,u$ contain no derivative of $\chi$ or $\kappa$ and no $L',B'$. One such term would break the count in Lemma 10.2. (2) Lemma 7.2(d), (e): the level does not decrease along both kinds of characteristics, and $s$ stays in the disc of holomorphy of $L$ and $B$ with a quadratic gain at $\rho_c$. (3) Lemma 9.1 with the splitting (10.1). (4) The constant in front of $\delta^{1/2}$ in (10.5), which must not depend on $N$ and $K$. (5) Lemma 11.1(b), the change of the domain in one step. (6) Theorem 3.1, Steps 1 to 3.

## References

Sources of facts used in the proof:

- NIST Digital Library of Mathematical Functions (DLMF), Sections 10.21, 10.47, 10.51, version 1.2.9. https://dlmf.nist.gov/10.21, https://dlmf.nist.gov/10.47, https://dlmf.nist.gov/10.51
- X. Fernández-Real, X. Ros-Oton, *Regularity Theory for Elliptic PDE*, EMS Press, Zurich 2022; arXiv:2301.01564.
- M. Visser, *The Kerr spacetime: A brief introduction*, arXiv:0706.0622 (2007).

Related work. The letter says what was read: **F** the full text, **P** the relevant parts, **A** the abstract or the publisher's summary only. `prior_work.md` has the full list.

- [BF] M. Bradley, G. Fodor, *The quadrupole moment of slowly rotating fluid balls*, Phys. Rev. D 79 (2009) 044018, arXiv:0812.1283. P
- [Bo] R. H. Boyer, *Rotating fluid masses in general relativity*, Proc. Camb. Phil. Soc. 61 (1965) 527, doi:10.1017/S0305004100004084. A
- [BSM] R. Birkl, N. Stergioulas, E. Müller, *Stationary, axisymmetric neutron stars with meridional circulation in general relativity*, Phys. Rev. D 84 (2011) 023003, arXiv:1011.5475. P
- [CGMR] J. E. Cuchí, A. Gil-Rivero, A. Molina, E. Ruiz, *An approximate global solution of Einstein's equation for a rotating compact source with linear equation of state*, Gen. Relativ. Gravit. 45 (2013) 1433-1456, arXiv:1212.4456. P
- [FE] K. Fujisawa, Y. Eriguchi, *Prolate stars due to meridional flows*, Mon. Not. R. Astron. Soc. Lett. 438 (2014) L61-L65, arXiv:1312.2814. P
- [FK] R. Filter, A. Kleinwächter, *On the multipole moments of a rigidly rotating fluid body*, Ann. Phys. (Berlin) 18 (2009) 102, arXiv:0902.1859. F
- [Ha] S. Haggag, *A fluid source for the Kerr metric*, Nuovo Cim. B 105 (1990) 365, doi:10.1007/BF02728818. F
- [Hi] W. M. Hicks, *Researches in vortex motion. Part III. On spiral or gyrostatic vortex aggregates*, Phil. Trans. R. Soc. Lond. A 192 (1899) 33, doi:10.1098/rsta.1899.0002. A
- [HM] S. Haggag, J. Marek, *A nearly-perfect-fluid source for the Kerr metric*, Nuovo Cim. B 62 (1981) 273, doi:10.1007/BF02721277. A
- [HPH] J. L. Hernández-Pastora, L. Herrera, *Interior solution for the Kerr metric*, Phys. Rev. D 95 (2017) 024003, arXiv:1701.02098. P
- [Ke] R. P. Kerr, *Discovering the Kerr and Kerr-Schild metrics*, arXiv:0706.1109. P
- [Li] L. Lindblom, *Stationary stars are axisymmetric*, Astrophys. J. 208 (1976) 873, doi:10.1086/154674. A. The abstract states the axial symmetry of a stationary viscous, heat-conducting star. That its flow is circular is quoted from [Sch].
- [Ma2] T. Makino, *A remark on the matter-vacuum matching problem for axisymmetric metrics governed by the Einstein-Euler equations*, arXiv:1907.09056. F
- [Ma3] T. Makino, *On the axisymmetric metric generated by a rotating perfect fluid with the vacuum boundary*, Class. Quantum Grav. 38 (2021) 134002, arXiv:2008.13179. P
- [MMR] J. Martín, A. Molina, E. Ruiz, *Can rigidly rotating polytropes be sources of the Kerr metric?*, Class. Quantum Grav. 25 (2008) 105019, arXiv:0709.1119. P
- [Mo] H. K. Moffatt, *The degree of knottedness of tangled vortex lines*, J. Fluid Mech. 35 (1969) 117. P
- [MR] A. Molina, E. Ruiz, *An approximate global solution of Einstein's equations for a differentially rotating compact body*, Gen. Relativ. Gravit. 49 (2017) 135, arXiv:1702.05908. P
- [MS] M. Mars, J. M. M. Senovilla, *On the construction of global models describing rotating bodies; uniqueness of the exterior gravitational field*, Mod. Phys. Lett. A 13 (1998) 1509-1519, arXiv:gr-qc/9806094. P
- [PC2] Physics Commons, submission #8853 on problem PC-46, 26 December 2026. https://github.com/OpenRSI-Foundation/physics-commons/issues/8853. F
- [PC3] The public work log, trace and proof of that submission, repository `nikkilkuang/physics-commons-solutions`, folder `PC-46`, commit 095be54. https://github.com/nikkilkuang/physics-commons-solutions. P
- [Ro1] W. Roos, *On the existence of interior solutions in general relativity*, Gen. Relativ. Gravit. 7 (1976) 431-444, doi:10.1007/BF00766138. A
- [Sch] J. S. Schiffrin, *Stationarity of extremum entropy fluid bodies in general relativity*, Class. Quantum Grav. 32 (2015) 185011, arXiv:1506.00002. P
- [Ve] R. Vera, *Influence of general convective motions on the exterior of isolated rotating bodies in equilibrium*, Class. Quantum Grav. 20 (2003) 2785-2792, arXiv:gr-qc/0305108. P
