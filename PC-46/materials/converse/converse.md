# Two classes of weakly gravitating barotropic bodies with circular flow that have no Kerr exterior of given $a/M\ne0$

This text proves that two classes of weakly gravitating perfect-fluid bodies without meridional circulation contain no body with an exactly Kerr exterior of given $a/M\ne0$, if $M/R$ is small enough. It has not been refereed by a journal, and there is no machine-checked proof of it. The Lean proof in the folder `lean` of the package concerns the existence of a body with circulation and not the theorems of this text. The proofs are written out in full, up to the textbook facts that are listed with their hypotheses in Section 11. The attached program `check.py` (output in `check.out`) tests identities and examples. No proof uses its results.

## Summary

*Question.* Which body could have exactly the Kerr metric as its exterior? The companion text, `proof.md` in the folder above, constructs perfect-fluid bodies with this property, for every $a/M\ne0$ and small $M/R$. Their fluid does not only rotate about the axis, it also circulates in the planes through the axis. Could a body do without this circulation? A flow without it is called circular: the four-velocity is a combination of $\partial_t$ and $\partial_\varphi$. Rigid and differential rotation are circular.

*Answer.* No, if $a/M\ne0$ is given, $M/R$ is small enough and the body belongs to one of two classes $\mathcal K(K)$ and $\mathcal W(K)$. We do not prove it for every circular body.

| | Bodies | Conclusion |
|---|---|---|
| Theorem A | Newtonian, barotropic, any rotation law and any speed | The mass quadrupole $Q$ about the centre of mass is negative unless the body is at rest. An exterior potential $M/r$ belongs only to a ball at rest. |
| Theorem B | class $\mathcal K(K)$, $M/R$ below a bound that depends on $K$ | An exactly Kerr exterior forces $\Omega=0$ and $a=0$. |
| Corollary C | rigid rotation, one given law with a density jump at the surface; connected, meets the axis, fills a fixed part of a ball; condition (K1); small $M/R$ | No exactly Kerr exterior with $a\ne0$. |
| Theorem D | class $\mathcal W(K)$, $M/R$ below a bound that depends on $K$ | An exactly Kerr exterior forces $a^2\le C_0M^3/R$. |
| Proposition E | any $M/R$ | A piece of circular fluid cannot replace a compact regular piece of Kerr if one rigidly rotating frame is timelike on it. |

*The classes.* $K$ is a fixed number. In both classes the energy density is a nondecreasing function of the pressure, the metric has one global chart of the usual form for rotating stars, with bounds on its coefficients, and density and $\Omega^2$ are at most of the order of $M/R^3$. In $\mathcal K(K)$ the squared sound speed in the body is at least of the order of $M/R$, and the rotation is not concentrated in a small part of the mass. $\mathcal W(K)$ drops these two conditions and asks for bounds on two derivatives of the metric, for reflection symmetry, and for a bound on the change of $\Omega$ along vertical lines.

*Reason (heuristic).* Rotation flattens a star. For slow rotation and weak gravity $-Q$ is of the order of $J^2R/M^2$. Kerr has $-Q=J^2/M$, which is smaller by a factor of the order of $M/R$. For slow rigid rotation and uniform density the ratio of the two is $25R/(8M)$. For weak gravity the relativistic corrections are too small to close this gap.

*What is not proved.* A weakly gravitating circular body outside both classes is not excluded. So we do not claim that every perfect-fluid source of Kerr needs a circulation. The bounds on $M/R$ have no numerical value here. We do not exhibit a rotating member of either class. For strong gravity there is only Proposition E. Section 1.7 has the full list.

*Earlier work.* We do not claim that Theorem A is new. For uniform density its last statement follows from a theorem of Aharonov, Schiffer and Zalcman (1981), and a paper of Friedman and Turkington (1980) on the oblateness of rotating fluids was not available to us. The relativistic obstruction was known at leading order in $M/R$ for slow rigid rotation, and Molina and Ruiz (2017) computed the moments of a family of differentially rotating bodies at that order. We found no earlier theorem on exact solutions like Theorems B and D. Section 1.8 has the references.

## 1. Results and limits

Labels: PROVED means that a full argument is given here, up to the facts in Section 11. FORMAL means a calculation or an estimate without error control. COMPUTED means a numerical test in `check.py`. No proof step rests on a FORMAL or COMPUTED statement. The curvature identities in Sections 3 and 9 are direct calculations that are stated without the lines of algebra. They were also tested numerically.

The restriction $a\ne0$ is necessary, since a static ball has the exterior $\mathrm{Kerr}(M,0)$. "The companion text" always means `proof.md` in the folder above; it has not been refereed by a journal either.

Units $G=c=1$, signature $(-,+,+,+)$. $(\varpi,z,\varphi)$ are cylindrical coordinates, $x=\varpi\cos\varphi$, $r^2=\varpi^2+z^2$, $\varpi=r\sin\theta$, $z=r\cos\theta$. $B_\rho$ is the open ball $\{r<\rho\}$. Two operators are used throughout Sections 2 to 8:
$$L=z\partial_x-x\partial_z ,\qquad D=\partial_\theta=z\partial_\varpi-\varpi\partial_z ,\qquad Lf=(Df)\cos\varphi\ \text{ for axisymmetric } f. \tag{1.1}$$
$L$ generates rotations about the $y$ axis. It commutes with the Laplacian and is antisymmetric in $L^2(\mathbb R^3)$.

### 1.1 Newtonian bodies of any rotation

**Class $\mathcal N$.** $G\subset\mathbb R^3$ is open, bounded, nonempty and axisymmetric; it need not be connected. $h$ is an axisymmetric Lipschitz function on $\mathbb R^3$ with $h>0$ on $G$ and $h=0$ off $G$. The density is $\rho=f(h)$ on $G$ and $\rho=0$ off $G$, where $f:(0,\infty)\to(0,\infty)$ is nondecreasing and $\rho$ is bounded. $\Phi=\rho*|x|^{-1}$, so $-\Delta\Phi=4\pi\rho$. There is an axisymmetric $S\in L^\infty(G)$, $S\ge0$, with
$$\nabla h=\nabla\Phi+S\,\varpi\,e_\varpi\quad\text{a.e. in }G. \tag{1.2}$$

This is the Euler equation of a barotropic body with circular flow and $S=\Omega^2$. Indeed let $\rho=\mathcal E(p)$ with $\mathcal E$ nondecreasing, positive for $p>0$, let $p>0$ in $G$ and $p=0$ on $\partial G$, and $\nabla p=\rho(\nabla\Phi+\Omega^2\varpi e_\varpi)$ with $\Omega$ bounded. Put $h=\int_0^pdp'/\mathcal E(p')$. Then (1.2) holds, also where $\mathcal E$ jumps. To see this, note that $\nabla p$ is bounded, so $p$ is locally Lipschitz in $G$, and $h$ is a locally Lipschitz function of $p>0$ that is differentiable at every $p$ where $\mathcal E$ is continuous. There the chain rule gives (1.2). The other values $p_j$ are countably many. At almost every point of $\{p=p_j\}$ we have $\nabla p=0$, hence $\nabla h=0$. Since $\rho>0$, Euler's equation then gives $\nabla\Phi+\Omega^2\varpi e_\varpi=0$ there, and both sides of (1.2) vanish. The integral converges at $0$: a primitive of $1/\mathcal E(p)$ has bounded gradient in $G$, so it stays bounded along a segment from a point of $G$ to $\partial G$. The density may jump at the surface ($f(0+)>0$) and inside. Nothing is assumed on the regularity of $\partial G$, and no plane of symmetry is assumed.

Let $M=\int\rho$, $J=\int\rho\varpi^2S^{1/2}$, $I=\int\rho\varpi^2$, $T=\frac12\int\rho\varpi^2S$, and $Q=\int\rho\,r^2P_2(\cos\theta)\,dx=\int\rho(z^2-x^2)dx$. If the centre of mass is at $0$ then $\Phi=M/r+QP_2(\cos\theta)/r^3+O(r^{-4})$ at infinity. $J$ is the angular momentum if $\Omega$ has one sign. In general the angular momentum is $J_\Omega=\int\rho\varpi^2\Omega$, and $|J_\Omega|\le J$. So every lower bound for $-MQ/J^2$ below holds for $-MQ/J_\Omega^2$ too, if $J_\Omega\ne0$.

**Theorem A (PROVED).** Let a body of class $\mathcal N$ be given. After a translation along the axis the following holds.

1. $G=\{|z|<\zeta(\varpi)\}$ over an open set of $\varpi$; $\rho$ is even in $z$ and nonincreasing in $|z|$; $\partial_z\Phi<0$ for $z>0$; $S$ depends on $\varpi$ only.
2. $Q\le0$, and $Q<0$ unless $S=0$ a.e. in $G$.
3. Let $S\ne0$. Let $\mu=-\partial_z\rho$ on $\{z>0\}$, a finite nonnegative measure, and put
$$P=\int_{\{z>0\}}\varpi^2S\,|\partial_z\Phi|\,d\mu,\qquad A=\sup\{-\partial_z\Phi/z:\ x\in\overline G,\ z>0\}\in(0,\infty].$$
   Then $0<P<\infty$, $P\le AT$, and, with $T/A=0$ if $A=\infty$,
$$-Q\ \ge\ \frac{T^2}P\ \ge\ \frac TA,\qquad -\frac{MQ}{J^2}\ \ge\ \frac{MT}{2IP}\ \ge\ \frac M{2AI}. \tag{1.2a}$$
4. If $Q=0$, in particular if $\Phi=M/|x|$ near infinity, then $S=0$ a.e., $G$ is a ball and $\rho$ is a nonincreasing function of $r$.

*When $A$ is infinite.* The bounds with $P$ are never empty. Those with $A$ are empty if $A=\infty$, and this can happen for bodies with a sharp edge. Let a homogeneous body meet the equator at the half opening angle $\alpha_0\in(0,\frac\pi2)$. At distance $d$ from the edge in the equatorial plane $-\partial_z\Phi/z\to-\Phi_{zz}$ as $z\to0$, and $-\Phi_{zz}$ grows like $2\rho\sin(2\alpha_0)|\ln d|$ (FORMAL, from the logarithmic potential of a wedge). An example is $|z|<0.3(1-\varpi^2)$, $\rho=1$, where $S\ge1.09$ at all computed points and the computed growth per decade of $d$ agrees with the formula (COMPUTED).

*Comparison with Kerr (FORMAL).* A Kerr metric has $-MQ/J^2=1$. For a radial nonincreasing density $A=\frac{4\pi}3\rho(0)$, and always $I\le MR^2$ if $G\subset B_R$. So for a nearly spherical body whose central density is at most $K$ times $3M/4\pi R^3$, item 3 gives $-MQ/J^2\gtrsim R/(2KM)$, which is large. For a slowly and rigidly rotating homogeneous body item 3 gives $\frac54R/M$. The true value there is $\frac{25}8R/M$ (COMPUTED), in agreement with the formal Remark 5.3 of the companion text and with earlier leading-order results (Section 1.8). The number $\frac{25}8$ belongs to slow rotation. It is not a lower bound for fast rotation: for Maclaurin spheroids of large eccentricity the ratio is smaller.

### 1.2 Relativistic bodies: metric, fluid, exterior

We consider stationary axisymmetric metrics in the quasi-isotropic gauge
$$ds^2=-e^{2\nu}dt^2+\varpi^2B^2e^{-2\nu}(d\varphi-\omega\,dt)^2+e^{2\zeta-2\nu}(d\varpi^2+dz^2),\qquad B>0, \tag{1.3}$$
on $\mathbb R\times\mathbb R^3$, where $\nu,B,\zeta,\omega$ depend on $(\varpi,z)$. They tend to $0,1,0,0$ at infinity, and $\zeta=\ln B$ on the axis. Regularity: $\nu,B,\omega,\zeta$, read as axisymmetric functions on $\mathbb R^3,\mathbb R^4,\mathbb R^5$ and as an even function on $\mathbb R^2$ respectively, are in $W^{2,q}_{loc}$ for all $q<\infty$. So the metric is $C^1$ and its curvature is locally in $L^q$; there is no surface layer.

**The body.** $G$ is a nonempty bounded open axisymmetric set, $T_{ab}=(\varepsilon+p)u_au_b+pg_{ab}$ in $G$ and $T_{ab}=0$ off $G$, $G_{ab}=8\pi T_{ab}$. The flow is circular: $u=u^t(\partial_t+\Omega\partial_\varphi)$ with $\Omega\in C^0(\overline G)$. $u$ is timelike in $G$; no uniform bound up to $\partial G$ is assumed. The pressure is continuous, $p>0$ in $G$, $p=0$ on $\partial G$. The law is $\varepsilon=\mathcal E(p)$ with $\mathcal E$ nondecreasing, $\mathcal E(0)\ge0$, $\mathcal E>0$ for $p>0$.

**The exterior.** We say that the exterior is $\mathrm{Kerr}(M,a)$ if a neighbourhood of infinity is isometric to a neighbourhood of infinity of Kerr with $M>0$, $a\in\mathbb R$, by a map that takes $\partial_t$ to $\partial_t$ and $\partial_\varphi$ to $\pm\partial_\varphi$. The centre of Kerr is then a point of the axis of the chart (1.3), defined by (4.3) and (4.4). $|a|>M$ is allowed.

**The mass.** Where a mass $M$ of a body is mentioned, it is the mass at infinity: $\nu=-M/r+o(1/r)$. That this expansion holds with some $M>0$ is then part of the hypotheses. If the exterior is $\mathrm{Kerr}(M,a)$, it holds with the $M$ of Kerr, by (3.9) and (4.3).

### 1.3 The class $\mathcal K(K)$

**Class $\mathcal K(K)$, $K\ge1$.** The body is as in Section 1.2, with mass $M>0$ at infinity, and there is $R>0$ such that $G$ lies in a ball of radius $R$ in the coordinates of (1.3) and the following holds.

- (K1) $\nu\ge-K$ on $\mathbb R^3$, and $\zeta\le K$ in $G$.
- (K2) in $G$: $\varepsilon\le KM/R^3$, $p\le K\varepsilon$, $\Omega^2\le KM/R^3$.
- (K3) the law satisfies $R^2|\mathcal E(p_1)-\mathcal E(p_2)|\le K\left|\int_{p_1}^{p_2}\frac{dp}{\mathcal E(p)+p}\right|$ for $0<p_1,p_2\le\max p$.
- (K4) $\ \sup_G\Omega^2\le K\,\int_G\varepsilon\,\Omega^2dx\Big/\int_G\varepsilon\,dx$.

The ball need not be centred at the centre of the Kerr exterior (Lemma 4.2). Its centre can be taken on the axis: if $|x-y|<R$ for all $x\in G$, average $|x-y|^2$ over the rotations of $x$ about the axis. This gives $|x-y_0|<R$ for the projection $y_0$ of $y$ to the axis.

(K1) says only that the lapse $e^\nu$ is bounded below and that the conformal factor of the meridional planes is bounded above in the body. That the field is weak, $|\nu|\le CM/R$ with gradient, is then a conclusion for bodies with a Kerr exterior and small $M/R$ (Lemmas 3.1 and 4.1). (K2) says that density and rotation have at most Newtonian size. (K3) says $dp/d\varepsilon\ge R^2(\varepsilon+p)/K$, a lower bound for the squared sound speed inside the body of the order of $M/R$. A density jump at the surface is allowed. (K4) says that the rotation is not concentrated in a negligible part of the mass. It holds with $K=1$ for rigid rotation. No plane of symmetry is assumed.

**Theorem B (PROVED).** For every $K\ge1$ there is $e_0(K)>0$ with the following property. If a body of class $\mathcal K(K)$ has the exterior $\mathrm{Kerr}(M,a)$ and $M/R<e_0(K)$, then $\Omega\equiv0$ and $a=0$. In particular no body of class $\mathcal K(K)$ with $M/R<e_0(K)$ has a Kerr exterior with $a\ne0$.

The law may differ from body to body, and no lower or upper bound on $a/M\neq 0$ is assumed. The rotation may be rigid or differential. For rigid rotation and a density jump the hypotheses reduce as follows.

**Corollary C (PROVED).** Fix a law $\mathcal E$ on $[0,p_1]$, nondecreasing and Lipschitz, with $\mathcal E(0)=\varepsilon_s>0$, and $K\ge1$. There is $e_0>0$, depending on the law and $K$, such that no body with the following properties has a Kerr exterior with $a\ne0$: it is as in Section 1.2 and obeys this law, $\Omega$ is constant, $G$ is connected, meets the axis and lies in a ball of radius $R$, $p\le p_1$, $\varepsilon_sR^3\le KM$, (K1) holds, and $M/R<e_0$.

$\varepsilon_sR^3\le KM$ says that the body fills a fixed fraction of the ball. No bound on the velocity is assumed. $e_0$ depends on the law only through $\mathcal E(p_1)/\varepsilon_s$, $p_1/\varepsilon_s$ and the Lipschitz constant, which do not change if the metric is multiplied by a constant.

### 1.4 The class $\mathcal W(K)$: arbitrary monotone laws

The second class drops (K3) and (K4). In exchange it asks for bounds on two derivatives of the metric and for reflection symmetry. Here the notation is slightly different: $\mathcal D$ is the body, $N$ is the lapse, $NB$ is the function called $B$ in (1.3), and $A^2$ is the conformal factor of the meridional planes. Put $\langle x\rangle=(R^2+|x|^2)^{1/2}$, $e=M/R$.

**Class $\mathcal W(K)$, $K\ge1$.** There are $R>0$ and $M>0$ such that (H1) to (H5) hold.

**(H1) Metric.**
$$g=-N^2dt^2+A^2(d\varpi^2+dz^2)+B^2\varpi^2(d\varphi-\omega dt)^2,\tag{D1.1}$$
where $\nu=\ln N$, $\ln A$, $\ln B$, $\omega$ are axisymmetric functions on $\mathbb R^3$ of class $C^{1,1}$, even in $z$, with $A=B$ on the axis, and for $k=0,1,2$ (for $k=2$ almost everywhere)
$$|\partial^k\nu|+|\partial^k\ln A|+|\partial^k\ln B|\le KM\langle x\rangle^{-1-k},\qquad|\partial^k\omega|\le KM^{3/2}R^{1/2}\langle x\rangle^{-3-k}.\tag{D1.2}$$

**(H2) Fluid.** $\mathcal D$ is an axisymmetric open set, even in $z$, contained in $|x|<R$. Einstein's equations hold almost everywhere. Outside $\mathcal D$ the energy tensor $T$ is zero. In $\mathcal D$, $T_{ab}=(\varepsilon+p)u_au_b+pg_{ab}$ with $u$ parallel to $\partial_t+\Omega\partial_\varphi$. The pressure is continuous on $\mathbb R^3$, positive in $\mathcal D$ and zero outside $\mathcal D$.

**(H3) Law.** $\varepsilon=\varepsilon(p)$ in $\mathcal D$ with a nondecreasing function $\varepsilon:(0,\infty)\to[0,\infty)$. Jumps are allowed. $\varepsilon(0+)$ may be positive or zero.

**(H4) Rotation.** $\Omega$ is continuous on $\overline{\mathcal D}$, $|\Omega|\le K(M/R^3)^{1/2}$, and on every vertical segment in $\mathcal D$ it is Lipschitz with constant $K(M/R^3)^{1/2}/R$.

**(H5) Exterior.** $M>0$, and the region $|x|>R$ is isometric to a region of the Kerr spacetime with mass $M$ and spin parameter $a\in\mathbb R$ that contains a neighbourhood of infinity and lies in $r>0$, outside a horizon if there is one. The isometry maps $\partial_t,\partial_\varphi$ to the corresponding Killing fields of Kerr and the equator $z=0$ to the equator of Kerr.

*Comments.* The bound (D1.2) on $\nu$ and the field equations give $\varepsilon\le CM/R^3$. The size $M^{3/2}$ in the bound on $\omega$ is that of a body whose velocities are at most of the order of $(M/R)^{1/2}$. (H4) allows angular velocities up to any fixed multiple of the Kepler value, of either sign, rigid or differential. For rigid rotation its last part is empty. The vertical Lipschitz bound restricts the law of differential rotation, see Section 1.7. Nothing is assumed about the topology of $\mathcal D$, the number of its components, the smoothness of $\partial \mathcal D$, or the law beyond monotonicity.

The condition $M>0$ is needed. Kerr with $M=0$ and any $a$ is flat space in spheroidal coordinates. So flat space without a body, with $M=0$ and $0<|a|<R$, has all the other properties, and Theorem D would be false for it. If $M>0$, then $\mathcal D$ is not empty: without matter, (D2.3) in Section 9 tested with $\omega$ gives $\omega=0$, and then the flux of (D2.2) through infinity gives $M=0$.

**Theorem D (PROVED).** For every $K$ there are $e_0>0$ and $C_0$ such that every body in $\mathcal W(K)$ with $M/R\le e_0$ satisfies
$$a^2\le C_0\,\frac{M^3}{R},\qquad\text{that is}\qquad\Big(\frac aM\Big)^2\le C_0\,\frac MR.$$
So for $j\ne0$ there is no body in $\mathcal W(K)$ with $a/M=j$ and $M/R<\min(e_0,j^2/C_0)$.

The two lists of conditions are different. No inclusion between the classes is claimed or excluded. $\mathcal K(K)$ needs no plane of symmetry, asks only for (K1) beyond the chart and its regularity, and gives $a=0$ exactly. $\mathcal W(K)$ admits phase transitions, polytropes of every index and concentrated rotation, and gives $a=0$ only up to $a^2\le C_0M^3/R$.

### 1.5 A statement for every $M/R$

**Proposition E (PROVED).** Let $g$ be a stationary axisymmetric metric of class $C^{1,1}$ with a nonempty open axisymmetric set $\mathcal D_1$ with compact closure and piecewise $C^1$ boundary. In $\mathcal D_1$ let there be a perfect fluid with circular flow, $\varepsilon+p>0$, $p\ge0$, in a chart (D1.1), and let Einstein's equations with this fluid hold almost everywhere in $\mathcal D_1$. Suppose the metric in a one-sided outer neighbourhood of $\partial \mathcal D_1$ is isometric, with the Killing fields preserved, to a region of the Kerr spacetime with mass $M\ge0$ and spin parameter $a\in\mathbb R$ that lies outside a compact set $\mathcal K_1$ and has $\partial\mathcal K_1$ as the image of $\partial \mathcal D_1$. Suppose $\mathcal K_1$ is contained in $r_{BL}>r_+$ if $|a|\le M$, or in $r_{BL}>0$ if $|a|>M$. Then for no constant $k$ is $\partial_t+k\partial_\varphi$ timelike on all of $\mathcal D_1$.

In words: a piece of a circular fluid body cannot replace a compact regular piece of Kerr, if one rigidly rotating frame is timelike on it. An example is a fluid ring for which the vacuum just outside it is isometric to the region just outside a solid torus in the regular part of Kerr. It says nothing about a body that covers the central region of Kerr.

### 1.6 Together with the existence theorem

Fix $j\ne0$ and $K\ge1$.

- *(Necessity, PROVED here.)* There is $e_1(j,K)>0$ such that no body in $\mathcal K(K)\cup\mathcal W(K)$ with $M/R<e_1(j,K)$ has the exterior $\mathrm{Kerr}(M,jM)$. The barotropic law is arbitrary within the class. This is Theorems B and D.
- *(Sufficiency, for one law; proved in the companion text, Theorem 1.1.)* There is $e_0(j)>0$ such that for every $0<e<e_0(j)$ there is a body with the law $p=\varepsilon-\varepsilon_s$, $\varepsilon_s=\frac{3e}{4\pi}(1-\frac{16}5e)$, whose exterior is exactly $\mathrm{Kerr}(e,je)$ and whose flow has a meridional component. Its radius is $1+O(e)$, so $M/R=e(1+O(e))$.

The two statements meet for one law. Take $\mathcal E(p)=\varepsilon_s+p$ and $p_1=\varepsilon_s$ in Corollary C. The bodies of the companion text obey this law, are connected and meet the axis, and satisfy $p\le p_1$ and $\varepsilon_sR^3\le M$ for small $e$. So with this law and these bounds, for given $a/M=j\ne0$ and small $M/R$, a body with an exact Kerr exterior exists if meridional circulation is allowed. It does not exist if the body rotates rigidly, is connected, meets the axis and satisfies (K1) with a given $K$, and $M/R$ is below a bound that depends on $K$. It does not exist either if the body rotates differentially and is in $\mathcal K(K)$ or $\mathcal W(K)$, and $M/R<e_1(j,K)$.

The precise meaning of "circulation is necessary" is therefore this. If a perfect-fluid body with a nondecreasing barotropic law and $M/R<e_1(j,K)$ has the exterior $\mathrm{Kerr}(M,jM)$, $j\ne0$, then it is in neither class. That means that for each of the two classes at least one of the following holds: the flow is not circular; the body has no global chart of the kind that the class requires, (1.3) or (D1.1), with the stated regularity; it violates another condition of the class. The theorems do not say which. The metric of a body with meridional circulation is in general not of the form (1.3). So (K1) and (H1) are conditions on the circular competitors only, and the bodies of the companion text are not compared with them.

"Sufficient" refers to the law $p=\varepsilon-\varepsilon_s$ only. For other laws nothing is claimed here.

### 1.7 What is not covered

- **Bodies outside the classes.** It is not proved that every weakly gravitating circular body lies in one of the classes with a fixed $K$. A sequence of circular bodies with $M/R\to0$ for which $K$ must tend to infinity is not excluded. Examples of what is left open: a compact core with a dilute envelope, and rotation far above the Kepler value in a law without density jump.
- **The gauge.** The existence of the global chart (1.3) or (D1.1), with the stated regularity, is a hypothesis. So are the bounds on the conformal factor in (K1) and (H1), which refer to this chart. One expects (FORMAL) that uniformisation gives the chart if the orbit space is a simply connected surface whose boundary is the axis, with one asymptotically flat end, and if the Killing orbits off the axis are timelike surfaces. This is not proved here and not used.
- **Constants.** $e_0(K)$ in Theorem B comes from a compactness argument. $e_0,C_0$ in Theorem D come from explicit steps, but no value was computed.
- **Laws in $\mathcal K(K)$.** (K3) excludes phase transitions inside the body and polytropes $\rho\propto h^n$ with $0<n<1$. It admits polytropes with $n\ge1$, uniformly scaled, and all laws of Corollary C. $\mathcal W(K)$ and Theorem A have no such restriction.
- **Rotation in $\mathcal K(K)$.** (K4) excludes rotation concentrated, relative to its maximum, on a set of small mass. $\mathcal W(K)$ admits it, but asks for a Lipschitz bound along vertical lines.
- **Rotation laws.** The usual law of differential rotation is $u^tu_\varphi=F(\Omega)$, see the end of Section 3.1. In $\mathcal K(K)$ no condition on $F$ is made beyond the size conditions (K2) and (K4). In $\mathcal W(K)$ the vertical Lipschitz bound in (H4) is a restriction on $F$. To leading order the law gives $|\Omega_z|\le C(M/R^2)\varpi|\Omega_\varpi|$ where $\Omega$ is of the order of $(M/R^3)^{1/2}$ (FORMAL). So the restriction concerns laws for which $\Omega$ varies very fast in the radial direction. We have no proof of Theorem D without this bound.
- **Very small spins in $\mathcal W(K)$.** $0<a^2\le C_0M^3/R$ is not excluded there. For fixed $a/M\ne0$ this does not matter.
- **Reflection symmetry in $\mathcal W(K)$** is assumed, not derived. In Theorem A and in $\mathcal K(K)$ it is not assumed.
- **Strong fields.** Nothing but Proposition E is said when $M/R$ is not small.
- **Existence.** The classes are not empty: for a suitable absolute $K$ and small $M/R$ both contain the static ball of constant density, that is Schwarzschild's interior solution in isotropic coordinates. The class $\mathcal N$ contains the Maclaurin spheroids. We do not exhibit a member of $\mathcal K(K)$ or $\mathcal W(K)$ with $\Omega\ne0$. Slowly and rigidly rotating relativistic stars exist by theorems of Heilig [He] and Makino [Ma]. We did not check their solutions against (K1) to (K4) or (H1) to (H5). So it is expected, but not proved here, that the theorems exclude bodies that do rotate. The truth of the theorems does not depend on it.

### 1.8 Earlier work

"Not found" refers to a search in arXiv, INSPIRE, OpenAlex, Crossref, zbMATH, Semantic Scholar, Zenodo and the public issues of Physics Commons, closed on 28 December 2026. It does not prove that nothing exists. The reference list says which papers were read only in part, or are known only from an abstract or a review.

*Newtonian part.* The sign $Q\le0$ is classical for slow rigid rotation and a density that does not increase outwards. It goes back to Clairaut. For slowly and rigidly rotating polytropes Jang and Makino proved that the equatorial radius exceeds the polar radius [JM]. That a barotropic body with circular flow has a plane of symmetry goes back to Lichtenstein; Lindblom [Li] extended it. The proof in Section 2.1 uses moving planes, a method known from Alexandrov, Serrin and Gidas, Ni and Nirenberg [GNN]. For uniform density the second half of item 4 of Theorem A follows from item 1 and a theorem of Aharonov, Schiffer and Zalcman [ASZ]: if a bounded open set of uniform density has the potential of a point mass in its whole complement, then it is a ball. Euler's equation on the sphere then gives $\Omega=0$. Their theorem does not apply to variable density.

We found no earlier proof of $Q<0$ for a general law, a general $\Omega(\varpi)$ and any speed. But the paper of Friedman and Turkington, *The oblateness of an axisymmetric rotating fluid* [FT], was not available to us. By its title it may contain a part of Theorem A. So we do not claim that Theorem A is new.

*Relativistic part, leading order.* The obstruction is known at leading order in $M/R$ and for slow rotation, without error control. For rigid rotation this was done for uniform density by Cabezas, Martín, Molina and Ruiz [CMMR], for polytropes by Martín, Molina and Ruiz [MMR], for linear laws by Cuchí, Gil-Rivero, Molina and Ruiz [CGMR], and for two concentric layers by Cuchí, Molina and Ruiz [CMR]. Bradley and Fodor [BF] treated rigid rotation at second order in the spin. For uniform density and weak fields their formula gives the relative excess $\frac{25}8R/M$ of the quadrupole over that of Kerr. The closest work on differential rotation is that of Molina and Ruiz [MR]. They computed the moments of a family of differentially rotating bodies with linear laws at leading order. They do not compare them with Kerr, but for this family the obstruction can be read off from their formulas.

*Relativistic part, other work.* Hernandez [Hz] gave an argument that reasonable perfect-fluid sources may not exist, as an indication and not as a theorem. Boyer [Bo] and Abramowicz, Lasota and Muchotrzeb [ALM] gave necessary conditions on a fluid source; the latter say that their conditions do not exclude one for Kerr. Filter and Kleinwächter [FK] conjecture for rigid rotation that no multipole moment is smaller in modulus than that of Kerr. Wolf and Neugebauer [WN] compare a family of hypothetical bodies with the Maclaurin spheroids; the abstract announces no non-existence theorem. Oganesian [Og] argues from mass formulas at second order in $\Omega$ that stationary equilibrium configurations cannot be sources of Kerr; this is not a proof of Theorem B or D. A bound $-MQ/J^2>51/50$ for rigid rotation at second order in the spin is claimed in issue #8853 of Physics Commons [PC], together with formal series for bodies with meridional flow. Pekeris and Frankowski [PF] suggest a search for a differentially rotating source; Theorems B and D limit it for weak fields. Roos [Ro] proved that perfect-fluid layers exist near suitable surfaces in Kerr. So a local argument cannot prove Theorem B or D, and the whole interior has to be used. We found no earlier theorem on exact solutions of the kind of Theorems B and D.

*Gaps of the search.* The papers [FT], of Spyrou [Sp] and of Herlt [Hl] were not read. The last two concern fluid sources of Kerr. The books of Lichtenstein, Wavre and Tassoul on rotating fluid masses were not read, and the older French and German literature is thinly indexed.

### 1.9 Idea of the proofs (FORMAL)

In Newtonian theory let $w=L\Phi$, the change of the potential under an infinitesimal tilt of the axis. It satisfies
$$-\Delta w=4\pi m\,(w+xz\,\Omega^2),\qquad m=\rho'(h)\ge0 .$$
The source $m\,xz\,\Omega^2$ is nonnegative in the quarter space $x,z>0$. The operator $-\Delta-4\pi m$ is positive on functions that are odd in $z$, because $-\Phi_z$ is a positive solution in $z>0$. If the exterior is spherical, then $w=0$ there. A positive solution of $l=2$ type as test function then gives $\int m\,x^2z^2\Omega^2=0$.

In general relativity the exterior is not spherical. But the relative asphericity of the Kerr field at distance $R$ is of order $a^2/R^2$. The rotation that is needed for the angular momentum $aM$ has $\Omega^2R^3/M$ of order at least $a^2/(MR)$, and it produces a relative asphericity of that order. The mismatch is a factor $R/M$. All relativistic corrections carry a factor $M/R$ and are themselves proportional to the rotation or to the asphericity. Theorem B makes this precise by compactness, Theorem D by direct estimates.

## 2. Newtonian bodies: proof of Theorem A

### 2.1 Moving planes for sequences

For $\lambda\in\mathbb R$ let $x^\lambda$ be the reflection of $x$ in the plane $T_\lambda=\{z=\lambda\}$ and $\Sigma_\lambda=\{z>\lambda\}$. The lemma is stated for sequences because Section 5 needs it. For Theorem A take a constant sequence with $e_n=0$, after scaling $G$ into $B_1$.

**Lemma 2.1 (PROVED).** Let $G_n\subset B_1$ be open, $h_n$ Lipschitz on $\mathbb R^3$, $h_n>0$ on $G_n$, $h_n=0$ off $G_n$, $\rho_n=f_n(h_n)$ on $G_n$ with $f_n\ge0$ nondecreasing, $\rho_n=0$ off $G_n$, $0\le\rho_n\le K$. Let $\Phi_n\in C^1(\overline B_4)$ and $|\partial_zh_n-\partial_z\Phi_n|\le e_n\to0$ a.e. in $G_n$. Let $\rho_n\rightharpoonup\rho_0\ne0$ weakly-* in $L^\infty$ and $\Phi_n\to\Phi_0:=\rho_0*|x|^{-1}$ in $C^1(\overline B_4)$. Then there is $\lambda_0\in[-1,1]$ such that

(a) $\rho_0$ is symmetric about $T_{\lambda_0}$, and $\rho_0(x',z_1)\le\rho_0(x',z_2)$ for a.e. $x'$ and a.e. $z_1>z_2>\lambda_0$; $\partial_z\Phi_0<0$ in $\Sigma_{\lambda_0}$;

(b) for every $\eta>0$ there are $c>0$, $n_0$ such that for $n\ge n_0$, every $x'$, and every component $(s_-,s_+)$ of $\{t:(x',t)\in G_n\}$: if $z\in(s_-,s_+)$, then $s_-+z<2\lambda_0+2\eta$. Moreover $\partial_zh_n\le-c$ a.e. in $G_n\cap\Sigma_{\lambda_0+\eta}$.

*Proof.* Let $S(\lambda)$ be the statement $\rho_0(x)\le\rho_0(x^\lambda)$ for a.e. $x\in\Sigma_\lambda$. Folding the integrals gives
$$\Phi_0(x^\lambda)-\Phi_0(x)=\int_{\Sigma_\lambda}\big(\rho_0(y^\lambda)-\rho_0(y)\big)\Big(\frac1{|x-y|}-\frac1{|x-y^\lambda|}\Big)dy\quad(x\in\Sigma_\lambda), \tag{2.1}$$
$$-\partial_z\Phi_0(x)=\int_{\Sigma_\lambda}\big(\rho_0(y^\lambda)-\rho_0(y)\big)\frac{y_z-\lambda}{|x-y|^3}dy\quad(x\in T_\lambda). \tag{2.2}$$
The kernels are positive. So if $S(\lambda)$ holds and $\rho_0$ is not symmetric about $T_\lambda$, both left sides are positive.

Let $\lambda_0$ be the infimum of all $\lambda$ such that $S(\mu)$ holds for all $\mu\ge\lambda$. $S(\mu)$ holds for $\mu\ge1$. For $\lambda<-1$ it would give $\rho_0=0$ a.e. So $\lambda_0\in[-1,1]$. Reflections are continuous in $L^1$, so $S(\lambda_0)$ holds.

*No $\mu>\lambda_0$ is a plane of symmetry.* Suppose $\rho_0$ is symmetric about $T_\mu$, and let $\lambda\in[\lambda_0,\mu)$. For a.e. $y$ with $y_z<\mu$ we have $\rho_0(y)=\rho_0(y^\mu)\le\rho_0((y^\mu)^\lambda)=\rho_0(y-2(\mu-\lambda)e_z)$, since $y^\mu\in\Sigma_\mu\subset\Sigma_\lambda$. Iterating moves the point out of the support, so $\rho_0(y)=0$ for $y_z<\mu$, and by symmetry $\rho_0=0$. This is a contradiction.

*Consequence.* Suppose $\rho_0$ is not symmetric about $T_\mu$ for any $\mu\in[\mu_1,1]$, where $\mu_1\ge\lambda_0$. The function
$$\mathcal Q(x',s,z)=\frac{\Phi_0(x',s)-\Phi_0(x',z)}{z-s}\ (s<z),\qquad \mathcal Q(x',z,z)=-\partial_z\Phi_0(x',z),$$
is continuous on the compact set $\{|x'|\le1,\ |s|,|z|\le7/2,\ s\le z,\ \mu_1\le(s+z)/2\le1\}$ and positive there by (2.1), (2.2). So it is $\ge3c>0$ there, and $\ge2c$ where $\mu_1-\eta'\le(s+z)/2\le1$, for some $c>0$, $\eta'\in(0,\frac14)$. The same quotients of $\Phi_n$ are averages of $-\partial_z\Phi_n$, so they converge uniformly. Let $s<z$ lie in one component of $\{t:(x',t)\in G_n\}$. Then $|h_n(x',s)-h_n(x',z)-\Phi_n(x',s)+\Phi_n(x',z)|\le e_n(z-s)$. This holds for a.e. $x'$ by Fubini, and for every $x'$ by continuity, because a neighbourhood of the segment lies in $G_n$. Hence for $n\ge n_0$, if $(s+z)/2\ge\mu_1-\eta'$,
$$h_n(x',s)-h_n(x',z)\ge c\,(z-s). \tag{2.3}$$
By continuity (2.3) also holds if $s=s_-$ is the lower end of the component. But $h_n(x',s_-)=0$ and $h_n(x',z)>0$. So $(s_-+z)/2<\mu_1-\eta'$ for every $z$ in the component. $\quad(2.4)$

*Symmetry.* Suppose $\rho_0$ is not symmetric about $T_{\lambda_0}$. Then $\mu_1=\lambda_0$ is allowed. Let $\lambda\ge\lambda_0-\eta'$ and $x=(x',z)\in G_n\cap\Sigma_\lambda$, so $\lambda<1$. By (2.4) $s_-<2\lambda_0-2\eta'-z\le2\lambda-z<z$, so $x^\lambda$ lies in the same component. By (2.3) $h_n(x^\lambda)\ge h_n(x)$, and so $\rho_n(x^\lambda)\ge\rho_n(x)$. This holds for a.e. $x\in\Sigma_\lambda$. Passing to the weak limit gives $S(\lambda)$ for all $\lambda\ge\lambda_0-\eta'$, against the choice of $\lambda_0$. So $\rho_0$ is symmetric about $T_{\lambda_0}$. The monotonicity in (a) is $S(\mu)$ for $\mu=(z_1+z_2)/2\ge\lambda_0$, and the sign of $\partial_z\Phi_0$ on $T_\mu$, $\mu>\lambda_0$, is (2.2); for $\mu>1$ it is (2.2) too, since then $\rho_0=0$ in $\Sigma_\mu$.

(b) If $\lambda_0+\eta\ge1$ there is nothing to prove, since $G_n\subset B_1$. Otherwise apply (2.3), (2.4) with $\mu_1=\lambda_0+\eta$. (2.4) gives the first claim, and (2.3) with $s\to z$ the second. $\square$

### 2.2 Structure

*Proof of Theorem A, item 1.* Use Lemma 2.1 with the constant sequence and translate so that $\lambda_0=0$. By (b) for all $\eta$, a component $(s_-,s_+)$ that contains some $z>0$ has $s_-\le-z$. The reflected statement holds too, because (a) is invariant under $z\mapsto-z$ and the lemma applied to the reflected body has the same plane. So every component is an interval $(-\zeta,\zeta)$, and there is only one for a given $x'$. So $G=\{x'\in O,|z|<\zeta(x')\}$ with $O$ open. The sign of $\partial_z\Phi$ is (a). $\Psi:=h-\Phi$ is locally Lipschitz on $G$ and $\partial_z\Psi=0$ a.e. The vertical sections of $G$ are intervals, so $\Psi=\Psi(\varpi)$, and $S=\Psi'(\varpi)/\varpi$ is a function of $\varpi$, defined for a.e. $\varpi$.

(a) gives the evenness and monotonicity of $\rho$ only almost everywhere. They hold at every point, for the following reason. $\Phi$ is even in $z$ by (a), and $h$ is continuous and zero at $(x',\pm\zeta(x'))\notin G$. Since $h-\Phi$ does not depend on $z$ in $G$,
$$h(x',z)=\int_{|z|}^{\zeta(x')}(-\partial_z\Phi)(x',t)\,dt\qquad\text{for every }(x',z)\in G. \tag{2.4a}$$
So $h$ is even in $z$ and strictly decreasing in $|z|$ in $G$, and $\rho=f(h)$ is even in $z$ and nonincreasing in $|z|$, at every point. $\square$

**Lemma 2.2 (PROVED).** On $\{z>0\}$ let $\mu=-\partial_z\rho$. It is a finite nonnegative measure, and $m:=\mu/(-\partial_z\Phi)$ is a locally finite nonnegative measure on $\{z>0\}$. Put $w=L\Phi=z\Phi_x-x\Phi_z$. Then, as measures on $\{z>0\}$,
$$L\rho=m\,(w+xzS),\qquad \partial_z\rho=m\,\partial_z\Phi . \tag{2.5}$$

*Proof.* $\mu\ge0$ by item 1, with mass at most $\int\rho(x',0+)dx'$. For $t\ge0$ let $h_t=\inf\{s>0:f(s)>t\}$. Up to a null set $\{\rho>t\}=\{h>h_t\}$, because level sets of $h$ are graphs over the $x'$ plane in $z>0$ and in $z<0$. (If $h_t=0$ the set is $G$.) So $\rho=\int_0^\infty1_{\{h>h_t\}}dt$. Fix $s=h_t$ and let $O_s=\{x':h(x',0)>s\}$. Then $\{h>s\}\cap\{z>0\}=\{x'\in O_s,0<z<\zeta_s(x')\}$ by (2.4a), and $h=s$ at $z=\zeta_s(x')$.

*$\zeta_s$ is locally Lipschitz on $O_s$, also for $s=0$.* The level $s=0$ is the surface of the body and carries the weight $f(0+)$. There $h=0$ above the surface, so the implicit function theorem is not available. Let $x_0'\in O_s$. $\{h>s\}$ is open, so there are $\delta>0$ and a disc $N\subset O_s$ about $x_0'$, with compact closure, such that $\zeta_s\ge\delta$ on $N$. Let $-\partial_z\Phi\ge c>0$ on the part of $\overline G$ over $N$ with $z\ge\delta/2$, and let $\ell$ be the Lipschitz constant of $h$. Let $x_1',x_2'\in N$. For $\delta/2\le z<\zeta_s(x_1')$ (2.4a) gives $h(x_1',z)-s\ge c(\zeta_s(x_1')-z)$. So if also $c(\zeta_s(x_1')-z)>\ell|x_1'-x_2'|$, then $h(x_2',z)>s$ and $z<\zeta_s(x_2')$. Put $z_1=\zeta_s(x_1')-(\ell/c)|x_1'-x_2'|$. If $z_1>\delta/2$, let $z$ increase to $z_1$. This gives $\zeta_s(x_2')\ge z_1$. If $z_1\le\delta/2$, the same holds because $\zeta_s(x_2')\ge\delta$. Exchange the points to get $|\zeta_s(x_1')-\zeta_s(x_2')|\le(\ell/c)|x_1'-x_2'|$.

*The slope.* On $O_s$ we have $\Phi(x',\zeta_s(x'))+\Psi(x')=s$, by continuity. $\Psi=h(\cdot,0)-\Phi(\cdot,0)$ is locally Lipschitz on $O$, and $\Phi$ is $C^1$. So at a.e. $x'\in O_s$ both $\zeta_s$ and $\Psi$ are differentiable and $\partial_x\zeta_s=-(\Phi_x+xS)/\Phi_z$ at $z=\zeta_s(x')$. As $x'\to\partial O_s$, $h(x',0)\to s$ and therefore $\zeta_s\to0$, by (2.4a). So for $g\in C_c^\infty(\{z>0\})$ integration by parts in $x$ over $O_s$ has no boundary term. With $\sigma_s$ the image of $dx'$ on $O_s$ under $x'\mapsto(x',\zeta_s(x'))$ this gives $\partial_z1_{\{h>s\}}=-\sigma_s$, $\partial_x1_{\{h>s\}}=(\partial_x\zeta_s)\sigma_s$, so
$$L1_{\{h>s\}}=(z\,\partial_x\zeta_s+x)\sigma_s=\frac{z\Phi_x-x\Phi_z+xzS}{-\Phi_z}\,\sigma_s .$$
Integrate over $t$ and use $\mu=\int\sigma_{h_t}dt$. $S(\varpi)$ is defined for a.e. $x'$, hence $\sigma_s$-a.e. $\square$

### 2.3 The sign of $w$

$\rho$ is bounded, so $\Phi\in W^{2,q}_{loc}$ for all $q<\infty$, and $w,\ u:=-\Phi_z$ are in $W^{1,q}_{loc}$, hence in $C^{0,3/4}_{loc}$. On $\{z>0\}$, by Lemma 2.2,
$$-\Delta w=4\pi m(w+xzS),\qquad -\Delta u=4\pi m\,u,\qquad u>0. \tag{2.6}$$
$w=0$ for $x=0$ and for $z=0$, because $\Phi$ is axisymmetric and even in $z$. At infinity $w=O(r^{-3})$ since $L(1/r)=0$ and $\Phi-M/r=O(r^{-3})$.

**Lemma 2.3 (PROVED).** $xz\,w\ge0$ in $\mathbb R^3$.

*Proof.* $w$ is odd in $x$ and in $z$. So it is enough to show $\phi:=\max(-w,0)1_{\{x>0,z>0\}}=0$. $\phi$ is in $W^{1,q}_{loc}$, continuous, zero on $\{z\le0\}\cup\{x\le0\}$ and tends to $0$ at infinity.

*$m\phi^2$ is integrable on $\{z>0\}$.* $m$ lives in $\overline G$, a bounded set. $u$ is superharmonic and positive in $z>0$. Comparison with the harmonic function in a large half ball that equals $u$ on the spherical part and $0$ on the flat part gives $u\ge cz$ on $\overline G\cap\{z>0\}$. Also $\phi\le Cz^{3/4}$ there. So $m\phi^2=\mu\phi^2/u\le C\mu z^{1/2}$, a finite measure.

*Energy.* For $k\ge1$ let $\phi_k=(\phi-1/k)^+$. It has compact support in $\{z>0\}$ and lies in $W^{1,2}\cap C^0$, so it is an admissible test function in (2.6). Where $\phi_k>0$ we have $w=-\phi$. So
$$\int|\nabla\phi_k|^2=4\pi\int m\phi\phi_k-4\pi\int m\,xzS\phi_k\le4\pi\int m\phi\phi_k .$$
Testing the equation of $u$ with $\phi_k^2/u$ gives $\int|\nabla\phi_k|^2=4\pi\int m\phi_k^2+\int u^2|\nabla(\phi_k/u)|^2$. Hence
$$\int u^2|\nabla(\phi_k/u)|^2\le4\pi\int m\,\phi_k(\phi-\phi_k).$$
The integrand on the right is at most $m\phi^2$ and tends to $0$ pointwise, so the right side tends to $0$. On compact subsets of $\{z>0\}$ $\phi_k/u\to\phi/u$ uniformly, so $\nabla(\phi/u)=0$ there. $\{z>0\}$ is connected and $\phi=0$ for $x<0$, so $\phi=0$. $\square$

### 2.4 End of the proof of Theorem A

**Lemma 2.4 (PROVED).** Extend $m$ to $\{z<0\}$ by reflection. Then
$$-Q=\int m\,(xz\,w+x^2z^2S)\,dx ,\qquad 2T=\int\rho\varpi^2S\,dx=\int m\,(-z\Phi_z)\,\varpi^2S . \tag{2.7}$$

*Proof.* $L(xz)=z^2-x^2$, so $Q=\int\rho L(xz)dx$. Let $\eta\in C^\infty(\mathbb R)$ be even, $\eta(s)=0$ for $|s|\le1$, $\eta(s)=1$ for $|s|\ge2$, nondecreasing in $|s|$, and $\eta_\epsilon(z)=\eta(z/\epsilon)$. By (2.5), and its reflection, $-\int\rho L(xz\eta_\epsilon)=\langle L\rho,xz\eta_\epsilon\rangle=\int m(xzw+x^2z^2S)\eta_\epsilon$. The integrand on the right is nonnegative by Lemma 2.3 and increases as $\epsilon\to0$. On the left $L(xz\eta_\epsilon)=(z^2-x^2)\eta_\epsilon-x^2z\eta'(z/\epsilon)/\epsilon$. The last term is bounded and supported in $|z|\le2\epsilon$. So the left side tends to $-Q$. For the second formula, for a.e. $x'$ $\int_0^\infty\rho(x',z)dz=\int_{(0,\infty)}z\,d\mu_{x'}(z)$, where $\mu=dx'\otimes\mu_{x'}$. Multiply by $\varpi^2S(\varpi)$, integrate, and use $\mu=m(-\Phi_z)$ and evenness in $z$. $\square$

*Items 2, 3.* By (2.7) and Lemma 2.3, $-Q\ge\int mx^2z^2S=\frac12\int m\varpi^2z^2S\ge0$. Let $S\ne0$. $m$ and $S$ are even in $z$ and $m=\mu/|\Phi_z|$ in $z>0$, so this and the second formula in (2.7) read
$$-Q\ge\int_{\{z>0\}}\varpi^2S\,\frac{z^2}{|\Phi_z|}\,d\mu,\qquad T=\int_{\{z>0\}}\varpi^2S\,z\,d\mu .$$
By Cauchy and Schwarz $T^2\le P\,(-Q)$. $P$ is finite: $P\le\sup|\Phi_z|\int_O\varpi^2S\,\rho(x',0+)\,dx'$, and $\nabla\Phi$, $S$, $\rho$ and $O$ are bounded. $P$ is positive: $S>0$ on a set of $x'\in O$ of positive measure, over each such $x'$ the measure $\mu_{x'}$ has mass $\rho(x',0+)>0$, and $|\Phi_z|>0$ for $z>0$. In the same way $T>0$. $\mu$ is carried by $\overline G$, where $|\Phi_z|\le Az$, so $P\le AT$. This proves the first chain in (1.2a). By Cauchy and Schwarz $0<J^2\le2TI$, and the second chain follows.

If $Q=0$ then $\int m\varpi^2z^2S=0$, so $S=0$ $m$-a.e., and so $\mu$-a.e. For a.e. $x'\in O$ the measure $\mu_{x'}$ has mass $\rho(x',0+)>0$. So $S(\varpi)=0$ for a.e. $x'\in O$, that is $S=0$ a.e. in $G$.

*Item 4.* If $Q=0$, both terms in (2.7) vanish, so $S=0$ and $w=0$ $m$-a.e. on $\{xz\ne0\}$. By (2.6) $\Delta w=0$ in $\{z>0\}$, with $w=0$ on $z=0$ and at infinity. So $w=0$. Then $\Phi$ is a function of $r$, and so is $\rho$ (as an $L^\infty$ function). It is nonincreasing in $|z|$, hence in $r$. Since $\{\rho>0\}=G$ up to a null set, $G$ agrees with a ball $B=B_{r_0}$ up to a null set. $G$ is open, so $G\subset B$. Write $G=\{x'\in O,|z|<\zeta(x')\}$ as in item 1 and $\ell(x')=(r_0^2-|x'|^2)^{1/2}$. By Fubini a.e. $x'$ with $|x'|<r_0$ is in $O$ and has $\zeta(x')=\ell(x')$. For $x'\in O$ we have $h(x',0)=\int_0^{\zeta(x')}|\Phi_z(x',z)|dz$, because $\partial_zh=\Phi_z$ and $h=0$ at the upper end. So $h(x',0)=\int_0^{\ell(x')}|\Phi_z|dz$ for a.e., and by continuity for every, $x'$ with $|x'|<r_0$. This is positive, so every such $x'$ is in $O$. Since $\Phi_z\ne0$ for $z>0$, also $\zeta(x')=\ell(x')$. So $G=B$. If $\Phi=M/|x|$ near infinity (after the translation the centre must be $0$ by symmetry), then $Q=0$. $\square$

## 3. Relativistic equations

### 3.1 Field equations and conservation law

Let $\Delta_df=f_{\varpi\varpi}+\frac{d-2}\varpi f_\varpi+f_{zz}$, the Laplacian of $\mathbb R^d$ on axisymmetric functions, and let $\nabla f\cdot\nabla g=f_\varpi g_\varpi+f_zg_z$. Put
$$\alpha=e^{2\zeta-2\nu},\quad X=\varpi Be^{-2\nu},\quad v=X(\Omega-\omega),\quad u^t=e^{-\nu}(1-v^2)^{-1/2}. \tag{3.1}$$
$|v|<1$ in $G$ because $u$ is timelike there. The Einstein equations contain
$$\Delta_3\nu+\nabla\nu\cdot\nabla\ln B=4\pi\alpha\Big[(\varepsilon+p)\tfrac{1+v^2}{1-v^2}+2p\Big]+\tfrac12\varpi^2B^2e^{-4\nu}|\nabla\omega|^2, \tag{3.2}$$
$$\Delta_4B=16\pi\alpha\,p\,B, \tag{3.3}$$
$$\Delta_5\omega+\nabla\ln(B^3e^{-4\nu})\cdot\nabla\omega=-16\pi\alpha\,(\varepsilon+p)\frac{\Omega-\omega}{1-v^2}, \tag{3.4}$$
$$\Delta_2\zeta=8\pi\alpha\Big[p+(\varepsilon+p)\tfrac{v^2}{1-v^2}\Big]+\tfrac34\varpi^2B^2e^{-4\nu}|\nabla\omega|^2-|\nabla\nu|^2, \tag{3.5}$$
and the conservation law is
$$\frac{dp}{\varepsilon+p}=-d\nu+\frac{(\Omega-\omega)^2X\,dX-X^2(\Omega-\omega)\,d\omega}{1-v^2}. \tag{3.6}$$

*Derivation.* Let $n=e^{-\nu}(\partial_t+\omega\partial_\varphi)$ and $\hat e=X^{-1}e^{-\nu}\partial_\varphi$, the unit vectors in the Killing directions. For arbitrary metric functions of the form (1.3)
$$\alpha R(n,n)=\Delta_3\nu+\nabla\nu\cdot\nabla\ln B-\tfrac12\varpi^2B^2e^{-4\nu}|\nabla\omega|^2,\qquad \alpha(R^t{}_t+R^\varphi{}_\varphi)=-B^{-1}\Delta_4B,$$
$$\alpha R(n,\hat e)=\tfrac12X\big[\Delta_5\omega+\nabla\ln(B^3e^{-4\nu})\cdot\nabla\omega\big],\qquad \alpha G(\hat e,\hat e)=\Delta_2\zeta-\tfrac34\varpi^2B^2e^{-4\nu}|\nabla\omega|^2+|\nabla\nu|^2 .$$
These identities follow by direct calculation, and `check.py` tests each of them at 40 digits for generic functions. The right sides follow from $R_{ab}=8\pi(T_{ab}-\frac12Tg_{ab})$, $T(n,n)=\frac{\varepsilon+p}{1-v^2}-p$, $T(\hat e,\hat e)=p+(\varepsilon+p)\frac{v^2}{1-v^2}$, $T(n,\hat e)=-(\varepsilon+p)\frac v{1-v^2}$. The right side of (3.6) is $\frac12u^Au^Bdg_{AB}$, summed over $A,B\in\{t,\varphi\}$, by direct calculation. So (3.6) is the last statement of Lemma 3.0.

*Integrability near $\partial G$.* At this point $(1-v^2)^{-1}$ may be unbounded near $\partial G$. The left side of (3.2) is in $L^q_{loc}$ for all $q<\infty$ and the terms on the right are nonnegative. So $(\varepsilon+p)/(1-v^2)\in L^q(G)$, and all right sides of (3.2) to (3.5) may be integrated against bounded functions with compact support. This is all that is used before a bound for $(1-v^2)^{-1}$ in $G$ is proved, in step (ii) of Lemma 4.1 and in Step 3 of Corollary C. By continuity the bound then holds on $\overline G$.

**Lemma 3.0 (conservation law at low regularity, PROVED).** Let the metric be of the form (1.3) or (D1.1), with coefficients in $W^{2,q}_{loc}(\{\varpi>0\})$ as functions of $(\varpi,z)$ for some $q>2$. Let $G_{ab}=8\pi T_{ab}$ hold a.e. in the open axisymmetric set $G$, with $T_{ab}=(\varepsilon+p)u_au_b+pg_{ab}$, $u=u^t(\partial_t+\Omega\partial_\varphi)$ timelike in $G$, $\Omega$ and $p$ continuous in $G$, $p>0$, and $\varepsilon=\mathcal E(p)\ge0$ with $\mathcal E$ nondecreasing. Then $p$ is locally Lipschitz in $G\cap\{\varpi>0\}$ and a.e.
$$\partial_ip=\tfrac12(\varepsilon+p)\,u^Au^B\partial_ig_{AB},\qquad i\in\{\varpi,z\}. \tag{3.6a}$$
If the right side of (3.6a) is bounded near each point of $G$ on the axis, then $p$ is locally Lipschitz in $G$. Every primitive $H=\int^pdp'/(\mathcal E(p')+p')$ is locally Lipschitz where $p$ is, and $\partial_iH=\frac12u^Au^B\partial_ig_{AB}$ a.e.

*Proof.* Use the coordinates $(t,\varphi,\varpi,z)$. The $g_{ab}$ depend on $(\varpi,z)$ only. They are in $W^{2,q}_{loc}$, $q>2$, hence $C^1$. Mollify them in $(\varpi,z)$. The mollified $g^\delta$ converge to $g$ in $W^{2,q}_{loc}$ and in $C^1_{loc}$. $G^a{}_b$ is linear in the second derivatives of the metric, with coefficients that are continuous in the metric, plus a continuous function of the metric and its first derivatives. So $G^a{}_b[g^\delta]\to G^a{}_b[g]$ in $L^q_{loc}$. For the smooth $g^\delta$ the contracted Bianchi identity reads $\partial_a(|g|^{1/2}G^a{}_b)=\frac12|g|^{1/2}G^{ac}\partial_bg_{ac}$. Both sides converge as distributions, so it holds for $g$. In $G$ insert $8\pi T$ and take $b=i$. We have $T^j{}_i=p\,\delta^j_i$ for $i,j\in\{\varpi,z\}$, $T^A{}_i=0$, and nothing depends on $t,\varphi$. So as distributions in $G\cap\{\varpi>0\}$
$$\partial_i(|g|^{1/2}p)=\tfrac12|g|^{1/2}\big[p\,g^{ac}\partial_ig_{ac}+(\varepsilon+p)u^Au^B\partial_ig_{AB}\big].$$
Since $\frac12|g|^{1/2}g^{ac}\partial_ig_{ac}=\partial_i|g|^{1/2}$ and $|g|^{1/2}$ is $C^1$ and positive, this is (3.6a) as distributions. $u$ is timelike and continuous in $G$, so $u^t$ is locally bounded in $G$, and so are $\varepsilon$ and $p$. So $\nabla p$ is locally bounded, $p$ is locally Lipschitz, and (3.6a) holds a.e. On a segment that misses the axis $p$ has the Lipschitz constant $\sup|\nabla p|$, and by continuity of $p$ this extends to segments that meet the axis. This is the second claim. For the last one, $H$ is a locally Lipschitz function of $p>0$, and it is differentiable at $p$ if $\mathcal E$ is continuous there. The other values $p_j$ are countably many. A.e. on $\{p=p_j\}$ we have $\nabla p=0$ and $\nabla H=0$, and since $\varepsilon+p>0$, (3.6a) shows that $u^Au^B\partial_ig_{AB}=0$ there. $\square$

For (1.3) the right side of (3.6) is bounded near points of $G$ on the axis, because $\nu,\omega,X$ have bounded gradients and $(1-v^2)^{-1}$ is locally bounded in $G$. The same holds for (D2.6).

*Rotation laws.* We have $u^t=(-g_{tt}-2\Omega g_{t\varphi}-\Omega^2g_{\varphi\varphi})^{-1/2}$ and $u_\varphi=u^t(g_{t\varphi}+\Omega g_{\varphi\varphi})$. So where $\Omega$ is differentiable
$$\tfrac12u^Au^Bdg_{AB}=d\ln u^t-u^tu_\varphi\,d\Omega , \tag{3.6b}$$
and (3.6) is the usual form $\frac{dp}{\varepsilon+p}=d\ln u^t-u^tu_\varphi\,d\Omega$ of the Euler equation. For a barotropic law $u^tu_\varphi\,d\Omega$ is then exact, which is the usual law $u^tu_\varphi=F(\Omega)$, locally where $d\Omega\ne0$. No $F$ is prescribed in this text, and different components of $G$ may have different $F$. (3.6) itself is used without any differentiability of $\Omega$.

Multiplying (3.4) by $\varpi^2B^3e^{-4\nu}$ gives divergence form in $\mathbb R^3$. For a Kerr exterior $\omega=2J/r^3+O(r^{-4})$, $J=aM$, and the flux through infinity gives
$$J=\int_G\varpi B^2\alpha e^{-2\nu}(\varepsilon+p)\frac{v}{1-v^2}\,dx . \tag{3.7}$$

### 3.2 Kerr in this gauge and a bound for the lapse

**Kerr in this gauge.** With $\kappa=(M^2-a^2)/4$, $\tilde r$ the radius, $r_{BL}=\tilde r+M+\kappa/\tilde r$, $\Delta=r_{BL}^2-2Mr_{BL}+a^2$, $\Sigma=r_{BL}^2+a^2\cos^2\theta$, $\mathcal A=(r_{BL}^2+a^2)^2-\Delta a^2\sin^2\theta$:
$$e^{2\nu_K}=\frac{\Sigma\Delta}{\mathcal A},\quad B_K=1-\frac\kappa{\tilde r^2},\quad\omega_K=\frac{2aMr_{BL}}{\mathcal A},\quad e^{2\zeta_K-2\nu_K}=\frac\Sigma{\tilde r^2}. \tag{3.8}$$
By scaling these are analytic functions of $(M/\tilde r,a/\tilde r,\cos\theta)$ near $M/\tilde r=a/\tilde r=0$, even in $a$ except $\omega_K$. For $a=0$ they do not depend on $\theta$. For $M=0$ the metric is flat and $\nu_K=0$. Hence there are absolute constants $c_*,C$ such that for $M+|a|\le c_*$ and $\tilde r\ge\frac12$, with the corresponding bounds for all derivatives of order $\le2$ (one more power of $\tilde r^{-1}$ per derivative),
$$\nu_K=-\frac M{\tilde r}+O\big(M(M+a^2)\tilde r^{-2}\big),\quad|\partial_\theta\nu_K|\le CMa^2\tilde r^{-3},\quad|\nabla\zeta_K|\le C(M^2+a^2)\tilde r^{-3},\quad|\partial_\theta\zeta_K|\le Ca^2\tilde r^{-2},\quad|\omega_K|\le C|a|M\tilde r^{-3}. \tag{3.9}$$
(For $\zeta_K$: at $a=0$ $\zeta_K=\ln(1-M^2/4\tilde r^2)$.)

**A lower bound for $\nu$.** The next lemma turns a bound on the lapse into smallness of the field. It uses the maximum principle for $-g_{tt}$, for which the dragging terms have a favourable sign.

**Lemma 3.1 (PROVED).** Let a body as in Section 1.2 be given, with any exterior. Let $G\subset B_1$, $e>0$ and $C_1\ge1$. Suppose

(a) $\frac12\le B\le1$ and $|\nabla B|\le C_1e(1+r)^{-3}$ on $\mathbb R^3$;
(b) $\alpha\le C_1$, $\varepsilon+p\le C_1e$, $(1-v^2)^{-1}\le C_1$, $X|\Omega|\le C_1$ in $G$;
(c) $X|\omega|\le\frac12$ on $\mathbb R^3$ and $X\omega\to0$ at infinity.

There are $C$ and $e_1>0$ that depend only on $C_1$ such that $-Ce(1+r^2)^{-1/2}\le\nu\le0$ if $e\le e_1$.

*Proof.* Of Section 1.2 the proof uses the field equations, $\varepsilon\ge0$, $p\ge0$, $T=0$ off $G$ and the limits of the metric functions at infinity. It uses no Kerr exterior.

*Upper bound.* By (3.2) $\nabla\cdot(B\nabla\nu)\ge0$ on $\mathbb R^3$, and $\nu\to0$. The maximum principle gives $\nu\le0$.

*An inequality.* Let $\xi=\partial_t$ and $V=-g(\xi,\xi)=e^{2\nu}(1-X^2\omega^2)$. By (c) $V>0$. $\xi$ is a Killing field, so $\nabla_a\xi_b$ is antisymmetric and $\Box\xi_b=-R_{bc}\xi^c$. Hence
$$\Box V=-2\nabla_a\xi_b\nabla^a\xi^b+2R(\xi,\xi) .$$
Let $E_b=V^{-1/2}\xi^a\nabla_a\xi_b=\frac12V^{-1/2}\nabla_bV$. This is the electric part of the 2-form $\nabla_a\xi_b$ with respect to the unit vector $V^{-1/2}\xi$. For a 2-form in signature $(-,+,+,+)$ the square is at least $-2|E|^2$. So $-2\nabla_a\xi_b\nabla^a\xi^b\le4|E|^2=|\nabla V|^2/V$, and
$$\Box\ln V=\frac{\Box V}V-\frac{|\nabla V|^2}{V^2}\le\frac{2R(\xi,\xi)}V .$$
For functions of $(\varpi,z)$ we have $\Box f=(\alpha B)^{-1}\nabla\cdot(B\nabla f)$ with the flat divergence of $\mathbb R^3$, since $|\det g|^{1/2}=\varpi B\alpha$ in the coordinates $(t,\varphi,\varpi,z)$. With $U=\frac12\ln V$ and $R(\xi,\xi)=8\pi\big[(\varepsilon+p)(u\cdot\xi)^2-\frac12V(\varepsilon-p)\big]$ this reads
$$\nabla\cdot(B\nabla U)\le8\pi\alpha B\Big[(\varepsilon+p)\frac{(u\cdot\xi)^2}V-\frac{\varepsilon-p}2\Big],\qquad\frac{(u\cdot\xi)^2}V=\frac{(1-X^2\omega^2+X^2\Omega\omega)^2}{(1-v^2)(1-X^2\omega^2)} . \tag{3.10}$$
By (b), (c) the right side is at most $C_2e$ in $G$. It is zero off $G$. (`check.py` tests the exact form of (3.10), with the dropped square, and the formula for $u\cdot\xi$.)

*Comparison.* Let $\vartheta=(1+r^2)^{-1/2}$. Then $\Delta_3\vartheta=-3(1+r^2)^{-5/2}$ and $|\nabla\vartheta|=r(1+r^2)^{-3/2}$. By (a), and since $r(1+r)^{-3}\le(1+r^2)^{-1}$,
$$\nabla\cdot(B\nabla\vartheta)\le-\tfrac32(1+r^2)^{-5/2}+C_1e(1+r^2)^{-5/2}\le-(1+r^2)^{-5/2}$$
for small $e$. On $B_1$ the last term is at most $-2^{-5/2}$. So $\nabla\cdot\big(B\nabla(U+2^{5/2}C_2e\,\vartheta)\big)\le0$ on $\mathbb R^3$. $U$ is in $W^{2,q}_{loc}$ and tends to $0$ at infinity. By the minimum principle $U\ge-2^{5/2}C_2e\,\vartheta$. Finally $e^{2\nu}\ge V$, so $\nu\ge U$. $\square$

## 4. Scaling and uniform estimates

A body of class $\mathcal K(K)$ with a Kerr exterior is called *centred* if the ball of radius $R$ that contains $G$ can be taken with its centre at the centre of Kerr, that is at the point $h_0=0$ in (4.3). In Sections 4 to 7 Theorem B is proved for centred bodies, for every $K$. Lemma 4.2 at the end of this section reduces the general case to this one.

Suppose Theorem B is false for centred bodies and some $K$. Then there is a sequence of centred bodies of class $\mathcal K(K)$ with Kerr exteriors, $e_n=M_n/R_n\to0$, and $(\Omega_n,a_n)\ne(0,0)$. If $\Omega_n=0$, then (3.4) and the maximum principle give $\omega=0$, so $a_n=0$ by (3.7). So $\Omega_n\not\equiv0$ for all $n$. We choose units with $R_n=1$, so $M=e$, and the origin at the centre of Kerr, so $G\subset B_1$. The index $n$ is dropped when no confusion is possible. $C,c>0$ denote constants that depend on $K$ only, and statements hold for $n$ large. Put
$$\nu=-e\Phi,\quad B=1+e^2\hat B,\quad\zeta=e^2\hat\zeta,\quad\omega=e^{3/2}\hat\omega,\quad\varepsilon=e\hat\rho,\quad p=e^2\hat p,\quad\Omega=e^{1/2}\hat\Omega,$$
$$\Lambda=\hat\Omega-e\hat\omega,\qquad \hat h=\frac1e\int_0^p\frac{dp'}{\mathcal E(p')+p'},\qquad w_*:=\sup_G|\hat\Omega|\in(0,K^{1/2}]. \tag{4.1}$$
$\hat h$ is finite by the argument in Section 1.1, applied to (3.6), see Lemma 3.0. Extend $\hat h$ by $0$ off $G$. (K2), (K3) say: $\hat\rho=\hat f(\hat h)$ in $G$ with $\hat f:(0,\max\hat h]\to(0,K]$ nondecreasing and Lipschitz with constant $K$. (3.6) becomes
$$d\hat h=d\Phi+\hat S,\qquad\hat S=\frac{\Lambda^2XdX-eX^2\Lambda\,d\hat\omega}{1-v^2},\qquad v^2=eX^2\Lambda^2. \tag{4.2}$$

**Lemma 4.1 (PROVED).** For $n$ large:

1. $|B-1|\le Ce^2(1+r)^{-2}$, $|\nabla B|\le Ce^2(1+r)^{-3}$, $|\zeta|\le Ce^2$, $|\alpha-1|\le Ce$.
2. $|e\hat\omega|\le w_*$, $|\Lambda|\le2w_*$, $v^2\le Cew_*^2$, $|\hat\omega|\le Cw_*(1+r)^{-3}$, $|\nabla\hat\omega|\le Cw_*(1+r)^{-4}$.
3. $J^2\le Ce^3w_*^2$, so $a^2\le Cew_*^2$.
4. $|\Phi|\le C(1+r)^{-1}$, $|\nabla\Phi|\le C(1+r)^{-2}$, $\|\Phi\|_{C^{1,1/2}(B_4)}\le C$; $\hat h,\hat p\le C$; $\hat h$ is Lipschitz with constant $C$.
5. $|\hat S-\varpi\Lambda^2d\varpi|\le Ce\varpi w_*^2$.

*Proof.* (i) *$\nu\le0$, $\alpha$, $B$.* By (3.2) $\nabla\cdot(B\nabla\nu)\ge0$ and $\nu\to0$, so $\nu\le0$. By (K1) $\alpha\le e^{4K}$ in $G$, and by (K2) $p\le K^2e$. By (3.3) $\Delta_4B\ge0$, and $B\to1$, so $0<B\le1$. $B-1$ is minus the Newtonian potential in $\mathbb R^4$ of a source that is bounded by $Ce$ and supported in $B_1$. So $|B-1|\le Ce(1+r)^{-2}$, $|\nabla B|\le Ce(1+r)^{-3}$. This is the first bound with $e$ instead of $e^2$. Moreover $X\le e^{2K}\varpi$.

(ii) *Rotation.* Let $\beta=B^3e^{-4\nu}$ and $\mathbf a=\varpi^2\beta$. For $n$ large $\frac18\le\beta\le e^{4K}$ on $\mathbb R^3$. Let $\bar s=\sup_G|\Omega|=e^{1/2}w_*$. $(\omega-\bar s)^+$ has compact support. Here only $|v|<1$ in $G$ is known, and Section 3.1 justifies the integrals. Testing the divergence form of (3.4) with $(\omega-\bar s)^+$ gives $\int\mathbf a|\nabla(\omega-\bar s)^+|^2=16\pi\int_G\mathbf a\alpha(\varepsilon+p)\frac{(\Omega-\omega)(\omega-\bar s)^+}{1-v^2}\le0$. So $\omega\le\bar s$, and similarly $\omega\ge-\bar s$. This gives $|\Lambda|\le2w_*$ and, as $X\le C$ on $B_1$, $v^2\le Cew_*^2\le\frac12$ in $G$.

In $\mathbb R^5$ (3.4) reads $\nabla\cdot(\beta\nabla\omega)=-16\pi\beta\alpha(\varepsilon+p)(\Omega-\omega)/(1-v^2)$. The right side is bounded by $Ce\cdot e^{1/2}w_*$ and vanishes off $B_1$. Near infinity $\omega=O(r^{-3})$, $\nabla\omega=O(r^{-4})$. $\beta$ is bounded above and below, so the Green function of $\nabla\cdot(\beta\nabla)$ in $\mathbb R^5$ is at most $C|x-y|^{-3}$ (Section 11, item 3). Hence $|\omega|\le Ce^{3/2}w_*(1+r)^{-3}$, that is $|\hat\omega|\le Cw_*(1+r)^{-3}$. No bound on $\nabla\nu$ was used. (3.7) gives $|J|\le Ce\,e^{1/2}w_*$, and $a=J/M$. This is item 3.

(ii') *$\Phi$ is bounded.* The hypotheses of Lemma 3.1 hold for $n$ large, by (i), (ii) and $X|\omega|\le C(1+r)e^{3/2}(1+r)^{-3}$. So $0\le\Phi\le C(1+r)^{-1}$. In particular $|\beta-1|\le Ce$.

(iii) *The exterior map.* In $r>1$ the metric is vacuum. The functions $\nu,B,\omega,\zeta$ are real analytic there for $\varpi>0$, since they solve the nonlinear elliptic system (3.2) to (3.5) without matter, whose principal part is the Laplacian and whose other terms are analytic in $\varpi>0$, the unknowns and their first derivatives (Section 11, item 8). Use the complex coordinate $s=z+i\varpi=re^{i\theta}$. The isometry with Kerr near infinity induces a conformal map $F$ of the orbit half planes; after a reflection $z\mapsto-z$, which is a symmetry of Kerr, it is holomorphic with $F'\to1$. ($|F'|\to1$ because $\zeta-\nu\to0$ on both sides.) The function $\varpi B$ is the square root of minus the determinant of the metric on the Killing directions, so $\varpi B=\operatorname{Im}(F+\kappa/F)$ near infinity by (3.8). By (3.3) $\varpi B$ is harmonic in the half plane for $r>1$, and it vanishes on the axis. So its odd extension is harmonic in $r>1$, and it is $\operatorname{Im}H$ with $H$ holomorphic, real on the axis and single-valued (the flux of an odd function through a circle vanishes). Choosing the additive real constant of $H$ we have $H=F+\kappa/F$ near infinity and
$$H(s)=s+h_0+\sum_{k\ge1}h_ks^{-k},\qquad h_k\in\mathbb R. \tag{4.3}$$
The origin is fixed by
$$h_0=0. \tag{4.4}$$
This is a translation along the axis. For a centred body it is consistent with $G\subset B_1$. By (i) $|\operatorname{Im}(H-s)|\le Cer^{-1}$, so $|h_k|\le C e(9/8)^k$ from the Fourier coefficients on $r=9/8$, and $H-s=O(er^{-1})$ for $r\ge5/4$, with derivatives. Since $|\kappa|\le Ce$, $F:=\frac12(H+\sqrt{H^2-4\kappa})$ is holomorphic in $r\ge5/4$,
$$F(s)=s+\sum_{k\ge1}f_ks^{-k},\quad f_k\in\mathbb R,\qquad|F-s|\le Cer^{-1},\ |F'-1|\le Cer^{-2}. \tag{4.5}$$
By analytic continuation, for $r\ge5/4$,
$$\nu=\nu_K\circ F,\quad\omega=\omega_K\circ F,\quad\zeta=\zeta_K\circ F+\ln|F'|. \tag{4.6}$$
With (3.9) this gives, for $r\ge\frac54$, $|\nabla\Phi|\le C(1+r)^{-2}$ and $|\nabla\hat\omega|\le Cw_*(1+r)^{-4}$. The second derivatives of $\Phi$ and $\hat\omega$ are bounded there by $C$ and $Cw_*$.

(iv) *Gradients in the interior.* Let $\eta$ be a smooth radial cut-off, $\eta=1$ for $r\le\frac{11}8$, $\eta=0$ for $r\ge\frac32$, and let $\mathbf u=\eta\hat\omega$ on $\mathbb R^5$. By (3.4), and because $\hat\omega$, $\nabla\hat\omega$ are $O(w_*)$ and $\nabla\beta=O(e)$ on the support of $\nabla\eta$ by (iii),
$$\nabla\cdot(\beta\nabla\mathbf u)=g_1,\quad|g_1|\le Cw_*,\quad g_1=0\text{ off }B_{3/2},\qquad\text{so}\quad\Delta_5\mathbf u=g_1-\nabla\cdot\big((\beta-1)\nabla\mathbf u\big).$$
For $\frac54<q<\infty$ the Calderón-Zygmund inequality gives $\|\nabla\mathbf u\|_{L^q(\mathbb R^5)}\le C_q\big(w_*+e\|\nabla\mathbf u\|_{L^q(\mathbb R^5)}\big)$. The norm on the right is finite, since $\omega\in W^{2,q}_{loc}(\mathbb R^5)$. So for $n$ large $\|\nabla\mathbf u\|_{L^q(\mathbb R^5)}\le C_qw_*$. The volume of axisymmetric functions on $\mathbb R^5$ is a multiple of $\varpi^2dx_3$, so $\varpi^2|\nabla\hat\omega|^2$ is bounded in $L^q(B_{11/8})$, $B_{11/8}\subset\mathbb R^3$, by $C_qw_*^2$ for every $q<\infty$.

Divide (3.2) by $-e$: $-\Delta_3\Phi=\nabla\ln B\cdot\nabla\Phi+g_2$, where $g_2$ consists of the matter terms, which are bounded since $\hat\rho\le K$, $p/e\le K^2$, and of $\frac12e^2\varpi^2B^2e^{4e\Phi}|\nabla\hat\omega|^2$. So $\|g_2\|_{L^q(B_5)}\le C_q$, and $|\nabla\ln B|\le Ce$, $|\Phi|\le C$. Interior estimates bound $\Phi$ in $W^{2,q}(B_{9/2})$ and in $C^{1,1/2}(\overline B_4)$. Now $\nabla\ln\beta=O(e)$ on $B_4$. (3.4) is an equation for $\hat\omega$ with bounded drift and with a right side that is $O(w_*)$. Interior estimates give $|\nabla\hat\omega|\le Cw_*$ on $B_2$. This completes item 2 and the bounds for $\Phi$ in item 4.

By (4.2) and $|\nabla X|\le C$ on $B_1$, $|\nabla\hat h|\le C$ in $G$. $\hat h=0$ on $\partial G$, so $\hat h\le C$ and the extension is Lipschitz: a segment that leaves $G$ passes through zeros of $\hat h$. $d\hat p/d\hat h=\hat\rho+e\hat p$ gives $\hat p\le C$. So $p\le Ce^2$, and (i) can be repeated with $e^2$ in place of $e$. This is the bound for $B$ in item 1.

(v) The right side of (3.5) is bounded by $Ce^2(1+r)^{-4}$, and $\zeta=\ln B=O(e^2)$ on the axis. $\zeta\to0$ at infinity. The integral of the Green function of the half plane, $\frac1{2\pi}\ln\frac{|s-\bar s'|}{|s-s'|}$, against $(1+|s'|)^{-4}$ is bounded. So $|\zeta|\le Ce^2$ and $|\alpha-1|\le Ce$. 

(vi) Write $X=\varpi Y$. Then $Y=1+O(e)$, $\nabla Y=O(e)$, $XdX=\varpi Y^2d\varpi+\varpi^2YdY$, and item 5 follows from (4.2). $\square$

**Lemma 4.2 (the centre of the ball, PROVED).** For every $K\ge1$ there is $e_2(K)>0$ with the following property. Let a body of class $\mathcal K(K)$, with radius $R$, have the exterior $\mathrm{Kerr}(M,a)$, let $\Omega\not\equiv0$ and $M/R<e_2(K)$. Then it is a centred body of class $\mathcal K(27K)$ with radius $3R$.

*Proof.* Take $R=1$, $M=e$, and the origin at the centre of the ball, which is on the axis. So $G\subset B_1$, and $h_0$ in (4.3) is free. $C$ depends on $K$ only and $e$ is small. Steps (i) and (ii) in the proof of Lemma 4.1 use $G\subset B_1$ and small $e$, but not the position of the centre of Kerr. They give $|B-1|\le Ce(1+r)^{-2}$ and $a^2\le Cew_*^2\le Ce$. The construction of $H$ in step (iii) up to (4.3) does not use it either. As there, $\varpi B=\operatorname{Im}H$ and $H(s)=s+h_0+O(e)$ for $r\ge\frac54$. Put $s_0=-h_0\in\mathbb R$. We claim $|s_0|<\frac74$.

*The map $F$.* Suppose $|s_0|\ge\frac74$. Let $\mathcal U=\{r\ge\frac54,\ |s-s_0|\ge\frac18\}$. The disc $|s-s_0|\le\frac18$ lies in $r\ge\frac{13}8$. On $\mathcal U$ $|H|\ge\frac18-Ce$ and $|\kappa|\le Ce$. So $F:=\frac12H\big(1+(1-4\kappa/H^2)^{1/2}\big)$ is holomorphic near $\mathcal U$, $F+\kappa/F=H$ and $F=s-s_0+O(e)$. It is the map $F$ of step (iii), since that is the root that tends to infinity. In the open upper half plane $\operatorname{Im}F\,(1-\kappa/|F|^2)=\operatorname{Im}H=\varpi B>0$, so $\operatorname{Im}F>0$. The Kerr functions (3.8) are analytic for $\tilde r\ge\frac1{32}$, because $M/\tilde r$ and $|a|/\tilde r$ are small there. $\mathcal U\cap\{\varpi>0\}$ is connected and $\nu,\omega$ are analytic on it. So by analytic continuation $\nu=\nu_K\circ F$, $\omega=\omega_K\circ F$ and $\varpi B=(\varpi_KB_K)\circ F$ on $\mathcal U$, where $\varpi_K=\operatorname{Im}F$.

*A conserved flux.* In vacuum (3.2) and the divergence form of (3.4) give, with $\mathbf a=\varpi^2B^3e^{-4\nu}=BX^2$,
$$\nabla\cdot\big(B\nabla\nu-\tfrac12\mathbf a\,\omega\nabla\omega\big)=0 . \tag{4.7}$$
The flux of this field through a surface of revolution is $2\pi$ times the integral of $\mathcal J=\varpi B\,{*(d\nu-\frac12X^2\omega\,d\omega)}$ over the generating curve, with the Hodge star of the half plane. The star of a 1-form is invariant under holomorphic maps, and $X=\varpi Be^{-2\nu}$. So $\mathcal J$ is the pullback under $F$ of the same form $\mathcal J_K$ for the Kerr functions (3.8).

Let $\Gamma$ be the half circle $|s-s_0|=\frac18$ in the upper half plane, oriented outwards. The ball inside contains no matter, because it does not meet $B_1$. The field in (4.7) is continuous there and smooth off the axis, and the axis has codimension 2. So its flux through the sphere is zero and $\int_\Gamma\mathcal J=0$.

On the other hand $\int_\Gamma\mathcal J=\int_{F(\Gamma)}\mathcal J_K$. $\mathcal J_K$ is smooth and closed on $\{\operatorname{Im}\ge0,\ \tilde r\ge\frac1{32}\}$, and it vanishes along the real axis, where $\varpi_KB_K=0$. The curves $F_\tau=(1-\tau)F+\tau(s-s_0)$ on $\Gamma$, $0\le\tau\le1$, stay in this set, since $|F_\tau|\ge\frac18-Ce$ and $\operatorname{Im}F_\tau\ge0$, and their end points stay on the real axis, because $F$ is real there. So by Stokes's theorem the integral over $F(\Gamma)$ equals that over the half circle $\tilde r=\frac18$, and this equals the one over every larger half circle. For $\tilde r\to\infty$ $B_K\partial_{\tilde r}\nu_K=M\tilde r^{-2}(1+o(1))$ and $\mathbf a_K\omega_K\partial_{\tilde r}\omega_K=O(\tilde r^{-5})$. So $2\pi\int_\Gamma\mathcal J=4\pi M\ne0$. This is a contradiction, and the claim is proved.

*End.* Translate so that $h_0=0$. Then $G$ lies in a ball of radius $1$ about a point at distance less than $\frac74$ from the origin, so $G\subset B_3$. With $R'=3R$ we have $R'^3=27R^3$ and $R'^2=9R^2$. So (K2) holds with $27K$, (K3) with $9K$, and (K1), (K4) do not contain $R$. $\square$

## 5. The Newtonian limit is a ball at rest

**Lemma 5.1 (PROVED).** After passing to a subsequence: $\Phi_n\to\Phi_0$ in $C^1(\overline B_4)$, $\hat h_n\to\hat h_0$ uniformly, and there are $0<r_1\le1$ and a nondecreasing Lipschitz $f_0:(0,\infty)\to[0,K]$ with $\hat f_n\to f_0$ locally uniformly (after constant extension) and $\hat f_n(0+)\to f_0(0+)$, such that

1. $\Phi_0$ is radial, $\Phi_0=1/r$ for $r\ge1$, $\Phi_0'<0$ for $r>0$; $\hat h_0=(\Phi_0(r)-\Phi_0(r_1))1_{\{r<r_1\}}$; $\hat\rho_n\to\rho_0:=f_0(\hat h_0)1_{\{r<r_1\}}$ in $L^1$, $-\Delta\Phi_0=4\pi\rho_0$.
2. $w_{*n}\to0$.
3. $G_n=\{r<\mathcal R_n(\theta)\}$ with $\mathcal R_n$ Lipschitz, $\mathcal R_n\to r_1$ uniformly. For every $\delta>0$ there is $c>0$ with $\partial_r\hat h_n\le-c$ on $\overline{G_n}\cap\{r\ge\delta\}$ for $n$ large.

*Proof.* *Convergence.* Lemma 4.1 and the theorem of Arzelà and Ascoli give $\Phi_n\to\Phi_0$, $\hat h_n\to\hat h_0$, $\hat f_n\to f_0$, and $\hat\rho_n\rightharpoonup\rho_0$, $\hat\Omega_n^21_{G_n}\rightharpoonup S_0$ weakly-* in $L^\infty$. By (3.2) $-\Delta\Phi_n=4\pi\hat\rho_n+O(e)$ on $B_4$. By (4.6), (3.9), (4.5) $\Phi_n\to1/r$ for $r\ge5/4$, and by unique continuation of harmonic functions $\Phi_0=1/r$ for $r>1$. So $-\Delta\Phi_0=4\pi\rho_0$, $\Phi_0=\rho_0*|x|^{-1}$, $\int\rho_0=1$.

*Moving planes.* By item 5 of Lemma 4.1 $|\partial_z\hat h_n-\partial_z\Phi_n|=|\hat S_z|\le Ce_n$. So Lemma 2.1 applies. $\Phi_0=1/r$ near infinity forces $\lambda_0=0$.

*Claim: $\rho_0=f_0(\hat h_0)$ a.e. on $\{\hat h_0>0\}$, $\rho_0=0$ a.e. on $\{\hat h_0=0\}$, and the convergence is in $L^1$.* On compact subsets of $\{\hat h_0>0\}$ $\hat h_n$ is bounded below for large $n$, so they lie in $G_n$ and $\hat\rho_n=\hat f_n(\hat h_n)\to f_0(\hat h_0)$ uniformly. Let $\eta>0$, $\tau_n=\sup|\hat h_n-\hat h_0|$. By Lemma 2.1(b) and reflection, for a.e. $x'$ the set $\{t\geq2\eta:(x',t)\in G_n\}$ is an interval starting at $2\eta$ or empty: a component with lower end $s_-\ge\eta$ would contain $z$ with $s_-+z\ge2\eta$. On it $\partial_z\hat h_n\le-c(\eta)$ and $\hat h_n=0$ at its upper end. So $\{t\ge2\eta:(x',t)\in G_n,\hat h_n\le\tau_n\}$ has length at most $\tau_n/c(\eta)$. Therefore $\int_{\{\hat h_0=0,|z|\ge2\eta\}}\hat\rho_n\to0$. Let $\eta\to0$.

*Reduction to Theorem A.* $\rho_0\ne0$, so $f_0(\hat h_0)\not\equiv0$. Let $h_*=\inf\{t:f_0(t)>0\}$ and $G'=\{\hat h_0>h_*\}$. $f_0$ is continuous, so $\rho_0>0$ on $G'$ and $\rho_0=0$ a.e. off $G'$. On compact subsets of $\{\hat h_0>0\}$ (4.2) and Lemma 4.1 give in the weak limit $\nabla\hat h_0=\nabla\Phi_0+S_0\varpi e_\varpi$, $S_0\ge0$. So $(G',(\hat h_0-h_*)^+,f_0(h_*+\cdot),S_0)$ is a body of class $\mathcal N$. Its potential is $1/r$ near infinity. By Theorem A, $S_0=0$ a.e. on $G'$, $G'$ is a ball, and it is centred at $0$; $\rho_0$ and $\Phi_0$ are radial and $\rho_0$ is nonincreasing. So $\Phi_0'=-r^{-2}\int_{B_r}\rho_0<0$ for $r>0$.

*Item 2.* By (K4) $w_{*n}^2\le K\int\hat\rho_n\hat\Omega_n^2/\int\hat\rho_n$. $\hat\rho_n\to\rho_0$ in $L^1$ and $\hat\Omega_n^21_{G_n}\rightharpoonup S_0$, so the right side tends to $K\int\rho_0S_0=0$.

*Item 3.* By item 2 and Lemma 4.1 $\hat S_n\to0$ uniformly, so $\sup_{G_n}|\nabla\hat h_n-\nabla\Phi_0|\to0$. This gives the last claim and $\epsilon_n:=\sup_{G_n}|D\hat h_n|\to0$. $\hat h_0>0$ on $G'\ni0$. So there is $\delta>0$ with $\hat h_n\ge\tau>0$ on $B_{2\delta}$ and $B_{2\delta}\subset G_n$ for large $n$. On a ray from $0$ the part of $G_n$ in $r\ge\delta$ is an interval that starts at $r=\delta$, since on another component $\hat h_n$ would start from $0$ at the lower end and decrease. So $G_n=\{r<\mathcal R_n(\theta)\}$ with $\mathcal R_n\ge2\delta$. If $\hat h_n(r,\theta_1)>\epsilon_n|\theta_1-\theta_2|$, then the arc from $(r,\theta_1)$ to $(r,\theta_2)$ stays in $G_n$. Since $\hat h_n(\mathcal R_n(\theta_1)-t,\theta_1)\ge ct$, this gives $\mathcal R_n(\theta_2)\ge\mathcal R_n(\theta_1)-(\epsilon_n/c)|\theta_1-\theta_2|$. So $\mathcal R_n$ is Lipschitz with a constant that tends to $0$, and a subsequence converges uniformly to a constant $r_1\in[2\delta,1]$. Then $\{\hat h_0>0\}=B_{r_1}$: inside, $\hat h_n(r,\theta)\ge c(\mathcal R_n-r)$. There $\nabla\hat h_0=\nabla\Phi_0$ and $\hat h_0=0$ at $r_1$. This proves the rest of item 1. $\square$

**The derivative of the density.** Let $\hat f_n'$ be a Borel version of the derivative with values in $[0,K]$, and
$$m_n=\hat f_n'(\hat h_n)1_{G_n}dx+\hat f_n(0+)\frac{\mathcal R_n^2}{|\partial_r\hat h_n|}\,d\sigma\Big|_{r=\mathcal R_n}, \tag{5.1}$$
where $\sigma$ is the area on the unit sphere of directions. Since $\hat\Omega_n\in C^0(\overline G_n)$, $\nabla\hat h_n$ is continuous on $\overline G_n$. The unit outer normal is $-\nabla\hat h_n/|\nabla\hat h_n|$ a.e. on $\partial G_n$ and the area element is $\mathcal R_n^2|\nabla\hat h_n|/|\partial_r\hat h_n|d\sigma$. So as distributions
$$\nabla\hat\rho_n=m_n\nabla\hat h_n,\qquad L\hat\rho_n=m_nL\hat h_n . \tag{5.2}$$
$m_n\ge0$ has total mass $\le C$. Moreover, weakly as measures,
$$m_n\rightharpoonup m_0:=f_0'(\hat h_0)1_{B_{r_1}}dx+\frac{f_0(0+)}{|\Phi_0'(r_1)|}\,dS_{r_1}, \tag{5.3}$$
where $dS_{r_1}$ is the area of the sphere $r=r_1$. For the surface part the factors converge uniformly by Lemma 5.1. For the bulk part: $\partial_r[\hat f_n(\hat h_n)]=\hat f_n'(\hat h_n)\partial_r\hat h_n$ converges weakly-* to $\partial_r[f_0(\hat h_0)]=f_0'(\hat h_0)\Phi_0'$ on compact subsets of $\{0<r<r_1\}$, and $\partial_r\hat h_n\to\Phi_0'\ne0$ uniformly there. The densities are bounded by $K$, so the remaining small sets do not matter. $m_0$ is radial, and differentiating $-\Delta\Phi_0=4\pi\rho_0$ gives
$$-\Delta(\partial_x\Phi_0)=4\pi m_0\,\partial_x\Phi_0 . \tag{5.4}$$

**Lemma 5.2 (PROVED).** $\int|z|\varpi^2\Lambda_n^2\,dm_n\ge cw_{*n}^2$ for $n$ large.

*Proof.* Let $\Psi=\hat h_n-\Phi_n$ on $\overline G_n$, so $d\Psi=\hat S\in C^0(\overline G_n)$. We claim
$$\int\hat\rho\,\varpi\Psi_\varpi dx=-\int z\varpi\Psi_\varpi\,\partial_z\hat h\,dm_n+\int\Psi_z\big[z\varpi\,\partial_\varpi\hat h\,dm_n+2z\hat\rho\,dx\big]. \tag{5.5}$$
Both sides are continuous in $\Psi$ for the norm of $C^1(\overline G_n)$, and $G_n$ is star-shaped with Lipschitz boundary, so we may take $\Psi$ smooth and axisymmetric on $\mathbb R^3$. Then $\varpi\Psi_\varpi=\partial_z(z\varpi\Psi_\varpi)-z\varpi\Psi_{\varpi z}$. With (5.2) the first term gives the first term on the right. In the second, $-\int\hat\rho z\varpi\,\partial_\varpi\Psi_z\,\varpi d\varpi dz\,2\pi=2\pi\int\Psi_z\partial_\varpi(\hat\rho z\varpi^2)d\varpi dz$, which is the last term. By Lemma 4.1, item 5, $\Psi_\varpi=\varpi\Lambda^2+O(ew_*^2)$ and $\Psi_z=O(ew_*^2)$. So
$$\int\hat\rho\varpi^2\Lambda^2dx\le C\int|z|\varpi^2\Lambda^2dm_n+Cew_*^2 .$$
It remains to bound the left side below. $\Lambda^2\ge\frac12\hat\Omega^2-e^2\hat\omega^2\ge\frac12\hat\Omega^2-Ce^2w_*^2$. By (K4) and $\int\hat\rho_n\to1$, $\int\hat\rho\hat\Omega^2\ge w_*^2/(2K)$. The part with $\varpi<\delta$ contributes at most $2\pi K\delta^2w_*^2$. With $\delta^2=1/(8\pi K^2)$ we get $\int\hat\rho\varpi^2\hat\Omega^2\ge\delta^2w_*^2/(4K)$. $\square$

## 6. The nonspherical parts

Put $q=D\Phi$, $b=D\hat B$, $k=D\hat\zeta$. These measure the deviation from spherical symmetry. No spherical background is subtracted. $D$ is a derivation, and $D(\nabla f\cdot\nabla g)=\nabla Df\cdot\nabla g+\nabla f\cdot\nabla Dg$ because $D$ generates rotations of the $(\varpi,z)$ plane. Let $\mathbf q=q\cos\varphi=L\Phi$ on $\mathbb R^3$; let $\mathbf b=b\,n_1$ on $\mathbb R^4$, where $\varpi$ is the distance from the $z$ axis and $n_1$ is the first component of the unit vector in $S^2$; let $k$ be a function on $\mathbb R^2$, odd in $\varpi$, since $\hat\zeta$ is even. Then $\mathbf q,\mathbf b,k$ are rotation derivatives of $\Phi,\hat B,\hat\zeta$ in $\mathbb R^3,\mathbb R^4,\mathbb R^2$ and commute with the Laplacians $\Delta_3,\Delta_4,\Delta_2$. Norms:
$$\|q\|^2=\int_{\mathbb R^3}|\nabla\mathbf q|^2=\pi\int\Big(|\nabla q|^2+\frac{q^2}{\varpi^2}\Big)\varpi\,d\varpi dz,\quad\|b\|^2=\int_{\mathbb R^4}|\nabla\mathbf b|^2=\frac{4\pi}3\int\Big(|\nabla b|^2+\frac{2b^2}{\varpi^2}\Big)\varpi^2d\varpi dz,$$
$$\|k\|^2=\int_{\mathbb R^2}|\nabla k|^2\ge\frac12\int_{\varpi>0}\frac{k^2}{\varpi^2}d\varpi dz. \tag{6.1}$$
The integrals over $d\varpi dz$ are over $\varpi>0$; the last inequality is Hardy's. All norms are finite: locally by regularity ($W^{2,q}_{loc}$), and for $r\ge2$ by (4.6), (3.9), (4.5), which give $q=O(r^{-3})$, $b=O(r^{-3})$, $k=O(r^{-2})$, and one more power for gradients. (For $b$: $\varpi B=\operatorname{Im}H$, and $s+h_1/s$ gives a spherical $B$.)

**Lemma 6.1 (exterior control, PROVED).** For $r\ge2$, $\ |q|\le C\big(a^2+e^2\|k\|\big)r^{-3}$.

*Proof.* Let $E=sF'-F=-\sum_{j\ge1}(j+1)f_js^{-j}$. Then $E'=sF''$. Since $D=\partial_\theta$ acts on a function of $s$ as $is\,d/ds$, (4.6) gives, for $r\ge5/4$ and with complex numbers read as vectors in the $(z,\varpi)$ plane,
$$e\,q=-(\partial_\theta\nu_K)\circ F-d\nu_K(F)[iE],\qquad e^2k=(\partial_\theta\zeta_K)\circ F+d\zeta_K(F)[iE]-\operatorname{Im}\frac{E'}{F'} . \tag{6.2}$$
Here $isF'=iF+iE$, the vector $iF$ is the rotation field at $F$, and $D\ln|F'|=\operatorname{Re}(isF''/F')=-\operatorname{Im}(E'/F')$. Let $\mathcal A=\{\frac32<r<3\}$ and use $L^2(\mathcal A)$ norms. By (6.2), (3.9), (4.5)
$$\|\operatorname{Im}E'\|\le e^2\|k\|_{L^2(\mathcal A)}+Ca^2+C(e^2+a^2)\|E\|+Ce\|E'\| .$$
$E'=\sum_{j\ge2}c_js^{-j}$ with real $c_j$. By orthogonality of $\sin j\theta$ and of $\cos j\theta$, $\|E'\|^2=2\|\operatorname{Im}E'\|^2$. Comparing term by term, $\|E\|\le3\|E'\|$. $\|k\|_{L^2(\mathcal A)}\le C\|k\|$ by (6.1). Since $e,a^2\to0$ (Lemma 4.1), $\|E'\|\le C(e^2\|k\|+a^2)$. Next $\|E'\|^2\ge c\sum c_j^2(5/3)^{-2j}$, by integrating over $\frac32<r<\frac53$ only. So for $r\ge2$
$$|E|\le\sum_{j\ge2}\frac{|c_j|r^{1-j}}{j-1}\le\frac4r\sum_{j\ge2}|c_j|2^{-j}\le\frac Cr\Big(\sum c_j^2(5/3)^{-2j}\Big)^{1/2}\Big(\sum(5/6)^{2j}\Big)^{1/2}\le\frac Cr(e^2\|k\|+a^2).$$
Insert this and (3.9) in the first formula of (6.2), and divide by $e=M$. $\square$

**Equations.** Apply $L$, or its analogue, to (3.2), (3.3), (3.5) in scaled form. $D\alpha=2\alpha(e^2k+eq)$, $DB=e^2b$, $D\hat h=q+\hat S_\theta$ with $\hat S_\theta=z\hat S_\varpi-\varpi\hat S_z$, $D\hat p=(\hat\rho+e\hat p)D\hat h$. By (5.2)
$$-\Delta_3\mathbf q=4\pi\alpha\,m_n(q+\hat S_\theta)\cos\varphi+\mathcal E_1, \tag{6.3}$$
$$-\Delta_4\mathbf b=-16\pi n_1\Big\{\alpha B(\hat\rho+e\hat p)(q+\hat S_\theta)+\hat pB\,D\alpha+e^2\alpha\hat p\,b\Big\}, \tag{6.4}$$
$$-\Delta_2k=2\nabla\Phi\cdot\nabla q-8\pi\big\{\alpha(\hat\rho+e\hat p)(q+\hat S_\theta)+\hat p\,D\alpha\big\}-D\mathcal R_3 , \tag{6.5}$$
where $\mathcal R_3=8\pi\alpha(\hat\rho+e\hat p)\frac{X^2\Lambda^2}{1-v^2}+\frac34e\varpi^2B^2e^{4e\Phi}|\nabla\hat\omega|^2$ and
$$\mathcal E_1=\cos\varphi\big\{12\pi e\alpha(\hat\rho+e\hat p)(q+\hat S_\theta)+4\pi(\hat\rho+3e\hat p)D\alpha\big\}+L\mathcal R_1+L\big(\nabla\Phi\cdot\nabla B/B\big),$$
$$\mathcal R_1=8\pi\alpha(\hat\rho+e\hat p)\frac{v^2}{1-v^2}+\tfrac12e^2\varpi^2B^2e^{4e\Phi}|\nabla\hat\omega|^2 .$$
To see (6.3) write (3.2) as $-\Delta_3\Phi=4\pi\alpha(\hat\rho+3e\hat p)+\mathcal R_1+\nabla\Phi\cdot\nabla B/B$, using $\frac{1+v^2}{1-v^2}=1+\frac{2v^2}{1-v^2}$. Similarly (3.5) divided by $e^2$ is $\Delta_2\hat\zeta=8\pi\alpha\hat p+\mathcal R_3-|\nabla\Phi|^2$.

Set
$$\delta_n=\max\big(\|q_n\|,\|b_n\|,\|k_n\|,w_{*n}^2\big)>0 .$$

**Lemma 6.2 (PROVED).** For every $\mathbf g=g(\varpi,z)\cos\varphi$ with $\|g\|^2=\int|\nabla\mathbf g|^2<\infty$: $\ |\langle\mathcal E_1,\mathbf g\rangle|\le Ce\,\delta_n\|g\|$.

*Proof.* By item 5 of Lemma 4.1 $|\hat S_\theta|\le Cw_*^2\le C\delta_n$. We use (6.1) for $q,b,k$ and for $g$, and that $\hat\rho,\hat p$ live in $B_1$. The first bracket in $\mathcal E_1$ is bounded by $Ce(|q|+\delta_n)+C(e^2|k|+e|q|)$ on $B_1$. Paired with $|g|\varpi$ this gives $Ce\delta_n\|g\|$, because $q^2/\varpi$, $g^2/\varpi$, $k^2/\varpi^2$ are integrable over $d\varpi dz$ with the bounds of (6.1). For $L\mathcal R_1$: $\langle L\mathcal R_1,\mathbf g\rangle=-\int\mathcal R_1L\mathbf g$, $|L\mathbf g|\le r|\nabla\mathbf g|$, and $\mathcal R_1\le Cew_*^21_{B_1}+Ce^2w_*^2\varpi^2(1+r)^{-8}$, so $\|r\mathcal R_1\|_{L^2}\le Cew_*^2$. For the last term,
$$L\Big(\frac{\nabla\Phi\cdot\nabla B}B\Big)=\cos\varphi\Big\{\frac{\nabla q\cdot\nabla B+e^2\nabla\Phi\cdot\nabla b}B-\frac{e^2b\,\nabla\Phi\cdot\nabla B}{B^2}\Big\}$$
a.e., and as distributions, since $\nabla\Phi\cdot\nabla B/B$ is bounded and its derivatives are locally integrable, so the axis, which has codimension 2, carries no extra term. The three parts, paired with $g$, are at most
$$Ce^2\int|\nabla q|(1+r)^{-3}|g|\varpi\le Ce^2\|q\|\,\|g\|,\quad Ce^2\Big(\int|\nabla b|^2\varpi^2\Big)^{1/2}\Big(\int g^2|\nabla\Phi|^2\Big)^{1/2}\le Ce^2\|b\|\,\|g\|,$$
$$Ce^4\Big(\int b^2\Big)^{1/2}\Big(\int g^2\varpi^2(1+r)^{-10}\Big)^{1/2}\le Ce^4\|b\|\|g\|,$$
all over $d\varpi dz$. In the second $g^2|\nabla\Phi|^2\le C\frac{g^2}\varpi\cdot\varpi(1+r)^{-4}$. $\square$

## 7. Proof of Theorem B

Divide by $\delta_n$. After passing to a subsequence, $\mathbf q_n/\delta_n\rightharpoonup\mathbf q_*=q_*\cos\varphi$ weakly in $\dot W^{1,2}(\mathbb R^3)$, and the measures $\lambda_n:=\alpha m_n\Lambda_n^2/\delta_n$ converge weakly to an axisymmetric measure $\lambda_*\ge0$ supported in $\overline B_{r_1}$. They have bounded mass because $\Lambda_n^2\le4w_*^2\le4\delta_n$.

**Step 0. Compactness.** Let $\mathbf g_n\rightharpoonup\mathbf g$ and $\mathbf p_n\rightharpoonup\mathbf p$ weakly in $\dot W^{1,2}(\mathbb R^3)$. Then
$$\int\alpha\,\mathbf p_n\mathbf g_n\,dm_n\to\int\mathbf p\,\mathbf g\,dm_0,\qquad\int|\mathbf g_n-\mathbf g|^2dm_n\to0. \tag{7.1}$$
In the bulk part of $m_n$ the densities are bounded and converge weakly-*, and $\mathbf g_n,\mathbf p_n$ converge strongly in $L^2(B_1)$ by Rellich's theorem. In the surface part write the integrals over directions $\sigma$. We have $\int_{S^2}|\mathbf g_n(\mathcal R_n\sigma)-\mathbf g_n(r_1\sigma)|^2d\sigma\le C\sup|\mathcal R_n-r_1|\,\|\nabla\mathbf g_n\|^2_{L^2}$ by Cauchy and Schwarz along rays, and the trace $W^{1,2}(B_{r_1})\to L^2(\partial B_{r_1})$ is compact. The coefficients converge uniformly by Lemma 5.1. This proves (7.1).

**Step 1. The limit equation.** By item 5 of Lemma 4.1 $\hat S_\theta=z\varpi\Lambda^2+O(e\varpi w_*^2)$. So for $\mathbf g=g\cos\varphi$, Lipschitz with compact support, (6.3), (7.1) and Lemma 6.2 give
$$\int\nabla\mathbf q_*\cdot\nabla\mathbf g=4\pi\int\mathbf q_*\mathbf g\,dm_0+4\pi\int z\varpi\cos\varphi\;\mathbf g\,d\lambda_* . \tag{7.2}$$

**Step 2. $\mathbf q_*=0$ for $r>r_1$.** By Lemma 6.1 and item 3 of Lemma 4.1 $|q_n|\le C(ew_*^2+e^2\delta_n)r^{-3}\le Ce\delta_n$ for $r\ge2$. So $\mathbf q_*=0$ for $r>2$. By (7.2) $\mathbf q_*$ is harmonic for $r>r_1$, so it vanishes there. This is the step in which the Kerr exterior enters.

**Step 3. A positive solution with $l=2$.** Let $\mathcal Y=xz/r^2=\sin\theta\cos\theta\cos\varphi$. There is a continuous, locally Lipschitz $\chi$ on $[0,\infty)$, $\chi=r^2(1+O(r^2))$ at $0$, with $-\Delta(\chi\mathcal Y)=4\pi m_0\chi\mathcal Y$ and $\chi>0$ on $(0,r_1]$. *Existence:* for $r<r_1$ the equation is $(r^2\chi')'=6\chi-4\pi f_0'(\hat h_0)r^2\chi$ with bounded $f_0'(\hat h_0)$. It is solved near $0$ by iterating the integral equation for $\chi/r^2$, and then continued. At $r_1$ impose the jump $\chi'(r_1+)-\chi'(r_1-)=-4\pi f_0(0+)\chi(r_1)/|\Phi_0'(r_1)|$, and continue by $(r^2\chi')'=6\chi$. *Positivity:* let $U=-\Phi_0'>0$ on $(0,\infty)$. By (5.4) $U$ satisfies the same equation with $2$ in place of $6$, with the same jump rule. So $(r^2(\chi'U-\chi U'))'=4\chi U$ without a jump. The bracket is $0$ at $r=0$. So as long as $\chi>0$ the quotient $\chi/U$ increases, and $\chi$ has no zero.

**Step 4. $w_{*n}^2/\delta_n\to0$.** Use $\chi\mathcal Y$, cut off for $r>2$, in (7.2). $\mathbf q_*$ vanishes for $r>r_1$, so the equation of $\chi\mathcal Y$ tested with $\mathbf q_*$ gives
$$0=\int\nabla\mathbf q_*\cdot\nabla(\chi\mathcal Y)-4\pi\int\mathbf q_*\chi\mathcal Y\,dm_0=4\pi\int\frac{\chi}{r^2}\,z^2\varpi^2\cos^2\varphi\,d\lambda_* .$$
$\lambda_*\ge0$ and $\chi>0$, so $\lambda_*(\{z\varpi\ne0\})=0$. Hence $\int|z|\varpi^2d\lambda_*=0$, and since $|z|\varpi^2$ is continuous, $\int|z|\varpi^2\Lambda_n^2dm_n/\delta_n\to0$. By Lemma 5.2 $w_{*n}^2/\delta_n\to0$. In particular $\lambda_*=0$, because $\Lambda_n^2/\delta_n\to0$ uniformly.

**Step 5. $\mathbf q_*=0$.** Now $-\Delta\mathbf q_*=4\pi m_0\mathbf q_*$, $\mathbf q_*\in\dot W^{1,2}$, $\mathbf q_*=0$ for $r>r_1$. $m_0$ is radial, so each coefficient $y_l(r)$, $l\ge1$, of $\mathbf q_*$ with respect to $P_l^1(\cos\theta)\cos\varphi$ satisfies $(r^2y_l')'=l(l+1)y_l-4\pi m_0r^2y_l$ in the sense of measures on $(0,\infty)$. $y_l$ is continuous there, so $y_l(r_1)=0$. The jump of $y_l'$ at $r_1$ is proportional to $y_l(r_1)$, so $y_l'(r_1-)=0$. For $r<r_1$ the coefficients are bounded on compact subsets of $(0,r_1]$, so $y_l=0$ by uniqueness for linear ordinary differential equations.

**Step 6. Strong convergence.** Test (6.3) with $\mathbf q_n/\delta_n^2$; this is allowed by the decay in Section 6. Lemma 6.2, $|\hat S_\theta|\le Cw_*^2$ and (7.1) with $\mathbf p=\mathbf g=0$ give
$$\frac{\|q_n\|^2}{\delta_n^2}\le4\pi\int\alpha\Big(\frac{|\mathbf q_n|^2}{\delta_n^2}+\frac{Cw_*^2}{\delta_n}\frac{|\mathbf q_n|}{\delta_n}\Big)dm_n+Ce\to0 .$$
Test (6.4) with $\mathbf b_n/\delta_n^2$. By (6.1) $\int_{B_1}|q||b|\varpi^2d\varpi dz\le C\|q\|\|b\|$, and in the same way for $|k||b|$, with a factor $e^2$, and for $b^2$, with a factor $e^2$. So $\|b_n\|^2/\delta_n^2\le C\frac{\|b_n\|}{\delta_n}\big(\frac{\|q_n\|+w_*^2}{\delta_n}+e\big)\to0$. Test (6.5) with $k_n/\delta_n^2$. Here
$$\int|\nabla\Phi||\nabla q||k|d\varpi dz\le\Big(\int|\nabla q|^2\varpi\Big)^{1/2}\Big(\int|\nabla\Phi|^2\frac{k^2}\varpi\Big)^{1/2}\le C\|q\|\|k\|,$$
since $|\nabla\Phi|^2k^2/\varpi\le C\,\varpi(1+r)^{-4}k^2/\varpi^2$. The braces in (6.5) are supported in $B_1$ and contribute at most $C(\|q\|+w_*^2+e^2\|k\|+e\|q\|)\|k\|$. Finally $\int kD\mathcal R_3=-\int\mathcal R_3Dk$ in the plane, and $\mathcal R_3\le Cw_*^2(1_{B_1}+e\varpi^2(1+r)^{-8})$, so this is at most $Cw_*^2\|k\|$. So $\|k_n\|/\delta_n\le C(\|q_n\|+w_*^2)/\delta_n+Ce\to0$.

Steps 4 and 6 give $\max(\|q_n\|,\|b_n\|,\|k_n\|,w_{*n}^2)/\delta_n\to0$. By definition this maximum is $1$. This contradiction proves Theorem B for centred bodies, with some $e_0^c(K)>0$.

*The general case.* Put $e_0(K)=\min\big(e_2(K),3e_0^c(27K)\big)$. Let a body of class $\mathcal K(K)$ have the exterior $\mathrm{Kerr}(M,a)$ and $M/R<e_0(K)$. If $\Omega\not\equiv0$, then by Lemma 4.2 it is a centred body of class $\mathcal K(27K)$ with radius $3R$ and $M/(3R)<e_0^c(27K)$. The case that is already proved gives $\Omega\equiv0$, a contradiction. So $\Omega\equiv0$, and then $\omega=0$ by (3.4) and the maximum principle, and $a=0$ by (3.7). $\square$

**Remark (why the argument fails with circulation, FORMAL).** A meridional flow of the same order adds to (3.6) a term that is not of the form $\varpi\Lambda^2d\varpi$ with a positive coefficient. Then $\lambda_*$ in (7.2) has no sign, and Step 4 gives nothing. This is consistent with the existence theorem of the companion text.

**Remark (size of the obstruction, FORMAL).** For small rotation $-Q$ is of order $w_*^2$ in scaled units by Theorem A, item 3. Kerr has $-Q=a^2\le Cew_*^2$. The mismatch is a factor of order $R/M$.

## 8. Proof of Corollary C

Choose units with $R=1$ and the origin at the centre of the ball, which is on the axis. The position of the centre of Kerr is not used. Let $\Lambda_0$ be the Lipschitz constant of $\mathcal E$ on $[0,p_1]$ in the original units, and $\varepsilon_s,p_1$ the values in the new units. The numbers $p_1/\varepsilon_s$, $\mathcal E(p_1)/\varepsilon_s$ and $\Lambda_0$ do not depend on the units. $C$ depends on them and on $K$. "For small $e$" has the corresponding meaning. If $\Omega=0$, then $a=0$ by (3.4) and (3.7). Let $\Omega>0$ without loss of generality.

*Step 1. (K2) without the velocity, (K3), (K4).* $\varepsilon\le\mathcal E(p_1)\le C\varepsilon_s\le Ce$ and $p\le p_1\le C\varepsilon_s\le C\varepsilon$. Further $|\mathcal E(p_1')-\mathcal E(p_2')|\le\Lambda_0\sup(\mathcal E+p)\,|\int dp/(\mathcal E+p)|\le Ce|\int dp/(\mathcal E+p)|$. (K4) holds with constant $1$. It remains to bound $\Omega^2$ by $Ce$.

*Step 2. $B$ and the sign of $\omega$.* Step (i) and the first part of (ii) in the proof of Lemma 4.1 use only $p\le Ce$, (K1) and $|v|<1$ in $G$. They give $\nu\le0$, $\frac12\le B\le1$, $|\nabla B|\le Ce(1+r)^{-3}$ and $0\le\omega\le\Omega$. (For the lower bound test with $\omega^-$.)

*Step 3. The Lorentz factor.* For constant $\Omega$ (3.6) is $dp/(\varepsilon+p)=d\ln u^t$. $G$ is connected, so $\ln u^t=\int_0^pdp'/(\mathcal E+p')+c_0$ in $G$. $G$ is bounded, open and meets the axis, so there is $x_0\in\partial G$ on the axis. There $p=0$ and $v=0$. $v$ is continuous on $\overline G$, so $c_0=\lim\ln u^t=-\nu(x_0)\le K$. The integral is at most $p_1/\varepsilon_s$. So $u^t\le C$, and since $\nu\le0$, $(1-v^2)^{-1}=(u^te^\nu)^2\le C$.

*Step 4. The dragging.* Let $\bar w=\omega/\Omega\in[0,1]$ and $\beta=B^3e^{-4\nu}\in[\frac18,e^{4K}]$. In $\mathbb R^5$ $-\nabla\cdot(\beta\nabla\bar w)=16\pi\beta\alpha(\varepsilon+p)(1-\bar w)/(1-v^2)$. The right side lies in $[0,Ce]$ and vanishes off $B_1$. As in (ii) of the proof of Lemma 4.1 $\bar w\le Ce(1+r)^{-3}\le\frac12$ for small $e$.

*Step 5. $G$ has volume at least $c$.* Integrate (3.2), written as $\nabla\cdot(B\nabla\nu)=B[\ldots]$. The flux at infinity is $4\pi M=4\pi e$. The matter terms contribute at most $Ce|G|$. The remaining term is $\frac12\int\mathbf a|\nabla\omega|^2=8\pi\int_G\mathbf a\alpha(\varepsilon+p)\frac{(\Omega-\omega)\omega}{1-v^2}dx$ with $\mathbf a=\varpi^2\beta$, by (3.4) tested with $\omega$. Here $\mathbf a(\Omega-\omega)\omega=BX^2(\Omega-\omega)\omega=Bv^2\bar w/(1-\bar w)\le C$. So this term is at most $Ce|G|$ as well, and $|G|\ge c$. Since $G\subset B_1$, there is $x_1\in G$ with $\varpi(x_1)\ge c$.

*Step 6. $\Omega\le C$ and $|\nu|\le Ce$.* $X\ge\varpi B\ge\frac12\varpi$, because $\nu\le0$. So $1>v(x_1)=X\Omega(1-\bar w)\ge c\,\Omega$. Hence $\Omega\le C$, $X\Omega\le C$ in $G$ and $X\omega\le C(1+r)\Omega\bar w\le Ce$ on $\mathbb R^3$. The hypotheses of Lemma 3.1 hold for small $e$, and $|\nu|\le Ce$.

*Step 7. $\Omega^2\le Ce$.* Move from $x_1$ in the direction $e_\varpi$ to the first point $y\in\partial G$. By Step 3 $(1-v^2)^{-1}$ is bounded in $G$, so $v(y)^2<1$ and $u^t$ is continuous at $y$ from inside. There $p=0$, so $u^t(y)=e^{c_0}$, that is $1-v(y)^2=e^{-2\nu(y)+2\nu(x_0)}\ge1-Ce$. So $v(y)^2\le Ce$. Since $v(y)=X(y)\Omega(1-\bar w)\ge c\,\Omega$, we get $\Omega^2\le Ce$, which is the last part of (K2).

So the body is in $\mathcal K(K')$ with $K'$ depending on the law and $K$, and Theorem B applies. $\square$

## 9. Proof of Theorem D

**Notation of this section.** It is independent of Sections 2 to 8. Equations, lemmas and propositions carry the letter D. The body is called $\mathcal D$, and $\hat a=a/R$ is the scaled spin parameter. $\Phi$ is now the Newtonian potential with the usual sign, negative near the body, so it is minus the $\Phi$ of the earlier sections. $L=z\partial_y-y\partial_z$ is the rotation about the $x$ axis. $C$ and $c>0$ denote constants that depend only on $K$ and may change from line to line. "For small $e$" means for $0<e\le e_0(K)$. The end of a proof is marked QED.

### 9.1 Equations

**Units.** From here on lengths are measured in units of $R$, so $R=1$, $M=e$ and $a=\hat a$. Define $\Phi,\rho,P,w,O$ by
$$\nu=e\Phi,\quad\varepsilon=e\rho,\quad p=e^2P,\quad\omega=e^{3/2}w,\quad\Omega=e^{1/2}O,\quad O_*=O-ew .\tag{D2.1}$$
Let $q=NB$, $\lambda=B\varpi/N$, $\zeta=\ln A$. The velocity relative to the zero angular momentum frame is $U=\lambda(\Omega-\omega)=e^{1/2}\hat U$ with $\hat U=\lambda O_*$, and $\Gamma=(1-U^2)^{-1/2}$. All of $\Phi,\ln q/e,\zeta/e,w$ have derivatives of order $\le2$ bounded by $C$, with the decay of (D1.2). By (H4) $|O|\le K$, so $|\hat U|\le C\varpi$ and $1\le\Gamma^2\le2$ for small $e$.

For the metric (D1.1) let $E=T(n,n)$ with the unit normal $n$ of $t=$ const and let $S_{\hat\varphi\hat\varphi}$, $S_{\hat\varpi\hat\varpi}+S_{\hat z\hat z}$ be the stresses. For the fluid $E+S=\varepsilon+3p+2(\varepsilon+p)\Gamma^2U^2$, $S_{\hat\varphi\hat\varphi}=p+(\varepsilon+p)\Gamma^2U^2$. Einstein's equations imply, with the flat $\nabla$ and $\mathrm{div}$ of $\mathbb R^3$,
$$\mathrm{div}(q\nabla\nu)=q\big[4\pi A^2(E+S)+\tfrac12\lambda^2|\nabla\omega|^2\big],\tag{D2.2}$$
$$\mathrm{div}(q\lambda^2\nabla\omega)=-16\pi qA^2\lambda^2(\varepsilon+p)\Gamma^2(\Omega-\omega),\tag{D2.3}$$
$$q_{\varpi\varpi}+q_{zz}+\tfrac2\varpi q_\varpi=16\pi qA^2p,\tag{D2.4}$$
$$(\partial_\varpi^2+\partial_z^2)(\zeta+\nu)=8\pi A^2S_{\hat\varphi\hat\varphi}+\tfrac34\lambda^2|\nabla\omega|^2-|\nabla\nu|^2 .\tag{D2.5}$$
These are the usual equations of this gauge. They follow by direct calculation. `check.py` tests them as identities for the Einstein tensor of (D1.1).

*Euler equation.* By Lemma 3.0, whose hypotheses hold since $C^{1,1}\subset W^{2,q}_{loc}$, $p$ is locally Lipschitz in $\mathcal D$ and $\partial_ip=-(\varepsilon+p)a_i$ a.e. for $i=\varpi,z$. The acceleration $a_i=-\frac12u^Au^B\partial_ig_{AB}$ is
$$a_i=\partial_i\nu-\Gamma^2U^2\partial_i\ln\lambda+\Gamma^2U\lambda\,\partial_i\omega .\tag{D2.6}$$
It contains no derivative of $\Omega$, and it is bounded and continuous on $\overline{\mathcal D}$. Put $H=\int^pdp'/(\varepsilon(p')+p')$. Then $\nabla H=-(a_i)$ in $\mathcal D$. (Jumps of $\varepsilon(p)$ are covered by Lemma 3.0.) A point of $\mathcal D$ is joined to a nearest boundary point by a segment in $\mathcal D$, and $\nabla H$ is bounded, so $H$ stays bounded while $p\to0$. Hence the integral converges at $p=0$ and we take $H=\int_0^p$. Let $h=H/e$ in $\mathcal D$, $h=0$ outside $\mathcal D$, and $W=h+\Phi$ in $\mathcal D$. Then $h\in C^1(\mathcal D)$, $\nabla h$ extends continuously to $\overline{\mathcal D}$, $|\nabla h|\le C$, $0<h\le C$ in $\mathcal D$, and
$$\nabla W=\Gamma^2\hat U^2\nabla\ln\lambda-e\Gamma^2\hat U\lambda\nabla w,\qquad\ln\lambda=\ln\varpi+\ln q-2e\Phi .\tag{D2.7}$$
$\rho$ and $P$ are nondecreasing functions of $h$, $\rho=g(h)$, and $dP=(\rho+eP)dh$.

*Reflection.* The metric is even in $z$. (D2.4) determines $p$, (D2.5) and (D2.2) then determine $(\varepsilon+p)\Gamma^2U^2$ and $\varepsilon$, and (D2.3) determines $\Omega$ in $\mathcal D$, where $\varepsilon+p\ge p>0$. So $p,h,W,\Omega$ are even in $z$, and $\rho$ is even almost everywhere.

*Scaled form of (D2.2).* With $a_0=A^2(1+2e\Gamma^2\hat U^2)$,
$$\mathrm{div}(q\nabla\Phi)=q\,s,\qquad s=4\pi a_0\rho+4\pi eA^2P(3+2e\Gamma^2\hat U^2)+\tfrac12e^2\lambda^2|\nabla w|^2 .\tag{D2.8}$$

### 9.2 First bounds

**Lemma D1 (PROVED).** For small $e$:

1. $\rho\le C$, $P\le C\rho$, $P$ is Lipschitz on $\mathbb R^3$ with constant $C$.
2. $q=1+e^2\chi$ with $|\partial^k\chi|\le C\langle x\rangle^{-2-k}$, $k\le2$, and $\chi\in C^2$. Hence $|L\ln q|\le Ce^2|yz|$.
3. $|\nabla(\zeta+\nu)|\le Ce^2$.
4. $|\Phi_z|+|w_z|\le C|z|$, $|w_y|\le C|y|$, $|Lw|\le C|yz|$, and in $\mathcal D$: $|W_z|\le Ce\,\varpi^2|z||O_*|$.
5. $\int\rho\,dx=1+O(e)$, and $|\hat a|\le Ce^{1/2}\big(\int\rho O_*^2\varpi^2dx\big)^{1/2}\le Ce^{1/2}$.

*Proof.* 1. The left side of (D2.8) is bounded and all terms of $s$ are nonnegative, so $\rho\le C$. By monotonicity $P(h)\le h(\rho(h)+eP(h))$, hence $P\le2h\rho$ for small $e$. In $\mathcal D$, $|\nabla P|=(\rho+eP)|\nabla h|\le C$, and $P$ is continuous and vanishes outside $\mathcal D$. A segment that leaves $\mathcal D$ passes through zeros of $P$, so the Lipschitz bound holds globally.

2. The left side of (D2.4) is the Laplacian of $\mathbb R^4=\{(X,z):X\in\mathbb R^3,|X|=\varpi\}$ applied to $q$. The right side is $16\pi e^2qA^2P$, where $qA^2P$ is Lipschitz with constant $C$ and support in the unit ball. $q-1\to0$ at infinity. So $q-1$ is $e^2$ times the Newtonian potential of that function in $\mathbb R^4$, and the usual estimates of a potential with a Lipschitz density give the claim. $\chi$ is even in $x,y,z$, so $|\chi_y|\le C|y|$, $|\chi_z|\le C|z|$ and $|L\chi|\le C|yz|$.

3. $\zeta+\nu$, extended evenly in $\varpi$, is a $C^{1,1}$ function on the plane. By (D2.5) its Laplacian is $e^2F$ with $F=8\pi A^2(P+(\rho+eP)\Gamma^2\hat U^2)+\frac34e\lambda^2|\nabla w|^2-|\nabla\Phi|^2=O(\langle x\rangle^{-4})$. The gradient of the logarithmic potential of $e^2F$ is bounded by $Ce^2$ and tends to zero at infinity, as does $\nabla(\zeta+\nu)$. The difference is harmonic on the plane, hence zero.

4. $\Phi$ and $w$ are even in $x,y,z$ with bounded second derivatives. This gives the first bounds. Then $|Lw|\le|z||w_y|+|y||w_z|\le C|yz|$. By (D2.7) $W_z=\Gamma^2\hat U^2(\partial_z\ln q-2e\Phi_z)-e\Gamma^2\hat U\lambda w_z$ with $|\hat U|\le C\varpi|O_*|$, $\lambda\le C\varpi$ and $|O_*|\le C$.

5. For a function $f$ of $(\varpi,z)$ the form $\varpi q\,{*df}$, with the Hodge star of the conformal plane metric, does not depend on the choice of conformal coordinates, because $\varpi q$ is the square root of minus the determinant of the Killing part of $g$. So the fluxes of (D2.2) and (D2.3) through a large sphere may be computed in Kerr's own coordinates. There $\nu\sim-M/r$ and $\omega\sim2aM/r^3$. The fluxes are $4\pi M$ and $-16\pi aM$. (D2.2) gives $4\pi=\int qs\,dx=4\pi\int\rho\,dx+O(e)$. (D2.3) gives $aM=\int qA^2\lambda^2(\varepsilon+p)\Gamma^2(\Omega-\omega)dx$, that is
$$\hat a=e^{1/2}\int qA^2\lambda^2(\rho+eP)\Gamma^2O_*\,dx .\tag{D3.1}$$
Now use $\rho+eP\le C\rho$ and the Cauchy-Schwarz inequality. QED

**Lemma D2 (Kerr in the annulus, PROVED).** Let $v=L\Phi$. For small $e$, $|v|+|\nabla v|\le C(e^2+\hat a^2)$ for $\frac54\le|x|\le2$.

*Proof.* Let $r,\vartheta$ be Boyer-Lindquist coordinates, $\Delta_K=r^2-2Mr+a^2$, $X=r-M$, $\delta=M^2-a^2=e^2-\hat a^2$. Weyl's coordinates of Kerr are $\varpi_K=\Delta_K^{1/2}\sin\vartheta$, $z_K=X\cos\vartheta$. They are conformal coordinates of the orbit space, and $\varpi_K$ is the square root of minus the determinant of the Killing part. So under the isometry $\varpi_K=q\varpi$, and $z_K$ is a harmonic conjugate of $q\varpi$. After a reflection, if necessary, $\partial_zz_K=\partial_\varpi(q\varpi)$, $\partial_\varpi z_K=-\varpi\partial_zq$. By Lemma D1.2 and since $z_K=0$ for $z=0$, the map $F:x\mapsto(qx_1,qx_2,z_K)$ differs from the identity by $O(e^2)$ in $C^2$ on the annulus.

Let $s^2=\varpi_K^2+z_K^2$. From $\varpi_K^2/(X^2-\delta)+z_K^2/X^2=1$ one finds
$$X^2=\tfrac12\big[s^2+\delta+\big((s^2+\delta)^2-4\delta z_K^2\big)^{1/2}\big].\tag{D3.2}$$
By Lemma D1.5 $\hat a^2\le Ce$, so $\delta$ is small and $X=s+O(\delta)$ in $C^3$ on $\frac98\le s\le\frac94$. Moreover
$$N^2=\frac{\Delta_K(r^2+a^2\cos^2\vartheta)}{(r^2+a^2)^2-a^2\Delta_K\sin^2\vartheta},\qquad\cos\vartheta=z_K/X .$$
$\ln N^2$ is analytic in $(M,a^2,X,\cos^2\vartheta)$ near $M=a^2=0$. It vanishes for $M=0$, and it equals $\ln\frac{X-M}{X+M}$ for $a=0$. So it is $\ln\frac{X-M}{X+M}+O(e\hat a^2)$, and with $X=s+O(\delta)$ it is $\ln\frac{s-M}{s+M}+O(e(e^2+\hat a^2))$ in $C^3$. As a function of $F(x)$ it is $O(e)$ in $C^3$, so composition with $F$ changes it by $O(e\cdot e^2)$ in $C^2$. Hence $\nu(x)=\frac12\ln\frac{|x|-M}{|x|+M}+O(e(e^2+\hat a^2))$ in $C^2$. Apply $e^{-1}L$. QED

### 9.3 The body is a vertical graph

For $\mu>0$ let $\Pi_\mu=\{z<\mu\}$, $x^\mu=(x_1,x_2,2\mu-z)$, $f^\mu(x)=f(x^\mu)$ and $B_r=\{|x|<r\}$.

**Proposition D5 (PROVED).** There is $c_1>0$, an absolute constant, such that for small $e$:

1. $\Phi_z\ge\frac12c_1z$ in $B_2\cap\{0<z\}$.
2. For every $(x_1,x_2)$ the set $\{z:(x_1,x_2,z)\in \mathcal D\}$ is empty or an interval $|z|<Z_0(x_1,x_2)$, and $c\,z\le-h_z\le Cz$ in $\mathcal D\cap\{z>0\}$.

*Proof.* Let $d_\mu=\Phi^\mu-\Phi$ in $\Pi_\mu$. Let $\mathcal S(\mu)$ be the statement $d_\mu(x)\ge c_1\mu(\mu-z)$ for $x\in\overline B_2\cap\Pi_\mu$.

*(a) Ordering.* Let $\mu\in(0,2]$ and suppose $\mathcal S(\mu')$ holds for all $\mu'\in[\mu,1)$ (no condition if $\mu\ge1$). Claim: if $x\in\Pi_\mu$ and $x^\mu\in \mathcal D$, then the segment from $x$ to $x^\mu$ lies in $\mathcal D$ and $h(x)\ge h(x^\mu)$. For $\mu\ge1$ there is no such $x$, since $\mathcal D\subset B_1$. Let $\mu<1$, $b=2\mu-z<1$ the height of $x^\mu$. Move down from $x^\mu$ to height $\sigma\in[z,b)$, and suppose the segment $[\sigma,b]$ is in $\mathcal D$. Put $\mu'=\frac12(\sigma+b)\in[\mu,1)$. The point at height $\sigma>-1$ is in $B_2$. By $\mathcal S(\mu')$, $\Phi(b)-\Phi(\sigma)\ge c_1\mu'(\mu'-\sigma)=\frac{c_1}4(b^2-\sigma^2)$. $W$ is even in $z$ and $|W_z|\le Ce|z|$, and $|\sigma|<b$, so $|W(b)-W(\sigma)|=|\int_{|\sigma|}^bW_zdt|\le Ce(b^2-\sigma^2)$. Hence $h(\sigma)-h(b)\ge(\frac{c_1}4-Ce)(b^2-\sigma^2)>0$. So $h$ stays above $h(b)>0$, while $h=0$ on $\partial \mathcal D$. The segment cannot leave $\mathcal D$, and the claim follows. In particular $\rho^\mu\le\rho$, $P^\mu\le P$ in $\Pi_\mu$, and $\rho-\rho^\mu\neq0$ only in $\mathcal D$.

*(b) Comparison of the sources.* Write (D2.8) as $\Delta\Phi=4\pi(a_0\rho+b_0)$,
$$b_0=eA^2P(3+2e\Gamma^2\hat U^2)+\tfrac{e^2}{8\pi}\lambda^2|\nabla w|^2-\tfrac1{4\pi}\nabla\ln q\cdot\nabla\Phi .$$
Under the assumption of (a), in $\Pi_\mu$, $\mu\le2$,
$$(a_0\rho+b_0)^\mu-(a_0\rho+b_0)\le-a_0(\rho-\rho^\mu)+Ce\mu\langle x\rangle^{-4}.\tag{D4.1}$$
To see this, let $f$ be even in $z$ and Lipschitz in $z$ with constant $\ell$. For $z<\mu$ the heights $|z|$ and $2\mu-z$ differ by at most $2\mu$. So $|f^\mu-f|\le2\ell\mu$. This applies to $A^2$ (with $\ell\le Ce$), to $\lambda^2|\nabla w|^2$ and to $\nabla\ln q\cdot\nabla\Phi$. The last two carry factors $e^2$, and their Lipschitz constants near $x$ are $\le C\langle x\rangle^{-4}$. It also applies to $\Gamma^2\hat U^2$ if $x^\mu\in \mathcal D$, because then the segment between the heights $|z|$ and $2\mu-z$ lies in $\mathcal D$, and $O$ is Lipschitz on it by (H4). If $x^\mu\in \mathcal D$, then $(a_0\rho)^\mu-a_0\rho=-a_0(\rho-\rho^\mu)+(a_0^\mu-a_0)\rho^\mu$ and $|a_0^\mu-a_0|\le Ce\mu$. If $x^\mu\notin \mathcal D$, the left side is $-a_0\rho=-a_0(\rho-\rho^\mu)$. The term with $P$ is treated in the same way, with $P^\mu-P\le0$.

*(c) Improvement.* $\Phi\to0$ at infinity and $\Delta\Phi=O(\langle x\rangle^{-4})$, so $\Phi$ is minus the Newtonian potential of $a_0\rho+b_0$. Reflection gives, with $r=|x-x'|$, $r_*=|x-x'^\mu|$,
$$d_\mu(x)=\int_{\Pi_\mu}\Big(\frac1r-\frac1{r_*}\Big)\big[(a_0\rho+b_0)-(a_0\rho+b_0)^\mu\big](x')dx' .$$
Here $r_*^2-r^2=4(\mu-z)(\mu-z')$, so $r_*\ge r$. For $x\in B_2$, $x'\in \mathcal D$ and $\mu\le2$ we have $|x'^\mu|\le7$, $r_*\le9$ and
$$\frac1r-\frac1{r_*}=\frac{4(\mu-z)(\mu-z')}{rr_*(r+r_*)}\ge\frac{2}{729}(\mu-z)(\mu-z').$$
The function $\int_{\Pi_\mu}(\frac1r-\frac1{r_*})\langle x'\rangle^{-4}dx'$ vanishes for $z=\mu$ and has gradient $\le C$, so it is $\le C(\mu-z)$. With $a_0\ge\frac12$, (D4.1) gives
$$d_\mu(x)\ge\tfrac1{729}(\mu-z)\int_{\Pi_\mu}(\mu-z')(\rho-\rho^\mu)dx'-Ce\mu(\mu-z).$$
The change of variable $x'\to x'^\mu$ in the second part turns the integral into $\int_{\mathbb R^3}(\mu-z')\rho\,dx'=\mu\int\rho$, because $\rho$ is even in $z$. By Lemma D1.5 it is $\ge\frac12\mu$. Put $c_1=\frac1{4\cdot729}$. For small $e$ we get $d_\mu\ge(2c_1-Ce)\mu(\mu-z)\ge\frac32c_1\mu(\mu-z)$ on $\overline B_2\cap\Pi_\mu$.

*(d) Continuity.* By (c), $\mathcal S(\mu)$ holds for $\mu\in[1,2]$. Let $\mu_*$ be the infimum of the $\mu\in(0,1]$ such that $\mathcal S$ holds on $[\mu,1]$. The quotient $d_\mu(x)/(\mu-z)$ is twice the mean of $\Phi_z$ over the segment from $x$ to $x^\mu$. It extends continuously to $z=\mu$ and depends continuously on $(\mu,x)$. Suppose $\mu_*>0$. Then $\mathcal S(\mu_*)$ holds by continuity. By (a) to (c) it holds with $\frac32c_1$ in place of $c_1$, and by uniform continuity on compact sets $\mathcal S(\mu)$ holds for $\mu$ slightly below $\mu_*$. This contradicts the choice of $\mu_*$. So $\mathcal S(\mu)$ holds for all $\mu\in(0,2]$. Letting $z\to\mu$ gives $2\Phi_z\ge c_1\mu$ at height $\mu$, which is part 1.

*(e)* In $\mathcal D\cap\{z>0\}$, $h_z=-\Phi_z+W_z$ lies between $-Cz$ and $-(\frac{c_1}2-Ce)z$. By (a) for all $\mu>0$, with a point of $\mathcal D$ also the segment to its mirror image in $z=0$ is in $\mathcal D$. QED

### 9.4 The equation for $v=L\Phi$

#### The measures $m$ and $\mathfrak m$

For $s\ge0$ let $\omega_s=\{(x_1,x_2):(x_1,x_2,0)\in \mathcal D,\ h(x_1,x_2,0)>s\}$. By Proposition D5, $\{h>s\}\cap \mathcal D=\{|z|<Z_s(x_1,x_2),(x_1,x_2)\in\omega_s\}$. The implicit function theorem, with the continuity of $\nabla h$ on $\overline{\mathcal D}$ and $h_z\le-cz$, gives $Z_s\in C^1(\omega_s)$ for $s>0$. For $s\downarrow0$ one has $0\le Z_0^2-Z_s^2\le Cs$, and the gradients converge locally uniformly, so $Z_0\in C^1(\omega_0)$ too. We have
$$\nabla Z_s=-\nabla'h/h_z\ \text{at }z=Z_s\ \ (\nabla'=(\partial_{x_1},\partial_{x_2})),\qquad|Z_s\nabla Z_s|\le C,\qquad Z_s\to0\text{ at }\partial\omega_s .\tag{D5.1}$$
For the last statement: if $Z_s\ge\eta>0$ along a sequence converging to a point of $\partial\omega_s$, then $h(\cdot,0)\ge s+c\eta^2$ in the limit, so the limit point is in $\omega_s$, which is open.

Let $g$ be made left continuous. This changes $\rho$ only on countably many sets $\{h=s\}$, which have measure zero. Then $\rho=\int_{[0,\infty)}1_{\{h>s\}\cap \mathcal D}\,dg(s)$ with a finite positive measure $dg$ (it has an atom at $0$ if $\rho$ jumps at the surface). Define measures on $\{z>0\}$ by
$$\int f\,dm=\int dg(s)\int_{\omega_s}f(x_1,x_2,Z_s)dx_1dx_2,\qquad\mathfrak m=\frac m{-h_z}.$$
$m$ is $-\partial_z\rho$ on $z>0$: for Lipschitz $f$ with $f=0$ at $z=0$, $\int_{z>0}\rho f_zdx=\int f\,dm$. $\mathfrak m$ is the measure $g'(h)dx$. By Proposition D5, $c\,z\,\mathfrak m\le m\le Cz\,\mathfrak m$, and $m$ has total mass $\le C$.

**Lemma D6 (PROVED).** Let $f\in H^1(\mathbb R^3)$ be odd in $z$ with compact support in $\overline B_2$. Then
$$\int|f|dm+\Big(\int f^2d\mathfrak m\Big)^{1/2}\le C\lVert\nabla f\rVert_{L^2}.\tag{D5.2}$$

*Proof.* For Lipschitz $f$: $\int|f|dm=\int_{z>0}\rho\,\partial_z|f|dx\le C\lVert\nabla f\rVert$, and $\int f^2d\mathfrak m\le C\int f^2z^{-1}dm=C\int_{z>0}\rho\,\partial_z(f^2/z)dx\le C\int_{z>0}(|ff_z|/z+f^2/z^2)dx\le C\lVert f_z\rVert^2$ by Hardy's inequality. The general case follows by density and defines the values of $f$ in $L^2(\mathfrak m)$. Since $f\mapsto\min(f,0)$ is continuous in $H^1$ and in $L^2(\mathfrak m)$, inequalities that hold almost everywhere hold $\mathfrak m$-almost everywhere. QED

**Lemma D7 (chain rule, PROVED).** For Lipschitz $f$ with compact support, odd in $z$, $\int\rho\,Lf\,dx=-2\int_{z>0}f\,Lh\,d\mathfrak m$.

*Proof.* By Fubini it is enough to show, for each $s$, $\int_{h>s}Lf\,dx=-2\int_{\omega_s}\big[f\,Lh/(-h_z)\big]_{z=Z_s}dx_1dx_2$. Write $Z=Z_s$ and $k(x_1,x_2)=\int_{-Z}^Zzf\,dz$ on $\omega_s$, $k=0$ elsewhere. Since $|k|\le CZ^3$ and $Z\nabla Z$ is bounded, $k$ is Lipschitz with compact support, so $\int\partial_yk=0$. As $zf$ is even in $z$, $\partial_yk=2ZZ_yf(Z)+\int_{-Z}^Zzf_ydz$. Further $\int_{-Z}^Zyf_zdz=2yf(Z)$. So $\int_{h>s}(zf_y-yf_z)dx=-2\int_{\omega_s}(ZZ_y+y)f(Z)$, and $ZZ_y+y=(Zh_y-yh_z)/(-h_z)=Lh/(-h_z)$. QED

#### The weak equation

$L$ is a rotation field. It is divergence free and
$$\nabla a\cdot\nabla Lb+\nabla La\cdot\nabla b=L(\nabla a\cdot\nabla b).\tag{D5.3}$$
Let $\mathcal H$ be the closure in $H^1_0(B_2)$ of the Lipschitz functions that are odd in $y$ and odd in $z$, with norm $\lVert\nabla f\rVert=\lVert\nabla f\rVert_{L^2}$. For $f_1,f_2\in H^1(B_2)$, odd in $y$ and $z$, let
$$\mathcal B(f_1,f_2)=\int_{B_2}q\nabla f_1\cdot\nabla f_2dx-8\pi\int_{z>0}qa_0f_1f_2\,d\mathfrak m .$$
$\mathcal D\subset B_1$, so $\mathcal B$ is bounded by (D5.2), applied after a cutoff.

**Lemma D8 (PROVED).** $v=L\Phi$ is Lipschitz and odd in $y$ and $z$. For $f\in\mathcal H$
$$\mathcal B(v,f)=-8\pi\int_{z>0}qA^2\Gamma^2\hat U^2\frac{yz}{\varpi^2}f\,d\mathfrak m+\mathcal E(f),\tag{D5.4}$$
$$\begin{aligned}\mathcal E(f)=&-8\pi\int_{z>0}qA^2\Gamma^2\big[\hat U^2L\ln q-e\hat U\lambda Lw\big]f\,d\mathfrak m-4\pi\int\rho fL(qA^2)dx+8\pi e\int\rho qA^2\Gamma^2\hat U^2Lf\,dx\\&+4\pi e\int qA^2P(3+2e\Gamma^2\hat U^2)Lf\,dx+\tfrac12e^2\int q\lambda^2|\nabla w|^2Lf\,dx-\int(Lq)\nabla\Phi\cdot\nabla f\,dx .\end{aligned}$$

*Proof.* Let $f$ be smooth. Test (D2.8) with $Lf$: $-\int q\nabla\Phi\cdot\nabla Lf=\int qs\,Lf$. By (D5.3) and integration by parts, $\int q\nabla\Phi\cdot\nabla Lf=-\int(Lq)\nabla\Phi\cdot\nabla f-\int q\nabla v\cdot\nabla f$. So $\int q\nabla v\cdot\nabla f=\int qs\,Lf-\int(Lq)\nabla\Phi\cdot\nabla f$. The part $4\pi qA^2\rho$ of $qs$ gives $4\pi\int\rho L(qA^2f)-4\pi\int\rho fL(qA^2)$, and Lemma D7 applies to the first term. By (D2.7) and $L\ln\varpi=yz/\varpi^2$,
$$Lh=-v+LW,\qquad LW=\Gamma^2\hat U^2\Big(\frac{yz}{\varpi^2}+L\ln q-2ev\Big)-e\Gamma^2\hat U\lambda Lw .\tag{D5.5}$$
The terms with $v$ combine to $+8\pi\int qA^2(1+2e\Gamma^2\hat U^2)vf\,d\mathfrak m$. This is (D5.4) for smooth $f$. All terms are continuous in $f\in\mathcal H$, by (D5.2) and because $v^2\le Cz^2$. QED

#### Two measures of rotation

$$\mathcal T=\int_{z>0}O_*^2y^2z^2\,d\mathfrak m,\qquad T=\int\rho\,O_*^2\varpi^2dx .$$

**Lemma D9 (PROVED).** $T\le C(\mathcal T+e^2)$ for small $e$.

*Proof.* From (D2.7), $W_\varpi=\Gamma^2O_*^2\lambda\lambda_\varpi-e\Gamma^2\lambda^2O_*w_\varpi$ and $\lambda\lambda_\varpi=\varpi(1+O(e))$. So
$$\varpi O_*^2\le2W_\varpi+Ce\varpi^3|O_*|,\qquad W_\varpi\le2\varpi O_*^2+Ce\varpi^3|O_*| .$$
Fix $s$ and let $Z=Z_s(\varpi)$, $Z'=dZ/d\varpi$, $k(\varpi)=\int_0^ZzW_zdz=ZW(\varpi,Z)-\int_0^ZW\,dz$. Differentiation gives
$$\int_0^ZW_\varpi dz=ZW_\varpi(\varpi,Z)+ZZ'W_z(\varpi,Z)-k' .\tag{D5.6}$$
All terms are bounded and $k\to0$ at the ends of the intervals of $\omega_s$, except possibly at $\varpi=0$. So $\int\varpi^2k'd\varpi=-2\int\varpi k\,d\varpi$ over $\omega_s$. By Lemma D1.4, $|W_z|\le Ce\varpi^2z|O_*|$. Multiply (D5.6) by $\varpi^2$, integrate, and use $dx_1dx_2=2\pi\varpi d\varpi$ and $\varpi,z\le1$:
$$\int_{\omega_s}\varpi^2\int_0^ZO_*^2dz\,dx_1dx_2\le C\int_{\omega_s}\big[\varpi^2zO_*^2+e\varpi^2z|O_*|\big]_{z=Z}dx_1dx_2+Ce\int_{\omega_s}\int_0^Z\varpi^2|O_*|dz\,dx_1dx_2 .$$
Integrate with $dg(s)$. Since $z\,m\le Cz^2\mathfrak m$ and the mean of $y^2$ over $\varphi$ is $\frac12\varpi^2$, this is $T\le C\mathcal T+Ce\mathcal T^{1/2}+CeT^{1/2}$. QED

**Lemma D10 (PROVED).** For $f\in\mathcal H$ and small $e$
$$|\mathcal E(f)|\le C\big(e^2+e\lVert v\rVert_{L^2(\mathcal D)}+e\mathcal T^{1/2}+eT^{1/2}\big)\lVert\nabla f\rVert .$$

*Proof.* We take the terms in the order of (D5.4). (i) By Lemma D1.2, $\hat U^2|L\ln q|\le Ce^2z$, and $z\,\mathfrak m\le Cm$. The bound is $Ce^2\int|f|dm\le Ce^2\lVert\nabla f\rVert$. (ii) $e|\hat U|\lambda|Lw|\le Ce|O_*||yz|$. The Cauchy-Schwarz inequality in $L^2(\mathfrak m)$ gives $Ce\mathcal T^{1/2}\lVert\nabla f\rVert$. (iii) $L\ln(qA^2)=L\ln q+2L(\zeta+\nu)-2ev$, which is $O(e^2+e|v|)$ in $\mathcal D$ by Lemma D1. (iv) $\int\rho\hat U^2|Lf|\le C(\int\rho O_*^4\varpi^4)^{1/2}\lVert\nabla f\rVert\le CT^{1/2}\lVert\nabla f\rVert$. (v) $12\pi e\int qA^2PLf=-12\pi e\int fL(qA^2P)$, and $L(qA^2P)=PL(qA^2)+qA^2(\rho+eP)Lh$ in $\mathcal D$. By (D5.5) $|Lh|\le C(|v|+O_*^2|yz|+e^2+e|O_*||yz|)$, and $\int\rho|f|O_*^2|y|dx\le CT^{1/2}\lVert\nabla f\rVert$. The remaining term has the factor $e^2P\hat U^2\le Ce^2\rho O_*^2\varpi^2$. (vi) and (vii) are $\le Ce^2\lVert\nabla f\rVert$, since $|Lq|\le Ce^2$. QED

### 9.5 Positivity

**Proposition D11 (PROVED).** For small $e$, $\mathcal B(f,f)\ge c\lVert\nabla f\rVert^2$ for all $f\in\mathcal H$.

*Proof.* Let $f$ be Lipschitz and $g_1=\Phi_z$. By Proposition D5, $cz\le g_1\le Cz$ in $B_2\cap\{z>0\}$, and $|\nabla g_1|\le C$. Put $F=f^2/g_1$ for $z>0$ and $F=0$ for $z\le0$. Since $|f|\le C_fz$, $F$ is Lipschitz, and
$$|F|\le Cf^2/z,\qquad|\nabla F|\le C(|f||\nabla f|/z+f^2/z^2),\qquad\int(|F|/z+|\nabla F|)dx\le C\lVert\nabla f\rVert^2\tag{D6.1}$$
by Hardy's inequality. Test (D2.8) with $\partial_zF$ (for smooth $F$, then by approximation) and integrate by parts:
$$\int_{z>0}q\nabla g_1\cdot\nabla F=\int_{z>0}qs\,F_z-\int_{z>0}q_z\nabla\Phi\cdot\nabla F .$$
The last term is $O(e)\lVert\nabla f\rVert^2$. In $qs$ the terms with $P$, with $|\nabla w|^2$ and with $2e\Gamma^2\hat U^2\rho$ also contribute $O(e)\lVert\nabla f\rVert^2$. What remains is $4\pi\int_{z>0}\rho qA^2F_z=4\pi\int qA^2F\,dm-4\pi\int_{z>0}\rho F\partial_z(qA^2)$, and $|\partial_z(qA^2)|\le Cez$. Finally $m=-h_z\mathfrak m$ and, by (D2.7), $-h_z=g_1-W_z=g_1(1+2e\Gamma^2\hat U^2)+O(ez)$. With $Fg_1=f^2$ and (D5.2)
$$\int_{z>0}q\nabla g_1\cdot\nabla F=4\pi\int_{z>0}qa_0f^2d\mathfrak m+O(e)\lVert\nabla f\rVert^2 .$$
Let $u=f/g_1$. The identity $|\nabla f|^2=g_1^2|\nabla u|^2+\nabla g_1\cdot\nabla(f^2/g_1)$ yields
$$\tfrac12\mathcal B(f,f)=\int_{z>0}qg_1^2|\nabla u|^2dx+O(e)\lVert\nabla f\rVert^2 .$$
$u$ is bounded with bounded support, so $\int_0^\infty u^2dz=-2\int_0^\infty zuu_zdz$ and $\int_{z>0}u^2\le4\int_{z>0}z^2|\nabla u|^2$. Hence $\int_{z>0}|\nabla f|^2\le2\int_{z>0}(g_1^2|\nabla u|^2+u^2|\nabla g_1|^2)\le C\int_{z>0}g_1^2|\nabla u|^2$. For small $e$ the error is absorbed. The general case follows by density. QED

**Proposition D12 (test function, PROVED).** For small $e$ there is $\phi\in H^1(B_2)$, odd in $y$ and $z$, with $\lVert\phi\rVert_{H^1}\le C$, $\mathcal B(\phi,f)=0$ for all $f\in\mathcal H$, and $\phi\ge\frac12yz$ for $y,z>0$, almost everywhere and $\mathfrak m$-almost everywhere.

*Proof.* Let $G$ solve $\mathrm{div}(q\nabla G)=0$ in $B_2$, $G=yz$ on $\partial B_2$. Then $u=G-yz$ satisfies $q\Delta u+\nabla q\cdot\nabla u=-\nabla q\cdot\nabla(yz)$ and $u=0$ on $\partial B_2$. By Lemma D1.2 and the Schauder estimate, $\lVert u\rVert_{C^2(\overline B_2)}\le Ce^2$. By uniqueness $u$ is odd in $y$ and in $z$, so $|u|\le|yz|\sup|u_{yz}|\le Ce^2|yz|$, and $G\ge\frac12yz$ for $y,z>0$.

By Proposition D11 and the Lax-Milgram theorem there is $\psi\in\mathcal H$ with $\mathcal B(\psi,f)=8\pi\int_{z>0}qa_0Gf\,d\mathfrak m$ for all $f\in\mathcal H$, and $\lVert\nabla\psi\rVert\le C$. Let $\phi=G+\psi$. Then $\mathcal B(\phi,f)=0$. Let $f_-$ be $\min(\psi,0)$ in the quarter $y,z>0$, continued to be odd in $y$ and in $z$. It is in $\mathcal H$, since $\psi$ has zero trace on $y=0$ and $z=0$. Then $\mathcal B(f_-,f_-)=\mathcal B(\psi,f_-)=8\pi\int_{z>0}qa_0Gf_-d\mathfrak m\le0$. By Proposition D11 $f_-=0$. So $\psi\ge0$ and $\phi\ge G\ge\frac12yz$ for $y,z>0$. QED

### 9.6 Proof of Theorem D

Let $\theta$ be a smooth radial function with $\theta=1$ for $|x|\le\frac54$ and support in $B_2$. Put $\beta=e^2+\hat a^2$ and $V=\lVert\nabla(\theta v)\rVert$. We have $\theta v\in\mathcal H$ and $\lVert v\rVert_{L^2(\mathcal D)}\le CV$. By Lemma D2, $|v|+|\nabla v|\le C\beta$ where $\nabla\theta\ne0$.

*Step 1. $V\le C(\mathcal T^{1/2}+T^{1/2}+\beta)$.* Take $f=\theta^2v$ in (D5.4). Since $\nabla v\cdot\nabla(\theta^2v)=|\nabla(\theta v)|^2-v^2|\nabla\theta|^2$, the left side is $\mathcal B(\theta v,\theta v)+O(\beta^2)$. On the right, $\hat U^2|yz|/\varpi^2\le CO_*^2|yz|\le C|O_*||yz|$, so the first term is $\le C\mathcal T^{1/2}(\int(\theta v)^2d\mathfrak m)^{1/2}\le C\mathcal T^{1/2}V$. By Lemma D10 and $\lVert\nabla(\theta^2v)\rVert\le CV$
$$cV^2\le C\beta^2+C\mathcal T^{1/2}V+C(e^2+eV+e\mathcal T^{1/2}+eT^{1/2})V .$$
For small $e$ the term $CeV^2$ is absorbed.

*Step 2. $\mathcal T\le C(\beta+eV+e\mathcal T^{1/2}+eT^{1/2})$.* Take $f=\theta\phi$ in (D5.4). Since $\mathcal B(\phi,\theta v)=0$ and $\theta=1$ on $\mathcal D$,
$$\mathcal B(v,\theta\phi)=\mathcal B(v,\theta\phi)-\mathcal B(\phi,\theta v)=\int q\nabla\theta\cdot(\phi\nabla v-v\nabla\phi)dx=O(\beta).$$
So (D5.4) gives
$$8\pi\int_{z>0}qA^2\Gamma^2\frac{\hat U^2}{\varpi^2}\,yz\,\phi\,d\mathfrak m=\mathcal E(\theta\phi)+O(\beta).$$
Here $\hat U^2/\varpi^2=(B/N)^2O_*^2$, and $yz\phi\ge\frac12y^2z^2$. So the left side is $\ge\mathcal T$ for small $e$. Lemma D10 bounds the right side.

*Step 3.* Insert Step 1 and Lemma D9 into Step 2: $\mathcal T\le C(\beta+e\mathcal T^{1/2}+e^2)$, hence $\mathcal T\le C\beta$ and $T\le C\beta=C(e^2+\hat a^2)$. By Lemma D1.5
$$\hat a^2\le CeT\le Ce^3+Ce\hat a^2 .$$
For small $e$ this gives $\hat a^2\le C_0e^3$. In the original units $\hat a=a/R$, so $a^2\le C_0R^2(M/R)^3=C_0M^3/R$. QED

If $a/M=j$, this says $j^2\le C_0M/R$, which is the last statement of Theorem D.

*Remark (what was used of Kerr).* Only $|v|+|\nabla v|\le C(e^2+\hat a^2)$ in the annulus and $J=aM$ enter.

## 10. Proof of Proposition E

The notation is that of Section 9, without the units $R=1$. $\lambda$, $q$, $U$, $\Gamma$ are as defined before (D2.2).

*Proof.* Let $k$ be a constant for which $\partial_t+k\partial_\varphi$ is timelike on all of $\mathcal D_1$. Einstein's equations hold almost everywhere in $\mathcal D_1$, so (D2.2) and (D2.3) hold there, and they give
$$\mathrm{div}\big(q\nabla\nu-\tfrac12q\lambda^2(\omega-k)\nabla\omega\big)=4\pi qA^2\big[(\varepsilon+p)\Gamma^2\big(1+U^2+2\lambda(\omega-k)U\big)+2p\big].\tag{E1}$$
$\partial_t+k\partial_\varphi$ is timelike if and only if $\lambda|\omega-k|<1$. As $|U|<1$, the bracket is then $\ge(\varepsilon+p)\Gamma^2(1-|U|)^2>0$. $\mathcal D_1$ is open and not empty. So the flux of the vector field on the left through $\partial \mathcal D_1$ is positive. This flux is the integral of $2\pi\varpi q\,{*(d\nu-\frac12\lambda^2(\omega-k)d\omega)}$ over the boundary curve in the orbit space. It does not depend on the conformal coordinates (proof of Lemma D1.5), and it is the same from both sides, because $g$ is $C^1$. In the stated region of Kerr $\Delta_K=r_{BL}^2-2Mr_{BL}+a^2>0$, and off the axis
$$g_{\varphi\varphi}=\sin^2\vartheta\Big(r_{BL}^2+a^2+\frac{2Ma^2r_{BL}\sin^2\vartheta}{r_{BL}^2+a^2\cos^2\vartheta}\Big)>0,$$
because $M\ge0$ and $r_{BL}>0$. (For $M<0$ this fails at small $r_{BL}>0$.) So $\partial_\varphi$ is spacelike off the axis and the lapse is positive, and $\nu,\lambda,\omega,\varpi q$ are regular. The form is closed there by (E1) without matter, regular on $\mathcal K_1$, and zero on the axis, where $\varpi q=0$. So the flux through $\partial\mathcal K_1$ is zero. This is a contradiction. QED

## 11. Textbook facts used, with their hypotheses

1. *Potentials and interior estimates.* The Newtonian potential in $\mathbb R^d$, $d\ge3$, of a bounded function with compact support is in $W^{2,q}_{loc}$, $q<\infty$; for a Lipschitz density it is $C^2$ with the natural decay. If $\Delta u+\beta\cdot\nabla u=f$ in a ball, $\beta$ bounded, $u\in W^{2,q}$, $1<q<\infty$, then $\|u\|_{W^{2,q}}$ on a smaller ball is bounded by $\|u\|_{L^q}+\|f\|_{L^q}$. For $q>d$ this gives $C^{1,1-d/q}$ bounds. The Schauder estimate up to the boundary for the Dirichlet problem in a ball, for an operator $\Delta+\beta\cdot\nabla$ with $\beta\in C^{0,1}$.
2. *Calderón-Zygmund.* If $\Delta u=\nabla\cdot F+g$ on $\mathbb R^d$ with $F\in L^q$, $g$ bounded with compact support and $\nabla u\in L^q$, $\frac d{d-1}<q<\infty$, then $\|\nabla u\|_q\le C\|F\|_q+C(\operatorname{supp}g)\|g\|_\infty$.
3. *Green functions.* Let $d\ge3$ and let $\beta$ be measurable on $\mathbb R^d$ with $c\le\beta\le C$. Then $-\nabla\cdot(\beta\nabla)$ has a Green function with $0\le\mathcal G(x,y)\le C'|x-y|^{2-d}$, $C'=C'(c,C,d)$ (Littman, Stampacchia, Weinberger [LSW]). A solution $u$ with $\nabla u\in L^2$, $u\to0$ at infinity, of $-\nabla\cdot(\beta\nabla u)=g$, $g$ bounded with compact support, is $\int\mathcal G(\cdot,y)g(y)dy$.
4. *Maximum principle* for $\nabla\cdot(b\nabla u)\ge0$ with bounded $b\ge c>0$ and $u\in W^{1,2}_{loc}\cap C^0$, on bounded domains, and on $\mathbb R^3$ if $u\to0$ at infinity.
5. *Function spaces.* The Sobolev, Hardy and Rellich theorems. The trace $W^{1,2}(B)\to L^2(\partial B)$ is compact for a ball $B$. Banach-Alaoglu, Arzelà-Ascoli, Lax-Milgram.
6. *Half ball comparison.* A continuous function that is superharmonic and positive in $\{r<\rho,z>0\}$ and zero on $z=0$ is at least $cz$ in $\{r<\rho/2,z>0\}$, $c>0$.
7. Lipschitz functions are differentiable almost everywhere (Rademacher). Gauss's theorem on Lipschitz domains. Schwarz reflection for harmonic functions.
8. *Analyticity.* Solutions of nonlinear elliptic systems with analytic nonlinearity are analytic in the interior (Morrey [Mo]). It is used only in the vacuum region and off the axis, for systems $\Delta u=F(x,u,\nabla u)$ with analytic $F$. The solutions are at first in $W^{2,q}_{loc}$, $q<\infty$, and hence smooth by item 1 and the interior Schauder estimates.
9. Existence and uniqueness for linear ordinary differential equations with bounded measurable coefficients.
10. The Kerr metric in Boyer-Lindquist form and its Weyl coordinates.
11. The contracted Bianchi identity for smooth metrics, and convergence of mollified functions in $W^{2,q}_{loc}$ and $C^1_{loc}$. Stokes's theorem in the half plane.

The curvature identities in Sections 3 and 9 are direct calculations. They are stated and not written out line by line. `check.py` tests each of them.

The gauge (1.3) and equations of the type (3.2) to (3.5) are standard in the theory of rotating stars. A circular flow in an asymptotically flat spacetime that is regular on the axis has a metric that is block diagonal in $(t,\varphi)$ and the two other directions (Kundt and Trümper, Carter). That a given metric can be put globally in the form (1.3) is part of the hypotheses here, not a claim.

## 12. Checks (COMPUTED)

The output of `check.py` is in `check.out`. Every numerical test of an identity has a control with one factor, sign or term changed, and the control has to fail. The control for the inequalities in (1.2a) is a prolate spheroid. The symbolic test of (D5.3) and the sign tests for slow rotation in the last item of Part 1 have no control. All tests pass and all controls fail as required. Some of the surface integrals for (1.2a) have logarithmic singularities, and the integration routine gives accuracy warnings for them. For the spheroid the computed $T/P$ agrees with the exact value $1/A$ to 14 digits.

*Part 1 (Theorems A and B, Corollary C).*

- The four curvature identities behind (3.2) to (3.5), and (3.6), for generic metric functions and generic $\Omega$.
- The exact form of (3.10), the formula for $(u\cdot\xi)^2/V$ and $\Delta_3\vartheta$.
- (3.8) solves the four vacuum equations; the flux normalisation in (3.7); the orders in (3.9) of $\partial_\theta\nu_K$ and $\partial_\theta\zeta_K$; for $M=0$ the pulled back metric is flat.
- (3.6b) for the same functions. The flux of (4.7) for Kerr through a displaced sphere is $4\pi M$ if the sphere encloses the centre; the control, a sphere that does not, gives $0$.
- (5.5) for a ball with a density jump and a generic $\Psi$.
- (6.2) for a generic $F$, and the norm identity $\|E'\|^2=2\|\operatorname{Im}E'\|^2$.
- (2.7), the sign of $w$ and the bound $-Q\ge T/A$ for Maclaurin spheroids of eccentricity $0.3$ and $0.8$; the slow-rotation value $25/8$.
- (1.2a) for a spheroid and for the body $|z|<0.3(1-\varpi^2)$ with a sharp edge, by quadrature of the potential of the surface; $S>0$ for that body at the nodes; the growth of $-\Phi_z/z$ near its edge. The control for the inequality is a prolate spheroid, for which it fails. The control for the growth is a spheroid, for which there is none.
- (2.7), $w\ge0$, $Q<0$, the identity of Step 4 and the monotonicity of $\chi/U$, for slow rigid and slow differential rotation of two laws, one with and one without a density jump.

*Part 2 (Theorem D, Proposition E).*

- The sign of $g_{\varphi\varphi}$ in Kerr for $r_{BL}>0$, used in Section 10, on a grid with $M\ge0$. The control is $M<0$, where the sign fails.
- (D2.2) to (D2.5), (D2.6) and (E1) as identities for the Einstein tensor of (D1.1), with random values for all derivatives of the metric functions.
- (D5.3), symbolic, without a control.
- (D3.2), with the sign of $\delta$ changed as control, and the size of $L\nu$ for Kerr with $a^2=e$. The control of the latter shows that the term $\hat a^2$ is necessary.
- Lemma D7 for a law with two jumps; (D5.6) for an explicit $W$.
- (D5.4) with $e=0$ for a Maclaurin spheroid of axis ratio $0.8$, where the identity is exact.
- Proposition D12 for the polytrope of index $1$ with $e=0$. For a potential that does not come from a star the sign fails.

No relativistic rotating body was computed. No number in this text is a value of $e_0(K)$ or $C_0$. The tests concern identities and signs. They do not test the compactness argument or the constants in the estimates. (2.7) is a kinematic identity that also holds for prolate bodies. Only the tests of the sign of $w$, $Q$ and (1.2a) bear on the content of Theorem A.

## 13. Labels

PROVED: Theorems A, B and D, Corollary C, Proposition E, with all lemmas. FORMAL: the paragraph "Reason" in the summary, the two paragraphs after Theorem A as marked there, the remarks on the chart and on rotation laws in Section 1.7, Section 1.9, the two remarks at the end of Section 7. COMPUTED: Section 12. Quoted, not proved here: the existence theorem of the companion text, the existence theorems [He] and [Ma], and the results in Section 1.8. Not covered: Section 1.7.

## References

- [ALM] M. A. Abramowicz, J. P. Lasota, B. Muchotrzeb, *On fitting rotating bodies to exterior gravitational fields*, Commun. Math. Phys. 47 (1976) 109. https://doi.org/10.1007/BF01608369. Known from the abstract.
- [ASZ] D. Aharonov, M. M. Schiffer, L. Zalcman, *Potato kugel*, Israel J. Math. 40 (1981) 331-339. https://doi.org/10.1007/BF02761373. The theorem is known to us as quoted in a review of [La].
- [BF] M. Bradley, G. Fodor, *Quadrupole moment of slowly rotating fluid balls*, Phys. Rev. D 79 (2009) 044018. https://arxiv.org/abs/0812.1283. Read in part.
- [Bo] R. H. Boyer, *Rotating fluid masses in general relativity*, Proc. Camb. Phil. Soc. 61 (1965) 527. https://doi.org/10.1017/S0305004100004084. Known from the abstract.
- [CGMR] J. E. Cuchí, A. Gil-Rivero, A. Molina, E. Ruiz, Gen. Relativ. Gravit. 45 (2013) 1433. https://arxiv.org/abs/1212.4456. Read in part.
- [CMMR] J. A. Cabezas, J. Martín, A. Molina, E. Ruiz, *An approximate global solution of Einstein's equations for a finite body*, Gen. Relativ. Gravit. 39 (2007) 707. https://arxiv.org/abs/gr-qc/0611013. Read in part.
- [CMR] J. E. Cuchí, A. Molina, E. Ruiz, *Double shell stars as source of the Kerr metric in the CMMR approximation*, J. Phys. Conf. Ser. 314 (2011) 012070. https://doi.org/10.1088/1742-6596/314/1/012070. Known from the abstract.
- [FK] R. Filter, A. Kleinwächter, *On the multipole moments of a rigidly rotating fluid body*, Ann. Phys. (Berlin) 18 (2009) 102. https://arxiv.org/abs/0902.1859
- [FT] A. Friedman, B. Turkington, *The oblateness of an axisymmetric rotating fluid*, Indiana Univ. Math. J. 29 (1980) 777-792. https://doi.org/10.1512/iumj.1980.29.29056. Not read.
- [GNN] B. Gidas, W.-M. Ni, L. Nirenberg, *Symmetry and related properties via the maximum principle*, Commun. Math. Phys. 68 (1979) 209-243.
- [He] U. Heilig, *On the existence of rotating stars in general relativity*, Commun. Math. Phys. 166 (1995) 457. https://doi.org/10.1007/BF02099884. Read in part.
- [Hl] E. Herlt, Ann. Phys. 24 (1970) 177. Not read.
- [Hz] W. C. Hernandez, *Material sources for the Kerr metric*, Phys. Rev. 159 (1967) 1070. https://doi.org/10.1103/PhysRev.159.1070. Known from the abstract.
- [JM] J. Jang, T. Makino, *On slowly rotating axisymmetric solutions of the Euler-Poisson equations*, Arch. Ration. Mech. Anal. (2017). https://arxiv.org/abs/1611.02812. Read in part.
- [La] E. Lanconelli, *"Potato kugel" for sub-Laplacians*, Israel J. Math. 194 (2013) 277-283. https://doi.org/10.1007/s11856-012-0060-x. Known from a review.
- [Li] L. Lindblom, *Mirror planes in Newtonian stars with stratified flows*, J. Math. Phys. 18 (1977) 2352-2355. https://doi.org/10.1063/1.523218. Known from the abstract.
- [LSW] W. Littman, G. Stampacchia, H. F. Weinberger, *Regular points for elliptic equations with discontinuous coefficients*, Ann. Scuola Norm. Sup. Pisa 17 (1963) 43-77.
- [Ma] T. Makino, *On the axisymmetric metric generated by a rotating perfect fluid with the vacuum boundary*, Class. Quantum Grav. 38 (2021) 134002. https://arxiv.org/abs/2008.13179. Read in part.
- [MMR] J. Martín, A. Molina, E. Ruiz, *Can rigidly rotating polytropes be sources of the Kerr metric?*, Class. Quantum Grav. 25 (2008) 105019. https://arxiv.org/abs/0709.1119. Read in part.
- [Mo] C. B. Morrey, *On the analyticity of the solutions of analytic non-linear elliptic systems of partial differential equations. I. Analyticity in the interior*, Amer. J. Math. 80 (1958) 198-218.
- [MR] A. Molina, E. Ruiz, *An approximate global solution of Einstein's equations for a differentially rotating compact body*, Gen. Relativ. Gravit. 49 (2017) 135. https://arxiv.org/abs/1702.05908. Read in part.
- [Og] G. Oganesian, *Mass formula for a stationary axisymmetric configuration and the physical realization of the Kerr metric*, Phys. Lett. A 209 (1995) 261. https://arxiv.org/abs/gr-qc/9505029. Read in part.
- [PC] Physics Commons, issue #8853. https://github.com/OpenRSI-Foundation/physics-commons/issues/8853
- [PF] C. L. Pekeris, K. Frankowski, *Matching the Kerr solution on the surface of a rotating perfect fluid*, Gen. Relativ. Gravit. 25 (1993) 603-612. https://doi.org/10.1007/BF00757071. Known from a review.
- [Ro] W. Roos, *On the existence of interior solutions in general relativity*, Gen. Relativ. Gravit. 7 (1976) 431-444. https://doi.org/10.1007/BF00766138. Known from the abstract.
- [Sp] N. K. Spyrou, *Perfect fluids as possible sources of the Kerr metric*, Gen. Relativ. Gravit. 13 (1981) 771-776. https://doi.org/10.1007/BF00758215. Not read.
- [WN] T. Wolf, G. Neugebauer, *About the non-existence of perfect fluid bodies with the Kerr metric outside*, Class. Quantum Grav. 9 (1992) L37-L42. https://doi.org/10.1088/0264-9381/9/3/002. Known from the abstract.
