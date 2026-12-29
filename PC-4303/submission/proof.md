# Equilibrium configurations of three-dimensional classical jellium that are not crystals with at most N charges per cell

Date: 28 December 2026. This text has not been refereed or checked by an outside reader.

**Scope.** We disprove part (b), the structural statement, of the Physics Commons entry PC-4303. This is Lewin's Conjecture 38 for the Coulomb exponent $s=1$ in dimension $d=3$, with equilibrium configurations defined by their properties, as the entry does. The statement restricted to limits of minimizers in containers stays open (Section 1.5). Part (a) of the entry, whether the body-centred cubic lattice (BCC) has the lowest energy per unit volume, remains open, and nothing here bears on it. The result says nothing about the energy per unit volume or about translation-invariant states, so it is not evidence against Wigner crystallization. The proof is an existence proof. It does not say what the configurations look like.

**Machine check.** Theorem 1 is proved in Lean 4 with Mathlib. The Lean statement is `Jellium.FinalStatement` in `lean/Jellium/FinalDefs.lean`, and the proof is `Jellium.final_theorem` in `Final.lean`. The name of the corresponding Lean theorem or definition is given in square brackets after each statement below. Section 12 lists the files, the places where the two arguments differ, and what was checked by machine. Sections 10 and 11 are not used in the proof.

## 1. Statement

### 1.1 Equilibrium configurations

Unit point charges in $\mathbb R^3$ repel each other with pair energy $1/|x-y|$, in a uniform background of opposite charge with density one. For a finite set $Y$ write

$$ I(Y)=\sum_{\text{pairs } y\ne y' \text{ in } Y}\frac1{|y-y'|}, $$

each unordered pair counted once.

**Definition 1.** Let $X\subset\mathbb R^3$, $\Phi:\mathbb R^3\to\mathbb R$ and $\mu\in\mathbb R$. The set $X$ is an *infinite equilibrium configuration with potential $\Phi$ at chemical potential $\mu$* if (E1) to (E5) hold.

- (E1) $X$ is infinite.
- (E2) There is $\delta>0$ with $|x-y|\ge\delta$ for all distinct $x,y\in X$.
- (E3) $\Phi$ is continuous on $\mathbb R^3\setminus X$ and locally integrable. For every $z\in X$, $\Phi(x)-1/|x-z|\to\Phi(z)$ as $x\to z$, $x\ne z$. So at a charge $z$ the number $\Phi(z)$ is the potential of everything except the charge at $z$.
- (E4) $-\Delta\Phi=4\pi\left(\sum_{x\in X}\delta_x-1\right)$ on all of $\mathbb R^3$ in the sense of distributions: for every $\varphi\in C_c^\infty(\mathbb R^3)$,

$$ -\int\Phi\Delta\varphi=4\pi\left(\sum_{x\in X}\varphi(x)-\int\varphi\right). $$

- (E5) Let $D\subset\mathbb R^3$ be bounded, $P=X\cap D$, and let

$$ \Phi_D(y)=\Phi(y)-\sum_{z\in P, z\ne y}\frac1{|y-z|} $$

be the potential of the background and of the charges outside $D$. Then for every finite set $Y\subset D$

$$ I(P)+\sum_{x\in P}\Phi_D(x)-\mu|P|\le I(Y)+\sum_{y\in Y}\Phi_D(y)-\mu|Y| . $$

In words, (E5) says that for every bounded $D$, of any size, the charges in $D$ have the least energy, minus $\mu$ times their number, among all finite sets of charges in $D$, with everything outside $D$ held fixed. The number of charges may change. The number $\mu$ is the same for all $D$. The inequality is not claimed to be strict. [`IsEquilibrium`, `outerPotential`, `energy`]

### 1.2 Crystals

A *Bravais lattice* is a discrete additive subgroup $L\subset\mathbb R^3$ that spans $\mathbb R^3$.

**Definition 2.** Let $N\ge0$ be an integer. A set $X\subset\mathbb R^3$ is a *crystal with at most $N$ charges per cell* if there are a Bravais lattice $L$ with $X+L\subset X$ and a finite set $F\subset\mathbb R^3$ with $|F|\le N$ such that every $x\in X$ differs from some $y\in F$ by a vector of $L$. [`IsCrystal`]

The condition on $F$ says that $X$ consists of at most $N$ classes modulo $L$. [`isCrystal_iff`] The lattice $L$ need not contain all periods of $X$. If $X$ is not empty and satisfies (E2), then every non-zero period has length at least $\delta$, so the group of all periods is a Bravais lattice that contains $L$, and $X$ has at most as many classes modulo this larger group. So Definition 2 means: periodic, with at most $N$ charges per primitive cell.

If $L$ is a Bravais lattice, $A$ a linear isometry and $t$ a vector, then $AL+t$ is a crystal with at most one charge per cell, with lattice $AL$ and $F=\lbrace t\rbrace$. [`IsLatticeCopy.isCrystal`]

The *BCC lattice* of density one is the set of the points $am$ and $a\left(m+(\frac12,\frac12,\frac12)\right)$ with $m\in\mathbb Z^3$ and $a=2^{1/3}$. There are two points for each cube of volume $a^3=2$. It is a Bravais lattice, because $(1,1,1)\in\mathbb Z^3$. We say that $X$ *is a BCC lattice* if $X=\lbrace Ax+t\rbrace$, where $x$ runs through these points, $A$ is a linear isometry and $t$ is a vector. [`bccLattice`, `IsBCCLattice`] Such a set is a crystal with at most one charge per cell. [`IsBCCLattice.isCrystal`]

### 1.3 The theorem

**Theorem 1.** There are real numbers $\delta>0$, $R$, $C$ and $K$ with the following property. For every integer $N\ge0$ there are a set $X\subset\mathbb R^3$ and a function $\Phi:\mathbb R^3\to\mathbb R$ such that $X$ is an infinite equilibrium configuration with potential $\Phi$ at chemical potential $0$, and

1. $|x-y|\ge\delta$ for all distinct $x,y\in X$;
2. for every $p\in\mathbb R^3$ some $x\in X$ has $|x-p|\le R$;
3. $\Phi(x)\ge0$ for every $x\notin X$;
4. $\int_{B_1(p)}|\Phi|\le C$ for every $p\in\mathbb R^3$;
5. for every $p\in\mathbb R^3$ and every $\rho\ge1$ the set $X\cap B_\rho(p)$ is finite, and the number of its points differs from $\frac{4\pi}3\rho^3$ by at most $K\rho^2$;
6. $X$ is not a crystal with at most $N$ charges per cell;
7. if $N\ge1$, then $X$ is not a BCC lattice.

[`FinalStatement`, proved as `final_theorem`]

The constants do not depend on $N$. The configuration does. The proof gives $\delta=\frac17$ and $R=\frac{303}2$, and Section 7 computes $C$ from $R$, and $K$ from $R$ and one absolute constant. No attempt was made to improve these numbers, and they are far from realistic. The value of $R$ allows a hole of volume about $1.5\cdot10^7$, and $K$ is so large that item 5 is informative only for very large $\rho$. So items 2 and 5 are qualitative statements. Item 7 follows from item 6. Item 6 with $N=1$ also excludes BCC lattices of any other density and all other Bravais lattices, in every position and orientation.

### 1.4 Why items 1 to 5 are part of the theorem

Conditions (E2) to (E5) say nothing about $\Phi$ at infinity. They also hold for configurations in which the charges do not neutralize the background, or in which an additional outer field holds the charges. The simplest one has no charges at all: $X=\emptyset$ with $\Phi(x)=\frac{2\pi}3|x|^2$ and $\mu=0$. This is the potential of the background alone, which grows at infinity. The Poisson equation holds, and every set of charges $Y$ has energy $I(Y)+\sum_{y\in Y}\Phi(y)\ge0$. [`isLocalEquilibrium_empty_trap`] There are examples with finitely many charges too. Let $c>0$ and let $X$ be a finite set for which $I(X)+\sum_{z\in X}\left(\frac{2\pi}3|z|^2-c\right)$ is least. Such a set exists, by the argument of Lemma 3.1, since charges with $\frac{2\pi}3|z|^2\ge c$ can be removed without raising this energy. It is not empty, because a single charge at $0$ has energy $-c$. With $\Phi(x)=\frac{2\pi}3|x|^2-c+\sum_{z\in X,z\ne x}\frac1{|x-z|}$ and $\mu=0$ it satisfies (E2) to (E5).

(E1) excludes finite sets, but it does not exclude infinitely many charges near a line or a plane in a potential that grows quadratically away from it. We expect that such equilibrium configurations exist. We have only numerical tests for equally spaced charges on a line, and no proof. An example of this kind would contradict the wording of the conjecture but would say nothing about jellium in the bulk.

The configurations of Theorem 1 are not of this kind. They have no large holes (item 2), their potential does not grow at infinity (item 4), and their density is that of the background (item 5). The trap potential violates item 4 [`trap_violates_field_bound`]. More generally, item 4 determines $\Phi$ up to a constant, so no outer field of any shape can be added to it [`final_potential_unique`]. No finite set satisfies item 2 [`finite_excluded`] or item 5 [`empty_violates_density`, for the empty set]. So part (b) stays false if these conditions are added to it. [`not_every_equilibrium_isBCCLattice`]

The items are not independent. Section 7 shows that every equilibrium configuration at chemical potential $0$ that satisfies item 2 also satisfies items 3, 4 and 5.

The potential itself is not bounded: $\Phi(x)\to\infty$ as $x$ tends to a charge. Item 4 bounds it in the mean over unit balls. Proposition 7.1(c) also bounds it from above at every fixed distance from the charges.

### 1.5 How the definition is read

For $s>d$ Lewin defines equilibrium configurations by their properties: separation, no large holes, and the inequalities for all bounded domains ([Lew], Definition 11). For $d-2\le s<d$, which includes our case, he refers to his Theorem 28. That theorem constructs such configurations as local limits of minimizers in dilated containers and lists the properties of the limit: the Poisson equation, the finite part of the potential at the charges, and the inequalities.

We read the definition by its properties, as in Definition 11. The entry PC-4303 does the same. It asks for separated points, the Poisson equation with the background on all of $\mathbb R^3$, and Lewin's inequalities for every bounded domain at a fixed chemical potential. Section 10.1 compares (E5) with Lewin's formula.

Two texts support this reading. Before Conjecture 38 Lewin proposes to ask whether all infinite equilibrium configurations are crystallized. He adds that some of them might occur only with exotic boundary conditions, and that, to his knowledge, crystallization of all equilibrium configurations has not been proved even in dimension one. The second text is the decision of the Physics Commons maintainers in issue 6227 [PC6227]. They define equilibrium configurations on the whole space with the background everywhere, and they do not count limits taken at the boundary of a container. They declined to restrict the question to limits around uniformly random centres, because the source keeps configurations that can be reached only through unusual boundary conditions.

We do not show that $X$ is a local limit of minimizers in containers. Our $X$ is a local limit of minimizers on large 3-spheres. By (E5), for every bounded $D$ the set $X\cap D$ is a minimizer in $D$ with the charges outside $D$ as boundary condition. In this sense $X$ is a limit with a special boundary condition. If Conjecture 38 is read as a statement only about limits of minimizers in containers, then it stays open.

### 1.6 What is settled and what is not

Theorem 1 disproves part (b) of PC-4303, which asks for a proof that every infinite equilibrium configuration is a translate of a rotated unit-density BCC lattice. By the last sentence of the entry, one equilibrium configuration that is not BCC disproves the combined conjecture (a) and (b). Here this happens only through (b). The background fills all of $\mathbb R^3$, so $X$ is not one of the half-space limits that the entry excludes.

Conjecture 38 says that the equilibrium configurations are exactly the optimal lattices. Theorem 1 refutes the half that says there are no others, for $s=1$ and $d=3$. It does not address whether BCC is an equilibrium configuration.

The following questions stay open.

- Part (a) of the entry, and the energy per unit volume of $X$. By (E5) no change in a bounded region, however large, lowers the energy of $X$. We expect that $X$ has the least energy per unit volume, but we do not prove it.
- The form of $X$. We do not identify the defect. For a given $N$ the set $X$ may be periodic with more than $N$ charges per cell.
- One configuration for all $N$. Theorem 1 gives a configuration for each $N$. It does not give a single $X$ that is not a crystal for any $N$.
- Stationary point processes. A natural modified form of part (b) is: is every translation-invariant probability measure on equilibrium configurations supported on translated and rotated BCC lattices? Theorem 1 does not answer this question in either direction.
- Other exponents $s$ and other dimensions $d$.

### 1.7 Plan of the proof

Put charges on a 3-sphere of radius $n$ in $\mathbb R^4$ and take a set of charges of least energy. Sections 3 to 5 show that these minimizers are separated and have no large holes, uniformly in $n$. Section 6 shows that, seen from any of their charges, they converge locally to equilibrium configurations in $\mathbb R^3$ as $n\to\infty$. Section 7 proves items 3, 4 and 5 for every equilibrium configuration without large holes. Section 8 shows that a finite set on a 3-sphere cannot be close to a crystal with at most $N$ charges per cell around each of its points. Otherwise the points could be given consistent coordinates in $\mathbb R^3$, because the 3-sphere is simply connected, and a point with the largest first coordinate would have a neighbour with a larger one. So every minimizer has a charge around which it is not close to such a crystal. Section 9 takes the limit seen from these charges.

**Notation.** $B_\rho(c)$ is the open ball in $\mathbb R^3$, $\bar B_\rho(c)$ the closed ball, $|B_\rho|=\frac{4\pi}3\rho^3$ the volume, and $\langle f\rangle_{c,\rho}$ the mean of $f$ over $B_\rho(c)$. $|Y|$ is the number of elements of a finite set $Y$. In Lemmas 3.1, 5.2, 6.4 and 8.7 the letters $N$, $K$ and $\psi$ have a local meaning, which is defined there.

## 2. Two facts about $1/|x|$

**Lemma 2.1** (Newton). Let $c,\eta\in\mathbb R^3$, $d=|c-\eta|$, $\rho>0$, and let $M$ be the mean of $1/|\xi-\eta|$ over $\xi\in B_\rho(c)$.

- (a) If $d\ge\rho$, then $M=1/d$.
- (b) If $d\le\rho$, then $M=\frac3{2\rho}-\frac{d^2}{2\rho^3}$.
- (c) $M\le\frac3{2\rho}$ always, and $M\le1/d$ if $d>0$.

[`average_inv_dist_eq`, `NewtonAux.average_inside`, `average_inv_dist_le'`, `average_inv_dist_le`]

*Proof.* The mean of $1/|\xi-\eta|$ over the sphere $|\xi-c|=t$ is $1/\max(t,d)$, so $M=\frac3{\rho^3}\int_0^\rho\frac{t^2}{\max(t,d)}dt$. This gives (a), and for $d\le\rho$ it gives $\frac3{\rho^3}\left(\frac{d^2}3+\frac{\rho^2-d^2}2\right)$, which is (b). Since $1/\max(t,d)\le1/d$ and $1/\max(t,d)\le1/t$, (c) follows. $\square$

**Lemma 2.2.** For $\varphi\in C_c^\infty(\mathbb R^3)$ and $y\in\mathbb R^3$,

$$ \int\frac{\Delta\varphi(x)}{|x-y|}dx=-4\pi\varphi(y),\qquad \int|x|^2\Delta\varphi(x)dx=6\int\varphi,\qquad \int\Delta\varphi=0 . $$

[`integral_inv_dist_mul_laplacian`, `integral_normSq_mul_laplacian`, `lp_integral_laplacian`]

*Proof.* The first identity says that $1/(4\pi|x|)$ is the fundamental solution of $-\Delta$. The others follow by integrating by parts twice. $\square$

## 3. The finite problem on a 3-sphere

For $n\ge1$ let $S_n=\lbrace x\in\mathbb R^4:|x|=n\rbrace$, with the distance $|x-y|$ of $\mathbb R^4$ (chordal distance). Put $\mu_n=16\pi n^2/3$. This is the potential $\int_{S_n}d\sigma(y)/|x-y|$ of a uniform charge of density one on $S_n$, but only its value is used. For finite $Z\subset S_n$ let

$$ H_n(Z)=I(Z)-\mu_n|Z| . $$

A *minimizer* is a finite set $Z\subset S_n$ with $H_n(Z)\le H_n(Z')$ for all finite $Z'\subset S_n$. [`muS`, `sphereEnergy`, `IsGround`]

This is an auxiliary problem and not a model of jellium on a curved space. The chordal $1/|x-y|$ is not the Coulomb kernel of the 3-sphere, and the minimizers need not be neutral. Both effects vanish in the limit $n\to\infty$ (Section 10.3), and the proof does not need to control them separately. The Poisson equation with background density one and the inequalities (E5) are proved directly for the limit, in Section 6.

**Lemma 3.1.** For every $n\ge1$ there is a minimizer, and every minimizer is non-empty. [`exists_isGround`, `IsGround.nonempty`]

*Proof.* Let $N=|Z|$. All distances are at most $2n$, so $H_n(Z)\ge\frac{N(N-1)}{4n}-\mu_nN$, and this is non-negative if $N\ge4n\mu_n+1$. Since $H_n(\emptyset)=0$, it is enough to find the least energy for each of the finitely many $N<4n\mu_n+1$. For $N\le1$ the energy depends only on $N$. For $N\ge2$ fix a set $Z_0$ of $N$ points with pair energy $I_0$. Sets of $N$ points with pair energy at most $I_0$ have all distances at least $1/I_0$. The $N$-tuples in $S_n^N$ with all distances at least $1/I_0$ form a compact set on which the pair energy is continuous, so it has a minimum. A single point has energy $-\mu_n<0=H_n(\emptyset)$, so a minimizer is not empty. $\square$

For finite $Z\subset S_n$ and $x\in S_n$ define the potential

$$ U(x)=U_Z(x)=\sum_{y\in Z, y\ne x}\frac1{|x-y|}-\mu_n . $$

At a charge the charge itself is left out. [`potS`]

**Lemma 3.2** (exchange). Let $Z\subset S_n$ be a minimizer, $P\subset Z$, and let $Y\subset S_n$ be finite with $Y\cap(Z\setminus P)=\emptyset$. For $x\in P\cup Y$ put $U^P(x)=U(x)-\sum_{z\in P,z\ne x}1/|x-z|$. Then

$$ I(P)+\sum_{x\in P}U^P(x)\le I(Y)+\sum_{y\in Y}U^P(y). $$

In particular

- (3.1) $U(x)\ge0$ for every $x\in S_n\setminus Z$;
- (3.2) $U(x)\le0$ for every $x\in Z$.

[`IsGround.exchange`, `IsGround.potS_nonneg`, `IsGround.potS_nonpos`]

*Proof.* Points of $P\cup Y$ are not in $Z\setminus P$, so $U^P(x)=\sum_{y\in Z\setminus P}1/|x-y|-\mu_n$ for $x\in P\cup Y$. Hence $H_n((Z\setminus P)\cup Y)=H_n(Z\setminus P)+I(Y)+\sum_{y\in Y}U^P(y)$, and the same holds with $P$ in place of $Y$, where the left side is $H_n(Z)$. Minimality of $Z$ gives the inequality. For (3.1) take $P=\emptyset$, $Y=\lbrace x\rbrace$. For (3.2) take $P=\lbrace x\rbrace$, $Y=\emptyset$. $\square$

## 4. Stereographic charts

Let $a\in S_n$. A *frame* at $a$ is a linear isometry $T:\mathbb R^3\to\mathbb R^4$ with $Tv\perp a$ for all $v$. Frames exist. For $\xi\in\mathbb R^3$ put

$$ m(\xi)=\left(1+\frac{|\xi|^2}{4n^2}\right)^{1/2},\qquad \psi(\xi)=\frac{(4n^2-|\xi|^2)a+4n^2T\xi}{4n^2+|\xi|^2}=\left(\frac2{m^2}-1\right)a+\frac1{m^2}T\xi . $$

[`IsFrame`, `exists_isFrame`, `mfac`, `chart`, `chart_eq`]

**Lemma 4.1.** For $\xi,\eta\in\mathbb R^3$:

- (4.1) $\psi$ is a bijection from $\mathbb R^3$ onto $S_n\setminus\lbrace-a\rbrace$, and $\psi(0)=a$;
- (4.2) $|\psi(\xi)-\psi(\eta)|=\dfrac{|\xi-\eta|}{m(\xi)m(\eta)}$ and $|\psi(\xi)+a|=\dfrac{2n}{m(\xi)}$;
- (4.3) $|\psi(\xi)-a-T\xi|\le\dfrac{|\xi|^2}{2n}$;
- (4.4) $m(\xi)\ge1$, $m(\xi)-1\le\dfrac{|\xi|^2}{8n^2}$, and $0\le\frac{2\pi}3|\xi|^2-\mu_n(m(\xi)-1)\le\dfrac{\pi|\xi|^4}{24n^2}$.

[`norm_chart`, `chart_zero`, `chart_injective`, `chart_ne_antipode`, `exists_chart_eq`; `dist_chart`, `dist_chart_antipode`; `norm_chart_sub_le`; `one_le_mfac`, `mfac_sub_one_le`, `muS_mul_mfac_sub_one`, `abs_muS_mul_mfac_sub_one_sub_le`]

*Proof.* Write $m=m(\xi)$, $k=m(\eta)$. Then $|\xi|^2=4n^2(m^2-1)$, and $|sa+Tv|^2=s^2n^2+|v|^2$. So

$$ |\psi(\xi)|^2=n^2\left(\tfrac2{m^2}-1\right)^2+\tfrac{4n^2(m^2-1)}{m^4}=n^2,\qquad |\psi(\xi)+a|^2=\tfrac{4n^2}{m^4}+\tfrac{4n^2(m^2-1)}{m^4}=\tfrac{4n^2}{m^2}, $$

$$ |\psi(\xi)-\psi(\eta)|^2=4n^2\left(\tfrac1{m^2}-\tfrac1{k^2}\right)^2+\left|\tfrac{\xi}{m^2}-\tfrac{\eta}{k^2}\right|^2=\tfrac{4n^2(m^2-1)+4n^2(k^2-1)-2\xi\cdot\eta}{m^2k^2}=\tfrac{|\xi-\eta|^2}{m^2k^2}. $$

By (4.2), $\psi$ is injective and misses $-a$. A point $x\ne-a$ of $S_n$ has the form $ca+Tv$ with $-1<c\le1$ and $|v|^2=n^2(1-c^2)$, and inserting $\xi=2v/(1+c)$ gives $\psi(\xi)=x$. For (4.3), $\psi(\xi)-a-T\xi=\left(\frac2{m^2}-2\right)a+\left(\frac1{m^2}-1\right)T\xi$ has squared length $4n^2(m^2-1)^2/m^2$, so its length is $|\xi|^2/(2nm)$. For (4.4), $m-1=\frac{m^2-1}{m+1}\le\frac{|\xi|^2}{8n^2}$, and

$$ \tfrac{2\pi}3|\xi|^2-\mu_n(m-1)=\tfrac{8\pi n^2}3\left[(m^2-1)-2(m-1)\right]=\tfrac{8\pi n^2}3(m-1)^2 . \qquad\square $$

**The chart potential.** Let $Z\subset S_n$ be finite, $Q=\psi^{-1}(Z)\subset\mathbb R^3$, and define for all $\xi\in\mathbb R^3$

$$ W(\xi)=\frac{U(\psi(\xi))+\mu_n}{m(\xi)}-\mu_n . $$

[`pull`, `chartPot`]

**Lemma 4.2.** With $b=\frac1{2n}$ if $-a\in Z$ and $b=0$ otherwise,

- (4.5) $W(\xi)=\sum_{\eta\in Q,\eta\ne\xi}\dfrac{m(\eta)}{|\xi-\eta|}+b-\mu_n$;
- (4.6) $U(\psi(\xi))=m(\xi)W(\xi)+\mu_n(m(\xi)-1)$.

[`chartPot_eq`, `potS_chart`]

*Proof.* By (4.2) a charge $\psi(\eta)$ contributes $\frac{m(\xi)m(\eta)}{|\xi-\eta|}$ to $U(\psi(\xi))+\mu_n$, and a charge at $-a$ contributes $\frac{m(\xi)}{2n}$. Divide by $m(\xi)$. (4.6) is the definition of $W$ solved for $U$. $\square$

So $W$ is the Newtonian potential of finitely many positive charges plus a constant. The antipode, which the chart does not cover, only changes the constant.

**Lemma 4.3.** Let $c\in\mathbb R^3$ and $\rho>0$.

- (a) If $|c-\eta|\ge\rho$ for all $\eta\in Q$, then $\langle W\rangle_{c,\rho}=W(c)$.
- (b) $\langle W\rangle_{0,\rho}\le W(0)+\frac3{2\rho}$.
- (c) If $\zeta\in Q$ and $\zeta\ne0$, then $\langle W\rangle_{0,\rho}+\left(\frac1{|\zeta|}-\frac3{2\rho}\right)\le W(0)+\frac3{2\rho}$.

[`setAverage_chartPot_eq`, `setAverage_npot_le`, `setAverage_npot_le_sep`]

*Proof.* Average (4.5) term by term with Lemma 2.1. (a) is Lemma 2.1(a). For (b), the mean of a term with $\eta\ne0$ is at most its value at $0$, and the term $\eta=0$, if present, has weight $m(0)=1$, mean $\frac3{2\rho}$, and is left out of $W(0)$. For (c), the mean $M$ of $1/|\xi-\zeta|$ satisfies $M\le1/|\zeta|$ and $M\le\frac3{2\rho}$, and $m(\zeta)\ge1$. So the term of $\zeta$ in $W(0)$ exceeds its mean by $m(\zeta)\left(\frac1{|\zeta|}-M\right)\ge\frac1{|\zeta|}-\frac3{2\rho}$. The other terms are treated as in (b). $\square$

## 5. Uniform estimates for minimizers

In this section $n\ge1$, $Z\subset S_n$ is a minimizer and $U=U_Z$. In a chart at $a$ we use $\psi$, $m$, $Q$, $W$ as above.

**Lemma 5.1.** Let $a\in S_n$, with any frame. If $\psi(\xi)\notin Z$, then $W(\xi)\ge-\frac{2\pi}3|\xi|^2$. In particular this holds for almost every $\xi$. [`chartPot_lower`, `ae_chartPot_lower`]

*Proof.* By (3.1), (4.6) and (4.4), $0\le U(\psi(\xi))\le m(\xi)W(\xi)+\frac{2\pi}3|\xi|^2$. Divide by $m(\xi)\ge1$. $\square$

**Lemma 5.2.** Let $a\in Z$. For every $\rho>0$

- (5.1) $\langle W\rangle_{0,\rho}\le\dfrac3{2\rho}$;
- (5.2) $\displaystyle\int_{B_\rho(0)}|W|\le K(\rho):=|B_\rho(0)|\left(\frac3{2\rho}+\frac{4\pi}3\rho^2\right)$, where $|B_\rho(0)|$ is the volume.

[`setAverage_chartPot_le`, `chartPot_L1_bound`]

*Proof.* Since $m(0)=1$, (3.2) gives $W(0)=U(a)\le0$, and (5.1) is Lemma 4.3(b). By Lemma 5.1, $|W|\le W+\frac{4\pi}3|\xi|^2$ almost everywhere, and (5.2) follows from (5.1). $\square$

**Lemma 5.3** (separation). If $x,y\in Z$ and $x\ne y$, then $|x-y|\ge1/7$. [`norm_ge_of_charge`, `ground_separated`]

*Proof.* If $y=-x$, then $|x-y|=2n\ge2$. Otherwise use a chart at $a=x$ and let $y=\psi(\zeta)$, $\zeta\ne0$. By Lemma 5.1, $\langle W\rangle_{0,1}\ge-\frac{2\pi}3$. Lemma 4.3(c) with $\rho=1$ and $W(0)\le0$ give $\frac1{|\zeta|}\le3+\frac{2\pi}3<6$, so $|\zeta|\ge\frac16$. By (4.2), $|x-y|=|\zeta|/m(\zeta)$. Since $n\ge1$, $m(\zeta)^2\le1+\frac14|\zeta|^2\le49|\zeta|^2$, where the last step holds because $|\zeta|^2\ge\frac1{36}$. So $|x-y|\ge\frac17$. $\square$

**Lemma 5.4.** Let $F=\lbrace w\in S_n:|x-w|\ge\frac12\text{ for all }x\in Z\rbrace$ and suppose that $U$, restricted to $F$, has its maximum at $w\in F$. Then $|a-w|=\frac12$ for some $a\in Z$. [`no_free_max`]

*Proof.* Suppose $|x-w|>\frac12$ for all $x\in Z$. The set $Z$ is not empty (Lemma 3.1). Let $d_0$ be the least of these distances and $r=\min(d_0-\frac12,\frac12)>0$. Use a chart at $w$. By (4.2), $|\psi(\xi)-w|=|\xi|/m(\xi)\le|\xi|$, so $\psi(\xi)\in F$ for $|\xi|<r$. For $\eta\in Q$ we have $|\eta|\ge|\psi(\eta)-w|>\frac12\ge r$, so $\langle W\rangle_{0,r}=W(0)=U(w)$ by Lemma 4.3(a). Hence there is $\xi$ with $0<|\xi|<r$ and $W(\xi)\ge U(w)$. Now $U(w)+\mu_n=\sum_{y\in Z}1/|w-y|>0$ and $m(\xi)>1$, so

$$ U(\psi(\xi))+\mu_n=m(\xi)(W(\xi)+\mu_n)\ge m(\xi)(U(w)+\mu_n)>U(w)+\mu_n , $$

which contradicts the maximality of $U(w)$. $\square$

**Lemma 5.5** (upper bound). If $z\in S_n$ and $|x-z|\ge\frac12$ for all $x\in Z$, then $U(z)\le1200$. [`potS_le_of_touch`, `ground_upper`]

*Proof.* The set $F$ of Lemma 5.4 is compact, contains $z$, and $U$ is continuous on it. Let $w\in F$ be a maximum point. By Lemma 5.4 there is $a\in Z$ with $|a-w|=\frac12$. Use a chart at $a$. Since $|a-(-a)|=2n\ge2$, we have $w\ne-a$ and $w=\psi(\zeta)$. By (4.2), $|\zeta|=\frac12m(\zeta)$, so $|\zeta|^2\le\frac14(1+\frac14|\zeta|^2)$. This gives $|\zeta|\le1$ and $m(\zeta)\le2$.

For $\eta\in Q$, $|\zeta-\eta|=m(\zeta)m(\eta)|w-\psi(\eta)|\ge\frac12$, so $W(\zeta)=\langle W\rangle_{\zeta,1/2}$ by Lemma 4.3(a). The function $W+\frac{2\pi}3|\xi|^2$ is non-negative almost everywhere (Lemma 5.1), $B_{1/2}(\zeta)\subset B_2(0)$, and the volumes of these balls have ratio 64. With (5.1) for $\rho=2$,

$$ W(\zeta)\le\left\langle W+\tfrac{2\pi}3|\xi|^2\right\rangle_{\zeta,1/2}\le64\left\langle W+\tfrac{2\pi}3|\xi|^2\right\rangle_{0,2}\le64\left(\tfrac34+\tfrac{8\pi}3\right)<590 . $$

By (4.6) and (4.4), $U(z)\le U(w)\le m(\zeta)W(\zeta)+\frac{2\pi}3|\zeta|^2\le2\cdot590+\frac{2\pi}3<1200$. $\square$

**Lemma 5.6** (no holes). Let $n\ge100$. For every $z\in S_n$ there is $x\in Z$ with $|x-z|\le101$. [`mfac_mul_sq_le`, `ground_no_hole`]

*Proof.* Suppose $|x-z|>101$ for all $x\in Z$. Use a chart at $z$. For $\eta\in Q$, $|\eta|\ge|\psi(\eta)-z|>101$, so Lemma 4.3(a) and (3.1) give $\langle W\rangle_{0,100}=W(0)=U(z)\ge0$.

Let $0<|\xi|<100$. All charges have distance greater than $1$ from $\psi(\xi)$, so $U(\psi(\xi))\le1200$ by Lemma 5.5. Since $|\xi|\le2n$, we have $m\le\sqrt2$ and $m(m+1)\le2+\sqrt2<\frac{4\pi}3$. Hence

$$ \mu_n(m-1)=\tfrac{16\pi n^2}3(m-1)\ge4n^2m(m+1)(m-1)=m|\xi|^2 . $$

With (4.6), $m(W(\xi)+|\xi|^2)\le U(\psi(\xi))\le1200$, so $W(\xi)\le1200-|\xi|^2$. The mean of $|\xi|^2$ over $B_{100}(0)$ is $\frac35\cdot100^2=6000$. So $0\le\langle W\rangle_{0,100}\le1200-6000<0$, a contradiction. $\square$

**Proposition 5.7.** Let $n\ge100$ and let $Z\subset S_n$ be a minimizer. Distinct points of $Z$ have distance at least $1/7$. Every point of $S_n$ is within distance $101$ of $Z$. If $z\in S_n$ has distance at least $\frac12$ from every point of $Z$, then $U_Z(z)\le1200$. [`ground_estimates`]

The bound on $U$ was needed for Lemma 5.6. It is not used again.

## 6. Local limits are equilibrium configurations

In this section $n_k\to\infty$, $Z_k\subset S_{n_k}$ are minimizers, $a_k\in Z_k$, and $T_k$ is a frame at $a_k$. We write $\psi_k,m_k,W_k,U_k$ for the corresponding objects and $Q_k=\psi_k^{-1}(Z_k)\subset\mathbb R^3$. So $0\in Q_k$. We may assume $n_k\ge100$ for all $k$.

**Proposition 6.1.** There are $X\subset\mathbb R^3$ and $\Phi:\mathbb R^3\to\mathbb R$ such that

- (6.1) $X$ is an infinite equilibrium configuration with potential $\Phi$ at chemical potential $0$, and $0\in X$;
- (6.2) distinct points of $X$ have distance at least $\frac17$, and for every $p\in\mathbb R^3$ some $x\in X$ has $|x-p|\le\frac{303}2$;
- (6.3) for all $r,\varepsilon>0$ there are infinitely many $k$ such that for every $v\in X$ with $|v|\le r$ there is $x\in Z_k$ with $|x-a_k-T_kv|<\varepsilon$, and for every $x\in Z_k$ with $|x-a_k|\le r$ there is $v\in X$ with $|x-a_k-T_kv|<\varepsilon$.

[`exists_limit`]

The proof takes the rest of the section. By (4.4), as $k\to\infty$,

- (6.4) $m_k\to1$ and $\mu_{n_k}(m_k-1)\to\frac{2\pi}3|\xi|^2$, uniformly on bounded sets.

[`tendsto_mfac`, `tendsto_muS_mul_mfac_sub_one`]

**Lemma 6.2.** Let $x\in\mathbb R^3$ and $R>0$. For all large $k$, every $y\in S_{n_k}$ with $|y-\psi_k(x)|\le R$ has the form $y=\psi_k(\xi)$ with $|\xi-x|\le\frac32|y-\psi_k(x)|$. [`exists_chart_near_of_le`, `exists_chart_near`]

*Proof.* Let $k$ be so large that $n=n_k\ge5R$ and $m_k(x)\le\frac{10}9$. By (4.2), $|\psi_k(x)+a_k|\ge\frac95n$, so $|y+a_k|\ge\frac85n>0$. Hence $y=\psi_k(\xi)$ with $m_k(\xi)=2n/|y+a_k|\le\frac54$, and $|\xi-x|=m_k(\xi)m_k(x)|y-\psi_k(x)|\le\frac{25}{18}|y-\psi_k(x)|$. $\square$

**Lemma 6.3** (limit set). After passing to a subsequence there is a set $X\subset\mathbb R^3$ such that

- (a) for every $x\in X$ there are $x_k\in Q_k$ with $x_k\to x$;
- (b) if $\eta_j\in Q_{k_j}$ with $k_j\to\infty$ and $\eta_j\to x$, then $x\in X$;
- (c) distinct points of $X$ have distance at least $\frac17$;
- (d) for all $\rho,\varepsilon>0$ and all large $k$, every point of $X\cap\bar B_\rho(0)$ is within $\varepsilon$ of $Q_k$ and every point of $Q_k\cap\bar B_\rho(0)$ is within $\varepsilon$ of $X$.

[`limSet`, `pts_separated`, `exists_nearest`, `exists_lim_of_mem`, `limSet_separated`, `limSet_close`]

*Proof.* By (4.2) and Lemma 5.3, distinct points of $Q_k$ satisfy $|\xi-\eta|\ge|\psi_k(\xi)-\psi_k(\eta)|\ge\frac17$. So for each integer $j$ the number of points of $Q_k$ in $\bar B_j(0)$ is bounded in $k$. By a diagonal argument we may assume that for every $j$ this number does not depend on $k$ for $k\ge k(j)$ and that these points, listed in some order, converge. Let $X$ be the set of all these limits. (a) holds by construction. In (b) the $\eta_j$ lie in some $\bar B_i(0)$, and a subsequence keeps a fixed place in the list. (c) follows from (a) and the separation of $Q_k$. In (d) the first claim follows from (a), since $X\cap\bar B_\rho(0)$ is finite. If the second failed, there would be points of $Q_k\cap\bar B_\rho(0)$, for infinitely many $k$, at distance at least $\varepsilon$ from $X$; by (b) a limit point of them would be in $X$, which is impossible. $\square$

Every further passage to a subsequence keeps (a) to (d). Call a sequence $\xi_k\to x$ in $\mathbb R^3$ *admissible* if either $x\notin X$, or $x\in X$ and $\xi_k\in Q_k$ for all large $k$. By (a) every $x\in\mathbb R^3$ is the limit of an admissible sequence.

**Lemma 6.4** (limit of the chart potentials). After passing to a subsequence there is $V:\mathbb R^3\to\mathbb R$ such that

- (a) $W_k(\xi_k)\to V(x)$ for every admissible sequence $\xi_k\to x$;
- (b) $V$ is continuous on $\mathbb R^3\setminus X$ and locally integrable, and $V(x)-1/|x-z|\to V(z)$ as $x\to z$, $x\ne z$, for every $z\in X$;
- (c) $\int V\Delta\varphi=-4\pi\sum_{x\in X}\varphi(x)$ for every $\varphi\in C_c^\infty(\mathbb R^3)$.

[`exists_limit_potential`; the local statement on a ball is `lp_local`]

*Proof.* Let $R\ge1$ be an integer and let $\chi:\mathbb R^3\to[0,1]$ be continuous with $\chi=1$ on $\bar B_{2R}(0)$ and $\chi=0$ outside $B_{3R}(0)$. By (4.5), $W_k=N_k+F_k$ with

$$ N_k(\xi)=\sum_{\eta\in Q_k,\eta\ne\xi}\frac{\chi(\eta)m_k(\eta)}{|\xi-\eta|},\qquad F_k(\xi)=\sum_{\eta\in Q_k,\eta\ne\xi}\frac{(1-\chi(\eta))m_k(\eta)}{|\xi-\eta|}+c_k , $$

where $c_k$ does not depend on $\xi$.

*Near part.* Let $\xi_k\to x$ be admissible. Then $N_k(\xi_k)\to N(x):=\sum_{y\in X,y\ne x}\chi(y)/|x-y|$. Indeed, only points of $Q_k\cap\bar B_{3R}(0)$ contribute. For large $k$ they belong to a list of fixed length whose members converge to distinct points of $X$, and every point of $X\cap B_{3R}(0)$ is such a limit. The member converging to $y\ne x$ contributes in the limit $\chi(y)/|x-y|$, by (6.4) and the continuity of $\chi$. If $x\notin X$, no member converges to $x$. If $x\in X$, the only member that converges to $x$ is $\xi_k$ itself, by separation, and it is left out of the sum. [`lp_near_tendsto'`]

*Far part.* In $B_{2R}(0)$ the function $F_k$ is harmonic, because $1-\chi$ vanishes there. The sum of the weights $\chi(\eta)m_k(\eta)$ is bounded in $k$, so $\int_{B_{2R}(0)}|N_k|$ is bounded in $k$ by Lemma 2.1(c). By (5.2), $\int_{B_{2R}(0)}|W_k|\le K(2R)$. So $\int_{B_{2R}(0)}|F_k|$ is bounded in $k$. Harmonic functions bounded in $L^1(B_{2R}(0))$ are bounded in $C^1(\bar B_R(0))$. So a subsequence of $F_k$ converges uniformly on $\bar B_R(0)$ to a continuous function $g$ that is harmonic in $B_R(0)$. [`lp_far_estimates`, `lp_far_limit`, `lp_far_laplacian`]

Together, $W_k(\xi_k)\to N(x)+g(x)$ for every admissible $\xi_k\to x$ with $|x|<R$. Do this for $R=1,2,\dots$ and take a diagonal subsequence. The limit of $W_k(\xi_k)$ does not depend on $R$ and, by the formula, not on the admissible sequence. Call it $V(x)$. This is (a), and

- (6.5) $V(x)=\sum_{y\in X,y\ne x}\dfrac{\chi_R(y)}{|x-y|}+g_R(x)$ for $|x|<R$.

The sum is finite, $\chi_R=1$ on $\bar B_{2R}(0)$ and $g_R$ is continuous, so (b) follows. For (c) choose $R$ with $\operatorname{supp}\varphi\subset B_R(0)$. By Lemma 2.2 the sum in (6.5) contributes $-4\pi\sum_y\chi_R(y)\varphi(y)=-4\pi\sum_{y\in X}\varphi(y)$, and $g_R$ contributes $0$ because it is harmonic in $B_R(0)$. $\square$

**Lemma 6.5.** Put $\Phi(x)=V(x)+\frac{2\pi}3|x|^2$. Then

- (6.6) $U_k(\psi_k(\xi_k))\to\Phi(x)$ for every admissible sequence $\xi_k\to x$,

and $\Phi$ satisfies (E3) and (E4). [`exists_limit_phi`, `poisson_add_background`]

*Proof.* By (4.6), $U_k(\psi_k(\xi_k))=m_k(\xi_k)W_k(\xi_k)+\mu_{n_k}(m_k(\xi_k)-1)$, and (6.6) follows from Lemma 6.4(a) and (6.4). (E3) is Lemma 6.4(b). By Lemma 6.4(c) and Lemma 2.2, $-\int\Phi\Delta\varphi=4\pi\sum_{x\in X}\varphi(x)-\frac{2\pi}3\cdot6\int\varphi$, which is (E4). $\square$

*Proof of Proposition 6.1.* Let $X$ and $\Phi$ be as in Lemmas 6.3 and 6.5. Lemma 6.5 contains (E3) and (E4).

*Step 1: (6.2), (E1), (E2) and $0\in X$.* Separation is Lemma 6.3(c). Since $0\in Q_k$ for all $k$, $0\in X$. Let $p\in\mathbb R^3$. By Lemma 5.6 there is $y\in Z_k$ with $|y-\psi_k(p)|\le101$, and by Lemma 6.2 $y=\psi_k(\xi)$ with $\xi\in Q_k$ and $|\xi-p|\le\frac{303}2$ for large $k$. A limit point of these $\xi$ lies in $X$ by Lemma 6.3(b). So $X$ meets every closed ball of radius $\frac{303}2$ and is infinite. [`exists_limSet_near`, `infinite_of_covering`]

*Step 2: (E5) with $\mu=0$.* Let $D$ be bounded, $P=X\cap D$, which is finite, and let $Y\subset D$ be finite. For $x\in\mathbb R^3$ let $h_k(x)=x$ if $x\notin X$, and let $h_k(x)$ be a point of $Q_k$ nearest to $x$ if $x\in X$. By Lemma 6.3(a), $h_k(x)\to x$, so $(h_k(x))_k$ is admissible for every $x$. Put $w_k(x)=\psi_k(h_k(x))\in S_{n_k}$. By (4.2), (6.4) and (6.6), for all $x,y\in\mathbb R^3$,

$$ |w_k(x)-w_k(y)|\to|x-y|,\qquad U_k(w_k(x))\to\Phi(x). $$

For large $k$ the following hold: $w_k$ is injective on $P\cup Y$; $w_k(x)\in Z_k$ for $x\in P$; and $w_k(y)\notin Z_k$ for $y\in Y\setminus P$. For the last, $y\in D\setminus P$ is not in $X$, so $h_k(y)=y\notin Q_k$ for large $k$. Hence $w_k(P)\subset Z_k$, and $w_k(Y)$ does not meet $Z_k\setminus w_k(P)$. Lemma 3.2 with $w_k(P)$ and $w_k(Y)$ gives

$$ I(w_k(P))+\sum_{x\in P}\left[U_k(w_k(x))-\sum_{z\in P,z\ne x}\tfrac1{|w_k(x)-w_k(z)|}\right]\le I(w_k(Y))+\sum_{y\in Y}\left[U_k(w_k(y))-\sum_{z\in P,z\ne y}\tfrac1{|w_k(y)-w_k(z)|}\right]. $$

The sums have a fixed finite number of terms and each term converges. The limit is

$$ I(P)+\sum_{x\in P}\Phi_D(x)\le I(Y)+\sum_{y\in Y}\Phi_D(y), $$

which is (E5) with $\mu=0$. The constant $\mu_{n_k}$ of the sphere is contained in $U_k$, and this is why the limit has $\mu=0$. No regularity of $D$ is used, and $Y$ may contain points of $X$. [`stable_of_tendsto`, `limit_stable`]

*Step 3: (6.3).* Let $r,\varepsilon>0$ and let $k$ be large. If $v\in X$ and $|v|\le r$, take $\eta\in Q_k$ with $|\eta-v|<\min(\frac\varepsilon2,1)$. By (4.3), $|\psi_k(\eta)-a_k-T_k\eta|\le\frac{(r+1)^2}{2n_k}<\frac\varepsilon2$, so $x=\psi_k(\eta)\in Z_k$ satisfies $|x-a_k-T_kv|<\varepsilon$. If $x\in Z_k$ and $|x-a_k|\le r$, then $x=\psi_k(\xi)$ with $|\xi|\le\frac32r$ by Lemma 6.2 at the point $0$, some $v\in X$ has $|\xi-v|<\frac\varepsilon2$ by Lemma 6.3(d), and (4.3) gives $|x-a_k-T_kv|<\varepsilon$. This holds for all large $k$ of the subsequence, hence for infinitely many $k$ of the original sequence. [`limit_close`] $\square$

## 7. The field bound and density one

This section is about arbitrary equilibrium configurations without large holes. The sphere plays no role in it.

**Proposition 7.1.** Let $X$ be an infinite equilibrium configuration with potential $\Phi$ at chemical potential $0$. Let $R>0$ be such that for every $p\in\mathbb R^3$ some $x\in X$ has $|x-p|\le R$. For $s>0$ put

$$ C(R,s)=|B_{R+s}|\left(\tfrac{2\pi}5(R+s)^2+\tfrac3{2(R+s)}\right). $$

- (a) $\Phi(x)\ge0$ for every $x\notin X$, and $\Phi(z)\le0$ for every $z\in X$.
- (b) $\int_{B_s(p)}|\Phi|\le C(R,s)$ for all $p\in\mathbb R^3$ and $s>0$.
- (c) Let $s>0$, and let $x\in\mathbb R^3$ have distance at least $s$ from every charge. Then $\Phi(x)\le C(R,s)/|B_s|$.
- (d) There is an absolute constant $K_0$ such that, with $K=27K_0C(R,1)+\frac{28\pi}3$, for all $p\in\mathbb R^3$ and $\rho\ge1$ the set $X\cap B_\rho(p)$ is finite and

$$ \left||X\cap B_\rho(p)|-\tfrac{4\pi}3\rho^3\right|\le K\rho^2 . $$

[(a) `IsEquilibrium.nonneg_of_notMem`, `IsEquilibrium.nonpos_of_mem`; (b) `exists_L1_bound`; (c) `exists_upper_bound`; (d) `density_one_uniform`. In (b) and (c) Lean proves that there is a constant that depends only on $R$ and $s$, by a different argument and with a different value; see Section 12.]

*Proof of (a).* In (E5) with $\mu=0$ take $D=\lbrace x\rbrace$. If $x\notin X$, then $P=\emptyset$, and $Y=\lbrace x\rbrace$ gives $0\le\Phi(x)$. If $x\in X$, then $P=\lbrace x\rbrace$, and $Y=\emptyset$ gives $\Phi(x)\le0$.

*Proof of (b).* Let $b\in X$, $\rho>0$, $\rho'>\rho$ and $B'=B_{\rho'}(b)$. The set $X\cap B'$ is finite by (E2). By (E4) and Lemma 2.2 the locally integrable function

$$ \Phi(x)-\tfrac{2\pi}3|x-b|^2-\sum_{z\in X\cap B'}\frac1{|x-z|} $$

has distributional Laplacian zero in $B'$. By Weyl's lemma it agrees almost everywhere in $B'$ with a harmonic function $h$. Both are continuous on $B'\setminus X$, so they agree there. With (E3) at the charges this gives, for every $x\in B'$,

- (7.1) $\Phi(x)=\frac{2\pi}3|x-b|^2+\sum_{z\in X\cap B',z\ne x}\frac1{|x-z|}+h(x)$.

Take means over $B_\rho(b)$. The first term has mean $\frac{2\pi}3\cdot\frac35\rho^2=\frac{2\pi}5\rho^2$. The term $z=b$ has mean $\frac3{2\rho}$ (Lemma 2.1(b)). Every other term has mean at most its value at $b$ (Lemma 2.1(c)). The mean of $h$ is $h(b)$. By (7.1) at $x=b$ and by (a),

- (7.2) $\langle\Phi\rangle_{b,\rho}\le\frac{2\pi}5\rho^2+\frac3{2\rho}+\Phi(b)\le\frac{2\pi}5\rho^2+\frac3{2\rho}$.

Now let $p\in\mathbb R^3$ and $s>0$. Choose $b\in X$ with $|b-p|\le R$ and put $\rho=R+s$. Then $B_s(p)\subset B_\rho(b)$. Since $\Phi\ge0$ outside the countable set $X$, $\int_{B_s(p)}|\Phi|\le\int_{B_\rho(b)}\Phi\le C(R,s)$.

*Proof of (c).* There is no charge in $B_s(x)$. As in the proof of (b), $\Phi-\frac{2\pi}3|\cdot-x|^2$ is harmonic in $B_s(x)$. It is integrable there, so its mean over $B_s(x)$ is its value at $x$. Hence $\Phi(x)=\langle\Phi\rangle_{x,s}-\frac{2\pi}5s^2\le\langle\Phi\rangle_{x,s}$, and (b) applies.

*Proof of (d).* Finiteness follows from (E2). Fix a smooth function $j\ge0$ on $\mathbb R^3$ with integral $1$ that vanishes outside $B_{1/2}(0)$, and put $K_0=\int|\Delta j|$. For $p\in\mathbb R^3$ and $\rho\ge1$ let $\chi$ be the convolution of $j$ with the indicator function of $B_{\rho+1/2}(p)$. Then $\chi$ is smooth, $0\le\chi\le1$, $\chi=1$ on $\bar B_\rho(p)$, $\chi=0$ outside $B_{\rho+1}(p)$, and $|\Delta\chi|\le K_0$. [`Density.exists_cutoff`] Write $C=C(R,1)$. We claim

- (7.3) $\int_{\rho\le|x-p|\le\rho+1}|\Phi|\le27C\rho^2$;
- (7.4) $\left|\sum_{x\in X}\chi(x)-\int\chi\right|\le27K_0C\rho^2$.

[`Density.shell_bound`, `Density.test_bound`] For (7.3), let $\Sigma$ be the shell. Every $x\in\Sigma$ lies in $B_1(q)$ for a set of points $q$ of volume $|B_1|$, and all these $q$ satisfy $\rho-1<|q-p|<\rho+2$. By Fubini's theorem and (b),

$$ |B_1|\int_\Sigma|\Phi|=\int_{\rho-1<|q-p|<\rho+2}\int_{\Sigma\cap B_1(q)}|\Phi|dq\le C\cdot\tfrac{4\pi}3\left((\rho+2)^3-(\rho-1)^3\right)=C|B_1|(9\rho^2+9\rho+9)\le27C|B_1|\rho^2 . $$

For (7.4), $\Delta\chi=0$ outside $\Sigma$, so (E4) gives $4\pi\left|\sum_{x\in X}\chi(x)-\int\chi\right|\le K_0\int_\Sigma|\Phi|$, and (7.3) applies.

*Upper bound.* We have $|X\cap B_\rho(p)|\le\sum_{x\in X}\chi(x)$ and $\int\chi\le\frac{4\pi}3(\rho+1)^3\le\frac{4\pi}3(\rho^3+7\rho^2)$. With (7.4), $|X\cap B_\rho(p)|\le\frac{4\pi}3\rho^3+K\rho^2$.

*Lower bound.* Let $\rho\ge2$ and take $\chi$ for the radius $\rho-1\ge1$. It vanishes outside $B_\rho(p)$, so $|X\cap B_\rho(p)|\ge\sum_{x\in X}\chi(x)$. Also $\int\chi\ge\frac{4\pi}3(\rho-1)^3\ge\frac{4\pi}3(\rho^3-3\rho^2)$, and the error in (7.4) is at most $27K_0C\rho^2$. If $1\le\rho<2$, then $\frac{4\pi}3\rho^3-K\rho^2\le\left(\frac{8\pi}3-K\right)\rho^2<0$, and there is nothing to prove. [`Density.count_bounds_uniform`] $\square$

## 8. A finite set on a 3-sphere is not close to a crystal everywhere

### 8.1 Statement

Fix $\delta,R>0$ and an integer $N\ge1$, and put

- (8.1) $M=N!$, $R_1=4NR$, $r=20NM^2R_1$, $\varepsilon=\dfrac{\min(R,\delta)}{1000M^2}$, $\eta=4M\varepsilon$.

So $R_1\ge4R$. All smallness conditions on $\varepsilon$ used below follow from $1000M^2\varepsilon\le R$ and $1000M^2\varepsilon\le\delta$.

Let $\mathcal C$ be the class of all pairs $(Y,L)$ of a set $Y\subset\mathbb R^3$ and an additive subgroup $L\subset\mathbb R^3$ with

- (C1) $0\in Y$, and distinct points of $Y$ have distance at least $\delta$;
- (C2) for every $p\in\mathbb R^3$ some $y\in Y$ has $|y-p|\le R$;
- (C3) $Y+L=Y$, and $Y$ consists of at most $N$ classes modulo $L$.

**Definition 8.1.** Let $Z\subset\mathbb R^4$ be finite and $a\in Z$. The patch of $Z$ around $a$ is *good* if there are $(Y,L)\in\mathcal C$ and a linear isometry $A:\mathbb R^3\to\mathbb R^4$ with

- (P1) for every $y\in Y$ with $|y|\le r$ some $x\in Z$ has $|x-a-Ay|<\varepsilon$;
- (P2) for every $x\in Z$ with $|x-a|\le r$ some $y\in Y$ has $|x-a-Ay|<\varepsilon$.

[`GoodCrysPatch`]

**Proposition 8.2.** Let $n\ge1$ and let $Z\subset S_n$ be finite and non-empty, such that every point of $S_n$ is within distance $R$ of $Z$. Then some $a\in Z$ has a patch that is not good. [`not_all_goodCrysPatch`]

The numbers $r$ and $\varepsilon$ do not depend on $n$ or $Z$, and no relation between $n$ and $R$ is needed.

### 8.2 The idea

This subsection explains the proof and is not used in it.

Let first $N=1$. Then $Y=L$, since $0\in Y$. Suppose that all patches are good. Around each charge $a$ the other charges are labelled, up to an error $\varepsilon$, by the vectors of a lattice $L_a$. Two neighbouring charges $a$ and $b$ see the same charges near them, so there is a map $L_a\to L_b$ that takes the label of a charge as seen from $a$ to its label as seen from $b$. The labels form discrete sets, so small errors disappear: the maps are exactly affine, and for three charges they compose exactly. Since the 3-sphere is simply connected, one can choose affine coordinates $f_a:L_a\to\mathbb Z^3$ for all $a$ at once such that every charge gets the same coordinates from all its neighbours. Now take a charge whose first coordinate is as large as possible. Its surroundings look like a full lattice, so it has a neighbour whose first coordinate is larger. This is a contradiction. [This case is also proved separately in Lean: `not_all_goodPatch`.]

For $N>1$ this does not work as it stands, for two reasons.

- The period lattices of neighbouring patches need not correspond to each other. Move every second plane of a lattice by a distance much smaller than $\varepsilon$. The new set is $\varepsilon$-close to the old one, but its lattice of periods has index $2$ in the old lattice. The displacement can be smaller than any given $\varepsilon$, so a smaller $\varepsilon$ does not help.
- The classes modulo the lattice can be displaced against each other by $O(\varepsilon)$ from one patch to the next. So the change of position coordinates is affine only up to errors $O(\varepsilon)$, and such errors could add up on a sphere of radius much larger than $1/\varepsilon$.

The first problem is solved by comparing not lattice vectors but their multiples by $M=N!$. The second is solved by averaging over the classes modulo the lattice. The averaged changes of coordinates are exactly affine and compose exactly (Lemma 8.8).

### 8.3 Lattices

**Lemma 8.3.** Let $L\subset\mathbb R^3$ be an additive subgroup and $\delta,S>0$, such that $|v|\ge\delta$ for all $v\in L$, $v\ne0$, and for every $p\in\mathbb R^3$ some $v\in L$ has $|v-p|\le S$.

- (a) $L$ is a Bravais lattice. So it has a $\mathbb Z$-basis that is a basis of $\mathbb R^3$.
- (b) If $s\ge3S$, the vectors of $L$ of length at most $s$ generate $L$. So two homomorphisms on $L$ that agree on these vectors are equal.
- (c) Let $s\ge5S$, let $G$ be an abelian group and let $f$ map the vectors of $L$ of length at most $s$ to $G$, with $f(v+w)=f(v)+f(w)$ whenever $v,w,v+w$ all have length at most $s$. Then $f$ is the restriction of a unique homomorphism $L\to G$.

[`lattice_disc`, `lattice_span`; `short_generate`, `hom_ext_short`; `partHom_extend`]

*Proof.* (a) $L$ is discrete by the first condition. If it did not span $\mathbb R^3$, there would be a unit vector $u\perp L$, and $(S+1)u$ would have distance at least $S+1$ from $L$, against the second condition.

(b) Let $H$ be the subgroup generated by the vectors of length at most $s$. We show by induction on $k$ that $H$ contains all $v\in L$ with $|v|\le s+kS$. Let $|v|\le s+(k+1)S$ and choose $q\in L$ with $|q-\frac v2|\le S$. Then $|q|$ and $|v-q|$ are at most $\frac{|v|}2+S\le\frac{s+(k+3)S}2\le s+kS$, because $s\ge3S$. So $q,v-q\in H$ and $v\in H$.

(c) We first extend $f$ to the vectors of length at most $s+S$. Let $|v|\le s+S$. If $q\in L$ and $|q-\frac v2|\le2S$, then $|q|$ and $|v-q|$ are at most $\frac{s+S}2+2S\le s$. The value $f(q)+f(v-q)$ does not depend on $q$: for another such $q'$ we have $|q'-q|\le4S\le s$, so $f(q')=f(q)+f(q'-q)$ and $f(v-q)=f(v-q')+f(q'-q)$. Let $g(v)$ be this common value. If $|v|\le s$, then $g(v)=f(v)$. The map $g$ is additive: let $v,w,v+w$ have length at most $s+S$, and choose $q_v,q_w\in L$ within $S$ of $\frac v2,\frac w2$. Then $q_v+q_w$ is within $2S$ of $\frac{v+w}2$, so

$$ g(v+w)=f(q_v+q_w)+f\left((v-q_v)+(w-q_w)\right). $$

All vectors here, including $q_v,q_w,v-q_v,w-q_w$, have length at most $s$, so the right side is $f(q_v)+f(q_w)+f(v-q_v)+f(w-q_w)=g(v)+g(w)$. Repeating the step gives a homomorphism on $L$. It is unique by (b). $\square$

**Lemma 8.4.** Let $(Y,L)\in\mathcal C$. Then $|v|\ge\delta$ for all $v\in L$, $v\ne0$, and for every $p\in\mathbb R^3$ some $v\in L$ has $|v-p|\le R_1$. So Lemma 8.3 applies to $L$ with $S=R_1$. [`lattice_cov`, `pigeon`]

*Proof.* If $v\in L$ and $v\ne0$, then $0$ and $v$ are distinct points of $Y$, so $|v|\ge\delta$. Let $p\in\mathbb R^3$ with $|p|>R_1=4NR$, and put $u=p/|p|$. For $i=0,\dots,N$ choose $y_i\in Y$ with $|y_i-4Riu|\le R$. Two of these $N+1$ points, say $y_i$ and $y_j$ with $i<j$, are in the same class modulo $L$. So $l=y_j-y_i\in L$, and with $k=j-i\in\lbrace1,\dots,N\rbrace$ we have $|l-4Rku|\le2R$. Since $4Rk\le4NR<|p|$,

$$ |p-l|\le|p|-4Rk+2R\le|p|-2R . $$

After finitely many such steps we reach a point $p-v$ with $v\in L$ and $|p-v|\le R_1$. $\square$

### 8.4 Transitions between neighbouring patches

From here to the end of Section 8 let $n$ and $Z$ be as in Proposition 8.2, and suppose that all patches are good. For every $a\in Z$ choose $(Y_a,L_a)\in\mathcal C$ and $A_a$ as in Definition 8.1 and keep them fixed. The choice need not be canonical in any sense. For $y\in Y_a$ let

$$ p_a(y)=a+A_ay\in\mathbb R^4 $$

be the position of $y$ as seen from $a$. Since $A_a$ is an isometry, (C1) and Lemma 8.4 give:

- (8.2) if $y,y'\in Y_a$ and $|p_a(y)-p_a(y')|<\delta$, then $y=y'$; if $u,u'\in L_a$ and $|A_au-A_au'|<\delta$, then $u=u'$.

We call $a,b\in Z$ *close* if $|a-b|<8R$. [`CrysSys`]

**Lemma 8.5.** Let $a,b\in Z$ be close.

- (a) For every $y\in Y_a$ with $|y|\le10NM^2R_1$ there is exactly one $z\in Y_b$ with $|p_b(z)-p_a(y)|<2\varepsilon$. We call it the partner of $y$.
- (b) There is a homomorphism $T:L_a\to L_b$ with $|A_bT(v)-MA_av|<\eta$ for all $v\in L_a$ with $|v|\le10MR_1$.
- (c) For $T$ as in (b) there is a map $B:Y_a\to Y_b$ with
  - (8.3) $B(y+Mv)=B(y)+T(v)$ for all $y\in Y_a$ and $v\in L_a$;
  - (8.4) $|p_b(B(y))-p_a(y)|<6M\varepsilon$ for all $y\in Y_a$ with $|y|\le5M^2R_1$.

[`exists_partner`; `exists_period`, `exists_hom`; `exists_reduce`, `exists_tr`]

*Proof.* (a) Since $10NM^2R_1\le r$, (P1) gives $x\in Z$ with $|x-p_a(y)|<\varepsilon$. Then $|x-b|\le|y|+\varepsilon+8R\le10NM^2R_1+\varepsilon+2R_1\le r$, and (P2) gives $z\in Y_b$ with $|x-p_b(z)|<\varepsilon$. This $z$ is unique by (8.2), because $4\varepsilon<\delta$.

(b) Let $v\in L_a$ with $|v|\le10MR_1$. The points $0,v,2v,\dots,Nv$ are in $Y_a$ and have length at most $10NMR_1$. Let $z_i\in Y_b$ be the partner of $iv$. Two of the $N+1$ points $z_i$ are in the same class modulo $L_b$, say for $i<j$. Then $u_0=z_j-z_i\in L_b$, and $|A_bu_0-(j-i)A_av|<4\varepsilon$. The number $k=j-i\le N$ divides $M=N!$, so $u=\frac Mku_0\in L_b$ satisfies

$$ |A_bu-MA_av|<\tfrac Mk\cdot4\varepsilon\le\eta . $$

By (8.2) there is only one $u\in L_b$ with $|A_bu-MA_av|<\eta$, because $2\eta<\delta$. Put $T(v)=u$. If $v,w,v+w\in L_a$ have length at most $10MR_1$, then $|A_b(T(v+w)-T(v)-T(w))|<3\eta<\delta$, so $T(v+w)=T(v)+T(w)$. By Lemma 8.3(c) with $S=R_1$ and $s=10MR_1$, $T$ extends to a homomorphism on $L_a$.

(c) For every $y\in Y_a$ choose $v_y\in L_a$ with $|v_y-\frac yM|\le R_1$ (Lemma 8.4) and put $y'=y-Mv_y$. Then $y'\in Y_a$ and $|y'|\le MR_1$. Let $z(y')$ be the partner of $y'$ and define

$$ B(y)=z(y')+T(v_y)\in Y_b . $$

We first show: if $y',y''\in Y_a$ have length at most $MR_1$ and $y''=y'+Mw$ with $w\in L_a$, then $z(y'')=z(y')+T(w)$. Indeed $|w|\le2R_1$, so

$$ |p_b(z(y')+T(w))-p_a(y'')|\le|p_b(z(y'))-p_a(y')|+|A_bT(w)-MA_aw|<2\varepsilon+\eta , $$

and $|p_b(z(y''))-p_a(y'')|<2\varepsilon$. Both points are in $Y_b$, and $4\varepsilon+\eta<\delta$, so they are equal by (8.2).

For (8.3) let $y_1=y+Mv$. Then $y_1'=y_1-Mv_{y_1}=y'+Mw$ with $w=v_y+v-v_{y_1}$. By what we have just shown, $z(y_1')=z(y')+T(v_y)+T(v)-T(v_{y_1})$, that is, $B(y_1)=B(y)+T(v)$. For (8.4) let $|y|\le5M^2R_1$. Then $|v_y|\le5MR_1+R_1\le10MR_1$, so (b) applies to $v_y$, and

$$ |p_b(B(y))-p_a(y)|\le|p_b(z(y'))-p_a(y')|+|A_bT(v_y)-MA_av_y|<2\varepsilon+\eta\le6M\varepsilon . \qquad\square $$

For close $a,b$ we call a pair $(T,B)$ with the properties in Lemma 8.5(b),(c) a *transition from $a$ to $b$*. The pair $(M\,\mathrm{id},\mathrm{id})$ is a transition from $a$ to $a$. [`tr_refl`]

**Lemma 8.6.** Let $a,b,c\in Z$ be pairwise close, not necessarily distinct, and let $(T_1,B_1)$, $(T_2,B_2)$, $(T_3,B_3)$ be transitions from $a$ to $b$, from $b$ to $c$ and from $a$ to $c$. Then $T_2T_1=MT_3$ and $B_2B_1=B_3$. [`tr_comp`]

*Proof.* Let $v\in L_a$ with $|v|\le3R_1$. Then $|T_1(v)|\le3MR_1+\eta\le10MR_1$, so

$$ |A_cT_2T_1(v)-M^2A_av|\le|A_cT_2(T_1(v))-MA_bT_1(v)|+M|A_bT_1(v)-MA_av|<(M+1)\eta . $$

Also $|MA_cT_3(v)-M^2A_av|<M\eta$. Since $(2M+1)\eta\le12M^2\varepsilon<\delta$, (8.2) gives $T_2T_1(v)=MT_3(v)$. By Lemma 8.3(b) with $S=R_1$ this holds for all $v\in L_a$.

Let $y\in Y_a$ with $|y|\le M^2R_1$. By (8.4), $|B_1(y)|=|p_b(B_1(y))-b|\le|y|+|a-b|+6M\varepsilon\le M^2R_1+8R+6M\varepsilon\le5M^2R_1$. So (8.4) applies to $B_2$ at $B_1(y)$ and to $B_3$ at $y$, and the points $p_c(B_2B_1(y))$ and $p_c(B_3(y))$ have distance less than $18M\varepsilon<\delta$. By (8.2), $B_2B_1(y)=B_3(y)$.

Every $y\in Y_a$ has the form $y'+M^2v$ with $v\in L_a$, $y'\in Y_a$ and $|y'|\le M^2R_1$, by Lemma 8.4 at the point $y/M^2$. By (8.3), applied to the vector $Mv$ and then to $T_1(v)$,

$$ B_2B_1(y'+M^2v)=B_2(B_1(y')+MT_1(v))=B_2B_1(y')+T_2T_1(v),\qquad B_3(y'+M^2v)=B_3(y')+MT_3(v), $$

and the right sides are equal. $\square$

Lemma 8.6 with $c=a$ and $(T_3,B_3)=(M\,\mathrm{id},\mathrm{id})$ gives $B_2B_1=\mathrm{id}$ and $T_2T_1=M^2\,\mathrm{id}$. The same holds with $a$ and $b$ exchanged. So for every transition $(T,B)$ from $a$ to $b$:

- (8.5) $B:Y_a\to Y_b$ is a bijection, and $T(L_a)$ contains $M^2L_b$, so it has finite index in $L_b$.

[`tr_bij`]

### 8.5 Averaged changes of coordinates

For a transition $(T,B)$ from $a$ to $b$ define

- the linear map $\tau:\mathbb R^3\to\mathbb R^3$ with $\tau(v)=\frac1MT(v)$ for $v\in L_a$, which exists and is unique by Lemma 8.3(a);
- $e(y)=B(y)-\tau(y)$ for $y\in Y_a$;
- the mean $t$ of $e$ over the finite set $Y_a/ML_a$;
- the affine map $g(p)=\tau(p)+t$ of $\mathbb R^3$.

The mean makes sense: by (8.3), $e(y+Mv)=e(y)$ for $v\in L_a$, and $Y_a/ML_a$ has at most $NM^3$ elements. No estimates are needed for the next two lemmas. [`CrysHom`, `lin`, `dis`, `tr`, `aff`, `Crys.mean`]

**Lemma 8.7.** Let $(T,B)$ be a transition from $a$ to $b$, and let $\psi:Y_b\to\mathbb R^3$ satisfy $\psi(z+Mu)=\psi(z)$ for all $u\in L_b$. Then the mean of $\psi\circ B$ over $Y_a/M^2L_a$ equals the mean of $\psi$ over $Y_b/ML_b$. [`mean_comp`]

*Proof.* By (8.3), $B(y+M^2v)=B(y)+MT(v)$ for $v\in L_a$. So $[y]\mapsto[B(y)]$ is a well-defined map $Y_a/M^2L_a\to Y_b/ML_b$, and it is onto by (8.5). The classes that are mapped to $[z]$ are the classes of the points $B^{-1}(z+Mu)$, $u\in L_b$. For $u,u'\in L_b$ these points are in the same class modulo $M^2L_a$ if and only if $z+Mu'=z+Mu+MT(v)$ for some $v\in L_a$, that is, if and only if $u'-u\in T(L_a)$. So every class $[z]$ has the same number of preimages, the index of $T(L_a)$ in $L_b$, which is finite by (8.5). $\square$

For the transition $(M\,\mathrm{id},\mathrm{id})$ from $a$ to $a$ the lemma says: a function on $Y_a$ that is periodic under $ML_a$ has the same mean over $Y_a/M^2L_a$ as over $Y_a/ML_a$. [`mean_sq`]

**Lemma 8.8.** In the situation of Lemma 8.6 the affine maps $g_1,g_2,g_3$ of the three transitions satisfy $g_2\circ g_1=g_3$ exactly. Every $g$ is invertible. [`aff_comp`, `aff_id`]

*Proof.* For $v\in L_a$, $\tau_2\tau_1(v)=\frac1{M^2}T_2T_1(v)=\frac1MT_3(v)=\tau_3(v)$. Since $L_a$ spans $\mathbb R^3$, $\tau_2\tau_1=\tau_3$. For $y\in Y_a$,

$$ e_3(y)=B_2B_1(y)-\tau_2\tau_1(y)=\left[B_2(B_1(y))-\tau_2(B_1(y))\right]+\tau_2\left(B_1(y)-\tau_1(y)\right)=e_2(B_1(y))+\tau_2(e_1(y)) . $$

Take the mean over $Y_a/M^2L_a$. By Lemma 8.7 the three terms have means $t_3$, $t_2$ and $\tau_2(t_1)$. So $t_3=t_2+\tau_2(t_1)$, and $g_2(g_1(p))=\tau_2\tau_1(p)+\tau_2(t_1)+t_2=g_3(p)$. The transition $(M\,\mathrm{id},\mathrm{id})$ has $\tau=\mathrm{id}$, $e=0$ and $g=\mathrm{id}$. With $c=a$ this gives $g_2\circ g_1=\mathrm{id}$, so $g_1$ is invertible. $\square$

**Lemma 8.9.** Let $(T,B)$ be a transition from $a$ to $b$, and let $y_0\in Y_a$ with $B(y_0)=0$. Then the point $q$ with $g(q)=0$ satisfies $|q-y_0|\le40M\varepsilon<\frac R2$. [`lin_close`, `dis_close`, `aff_small`]

*Proof.* Let $D=A_b\tau-A_a$, a linear map $\mathbb R^3\to\mathbb R^4$. We first show $\|D\|\le4\varepsilon/R_1$. Let $|p|=2R_1$ and choose $v\in L_a$ with $|v-p|\le R_1$. Then $|v|\le3R_1$, so $|Dv|=\frac1M|A_bT(v)-MA_av|<\frac\eta M=4\varepsilon$ and $|Dp|\le|Dv|+|D(p-v)|\le4\varepsilon+\|D\|R_1$. Taking the maximum over all such $p$ we get $2R_1\|D\|\le4\varepsilon+R_1\|D\|$.

Now let $y\in Y_a$ with $|y|\le MR_1$. By (8.4),

$$ |A_be(y)-(a-b)|=|p_b(B(y))-p_a(y)-Dy|\le6M\varepsilon+\|D\||y|\le10M\varepsilon . $$

Every class of $Y_a$ modulo $ML_a$ contains such a point $y$, and $e$ is constant on the classes. So any two values of $e$ differ by at most $20M\varepsilon$, and so do $e(y_0)$ and the mean $t$. Since $B(y_0)=0$, $g(y_0)=\tau(y_0)+t=t-e(y_0)$, and $|g(y_0)|\le20M\varepsilon$. Finally $g(y_0)=g(y_0)-g(q)=\tau(y_0-q)$. For every $p$, $|\tau(p)|=|A_b\tau(p)|\ge|p|-\|D\||p|\ge\frac12|p|$. Hence $|y_0-q|\le40M\varepsilon\le\frac{R}{25}$. $\square$

### 8.6 The 3-sphere is simply connected

**Lemma 8.10.** Let $(O_i)_{i\in J}$ be a cover of $S_n$ by connected, relatively open sets, $G$ a group, and $h_{ij}\in G$ with $h_{jk}h_{ij}=h_{ik}$ whenever $O_i\cap O_j\cap O_k\ne\emptyset$. Then there are $f_i\in G$ with $h_{ij}=f_j^{-1}f_i$ whenever $O_i\cap O_j\ne\emptyset$. [`sphere_cocycle_trivial`]

*Proof.* We may assume that all $O_i$ are non-empty. The condition with $i=j=k$ gives $h_{ii}=1$. Give $G$ the discrete topology and glue the sets $O_i\times G$ by identifying $(z,g)$ in $O_i\times G$ with $(z,h_{ij}g)$ in $O_j\times G$ for $z\in O_i\cap O_j$. The condition on triples makes this an equivalence relation. The result is a covering space of $S_n$ with fibre $G$, trivial over each $O_i$. Since $S_n$ is a 3-sphere, it is simply connected and locally path connected, so the covering has a continuous section. Over $O_i$ the section has the form $z\mapsto(z,g_i(z))$ with $g_i$ locally constant, hence constant because $O_i$ is connected. At a point of $O_i\cap O_j$ we get $g_j=h_{ij}g_i$. Put $f_i=g_i^{-1}$. $\square$

### 8.7 End of the proof of Proposition 8.2

For every ordered pair $(a,b)$ of close charges choose a transition from $a$ to $b$ (Lemma 8.5), and let $g_{ab}$ be its affine map. By Lemma 8.8 the maps $g_{ab}$ belong to the group $G$ of affine bijections of $\mathbb R^3$, and $g_{bc}g_{ab}=g_{ac}$ if $a,b,c$ are pairwise close. [`exists_change`, `change_comp`]

For $a\in Z$ let $O_a=\lbrace z\in S_n:|z-a|<4R\rbrace$. This is a spherical cap, or all of $S_n$, so it is connected. [`isPreconnected_cap`] The sets $O_a$ cover $S_n$, because every point of $S_n$ is within $R$ of $Z$. If two of the sets $O_a,O_b,O_c$ have a common point, their centres are close. So Lemma 8.10 applies, and there are $f_a\in G$, one for each $a\in Z$, with

- (8.6) $g_{ab}=f_b^{-1}f_a$ whenever $O_a\cap O_b\ne\emptyset$.

Let $\ell(a)$ be the first coordinate of $f_a(0)\in\mathbb R^3$. Since $Z$ is finite and not empty, there is $a\in Z$ with $\ell(a)$ maximal. The first coordinate of $f_a(p)-f_a(0)$ is a linear function of $p$, and it is not zero because $f_a$ is a bijection of $\mathbb R^3$. So it equals $w\cdot p$ with a vector $w\ne0$.

By (C2) there is $y_0\in Y_a$ with $\left|y_0-2R\frac w{|w|}\right|\le R$. Then $|y_0|\le3R\le r$, and by (P1) there is $b\in Z$ with $|b-p_a(y_0)|<\varepsilon$. So $|b-a|<3R+\varepsilon<4R$. Hence $a$ and $b$ are close, and $b\in O_a\cap O_b$, so (8.6) holds for this pair. Let $(T,B)$ be the chosen transition from $a$ to $b$. By (8.4), $|p_b(B(y_0))-p_a(y_0)|<6M\varepsilon$, so

$$ |p_b(B(y_0))-p_b(0)|=|p_b(B(y_0))-b|<6M\varepsilon+\varepsilon\le7M\varepsilon<\delta . $$

Since $0\in Y_b$, (8.2) gives $B(y_0)=0$. By Lemma 8.9 the point $q$ with $g_{ab}(q)=0$ satisfies $|q-y_0|<\frac R2$. By (8.6), $f_a(q)=f_b(g_{ab}(q))=f_b(0)$. Taking first coordinates,

$$ \ell(b)-\ell(a)=w\cdot q\ge w\cdot2R\tfrac w{|w|}-|w|\left(R+\tfrac R2\right)=\tfrac R2|w|>0 . $$

This contradicts the choice of $a$. [`no_labelling`, `CrysSys.false`] $\square$

## 9. Proof of Theorem 1

Let $\delta=\frac17$ and $R=\frac{303}2$. Put $C=C(R,1)$ and $K=27K_0C+\frac{28\pi}3$ as in Proposition 7.1. These four numbers do not depend on $N$.

Let first $N\ge1$, and let $r$ and $\varepsilon$ be given by (8.1) for these $\delta$, $R$ and $N$. For $k=0,1,2,\dots$ let $n_k=k+100$ and let $Z_k\subset S_{n_k}$ be a minimizer (Lemma 3.1). It is not empty, and by Lemma 5.6 every point of $S_{n_k}$ is within $101\le R$ of $Z_k$. By Proposition 8.2 there is $a_k\in Z_k$ whose patch is not good. Choose a frame $T_k$ at $a_k$. [`exists_bad_crys_sequence`]

Let $X$ and $\Phi$ be given by Proposition 6.1 for these sequences. By (6.1), $X$ is an infinite equilibrium configuration with potential $\Phi$ at chemical potential $0$, and $0\in X$. Items 1 and 2 are (6.2). Items 3, 4 and 5 are Proposition 7.1(a), (b) with $s=1$, and (d).

*Item 6.* Suppose that $X$ is a crystal with at most $N$ charges per cell, with the lattice $L$. We check that $(X,L)\in\mathcal C$. (C1) holds by (6.1) and (6.2), and (C2) is (6.2). Since $X+L\subset X$ and $L$ is a group, $X+L=X$, and $X$ has at most $N$ classes modulo $L$. This is (C3). By (6.3) with the above $r$ and $\varepsilon$ there is an index $k$ for which (P1) and (P2) hold for $Z_k$ at $a_k$ with $Y=X$ and $A=T_k$. So the patch of $Z_k$ around $a_k$ is good, against the choice of $a_k$. [`exists_not_isCrystal_uniform`]

*Item 7.* A BCC lattice is a crystal with at most one charge per cell (Section 1.2), hence with at most $N$.

*The case $N=0$.* Take the pair $(X,\Phi)$ constructed for $N=1$. If $X$ were a crystal with at most $0$ charges per cell, it would be one with at most $1$. Item 7 says nothing for $N=0$. $\square$ [`final_theorem`]

## 10. Remarks

This section is not used in the proof of Theorem 1.

### 10.1 Comparison with Lewin's inequality

Inequality (82) in Lewin's Theorem 28 reads, for $\rho_b=1$, $s=1$, a bounded measurable set $D$, $X\cap D=\lbrace x_1,\dots,x_k\rbrace$ and $Y=\lbrace y_1,\dots,y_m\rbrace\subset D$,

$$ \sum_j\Phi_{D^c}(y_j)+\mathcal E(Y,D)\ge\sum_j\Phi_{D^c}(x_j)+\mathcal E(X\cap D,D)+\mu(m-k). $$

Here $\Phi_{D^c}(x)=\Phi(x)-\sum_{x_j\in D}\frac1{|x-x_j|}+\int_D\frac{dy}{|x-y|}$ is the potential of the charges and the background outside $D$, and $\mathcal E(Y,D)$ is the energy of the points $Y$ together with the background in $D$. At a charge $x=x_j$ the formula is read with the finite part of $\Phi$, which is our $\Phi(x_j)$, and without the term of $x_j$ itself. This is the limit of the formula as $x\to x_j$. [`tendsto_extPotential`]

The term $\int_D\frac{dy}{|x-y|}$ cancels against the interaction of the points with the background in $D$, and the self-energy of the background in $D$ is the same on both sides. What remains is the inequality in (E5) for this $D$. The integral over $D$ needs $D$ to be measurable, and (E5) does not. This makes no difference. If $D\subset D'$ and (E5) holds for $D'$, then it holds for $D$: use $Y\cup(X\cap D'\setminus D)$ as the new set of charges in $D'$. So (E5) for all bounded $D$ is equivalent to (82) for all bounded measurable $D$. It is also equivalent to (82) for any smaller family of domains, if every bounded set is contained in a member of the family. [`Ineq82`, `StableOn.mono`, `stable_iff_ineq82`, `stable_iff_ineq82_of_cofinal`]

### 10.2 The chemical potential and the uniqueness of the potential

If $\Phi$ and $\mu$ are replaced by $\Phi+c$ and $\mu+c$, all conditions of Definition 1 stay the same. [`isEquilibrium_add_const`] So $\mu=0$ is a normalization of $\Phi$ and not a restriction. For general $\mu$ Proposition 7.1 holds with $\Phi-\mu$ in place of $\Phi$.

By Proposition 7.1, $\Phi$ is bounded above at every fixed distance from the charges. Let $z\in X$ and let $\delta$ be as in (E2). The function $\Phi-\frac1{|\cdot-z|}-\frac{2\pi}3|\cdot-z|^2$ is harmonic in $B_\delta(z)$ and bounded on the sphere of radius $\frac\delta2$ around $z$, uniformly in $z$. By the maximum principle $\Phi-\frac1{|\cdot-z|}$ is bounded in $B_{\delta/2}(z)$, uniformly in $z$. So $\Phi$ is in the class for which Lewin's Lemma 54 gives uniqueness: $X$ determines $\Phi$ up to a constant. No linear or quadratic harmonic function can be hidden in $\Phi$.

### 10.3 The role of the sphere

The sphere is only a device to produce the configurations. The finite problem differs from neutral jellium on a curved space in two ways, and both effects vanish as $n\to\infty$.

First, $1/|x-y|$ with the distance of $\mathbb R^4$ is not the Coulomb kernel of the 3-sphere. It is $4\pi$ times the Green function of $-\Delta+\frac3{4n^2}$ on $S_n$, where $-\Delta$ is the Laplace-Beltrami operator. The extra term tends to zero. In the chart the kernel is $1/|\xi-\eta|$ up to factors that tend to $1$, and this is all that the proof uses.

Second, the minimizers need not be neutral. The volume of $S_n$ is $2\pi^2n^3$. The potential of a uniform charge of density one is $\mu_n$, so integrating the definition of $U$ over $S_n$ gives

$$ |Z|-2\pi^2n^3=\frac1{\mu_n}\int_{S_n}U . $$

For $n\ge100$ cover $S_n$ by at most a constant times $n^3$ balls of radius $1$. Each lies within distance $102$ of a charge (Lemma 5.6), and there (5.2) and (4.6) bound $\int|U|$ by a constant. So the surplus $|Z|-2\pi^2n^3$ is at most a constant times $n$ in absolute value, against a volume of order $n^3$. In numerical minimizations from random starts, whose results are candidates and not certified minimizers, the best sets had 22 charges for $n=1$ and 70 charges for $n=1.5$. The surplus divided by $n$ is then 2.26 and 2.25. In the limit the density is exactly one, by Proposition 7.1(d).

### 10.4 Defects held from infinity

It is familiar that states which cannot be improved in any bounded region need not be uniform. The three-dimensional Ising model has ground states with a flat interface between the two phases, and Dobrushin showed in 1972 that such an interface stays rigid at low temperature (see [GL]). One may expect similar states of a crystal, with a grain boundary or a dislocation held in place from infinity. For jellium the forces are long-ranged, the positions are continuous, the number of charges may change, and it is not known that a lattice is optimal among all configurations, so such states have to be constructed. Theorem 1 does not prove that $X$ is of the type just described.

The theorem is not evidence against BCC or against Wigner crystallization. The argument produces one bad patch on each large sphere and gives no positive density of defects.

### 10.5 What the topological argument uses

The proof of Proposition 8.2 turns on two facts: $S_n$ is simply connected, and $Z$ is finite. The corresponding statement for a circle and one-dimensional lattices is false. Equally spaced points on a large circle are close to a one-dimensional lattice around each point. The circle is not simply connected, and Lemma 8.10 is false for it.

As $N$ grows, $r$ grows and $\varepsilon$ tends to zero. A limit of the configurations for $N=1,2,3,\dots$ could be periodic. This is why Theorem 1 does not give one configuration for all $N$.

## 11. Prior work

**The question.** Wigner conjectured in 1934 that electrons at low density form a crystal, body-centred cubic in three dimensions (see Section 2.6 of [BL]). Lewin's review [Lew] defines infinite equilibrium configurations (Definition 11 for $s>d$, Theorem 28 for $d-2\le s<d$), proves that they arise as local limits of minimizers in large containers (Theorems 12 and 28), and states the crystallization conjecture for the energy (Conjecture 35) and for configurations (Conjecture 38). The review [BL] treats crystallization problems in general. The Physics Commons entry PC-4303 [PC4303] combines the two conjectures for three-dimensional jellium.

**The energy, part (a).** Muratov and Novaga [MN] and Qiu, Cheng, Hao and Liu [QCHL] prove, with computer assistance, that BCC has the least Coulomb energy among three-dimensional Bravais lattices of fixed density. Luo and Wei [LW] treat unions of three translates of a lattice. These preprints concern energies of periodic arrangements. They do not discuss equilibrium configurations in the sense of Conjecture 38.

**The closest precedent for the method.** Zhang [Zha] studies, among other things, minimizing measures of a finite-range interaction on round spheres, the causal action, when the range tends to zero. In Section 2.3 of that paper the minimizers are rescaled around chosen points. Subsequences converge to locally finite atomic measures on flat space, and these minimize against all changes in bounded regions that preserve the mass. Theorem 7 there concerns the 2-sphere. By Euler's formula a triangulation of the 2-sphere must have points that do not have six neighbours. The theorem bounds their number in minimizers from below and from above by negative powers of the range, and it states that the centres can be chosen such that none of the local limits is a triangular crystal. By Theorem 11 there, a limit that is periodic under a lattice of rank two is a triangular crystal. So these limits have no such lattice of periods at all. In this respect the conclusion for that model is stronger than ours.

The steps are the same as here: put the problem on a large sphere, show that the sphere forces a defect into every minimizer, move the origin to the defect, and take a local limit. The differences are these. Theorem 7 of [Zha] is two-dimensional, the interaction has finite range, and the masses of the atoms can vary at fixed total mass. The proof uses an optimality result for the triangular lattice in the plane, and the obstruction comes from Euler's formula. Here the space is $\mathbb R^3$, the interaction is the Coulomb interaction with its long range, the charges are equal and their number can change. It is not known that a lattice is optimal among all configurations, and the proof does not need it. The obstruction is that the 3-sphere is simply connected and the set of charges is finite.

Millot and Pisante [MP] use the same strategy for the Ginzburg-Landau functional in $\mathbb R^3$: boundary data of degree one force a zero, and recentring there and passing to the limit gives a non-constant map that minimizes the energy under all compactly supported changes. Passing from minimizers to locally stable infinite configurations is the method of Lewin's Theorems 12 and 28.

**Minimizers that are not lattices, at finite size.** Muratov and Simon [MS1] announce that for charges in a plane with $1/r$ repulsion on square tori there are infinitely many particle numbers for which no minimizer is a Bravais lattice. In [MS2] they treat the logarithmic interaction and remark that their result says nothing about uniqueness among infinite configurations. In three dimensions, a solution listed by the Physics Commons as AI-checked [PC9247] states that on cubic tori with $2n^3+k$ charges, $1\le k=o(n)$, no minimizer is a small affine distortion of BCC. With [MN] this excludes all Bravais lattices. As far as we have seen, these works stay at finite size and do not take a local limit at a defect. Such a limit might give an analogue of Theorem 1 in dimension two from [MS1], and another proof of a statement like Theorem 1 with $N=1$ from [PC9247]. On the tori the number of charges is fixed, so the inequalities with a chemical potential would need an extra argument. We have not checked either route.

**Infinite ground states that are not lattices, for other interactions.** The statement that infinite ground states of pair potentials need not be crystals is not new in general. Sütő [Sut] uses the corresponding notion of local stability. For integrable potentials with a non-negative Fourier transform of compact support he shows that, at high density and fixed particle number, unions of suitable periodic configurations are ground states. Such unions need not be periodic. A further part of his theorem treats fixed chemical potential, for periodic configurations that need not be lattices. The Coulomb potential is not in this class, and the proof is different. Bellissard, Radin and Shlosman [BRS] study the set of locally stable configurations for finite-range potentials with a hard core and show that zero-temperature limits of Gibbs states are supported on it. Hudson and Ortner [HO] prove that a screw dislocation in an anti-plane lattice model, with labelled atoms, cannot be improved by any finite-energy perturbation.

**Defects forced by curvature.** That curvature forces defects in a crystal is well known in physics, see for example [BNT] and the book [SM]. Besides [Zha], recent preprints give rigorous results on two-dimensional surfaces. Chandler [Cha] proves that the number of defects of logarithmic minimizers on the 2-sphere grows with the number of points. Two texts of 28 December 2026, by Bi [Bi] for logarithmic minimizers and by Oxford [Oxf] for Coulomb minimizers on the 2-sphere, state lower bounds of the order of the square root of the number of points. In the parts we read, both concern finite sets and take no local limit. O'Keeffe [OKe], assuming a sharp Gaussian bound, derives an interface energy for crystals on curved surfaces. Goel [Goe] states that near-minimizers on the spheres of dimension 2, 8 and 24 are close to the expected lattice around all but a vanishing fraction of the points. The page of that preprint says that no human has checked it, and it links a Lean formalization, which may cover only part of the paper. For planar gases, Chen [Che] classifies the translation-invariant minimizers, under the same kind of assumption as [OKe], and points out that a single defect can be invisible to the energy per area.

**A related open question.** Fejes Tóth, Kuperberg and Kuperberg [FKK] introduced completely saturated packings, which no finite replacement can improve. It is asked in [KKK] whether the honeycomb packing is the only completely saturated packing of the plane by unit discs. This is a hard-core analogue of the question treated here.

**A heuristic remark on the same problem.** Physics Commons issue 6227 [PC6227] pointed out that an earlier wording of part (b) admitted half-space limits at the boundary of a container. The maintainers upheld this in part and reworded part (b) to whole-space configurations (Section 1.5). The issue also contains a remark, marked there as heuristic and not a proof, that a container made of two lobes joined by a neck might hold a grain boundary in the neck.

**What we believe is new.** In searches of arXiv, Zenodo, Hexagon, the Physics Commons repository and the web up to 28 December 2026 we found no earlier proof or refutation of Conjecture 38 for Coulomb or Riesz interactions. An unindexed or very recent work could have been missed. We claim as new only the result for the Coulomb interaction in $\mathbb R^3$, Theorem 1, and the obstruction argument on the 3-sphere, Proposition 8.2. The strategy of moving to a forced defect and taking a local limit is not new.

## 12. Correspondence with the Lean files

All files are in `lean/Jellium`.

| Section | Lean files |
|---|---|
| 1 | `Defs`, `StrongDefs`, `FinalDefs`; for 1.4 `LewinTrap`, `Final`, `Uniqueness`; for BCC `LewinBCC`, `Sanity` |
| 2 | `NewtonAux`, `Newton`, `FundamentalAux`, `FundamentalAux2`, `Fundamental`, `LimitPotAux1` |
| 3 | `Minimizer` |
| 4 | `Chart`, `EstimatesAux1`, `EstimatesAux2` |
| 5 | `EstimatesAux2`, `EstimatesAux3`, `EstimatesAux4`, `Estimates` |
| 6 | `LimitSet`, `LimitPotAux1` to `LimitPotAux4`, `LimitPot`, `LimitAux1`, `LimitAux2`, `LimitAux3`, `Limit` |
| 7 (a), (b), (c) | `BoundedAux1`, `BoundedAux2`, `Bounded`, `BoundedMain` |
| 7 (d) | `DensityCutoff`, `DensityShell`, `Density`, `Final` |
| 8.3 | `PatchAux`, `StrongDefs` |
| 8.4 | `StrongPatch` |
| 8.5 | `StrongMean`, `StrongSphere` |
| 8.6 | `Bundle` |
| 8.7 | `StrongSphere` |
| 9 | `StrongMain`, `Final` |
| 10.1, 10.2 | `LewinIneq`, `LewinTrap`, `LewinMain` |

`Patch` and `Main` contain an earlier, weaker theorem (`MainStatement`). It is about Bravais lattices only, and in place of items 4 and 5 it has an upper bound for $\Phi$ at distance at least $1$ from the charges. `StrongDefs` contains an intermediate one (`StrongStatement`). `FinalStatement` implies both. [`FinalStatement.mainStatement`, `FinalStatement.strongStatement`] `Sanity` contains tests of the definitions. For example, $X$ determines $\Phi$ up to a constant among potentials that are bounded at a fixed distance from the charges [`equilibrium_potential_unique`], and a lattice copy with one point added or removed is not a lattice copy. `Check`, `StrongCheck`, `BoundedCheck`, `DensityCheck`, `LewinCheck` and `FinalCheck` print statements and axioms.

The fields of `IsEquilibrium` are `infinite` (E1), `separated` (E2), `continuousOn`, `finitePart`, `locallyIntegrable` (E3), `poisson` (E4) and `stable` (E5).

The Lean proof follows the same steps with the same constants, except in the following points.

1. Section 6 uses a non-principal ultrafilter on the index set in place of successive subsequences. The limit set is the set of points $x$ such that for every $\varepsilon>0$ the set $Q_k$ meets $B_\varepsilon(x)$ for ultrafilter-many $k$. The Lean form of Proposition 6.1 also contains $\Phi\ge0$ off $X$ and $\Phi\le1200$ at distance at least $1$ from $X$. We do not need the second bound, because Proposition 7.1(c) is stronger.
2. In Lemma 2.1 the ball integral is computed in cylindrical coordinates, not from the mean over spheres.
3. In Lemma 6.4 harmonicity of the far part is used through its two consequences, the mean value property over balls and the weak equation. The mean value property and the $L^1$ bound give a uniform bound and a uniform Lipschitz bound.
4. In Lemma 5.6 the mean of $|\xi|^2$ is not computed. The bound $|\xi|^2\ge\frac43\rho^2-\frac{16}{27}\rho^3\frac1{|\xi|}$ is used with $\rho=100$, and $0\le1200-\frac43\rho^2+\frac89\rho^2<0$ gives the contradiction.
5. Proposition 7.1(b) and (c) are proved without Weyl's lemma. The Poisson equation is tested with functions $G(u_c)$, where $u_c(x)=c(1+c^2|x-y|^2)^{-1/2}$ and $G$ is a fixed convex function that vanishes near $0$, and then $c\to\infty$. The constants differ from those in the text. In (d) Lean takes for $K_0$ the sum of the $L^1$ norms of the pure second derivatives of $j$.
6. In Lemma 8.10 the covering is trivialized separately over the complements of two antipodal points, each homeomorphic to $\mathbb R^3$, and the two sections are glued over the connected complement of both points.
7. In Section 9 Lean applies the argument with $N+1$ in place of $N$. This also covers $N=0$.

**What was checked by machine.** On 28 December 2026 a full rebuild compiled all 53 modules in the folder from source with Lean 4.35.0 and Mathlib v4.35.0, without errors (log: `check_output.txt` at the top of the repository). `FinalCheck` prints `final_theorem : FinalStatement` and the axioms `propext`, `Classical.choice` and `Quot.sound`. The sources contain no `sorry`, no added axiom and no `native_decide`. Separately, the 52 modules of that build were recompiled from a private copy, and `final_theorem` was exported with everything it depends on, Mathlib included: 60,729 declaration records, with exactly the three axioms above. Five checkers accept this export, each starting from an empty environment: `nanoda_bin`, `lean4lean`, `leanchecker`, `con-ron` and `con-leche`. All five reject the real proof attached to a stronger statement (error $K\rho$ instead of $K\rho^2$ in item 5), and the first three were also tested on a proof replaced by a trivial term and reject it. All these checkers ship with the Lean toolchain. After this check only comments were changed in the 52 modules, and the module `Uniqueness` was added, on which `final_theorem` does not depend.

**The written proof.** This text follows the machine-checked proof, but the text itself is checked only by reading. It has not been refereed. A separately written proof of the version for Bravais lattices, with better constants, is in `second_proof.md`.

## References

- [Bi] S. Bi, The square-root remainder in spherical logarithmic energy, preprint, 28 December 2026, hexagon:2612.09942v1.
- [BL] X. Blanc, M. Lewin, The crystallization conjecture: a review, EMS Surv. Math. Sci. 2 (2015), 255-306. arXiv:1504.01153.
- [BNT] M. J. Bowick, D. R. Nelson, A. Travesset, Interacting topological defects on frozen topographies, Phys. Rev. B 62 (2000), 8738-8751.
- [BRS] J. Bellissard, C. Radin, S. Shlosman, The characterization of ground states, J. Phys. A: Math. Theor. 43 (2010), 305001. arXiv:0907.5393.
- [Cha] J. Chandler, Near-optimal points on the sphere have a growing number of defects, preprint, 18 December 2026, doi:10.5281/zenodo.25401566.
- [Che] J. Chen, Stationary crystals and entropy in the planar Coulomb and Riesz gases, preprint, 23 December 2026, doi:10.5281/zenodo.25551113.
- [FKK] G. Fejes Tóth, G. Kuperberg, W. Kuperberg, Highly saturated packings and reduced coverings, Monatsh. Math. 125 (1998), 127-145. arXiv:math/9511225.
- [GL] R. Gheissari, E. Lubetzky, Maximum and shape of interfaces in 3D Ising crystals, arXiv:1901.04980 (2019).
- [Goe] D. Goel, Gruber's hexagonal conjecture holds on spheres and fails on disks, preprint, 16 December 2026, https://hexagonmath.org/2612.02883v2.
- [HO] T. Hudson, C. Ortner, Existence and stability of a screw dislocation under anti-plane deformation, Arch. Ration. Mech. Anal. 213 (2014), 887-929. arXiv:1304.2500.
- [KKK] G. Kuperberg, K. Kuperberg, W. Kuperberg, Lattice packings with gap defects are not completely saturated, Beiträge Algebra Geom. 45 (2004), 267-273. arXiv:math/0303366.
- [Lew] M. Lewin, Coulomb and Riesz gases: The known and the unknown, J. Math. Phys. 63 (2022), 061101. arXiv:2202.09240.
- [LW] S. Luo, J. Wei, On BCC crystallization for three-point periodic Coulomb systems, arXiv:2612.23538 (2026).
- [MN] C. B. Muratov, M. Novaga, BCC optimality for the three-dimensional Coulomb lattice energy, arXiv:2610.29732 (2026).
- [MP] V. Millot, A. Pisante, Symmetry of local minimizers for the three-dimensional Ginzburg-Landau functional, J. Eur. Math. Soc. 12 (2010), 1069-1096. arXiv:0804.0128.
- [MS1] C. B. Muratov, T. M. Simon, Wigner crystallization in the plane, arXiv:2612.00414 (2026), Theorem 2.10.
- [MS2] C. B. Muratov, T. M. Simon, Rigidity of the Abrikosov lattice, arXiv:2612.10083 (2026), remark after Corollary 2.6.
- [OKe] D. O'Keeffe, The energetic cost of curvature in crystals, preprint, 22 December 2026, doi:10.5281/zenodo.25546552.
- [Oxf] N. Oxford, Defect rates and the Coulomb energy remainder on the sphere, preprint, 28 December 2026, doi:10.5281/zenodo.25703556.
- [PC4303] Physics Commons, entry PC-4303, BCC optimality among three-dimensional classical jellium ground states.
- [PC6227] Physics Commons, issue 6227, challenge to PC-4303, 24 December 2026, with the maintainers' decision of the same day, https://github.com/OpenRSI-Foundation/physics-commons/issues/6227.
- [PC9247] F.-Y. Kuang (GitHub: fykuang02), Cubic jellium just above a compatible particle number, solution to PC-14893, 26 December 2026, https://github.com/OpenRSI-Foundation/physics-commons/issues/9247.
- [QCHL] Z. Qiu, X. Cheng, H. Hao, J. Liu, Body-centred cubic and face-centred cubic lattices as minimizers of the three-dimensional Epstein zeta function, arXiv:2612.01679 (2026).
- [SM] J.-F. Sadoc, R. Mosseri, Geometrical Frustration, Cambridge University Press, 1999.
- [Sut] A. Sütő, Crystalline ground states for classical particles, Phys. Rev. Lett. 95 (2005), 265501. arXiv:math-ph/0508004.
- [Zha] Q. Zhang, A power-law improvement of the Tammes bound and coordination defects on curved surfaces, preprint, December 2026, hexagon:2612.00494, doi:10.5281/zenodo.24830703.

What was read. The passages of [Lew] cited above and the PC-4303 entry were read in full. The discussions in [PC6227] and [PC9247] were read in full, but not the manuscript behind [PC9247]. Of [Zha] we read Sections 1 to 5 and the statements of Theorems 7 and 11 with their context, not the supplement. For [MS1], [MS2], [Sut], [MP], [HO], [BRS], [FKK] and [KKK] the relevant theorems were read. For [MN], [QCHL], [LW], [Bi], [Cha], [Che], [OKe], [Oxf] and [Goe] this text relies on abstracts and introductory passages. Of [BL] we read the abstract and the passages on jellium in Section 2.6, of [BNT] and [GL] the abstracts, and of the book [SM] the description by its publisher. The 2026 items are preprints or repository posts, and we did not check their proofs.
