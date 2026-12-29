# Computed, not proved: fluid bodies with an exactly Kerr exterior up to $M/R=0.32$

This text reports approximate, computed perfect-fluid bodies with rotation and meridional circulation and a Kerr exterior, up to $M/R=0.32$. It has not been refereed by a journal. It is a supplement to `proof.md` in the folder above, "Weakly gravitating stiff perfect-fluid bodies with meridional circulation and an exact Kerr exterior", which is called the base text here. The base text proves that for every $a/M\ne0$ such bodies exist if $M/R$ is small enough. It gives no value for "small enough"; a proved but extremely small value for $\frac12\le|a/M|\le1$ is in the supplement `explicit.md`. This supplement reports floating point solutions of the same equations at larger $M/R$. There are no error bounds. Nothing here proves that an exact solution lies near a computed one, and nothing here extends the theorem of the base text.

## 1. Result

Approximate solutions were computed for bodies of a perfect fluid with the law $p=\varepsilon-\varepsilon_s$. The fluid rotates and also circulates in the planes through the axis. The exterior is the Kerr metric with mass $M$ and angular momentum $aM$. $R$ is the circumference of the equator divided by $2\pi$, and $G=c=1$.

- With positive pressure in the whole body, approximate solutions were computed up to $M/R=0.30$, and with lower accuracy up to $M/R=0.32$. At both values $a/M=0.3$ was reached with each of the two types of flow of Section 2. All stars in Table 1 were tested by a program that does not use the solver.
- The errors grow with $M/R$. The largest error in Einstein's equations, relative to $8\pi\varepsilon_s$, is about $10^{-17}$ at $M/R=0.0099$, $10^{-9}$ at $M/R=0.20$, and $3\cdot10^{-4}$ at $M/R=0.32$.
- For larger $a/M$ the pressure at the centre becomes negative. In the computed range $0.001\le M/R\le0.30$ the largest $a/M$ with positive pressure is never below about $0.29$ for one type of flow and $0.40$ for the other (Section 5).
- Nothing is claimed above $M/R=0.32$.

For scale: a body of $1.4$ solar masses has $R=12.5$ km and $\varepsilon_s=3.2\cdot10^{14}\ \mathrm{g/cm^3}$ at $M/R=0.165$, and $R=6.5$ km and $\varepsilon_s=1.9\cdot10^{15}\ \mathrm{g/cm^3}$ at $M/R=0.32$. The law $p=\varepsilon-\varepsilon_s$ has sound speed $1$. It is the causal limit and not a model of known matter. Stability was not examined.

![Regions of positive pressure in the plane of M/R and a/M for the two branches](region.svg)

*Figure 1. Each panel shows one branch (Section 2). The shading is the region with $p>0$ in the whole body. It is interpolated between the computed boundary points (diamonds), at which the central pressure is zero. It ends at the last boundary point with $M/R\le0.32$, which is $M/R=0.32$ for $X_0<0$ and $M/R=0.30$ for $X_0>0$; this end is not a physical limit. Large dots are stars tested by the separate program. Small dots ($p>0$) and small crosses ($p<0$) are points of the continuation runs with a solver residual norm below $10^{-6}$. They have no separate test. Nothing is claimed in the grey strip beyond $M/R=0.32$. The dashed line is the leading law for small $e$. The dotted line is the largest $M/R$ of the static stars with the same law. It is not a proved limit for rotating bodies. On the branch $X_0>0$ the circulation and $u_\varphi$ are reversed in a thin shell below the surface. The same picture is in `region.png`.*

## 2. The problem and the two branches

**Parameters.** The body is $r\le1$ in isothermal coordinates $(\varpi,z)$ of the planes through the axis, $r^2=\varpi^2+z^2$. Write $M=e$ and $a=je$, so $j=a/M$. The metric, the fluid and the reduced equations are those of Sections 2 to 4 of the base text. They are also written out in the header of every star file. The unknowns are five functions on the ball and two functions of the stream function, the laws of the flow.

**Unit of length.** The base text fixes the unit of length by $\varepsilon_s=\frac{3e}{4\pi}(1-\frac{16}5e)$. This is harmless for small $e$, but it does not allow compact bodies. The number $\varepsilon_sM^2$ does not depend on the unit. With that choice it is $\frac3{4\pi}e^3(1-\frac{16}5e)$, which never exceeds $7.684\cdot10^{-4}$ (its value at $e=15/64$). The static stars reach $7.247\cdot10^{-3}$. Here the density constant is one more unknown $\sigma_2$, and one more equation fixes the circumference of the equator:
$$\varepsilon_s=\frac{3e}{4\pi}\Big(1-\frac{16}5e+e^2\sigma_2\Big),\qquad R=\Big(1+\frac e2\Big)^2,\qquad\frac MR=\frac e{(1+e/2)^2}.$$
So $M/R$ is prescribed and is not a result. The last formula is the one for a sphere of isotropic radius $1$ in the Schwarzschild metric. All other equations are unchanged.

**The two branches.** On the surface $u_\varphi=0$, and the fluid slides along the meridians from one pole to the other. For small $e$ its speed there is $|X_0|\,e^{3/2}\sin\theta$ with $X_0=\pm1.460\,|j|$ (Section 5 and Lemma 13.4 of the base text). $X_0$ is called the slip velocity. Its sign distinguishes two solutions with the same $M$ and $a$.

- $X_0<0$: the stream function has one sign. One vortex ring fills the body, and the flow at the surface belongs to it.
- $X_0>0$: the stream function changes sign in a thin shell below the surface. In this shell the meridional circulation and $u_\varphi$ are reversed. The last column of the table in Section 4 gives the smallest radius that the shell reaches.

## 3. Method

The five functions are expanded in $r^{2l}P_{2l}(\cos\theta)$ times Jacobi polynomials in $r^2$, and the two laws in Chebyshev polynomials of the stream function. The equations and the junction conditions are imposed at more points than there are unknowns and solved by least squares with Gauss-Newton steps. Residuals are computed in 113-bit arithmetic and the linear algebra in double precision. The resolution $(N_r,J,N_L)$ gives the radial degree, the number of even harmonics beyond the first, and the number of coefficients of each law. The finest one used here, $(26,10,11)$, has $1234$ unknowns.

The exterior metric is Kerr by construction. A conformal map of its meridional coordinates, which is determined by the solution, joins it to the body. The errors are in the interior equations and in the junction. Some equations are never imposed, among them the second-order equation for the conformal factor of the meridional planes and the conditions on its value and normal derivative at the surface. For an exact solution they follow from the others, so they serve as tests.

A solution is found by continuation. The run starts at $e=0.001$ from the explicit leading-order flow and increases $e$ at fixed $j$, or $j$ at fixed $e$.

## 4. Tests

The program `check_star.py` reads a star file, rebuilds the metric and the fluid from the formulas in the header of that file, and does the following. It does not use the solver.

- **Einstein's equations.** The *residual* is the largest component of $|G_{ab}-8\pi T_{ab}|$, divided by $8\pi\varepsilon_s$, in the basis $(\partial_t,\varpi^{-1}\partial_\varphi,\partial_\varpi,\partial_z)$. Derivatives are exact derivatives of the stored polynomials. The sample has 60 points on the surface (limit from inside) and 24 on each of 14 spheres inside. The residual is largest on the surface. The column "$r\le0.95$" shows how much smaller it is inside.
- **Matter from the metric alone.** $p$ and $\varepsilon$ are also obtained from $G_{ab}$ without the stored flow. They satisfy $\varepsilon-p=\varepsilon_s$ with one constant up to the size of the residual.
- **Junction.** The first and second fundamental forms of the surface are compared with those of a surface in the Kerr metric with the same $M$ and $a$. The table gives the largest jump of the second form, whose own size is about $1$.
- **Controls.** The junction test is repeated with $a$ changed by $10^{-4}$ in relative size. It must fail, and the column "control" shows the jump that results. A test that does not see the change says nothing.

| $X_0$ | $M/R$ | $e$ | $a/M$ | residual | residual, $r\le0.95$ | jump of second form | control: $a$ changed by $10^{-4}$ | $p_c/\varepsilon_s$ | min $\hat p$ | largest $v$ | reversed shell reaches down to $r=$ |
|---|---|---|---|---|---|---|---|---|---|---|---|
| $<0$ | 0.0099 | 0.01 | 0.95 | $8.1\cdot10^{-18}$ | $3.5\cdot10^{-19}$ | $5.9\cdot10^{-22}$ | $4.4\cdot10^{-8}$ | 0.000280 | 0.0280 | 0.097 | no shell |
| $>0$ | 0.0099 | 0.01 | 0.9 | $2.2\cdot10^{-17}$ | $1.1\cdot10^{-18}$ | $1.6\cdot10^{-21}$ | $4.0\cdot10^{-8}$ | 0.000019 | 0.0019 | 0.100 | 0.98 |
| $<0$ | 0.0907 | 0.1 | 0.3 | $1.0\cdot10^{-15}$ | $1.8\cdot10^{-17}$ | $3.8\cdot10^{-19}$ | $3.7\cdot10^{-7}$ | 0.02899 | 0.2899 | 0.229 | no shell |
| $>0$ | 0.0907 | 0.1 | 0.3 | $3.8\cdot10^{-14}$ | $6.6\cdot10^{-16}$ | $1.4\cdot10^{-17}$ | $3.7\cdot10^{-7}$ | 0.01093 | 0.1093 | 0.291 | 0.94 |
| $<0$ | 0.1975 | 0.25 | 0.4 | $1.7\cdot10^{-10}$ | $2.9\cdot10^{-12}$ | $8.2\cdot10^{-14}$ | $4.1\cdot10^{-6}$ | 0.00960 | 0.0384 | 0.511 | no shell |
| $>0$ | 0.1975 | 0.25 | 0.28 | $9.5\cdot10^{-10}$ | $1.7\cdot10^{-11}$ | $4.6\cdot10^{-13}$ | $2.0\cdot10^{-6}$ | 0.01799 | 0.0719 | 0.502 | 0.91 |
| $<0$ | 0.2268 | 0.3 | 0.4 | $1.7\cdot10^{-9}$ | $2.9\cdot10^{-11}$ | $7.9\cdot10^{-13}$ | $6.0\cdot10^{-6}$ | 0.03218 | 0.1073 | 0.541 | no shell |
| $>0$ | 0.2268 | 0.3 | 0.3 | $1.8\cdot10^{-8}$ | $3.2\cdot10^{-10}$ | $8.4\cdot10^{-12}$ | $3.4\cdot10^{-6}$ | 0.00286 | 0.0095 | 0.579 | 0.90 |
| $<0$ | 0.2778 | 0.4 | 0.3 | $5.2\cdot10^{-8}$ | $9.6\cdot10^{-10}$ | $2.3\cdot10^{-11}$ | $6.1\cdot10^{-6}$ | 0.27086 | 0.5136 | 0.422 | no shell |
| $>0$ | 0.2778 | 0.4 | 0.3 | $3.3\cdot10^{-6}$ | $6.1\cdot10^{-8}$ | $1.4\cdot10^{-9}$ | $6.2\cdot10^{-6}$ | 0.08531 | 0.2133 | 0.615 | 0.88 |
| $<0$ | 0.2999 | 0.45 | 0.3 | $9.9\cdot10^{-7}$ | $1.8\cdot10^{-8}$ | $4.1\cdot10^{-10}$ | $7.9\cdot10^{-6}$ | 0.38505 | 0.5186 | 0.423 | no shell |
| $>0$ | 0.2999 | 0.45 | 0.3 | $2.8\cdot10^{-5}$ | $5.0\cdot10^{-7}$ | $1.1\cdot10^{-8}$ | $8.0\cdot10^{-6}$ | 0.17087 | 0.3797 | 0.616 | 0.86 |
| $<0$ | 0.3200 | 0.5 | 0.3 | $2.1\cdot10^{-5}$ | $3.9\cdot10^{-7}$ | $8.0\cdot10^{-9}$ | $9.9\cdot10^{-6}$ | 0.55263 | 0.5245 | 0.420 | no shell |
| $>0$ | 0.3200 | 0.5 | 0.3 | $2.9\cdot10^{-4}$ | $5.4\cdot10^{-6}$ | $1.0\cdot10^{-7}$ | $1.0\cdot10^{-5}$ | 0.29871 | 0.5251 | 0.613 | 0.85 |

*Table 1. Representative stars. $p_c$ is the pressure at the centre, $v$ the speed relative to the zero-angular-momentum observers. The smallest value of $\hat p=p/(\varepsilon_se(1-r^2))$ on a grid of 16523 points is given; it is positive if $p>0$ at all grid points. The resolution is $(26,10,11)$, and $(22,8,9)$ in the first two rows. All 57 tested stars with $M/R\le0.32$ are in `results.json`. One of them ($e=0.2$, $a/M=0.3$, $X_0>0$) has negative central pressure, $p_c=-0.0072\,\varepsilon_s$, and is not a fluid body.*

The least accurate row is the last one, with residual $2.9\cdot10^{-4}$. In all rows the residual at $r\le0.95$ is smaller than on the surface by a factor between 20 and 58.

When $a$ is changed by $10^{-4}$, the jump grows by a factor of at least 96 in the rows of Table 1 and at least 58 in all tested stars with $M/R\le0.32$. When $M$ is changed by $10^{-4}$, the factor is at least 800. When the first coefficient of the law $L$ is changed by $10^{-4}$, the residual at $0.6\le r\le0.95$ grows by a factor of at least 12.

$M$ and $a$ were also fitted to the surface data of the star alone, from starting values that were wrong by up to 2 and 10 per cent. The results agree with $e$ and $je$ to $10^{-7}$ or better. The Komar integrals over the fluid give $M$ and $J$ to $5\cdot10^{-15}$ or better. The conical defect on the axis is at most $1.3\cdot10^{-11}$.

**Resolution.** From $(22,8,9)$ to $(26,10,11)$ the central pressure of the stars in Table 1 with $e\ge0.1$ and $X_0<0$ changes by at most $2\cdot10^{-9}\,\varepsilon_s$. For $X_0>0$ it changes by $3\cdot10^{-9}$, $6\cdot10^{-8}$, $4\cdot10^{-6}$, $2\cdot10^{-5}$ and $2\cdot10^{-4}$, in units of $\varepsilon_s$, at $e=0.25$, $0.3$, $0.4$, $0.45$ and $0.5$. So in the last row $p_c$ is good to about three digits.

**Static limit.** For $j\to0$ the central pressure must tend to that of the static star with the same $M/R$. It was extrapolated from $j=0.02,0.05,0.1$. At $M/R=0.0907$, $0.1975$ and $0.32$ the difference from an integration of the static equations is at most $6.1\cdot10^{-11}$, $4.5\cdot10^{-9}$ and $2.9\cdot10^{-7}$, in units of $\varepsilon_s$.

**A warning.** The linearised problem is badly conditioned. The condition number of the scaled matrix lies between $9\cdot10^6$ and $1.2\cdot10^{13}$ for the tested stars; the largest value occurs at $e=0.5$, $a/M=0.1$, $X_0<0$. A small residual therefore does not show that an exact solution is near. One failure of this kind was seen. At $e=0.5$, $X_0>0$, a step of $0.015$ in $j$ led to an approximate solution with solver residual norm $10^{-9}$ whose central pressure was wrong by 25 per cent. It was found because $p_c$ did not vary smoothly with $j$. It was discarded, and the scan was repeated with smaller steps.

## 5. The largest $a/M$

At fixed $e$ the solutions were followed in $j$. In all these runs the pressure first reaches zero at the centre. Let $j_p$ be that value of $a/M$.

| $e$ | $M/R$ | $j_p$, $X_0<0$ | $j_p$, $X_0>0$ | $(120e)^{-1/2}$ |
|---|---|---|---|---|
| 0.001 | 0.0010 | 2.9368 | 2.8625 | 2.8868 |
| 0.01 | 0.0099 | 0.9774 | 0.9017 | 0.9129 |
| 0.03 | 0.0291 | 0.6118 | 0.5331 | 0.5270 |
| 0.1 | 0.0907 | 0.4227 | 0.3326 | 0.2887 |
| 0.15 | 0.1298 | 0.4008 | 0.3022 | 0.2357 |
| 0.2 | 0.1653 | 0.4001 | 0.2926 | 0.2041 |
| 0.225 | 0.1818 | 0.4041 | 0.2922 | 0.1925 |
| 0.25 | 0.1975 | 0.4102 | 0.2937 | 0.1826 |
| 0.3 | 0.2268 | 0.4271 | 0.3016 | 0.1667 |
| 0.4 | 0.2778 | 0.4748 | 0.3308 | 0.1443 |
| 0.45 | 0.2999 | 0.5037 | 0.3477 | 0.1361 |
| 0.5 | 0.3200 | 0.5350 | not determined | 0.1291 |

*Table 2. Value of $a/M$ at which the central pressure vanishes. Approximate solutions of the equations continue beyond it, but they have negative pressure at the centre. The resolution is $(22,8,9)$ or lower. On the finer grid $(26,10,11)$ three values were repeated: $0.33077$ at $e=0.4$ and $0.34772$ at $e=0.45$ for $X_0>0$, and $0.53502$ at $e=0.5$ for $X_0<0$. The boundary solutions were not tested with `check_star.py`.*

What was computed: at 25 values of $e$ between $0.001$ and $0.45$ solutions with $p>0$ were found numerically for $j=0.02,0.05,0.1,0.2$ on both branches, and for $j=0.3$ on the branch $X_0<0$. The boundary $j_p$ was computed at 14 values of $e$ for $X_0>0$ (up to $e=0.45$) and at 15 values for $X_0<0$ (up to $e=0.5$), and interpolated between them. Its lowest computed points are $j=0.292$ and $j=0.400$. One more value, $j_p=0.568$ at $e=0.55$ for $X_0<0$, lies beyond the range for which anything is claimed.

- For small $e$ the boundary follows the leading law $j=(120e)^{-1/2}$ of the base text (its Section 13.1).
- The largest $a/M$ is smallest near $e=0.18$ for $X_0<0$ and near $e=0.22$ for $X_0>0$. Beyond these values it rises again. For $X_0>0$ and $a/M=0.3$ the central pressure is negative for $e$ between about $0.157$ and $0.292$, and positive on both sides.
- Positive pressure with $a/M>1$ occurs only for $M/R$ below about $0.01$. For $0.1\le e\le0.5$ the boundary is at most $0.535$.

## 6. Other properties

In all tested stars the four-velocity is timelike, and $-g_{tt}$ and the lapse are positive at all grid points (smallest values 0.13 and 0.37). The Boyer-Lindquist radius of the surface is at least 3.09 $M$, outside the ergosurface. Inside, $-g_{tt}$ is positive by the form in which the metric is written; outside, the Boyer-Lindquist radius is smallest on the surface. So $\partial_t$ is timelike everywhere, and there is no ergoregion. A spacetime in which a Killing field is timelike everywhere contains no closed trapped surface. The largest speed is 0.62 of the speed of light. The ratio of the polar to the equatorial circumference is between $0.9935$ and $1$.

If $p\ge0$, then $\varepsilon-p=\varepsilon_s>0$, so the dominant energy condition holds.

## 7. Limits

- Existence is not proved for any stated $M/R$ in this text. A proof with computer assistance would need a bound for the inverse of the linearised problem.
- Above $M/R=0.32$ solver output exists up to $M/R=0.351$. Two of these solutions were tested, both with $X_0>0$ and $a/M=0.2$. At $M/R=0.338$ the residual is $1.0\cdot10^{-3}$. At $M/R=0.347$ it is $1.7\cdot10^{-2}$, and the junction test no longer sees a change of $a$ by $10^{-4}$. So nothing is claimed there.
- The runs end between $e=0.519$ and $e=0.5875$ because Newton's method stops converging. This end is numerical. The static stars with this law have $M/R\le0.3638$. Whether rotating bodies approach this value is not known from these data.
- For $X_0>0$ and $e\ge0.5$ no value of $j_p$ is given, because the two finest resolutions do not agree there.
- $a/M<0.02$ was not computed, apart from the comparison with the static star. Uniqueness, stability and other laws $p(\varepsilon)$ were not examined.

## 8. How to repeat a test or a solution

The programs need a system on which `numpy.longdouble` is the 113-bit IEEE format. This holds on 64-bit ARM Linux, for example in an ARM Linux container on a Mac with an Apple processor. It does not hold on x86 or directly on macOS; there the programs stop with a message. Python 3.12 with numpy 2.5, scipy 1.18, mpmath 1.3 and matplotlib 3.11 was used.

**One test** (about half a minute per star), from this folder:

    python3 check_star.py stars/star_e0.45_j0.3_m_26_10_11.txt

The expected output is `outputs/check_e0.45_j0.3_m.out`. The output for all nine stored stars is `outputs/check_stars.out`.

**One solution from scratch, and the comparison with the stored one** (three to six minutes):

    python3 rerun.py 0.25 0.28 + new_star.txt

The arguments are $e$, $a/M$, the sign of $X_0$ and the output file. The expected output is `outputs/rerun_e0.25_j0.28_p.out`. There the new star agrees with the stored one to $2\cdot10^{-19}$ in $p/\varepsilon_s$. This shows that the run can be repeated. It says nothing about the distance to an exact solution.

| file | content |
|---|---|
| `stars/` | nine solutions. Name: $e$, $j$, sign of $X_0$ (`p` or `m`), resolution. The header gives all formulas |
| `check_star.py` | the test of Section 4 |
| `check4d.py` | a second test, with finite differences of the four-dimensional metric in Cartesian coordinates. It samples 24 points with $r\le0.999$ and misses the largest residual at the surface; its values are in `results.json` under names that begin with `fd_`, and one output is `outputs/check4d_e0.25_j0.28_p.out` |
| `solve.py`, `export.py`, `rerun.py` | solver, conversion to a star file, continuation from the leading-order flow |
| `static.py`, `geometry.py` | static stars with the same law; radii, circumferences, lapse and speeds of a star |
| `results.json` | all tested stars, the boundary points, and all 662 points of the continuation runs |
| `figure.py`, `region.svg`, `region.png` | Figure 1 |
| `outputs/` | stored outputs |
