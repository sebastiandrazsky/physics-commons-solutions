# Perfect-fluid sources of the Kerr metric: what is new, what is not, and earlier work

This text compares the results of the package with earlier work: the existence of perfect-fluid bodies with rotation and meridional circulation whose exterior is exactly the Kerr metric, and a converse for two classes of bodies with circular flow. The literature search on existence closed on 28 December 2026, 07:41 UTC. A second search, on bodies with circular flow, closed on the same day, 09:50 UTC. Some records were added or corrected later on the same day, without a new search. This text has not been refereed by a journal. Theorem 1.1 of `proof.md`, on bodies with rotation and meridional circulation, has a written proof for every a/M ≠ 0. For small mass the existence of such a body is also proved in Lean (folder `lean` for a = M, folder `lean_every_spin` for every a/M ≠ 0).

## 1. Summary

**Notation.** G = c = 1. M is the mass, a the angular momentum per unit mass, J = aM the angular momentum, j = a/M. R is the radius of the body. ε is the energy density of the fluid, p its pressure, u its four-velocity, u_φ the component of u along the rotation about the axis. Q is the mass quadrupole moment, negative for an oblate body. The Kerr metric has Q = -Ma² = -J²/M.

**Statement.** For every real j ≠ 0 there is a number e_0(j) > 0 such that for every 0 < e < e_0(j) there is a stationary, axisymmetric space-time on R × R³ with M/R = e(1 + O(e)) and with these properties.

- Outside a compact body, which is topologically a closed ball, the metric is exactly the Kerr metric with a/M = j. The outside region contains no horizon and no ring singularity. One Kerr-Schild chart covers the whole space-time.
- Inside the body there is a perfect fluid, with rotation and meridional circulation, and with the law p = ε - ε_s, where ε_s is a positive constant. The speed of sound equals the speed of light.
- p > 0 inside and p = 0 on the surface. ε ≥ ε_s > 0 everywhere in the body.
- The metric is smooth in the closed body and of class C¹ across its surface. The velocity is smooth in the closed body and tangent to the surface, and u_φ is not identically zero.

The values |j| ≥ 1 are included.

**What is new, as far as the search below shows.** The existence of the body. The fluid is perfect everywhere, it obeys one law p(ε), and the exterior is Kerr exactly, not to some order. We found no earlier proof of this for any law p(ε).

Two further texts of the package contain theorems. Both are written proofs.

- `explicit/explicit.md`: for 1/2 ≤ |j| ≤ 1 one can take e_0(j) = 10⁻¹⁰⁰. This refers to the bodies above, so there is no separate earlier work.
- `converse/converse.md`: two classes of weakly gravitating barotropic bodies with circular flow contain no body with an exactly Kerr exterior of given j ≠ 0, if M/R is small enough (Theorems B and D). We found no earlier theorem on exact solutions of this kind. The obstruction itself was known at leading order in M/R, for slow rigid rotation. For the Newtonian Theorem A of that text no novelty is claimed. Section 3.4 has the literature.

**What is not new.**

1. *The use of a meridional circulation* to remove the obstruction that comes from the quadrupole moment. It is in the public work log of Physics Commons issue #8853 [PC2, PC3]. The entry is dated 24 December 2026; the log became public on 26 December.
2. *The law p = ε - ε_s together with a formal power series that agrees with Kerr at every order.* The same log has it, for expansions in the spin at fixed M/R. It leaves convergence open.
3. *The flow at leading order.* It is a spherical vortex with swirl found by Hicks in 1899 [Hi], in the special case, pointed out by Moffatt in 1969 [Mo], in which the fluid outside is at rest. The same function describes Prendergast's magnetic star of 1956 [Pr, LM]. The log of #8853 uses the same vortex.
4. *Perfect-fluid solutions in a thin layer below a surface in the Kerr metric.* Roos proved this in 1976 [Ro1].
5. *The fact that a meridional flow can make a star prolate.* Fujisawa and Eriguchi showed it for incompressible Newtonian stars [FE].

**Limits.**

- *Weak field only.* M/R must be small. The only proved value is e_0(j) = 10⁻¹⁰⁰ for 1/2 ≤ |j| ≤ 1, which has no physical meaning by itself. The solutions with M/R up to 0.32 in `range/range.md` are computed and not proved. For large |j| the method needs M/R below about 1/(120 j²), because the pressure at the centre would otherwise become negative.
- *Slow rotation in the Newtonian sense,* also for |j| > 1: a/(MR)^{1/2} is about |j|(M/R)^{1/2} and tends to zero.
- *No claim about stability,* about uniqueness, or about how such a body could form.
- *The flow is not a pure rotation.* The fluid also moves in the planes through the axis, with a speed of the same order. This is steady only because the fluid is ideal. Viscosity would destroy it: a stationary star of viscous, heat-conducting fluid has purely circular flow (Lindblom [Li], as reported in [Sch]). For circular flow, rigid or not, see Section 3.4. Bodies with circular flow outside the two classes of `converse/converse.md` are not excluded.
- *The law is stiff* and the density jumps from ε_s to zero at the surface. It is allowed by causality, but it is a model, not a description of known matter. The proof is carried out only for sound speed 1.

## 2. Physics Commons, problem PC-46 and issue #8853

The page of PC-46 [PC1] says that the question has been open since 1963 and that no solution is known. All issues of the public list that mention PC-46 were looked up on 28 December 2026; the last look was at 07:41 UTC, when the newest issue was #11453. Only one is a submission on this problem: **#8853**, by the account nikkilkuang, opened on 26 December 2026 and accepted on the same day as a partial result. The author's repository [PC3] was read up to its newest commit 8a3cdaf (28 December, 07:28:58 UTC). Only one commit concerns PC-46: 095be54 of 26 December, 09:34:48 UTC. The titles were looked at again at 09:13 UTC on 28 December: #8853 was still the only issue with PC-46 in its title, and two newer commits, up to 6deae4f of 08:17:55 UTC, do not concern PC-46.

**What #8853 submits.** Take slowly and rigidly rotating stars at second order in the spin, with 0 ≤ p ≤ ε and a density that does not increase outwards. Then -MQ/J² > 51/50. The value for Kerr is 1. So these stars do not have a Kerr exterior. The submission says that circulation, differential rotation and the existence question are left open.

**What its public log contains beyond that.** The entries below are not claims of the submission and have not been refereed. The relevant entries were read; their proofs were not checked. Times are UTC. ρ in the log is our ε. Numbers in brackets are equation numbers there.

| Subject | What the log has | Entry |
|---|---|---|
| Circulation | Stream function f(r) sin²θ, swirl proportional to it, affine Bernoulli function. The incompressible spherical vortex with f = f' = 0 on the surface is named as the starting point. It has angular momentum and no quadrupole. | 24 Dec, 10:15 |
| Barotropic law, all orders | A formal solution of Einstein's equations with one causal law p(ρ), equal to Kerr at every order in the spin. M/R is fixed and avoids a countable set. | 24 Dec, 10:56 to 11:26 |
| Bodies with a defect | An exact Kerr exterior and an exact perfect fluid except in one thin shell. The error there is smaller than every power of the spin. | 24 Dec, 12:04 to 12:20 |
| Fixed M and a | The same for any given M and a ≠ 0, with no upper limit on a/M, as M/R → 0. The law is p = α(ρ - ρ_s) with 0 < α < 1, and the density scale ρ_s changes along the limit. The defective shell remains. | 24 Dec, 12:32, (111)-(112) |
| Self-bound fluids | No value of M/R in an open interval has to be excluded, for fluids with a density jump at the surface. | 24 Dec, 11:47 |
| Collars | Exact perfect-fluid layers below a surface in Kerr, also at finite spin. | 24 Dec, 12:38 to 12:42 and 20:03 |
| The law p = ρ - ρ_s | A formal solution to all orders on every sufficiently weak star, for laws whose squared speed of sound at the surface exceeds 0.1048. This includes our law. | 24 Dec, 16:39 to 16:44, (291)-(307) |
| Strong field | The same for p = ρ - ρ_s with central pressure up to 25/16 ρ_s, up to finitely many exceptions. | 24 Dec, 17:09 to 19:34 |

The log does not claim convergence. The public trace calls convergence to an actual body "a separate result". The closing entries of 25 December say that the existence theorem remains unproved.

**The leading flow is the same.** Let r be the distance from the centre in units of R, ϖ the distance from the axis, j_1 and j_2 spherical Bessel functions, and λ = 5.7634592 the first positive zero of j_2. Our leading stream function is a constant times ϖ²[1 - j_1(λr)/(r j_1(λ))]. The public trace computes the same function with the same λ. This flow is at rest on the surface; a surface speed appears at the next order. The numbers for it also agree. With A = 5j/(2λ), its square in our scaling is X_0² = A²(144λ²/175 - 16), so X_0²/(2j²) = 18/7 - 50/λ² = 1.0661962. The trace gives 1.06619616899 as its limit for the stiff law at the first radial mode. So the explicit leading solution must not be presented as new.

**What is new compared with #8853.** An actual solution instead of a formal series, or of a body with a defective shell. The two limits also differ. The series there is an expansion in the spin at fixed M/R. Our theorem fixes a/M and takes M/R small; at each such M/R it gives an exact solution. #8853 reaches further in one direction: its formal series also cover strong fields, about which our theorem says nothing.

**No claim of independence.** The log was public before our proof was completed, and the formal wording of PC-46 used in this package was first read from it. On 28 December 2026 this wording was compared with the official file: the definitions agree except for the name of one local variable and the order of two local definitions. The circulation idea and the formal series should be credited to #8853 without qualification.

## 3. Close results

Reading level: **F** full text, **P** relevant parts of the text, **A** abstract, publisher's summary or published review only, **N** not read.

### 3.1 Perfect fluids and the Kerr metric

| Work | What it shows | Difference |
|---|---|---|
| Roos 1976 [Ro1], A | Perfect-fluid sources, rigidly or differentially rotating, exist near suitable boundary surfaces, in particular for Kerr. The abstract adds that local arguments cannot exclude a global interior. | A layer near the surface, not a filled body. |
| Roos 1977 [Ro2], A | Rotating dust cannot be a source of Kerr. | Dust, no pressure. |
| Heilig 1995 [He], P | Rigidly rotating relativistic stars exist near Newtonian ones. | The exterior is not prescribed and not shown to be Kerr. |
| Makino 2018 [Ma1], A; 2021 [Ma3], P | Slowly and rigidly rotating barotropic stars exist; the second paper gives an asymptotically flat metric on all of space. | The exterior is not shown to be Kerr. The author says that the matching problem stays open. |
| Birkl, Stergioulas, Müller 2011 [BSM], P | Numerical relativistic stars with meridional circulation, with and without rotation. | Numerical. The exterior is not compared with Kerr in the parts read. |
| Vera 2003 [Ve], P | Meridional motion inside the body has no direct influence on the exterior problem. | No existence result. It agrees with a circular exterior and a non-circular interior, as here. |
| Mars and Senovilla 1998 [MS], P | Uniqueness of the exterior field of a given rotating body. The interior is assumed to have circular flow, which the authors call the usual assumption. | Our interior is outside this assumption. |
| Cuchí, Gil-Rivero, Molina, Ruiz 2013 [CGMR], P | Rigidly rotating fluid with ε + (1-n)p = ε_0, in an approximation for weak fields and slow rotation. The value n = 2 is our law. The quadrupole moment excludes Kerr as the exterior. | Rigid rotation, approximate. No circulation. |
| Wiltshire and Messenger 2004 [Wi], P | Conditions for joining slowly rotating fluid spheres to Kerr up to quadratic terms in the angular velocity. They are reduced to linear ordinary differential equations, which are not solved in the parts read. | Approximate. |

We also found no existence proof for a relativistic star with meridional circulation, whatever its exterior. This was not the main subject of the search.

### 3.2 Exact Kerr exterior, other matter

These works have the Kerr metric outside. In none of them is the matter a perfect fluid throughout.

| Work | Matter |
|---|---|
| Hernandez 1967, 1968 [Hz1, Hz2], A | The interior metric is chosen and the stress follows from it. |
| Haggag and Marek 1981 [HM], A | Called almost a perfect fluid in the abstract, which gives no stress tensor. Haggag 1990 [Ha] says that the principal pressures there agree up to a certain order. The title is the nearest one in the older literature. |
| Haggag 1990 [Ha], F | Static perfect-fluid core in an anisotropic shell. |
| Burghardt 2007 [Bu], P | Called a differentially rotating fluid. The principal pressures of the metric are unequal, by our own evaluation of its Einstein tensor. |
| Magli 1995 [Mg], A | Elastic solid and a shell with stresses on the matching surface. |
| Hernández-Pastora and Herrera 2017 [HPH], P | Anisotropic, energy conditions hold for a range of parameters. |
| Kyriakopoulos 2013 [Ky1], A | Anisotropic fluid; the matching surfaces are thin shells. |
| Ravi and Banerjee 2017 [RB], A | Fluid with high viscosity and negative stresses. |
| Kyriakopoulos 2022 [Ky2], P | Anisotropic. The paper shows that its class contains no perfect fluid. |
| Masa and Zanchin 2024 [MZ], Viaggiu 2023 [Vi], Chou 2025 [Ch], A | Anisotropic. |
| Brustein and Medved 2023 [BM], A | Exotic matter near the black-hole limit. |
| Discs, reviewed by Bičák 2000 [Bi], P | Infinitely thin discs of two streams of particles. |
| Extreme limit of the rigidly rotating disc of dust of Neugebauer and Meinel, reported in [BF, FK], P | Infinitely thin. Only the extreme Kerr metric is reached. |
| Rotating gravastars: Pani 2015 [Pa], A; Posada 2017 [Po], A; Rutkowski and Rostworowski 2021 [RR], A | Interior with negative pressure and a shell at the surface. At second order in the rotation the exterior tends to that of Kerr in the limit of maximal compactness. At third order the matching fails [RR]. |

### 3.3 Search results of the last months

None is an existence result for a source of Kerr.

- Maeda, December 2026 [Mae], A: for uniform slow rotation at second order, |Q|M/J² > 1 for every star with a density that does not increase outwards, and at least 1.219 if in addition the speed of sound does not exceed the speed of light.
- Vorel, 27 December 2026 [Vo], A: a similar bound; the excess over Kerr is at least 2.1242 per cent if the mean density inside each sphere does not increase outwards.
- D'Ambrosio, December 2026 [DA1], A: rotating dust stars do not exist in regular circular space-times. A second paper [DA2], A, compares black holes in matter with Kerr.
- Danielsson and Giri, December 2026 [DG], A: a rotating shell of radiation fluid around an anti-de Sitter interior, at all spins. Its multipole moments differ from those of Kerr, the quadrupole by 17 per cent at low spin.
- Basso and Zanchin, September 2026 [BZ], A: limits of rotating charged perfect fluids in which the boundary becomes a quasihorizon.
- Thrussell, November 2026 [Th], A: free fall around a slowly rotating star as a measure of its difference from Kerr.

The first two concern rigid rotation, the third dust. None of these results conflicts with our statement.

### 3.4 Circular flow: earlier work on the converse

`converse/converse.md` proves that some bodies without circulation cannot have a Kerr exterior. This section lists what was known. None of the works that we could read has a theorem on exact solutions of this kind. Q and J are as in Section 1.

**Relativistic bodies**

| Work | What it shows | Difference |
|---|---|---|
| Molina and Ruiz 2017 [MR], P. The closest item. | Moments of a family of *differentially* rotating bodies with linear laws, at leading order in the field strength. | The moments are not compared with Kerr. The obstruction for this family can be read off from the formulas. No error control. |
| Cabezas, Martín, Molina, Ruiz 2007 [CMMR], P | Rigid rotation, uniform density, same approximation. Kerr does not fit the exterior. | Approximate, rigid. |
| [MMR], P, and [CGMR], P | The same for polytropes and for linear laws. | Approximate, rigid. |
| Cuchí, Molina, Ruiz 2011 [CMR], A; thesis of Cuchí [Cu], P; Molina and Ruiz 2018 [MR2], P | Two concentric layers. The thesis says that its one-layer and two-layer perfect-fluid models cannot be matched to Kerr, unless a singular term is allowed at the centre. | Approximate, rigid. [MR2] has no comparison with Kerr in the parts read. |
| [BF], P; Persson 2010 [Pe], A | Second order in the spin. For weak fields and uniform density the excess of the quadrupole over that of Kerr is (25/8)R/M. Persson's thesis finds a difference in the weak-field limit. | Rigid, slow rotation. |
| [FK], F | Conjecture for rigid rotation: no multipole moment is smaller in modulus than that of Kerr. | A conjecture with numerical support. |
| Oganesian 1995 [Og], P | Argues from mass formulas at order Ω² that stationary equilibrium configurations cannot be a source of Kerr. | Not a proof of the converse. Its general wording conflicts with Theorem 1.1 of `proof.md` if bodies with circulation are included. |
| [Hz1], A; [Bo], A; [ALM], A; [WN], A | An indication against perfect-fluid sources, necessary conditions, and a comparison of shapes. | No theorem of non-existence is announced in the abstracts. |
| [PF], A | For differential rotation the authors regard a search for an interior with a spheroidal surface as worth trying. | An open suggestion in the opposite direction. Theorems B and D limit it for weak fields. |
| [Ro1], A | Fluid layers below a surface in Kerr exist, also with differential rotation. | So a local argument cannot prove the converse. |
| Herlt 1970 [Hl], A; Spyrou 1981 [Sp], N | Both concern perfect-fluid sources of Kerr. | The papers themselves were not available. |

**Newtonian bodies**

- *Sign of Q.* For slow rigid rotation and a density that does not increase outwards, Q ≤ 0 is classical and goes back to Clairaut. Jang and Makino prove for slowly rotating polytropes that the equatorial radius exceeds the polar one [JM1]. Strauss and Wu prove the existence of rotating stars, also for differential and fast rotation [SW1, SW2]; no statement on Q for a general rotation law was found in the parts read. We found no earlier proof of Q < 0 for every law and every speed.
- *An unread paper that matters.* Friedman and Turkington, *The oblateness of an axisymmetric rotating fluid* [FT], N. By its title it may contain a part of Theorem A of `converse/converse.md`. This is why no novelty is claimed for that theorem.
- *Exterior potential M/r.* For uniform density it follows from a theorem of Aharonov, Schiffer and Zalcman [ASZ] that the body is a ball at rest. For variable density the theorem does not apply.
- *Plane of symmetry.* A barotropic body with circular flow has one. This goes back to Lichtenstein [Wa]; Lindblom extended it [Li2].
- *Shape and size of rotating fluids.* Caffarelli and Friedman [CF], Li [LY], Chanillo and Li [CL], all N. By their titles they do not concern the exterior field.

## 4. Historical statements and what supports them

**"The question has been open since 1963."** Supported. Kerr writes that his letter of 1963 ended with the wish for an interior solution, that he and Sachs tried in 1964 and gave up, and that others have tried ever since [Ke]. Boyer asked in 1965 whether a perfect fluid can be matched to a given exterior, with Kerr in mind [Bo]. Makino treats the question as open in 2019 and again in the paper published in 2021 [Ma2, Ma3]. PC-46 lists it as open [PC1].

**"There were many attempts."** Supported by the reviews in Majidi [Mj] and Bičák [Bi]. Makino [Ma2] quotes the textbook of Plebański and Krasiński (2006): all attempts at an explicit perfect-fluid example had failed, and the work of Roos was the most promising positive result. Makino himself argues that continuing the layer of Roos to the centre fails for almost all data. He shows this for spherical symmetry. In our construction the surface is not given in advance but is part of the solution.

**"It was suspected that no perfect-fluid source exists."** Supported, as a suspicion. Hernandez gave an argument in this direction [Hz1]. Viaggiu mentions in 2006 a conjecture that he ascribes to Geroch: apart from a black hole, Kerr may have no source at all. He notes that no proof is known and gives no reference [Vg]. We did not find the original, so we report it only second-hand. Wolf and Neugebauer compared shapes and found evidence against such bodies, not a theorem [WN]. Other authors warned against such conclusions: Abramowicz, Lasota and Muchotrzeb state that their inequalities do not exclude a fluid source [ALM], and Bičák reports the same advice from Krasiński's review of 1978 [Bi].

**"Rigid rotation is thought to fail."** Supported, with care. The evidence is of three kinds.

1. *The quadrupole.* Take a Newtonian star of constant density in slow rigid rotation with angular velocity Ω. Then J = (2/5)MR²Ω and Q = -(1/2)Ω²R⁵, so |Q|M/J² = (25/8)(R/M). For Kerr this ratio is 1. A weak-field star is therefore too oblate by a factor of about 3R/M. Martín, Molina and Ruiz reach the same conclusion for polytropes in an approximation [MMR]. Cuchí, Gil-Rivero, Molina and Ruiz reach it for the linear laws ε + (1-n)p = ε_0, which contain ours [CGMR]. Bradley and Fodor find |Q| larger than for Kerr for several classes of laws, numerically and at second order in the rotation [BF]. The bounds in #8853, [Mae] and [Vo] claim proofs at that order. At leading order in M/R and for slow rotation the factor 25/8 is also a lower bound for every circular flow of a nearly uniform body (`proof.md`, Remark 5.3; a formal calculation). For fast rotation it is not.
2. *Fast rotation.* Filter and Kleinwächter conjecture that no rigidly rotating fluid body has a Kerr exterior, apart from the limit of the extreme black hole. The support is numerical for bodies, and there are checks in the Newtonian limit and for the disc of dust up to the tenth multipole moment [FK].
3. *The surface.* Boyer's surface condition fixes the possible surfaces in Kerr. Pekeris and Frankowski find, for rigid rotation, either two surfaces, the smaller of which touches the ring singularity, or a single torus that touches it [PF]. This restricts the surface but proves no non-existence.

Herlt states a theorem in 1970: a rigidly rotating perfect fluid cannot be the source of Kerr [Hl]. Only the abstract was available. Majidi writes that the proof rests on mistakes and refers to Roos for this [Mj]. The conjecture of Filter and Kleinwächter in 2009 also shows that the rigid case was not regarded as settled. So for bodies in general the statement is "conjectured" or "expected", not "proved". `converse/converse.md` proves it for weak gravity under listed conditions (Corollary C there).

**Why our result does not conflict with this.** The flow is not rigid and not a pure rotation. The rotation makes the body oblate, the circulation makes it prolate, and the two contributions cancel at leading order. The quadrupole of Kerr is of higher order in M/R and is produced by the corrections.

## 5. How the earlier work is described in the paper

The paragraphs on earlier work are in Section 1.4 of `proof.md`, with their own list of references. They credit #8853 for the circulation, the law and the formal series, and Hicks and Moffatt for the leading flow. The contribution claimed there is the existence of the solution. Section 1.8 of `converse/converse.md` does the same for circular flow.

## 6. Where the search was made, and its gaps

| Place | Extent |
|---|---|
| Physics Commons | Problem page, all issues that mention PC-46, titles and texts of issues #11144 to #11453; earlier issues from #8333, looked up earlier on the same day. Issue #8853 with its comments, log and trace. |
| Public repositories linked to Physics Commons | File lists of 19 repositories besides [PC3]. No other material on a source of Kerr. |
| arXiv | Title and abstract queries for perfect-fluid sources and interiors of Kerr, rotating stars with the Einstein-Euler equations, meridional circulation. |
| INSPIRE | Abstract and title queries, and papers since 2024 that cite [Ma2], [FK], [BF], [HPH], [Ve], [BSM]. |
| Hexagon | Titles of all 11,886 entries listed for September to December 2026. |
| Zenodo and DataCite (with OSF and figshare) | Records since June 2026. Two OSF records on "The Kerr Interior" by one author concern black holes, not stars. |
| Search on circular flow: arXiv, INSPIRE, OpenAlex, Crossref, zbMATH, Semantic Scholar, Zenodo, general web search, public issues of Physics Commons | Kerr interiors, circular flow, quadrupole of barotropic bodies, oblateness of rotating fluids. The titles of the papers that cite [WN], [PF], [ALM], [CMR], [MMR], [BF], [FT] and [CF] were read. |
| Crossref, general web search, theses | Two related theses, read as abstracts: one gives an interior with a viscous fluid, one treats slow rotation at second order. |

**Gaps.**

- For Roos, Herlt, Boyer, Hernandez, Wolf and Neugebauer, Pekeris and Frankowski, Abramowicz et al., and Haggag and Marek only abstracts were available. Krasiński's review of 1978 and the book of Plebański and Krasiński were not available and are cited through other papers.
- [FT], [Sp], [CF], [LY] and [CL] were not read. The books of Lichtenstein, Wavre and Tassoul on rotating fluid masses were not read either, and the older French and German literature on figures of equilibrium is thinly indexed. A proof of the sign of Q for a general rotation law could be there.
- The Hexagon list was filtered by title. The site asks programs not to use its search page. Three queries were sent to that page on 28 December by mistake, before this was noticed, and two more to the address `/api/search` of the site. They showed nothing on this problem.
- Access note. Four other places ask programs not to use pages that were opened during the search on circular flow: the site of the Indiana University Mathematics Journal, the PDF files of iopscience.iop.org, the search interface of zenodo.org, and export.arxiv.org. This was noticed after some pages had been opened, and their use was then stopped. Nothing from the first site is used here. The statements on [CMR] rest on its abstract and on the thesis [Cu], which is openly accessible.
- A full-text search of all public code was not possible without an account. Private or unindexed work cannot be found by any search.
- The proofs in the log of #8853 were not checked.
- The records for [CGMR], [Li], [Mg], [MS], [Pa], [Po], [RR] and [Sch] were added after the search was closed. They do not come from a systematic search of their subjects.
- The author of #8853 is active. The issue list (up to #11697) and the repository were last looked at on 28 December 2026, 09:14 UTC: no other submission on PC-46, and the PC-46 folder of [PC3] unchanged since 26 December.

"No earlier proof was found" is a statement about this search. It is not a proof that none exists.

## 7. References

Each entry was opened, except those with the letter N. The letter gives the reading level of Section 3.

- [ALM] M. A. Abramowicz, J. P. Lasota, B. Muchotrzeb, *On fitting rotating bodies to exterior gravitational fields*, Commun. Math. Phys. 47 (1976) 109. doi:10.1007/BF01608369. A
- [ASZ] D. Aharonov, M. M. Schiffer, L. Zalcman, *Potato kugel*, Israel J. Math. 40 (1981) 331-339. doi:10.1007/BF02761373. A (the theorem is taken from a review of [La])
- [BF] M. Bradley, G. Fodor, *The quadrupole moment of slowly rotating fluid balls*, Phys. Rev. D 79 (2009) 044018. arXiv:0812.1283. P
- [Bi] J. Bičák, *Selected solutions of Einstein's field equations: their role in general relativity and astrophysics*, arXiv:gr-qc/0004016, Section 6.2. P
- [BM] R. Brustein, A. J. M. Medved, *Sourcing the Kerr geometry*, arXiv:2310.16467. A
- [Bo] R. H. Boyer, *Rotating fluid masses in general relativity*, Proc. Camb. Phil. Soc. 61 (1965) 527. doi:10.1017/S0305004100004084. A
- [BSM] R. Birkl, N. Stergioulas, E. Müller, *Stationary, axisymmetric neutron stars with meridional circulation in general relativity*, Phys. Rev. D 84 (2011) 023003. arXiv:1011.5475. P
- [Bu] R. Burghardt, *A Kerr interior*, arXiv:0711.4952. P
- [BZ] M. L. W. Basso, V. T. Zanchin, *On the quasiblack-hole limit of rotating charged fluids*, arXiv:2609.36102. A
- [CF] L. A. Caffarelli, A. Friedman, *The shape of axisymmetric rotating fluid*, J. Funct. Anal. 35 (1980) 109-142. doi:10.1016/0022-1236(80)90082-8. N
- [CGMR] J. E. Cuchí, A. Gil-Rivero, A. Molina, E. Ruiz, *An approximate global solution of Einstein's equation for a rotating compact source with linear equation of state*, Gen. Relativ. Gravit. 45 (2013) 1433-1456. doi:10.1007/s10714-013-1528-7, arXiv:1212.4456. P
- [Ch] Y.-C. Chou, *An interior solution for the Kerr metric: a novel approach*, Universe 11 (2025) 23. arXiv:2501.17169. A
- [CL] S. Chanillo, Y. Y. Li, *On diameters of uniformly rotating stars*, Commun. Math. Phys. 166 (1994) 417-430. doi:10.1007/BF02112323. N
- [CMMR] J. A. Cabezas, J. Martín, A. Molina, E. Ruiz, *An approximate global solution of Einstein's equations for a finite body*, Gen. Relativ. Gravit. 39 (2007) 707. arXiv:gr-qc/0611013. P
- [CMR] J. E. Cuchí, A. Molina, E. Ruiz, *Double shell stars as source of the Kerr metric in the CMMR approximation*, J. Phys. Conf. Ser. 314 (2011) 012070. doi:10.1088/1742-6596/314/1/012070. A
- [Cu] F. J. Egido Cuchí, *Building approximate stellar models in general relativity*, thesis, Salamanca. doi:10.14201/gredos.124147. P
- [DA1] I. D'Ambrosio, *Rotating dust stars do not exist in regular circular spacetimes*, hexagon:2612.05786 (2026). A
- [DA2] Nth Research Collective, I. D'Ambrosio, *Kerr is extremal among stationary axisymmetric black holes in matter with pressure*, hexagon:2612.08005 (2026). A
- [DG] U. Danielsson, S. Giri, *A rotating black-hole mimicker at all spins: the black shell, its thermodynamics and its electromagnetic observables*, arXiv:2612.06195. A
- [FE] K. Fujisawa, Y. Eriguchi, *Prolate stars due to meridional flows*, Mon. Not. R. Astron. Soc. Lett. 438 (2014) L61-L65. doi:10.1093/mnrasl/slt159, arXiv:1312.2814. P
- [FK] R. Filter, A. Kleinwächter, *On the multipole moments of a rigidly rotating fluid body*, Ann. Phys. (Berlin) 18 (2009) 102. arXiv:0902.1859. F
- [FT] A. Friedman, B. Turkington, *The oblateness of an axisymmetric rotating fluid*, Indiana Univ. Math. J. 29 (1980) 777-792. doi:10.1512/iumj.1980.29.29056. N
- [Ha] S. Haggag, *A fluid source for the Kerr metric*, Nuovo Cim. B 105 (1990) 365. doi:10.1007/BF02728818. F
- [He] U. Heilig, *On the existence of rotating stars in general relativity*, Commun. Math. Phys. 166 (1995) 457. doi:10.1007/BF02099884. P
- [Hi] W. M. Hicks, *Researches in vortex motion. Part III. On spiral or gyrostatic vortex aggregates*, Phil. Trans. R. Soc. Lond. A 192 (1899) 33. doi:10.1098/rsta.1899.0002. A (the abstract contains the formula)
- [Hl] E. Herlt, *Folgerungen aus der Energie-Impuls-Bilanz starr rotierender idealer fluider Medien für die Quellen der äußeren Kerr-Lösung*, Ann. Phys. (Leipzig) 479 (1970) 177. doi:10.1002/andp.19704790502. A
- [HM] S. Haggag, J. Marek, *A nearly-perfect-fluid source for the Kerr metric*, Nuovo Cim. B 62 (1981) 273. doi:10.1007/BF02721277. A
- [HPH] J. L. Hernández-Pastora, L. Herrera, *Interior solution for the Kerr metric*, Phys. Rev. D 95 (2017) 024003. arXiv:1701.02098. P
- [Hz1] W. C. Hernandez, *Material sources for the Kerr metric*, Phys. Rev. 159 (1967) 1070. A
- [Hz2] W. C. Hernandez, *Kerr metric, rotating sources, and Machian effects*, Phys. Rev. 167 (1968) 1180. A
- [JM1] J. Jang, T. Makino, *On slowly rotating axisymmetric solutions of the Euler-Poisson equations*, Arch. Ration. Mech. Anal. (2017). arXiv:1611.02812. P
- [Ke] R. P. Kerr, *Discovering the Kerr and Kerr-Schild metrics*, arXiv:0706.1109. P
- [Ky2] E. Kyriakopoulos, *Regular interior solutions to the solution of Kerr which satisfy the weak and the strong energy conditions*, J. Math. Phys. 63 (2022) 012501. arXiv:2201.12458. P
- [Li] L. Lindblom, *Stationary stars are axisymmetric*, Astrophys. J. 208 (1976) 873. doi:10.1086/154674. A
- [La] E. Lanconelli, *"Potato kugel" for sub-Laplacians*, Israel J. Math. 194 (2013) 277-283. doi:10.1007/s11856-012-0060-x. A
- [Li2] L. Lindblom, *Mirror planes in Newtonian stars with stratified flows*, J. Math. Phys. 18 (1977) 2352-2355. doi:10.1063/1.523218. A
- [LY] Y. Y. Li, *On uniformly rotating stars*, Arch. Ration. Mech. Anal. 115 (1991) 367-393. doi:10.1007/BF00375280. N
- [LM] B. C. Low, S. W. McIntosh, *The steady incompressible ideal free-boundary flows of a hydromagnetic star*, arXiv:2607.05299. P (gives the eigenvalue 5.7635 and the same function)
- [Ma1] T. Makino, *On slowly rotating axisymmetric solutions of the Einstein-Euler equations*, J. Math. Phys. 59 (2018) 102502. arXiv:1705.07392. A
- [Ma2] T. Makino, *A remark on the matter-vacuum matching problem for axisymmetric metrics governed by the Einstein-Euler equations*, arXiv:1907.09056. F
- [Ma3] T. Makino, *On the axisymmetric metric generated by a rotating perfect fluid with the vacuum boundary*, Class. Quantum Grav. 38 (2021) 134002. arXiv:2008.13179. P
- [Mae] Y. Maeda, *The quadrupole of slowly rotating perfect-fluid stars with non-increasing density: at second order in the rotation, Q̄ = QM/J² > 1 for all of them, and the sharp bound Q̄ ≥ 1.21928… for those whose sound speed does not exceed the speed of light*, doi:10.5281/zenodo.25532568 (2026). A
- [Mg] G. Magli, *Kerr-Schild gravitational fields in matter and the Kerr-interior problem in general relativity*, J. Math. Phys. 36 (1995) 5877-5896. doi:10.1063/1.531226. A
- [Ky1] E. Kyriakopoulos, *Family of rotating anisotropic fluid solutions which match to Kerr's solution*, Int. J. Mod. Phys. D 22 (2013) 1350051. arXiv:1205.4113. A
- [Mj] F. Z. Majidi, *Another Kerr interior solution*, arXiv:1705.00584. P
- [MMR] J. Martín, A. Molina, E. Ruiz, *Can rigidly rotating polytropes be sources of the Kerr metric?*, Class. Quantum Grav. 25 (2008) 105019. arXiv:0709.1119. P
- [Mo] H. K. Moffatt, *The degree of knottedness of tangled vortex lines*, J. Fluid Mech. 35 (1969) 117. P
- [MR] A. Molina, E. Ruiz, *An approximate global solution of Einstein's equations for a differentially rotating compact body*, Gen. Relativ. Gravit. 49 (2017) 135. arXiv:1702.05908. P
- [MR2] A. Molina, E. Ruiz, *An approximate global solution of Einstein's equations for a rotating two layers star* (2018). arXiv:1806.03904. P
- [MS] M. Mars, J. M. M. Senovilla, *On the construction of global models describing rotating bodies; uniqueness of the exterior gravitational field*, Mod. Phys. Lett. A 13 (1998) 1509-1519. doi:10.1142/S0217732398001583, arXiv:gr-qc/9806094. P
- [MZ] A. D. D. Masa, V. T. Zanchin, *Rotating regular black holes and other compact objects with a Tolman-type potential as a regular interior for the Kerr metric*, Int. J. Mod. Phys. D 33 (2024) 2350102. doi:10.1142/S021827182350102X, arXiv:2204.08113. A
- [Og] G. Oganesian, *Mass formula for a stationary axisymmetric configuration and the physical realization of the Kerr metric*, Phys. Lett. A 209 (1995) 261. arXiv:gr-qc/9505029. P
- [Pa] P. Pani, *I-Love-Q relations for gravastars and the approach to the black-hole limit*, Phys. Rev. D 92 (2015) 124030. arXiv:1506.06050. A
- [PC1] Physics Commons, problem PC-46, <https://openrsi.foundation/openrsi-physics/#commons/p/PC-46>. F
- [PC2] Physics Commons, issue #8853 (account nikkilkuang, 26 December 2026), <https://github.com/OpenRSI-Foundation/physics-commons/issues/8853>. F
- [PC3] Repository `nikkilkuang/physics-commons-solutions`, folder `PC-46`, files `proof.md`, `log.md` and `trace/`, commit 095be54, <https://github.com/nikkilkuang/physics-commons-solutions>. P
- [Pe] D. Persson, *Post-Minkowskian analysis of slowly rotating stars*, thesis, Umeå (2010). A
- [PF] C. L. Pekeris, K. Frankowski, *Matching the Kerr solution on the surface of a rotating perfect fluid*, Gen. Relativ. Gravit. 25 (1993) 603. doi:10.1007/BF00757071. A
- [Po] C. Posada, *Slowly rotating supercompact Schwarzschild stars*, Mon. Not. R. Astron. Soc. 468 (2017) 2128-2139. doi:10.1093/mnras/stx523, arXiv:1612.05290. A
- [Pr] K. H. Prendergast, *The equilibrium of a self-gravitating incompressible fluid sphere with a magnetic field. I*, Astrophys. J. 123 (1956) 498. doi:10.1086/146186. A
- [Ro1] W. Roos, *On the existence of interior solutions in general relativity*, Gen. Relativ. Gravit. 7 (1976) 431. doi:10.1007/BF00766138. A
- [Ro2] W. Roos, *The matter-vacuum matching problem in general relativity: general methods and special cases*, Gen. Relativ. Gravit. 8 (1977) 753-760. doi:10.1007/BF00761785. A
- [RR] M. Rutkowski, A. Rostworowski, *Ultracompact rotating gravastars and the problem of matching with Kerr spacetime*, Phys. Rev. D 104 (2021) 084041. arXiv:2009.12504. A
- [Sch] J. S. Schiffrin, *Stationarity of extremum entropy fluid bodies in general relativity*, Class. Quantum Grav. 32 (2015) 185011. arXiv:1506.00002. P
- [Sp] N. K. Spyrou, *Perfect fluids as possible sources of the Kerr metric*, Gen. Relativ. Gravit. 13 (1981) 771-776. doi:10.1007/BF00758215. N
- [SW1] W. A. Strauss, Y. Wu, *Steady states of rotating stars and galaxies* (2017). arXiv:1703.04067. P
- [SW2] W. A. Strauss, Y. Wu, *Rapidly rotating stars*, Commun. Math. Phys. 368 (2019) 701-721. arXiv:1804.05413. P
- [Th] J. Thrussell, *Free fall around a slowly rotating star*, hexagon:2611.01412 (2026). A
- [Ve] R. Vera, *Influence of general convective motions on the exterior of isolated rotating bodies in equilibrium*, Class. Quantum Grav. 20 (2003) 2785. arXiv:gr-qc/0305108. P
- [Vg] S. Viaggiu, *Interior Kerr solutions with the Newman-Janis algorithm starting with static physically reasonable space-times*, Int. J. Mod. Phys. D 15 (2006) 1441-1453, arXiv:gr-qc/0603036. P
- [Vi] S. Viaggiu, *A new class of anisotropic rotating fluids and some throat-like sources for Kerr metric as examples*, Int. J. Mod. Phys. D 32 (2023) 2350008. doi:10.1142/S0218271823500086, arXiv:2309.15439. A
- [Vo] J. Vorel, *How close can a slowly rotating fluid star come to Kerr?*, doi:10.5281/zenodo.25692242 (2026). A
- [Wa] R. Wavre, *Figures planétaires et problème de Poincaré*, Bull. Soc. Math. France 57 (1929) 222-250. P
- [Wi] R. Wiltshire, P. Messenger, *Slowly rotating, compact fluid sources embedded in Kerr empty space-time*, Gen. Relativ. Gravit. 36 (2004) 1213-1223. doi:10.1023/B:GERG.0000018288.52206.ea, arXiv:gr-qc/0304097. P
- [WN] T. Wolf, G. Neugebauer, *About the non-existence of perfect fluid bodies with the Kerr metric outside*, Class. Quantum Grav. 9 (1992) L37. doi:10.1088/0264-9381/9/3/002. A
- [RB] A. P. Ravi, N. Banerjee, *An exact interior Kerr solution*, arXiv:1705.06496. A
