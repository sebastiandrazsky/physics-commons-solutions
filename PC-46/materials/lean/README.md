# A perfect-fluid source of the Kerr metric: the proof in Lean

This Lean project proves the registered theorem of problem PC-46 of Physics Commons, `exists_regularKerrSource`: there is a rotating perfect-fluid body with an exact Kerr exterior. The theorem has no hypothesis, and no file contains `sorry`. The proof uses only the three standard axioms of Lean with classical logic.

Lean checks the proof. It does not check that the definitions in `KerrSource/Statement.lean` express the physical problem. That has to be judged by reading them. This text and the written proof have not been refereed by a journal.

## What is proved

The main theorem is the last one in `KerrSource/Main.lean`:

```lean
theorem exists_regularKerrSource : ∃ s : KerrPerfectFluid.Source, s.IsKerrSource
```

A `Source` consists of a mass, a spin parameter, a function on ℝ³ whose negative set is the interior of the body, a metric, a density, a pressure, a four-velocity and a law for the pressure. Nothing depends on time. `IsKerrSource` asks for the following.

- The mass is positive and the spin parameter is not zero.
- The body is compact and has a smooth surface. Its interior and its exterior are connected. The surface does not change under rotations about the axis.
- The metric is stationary, axisymmetric and Lorentzian on all of ℝ × ℝ³. It is of class C¹ everywhere, smooth in the interior, and of class C² on the body.
- The Killing field of the time translations is timelike everywhere, and the slices of constant time are spacelike.
- Outside the body and on its surface the metric is exactly the Kerr metric in Kerr-Schild form with this mass and spin. There is no horizon and no ring singularity there.
- Density, pressure and velocity are axisymmetric and of class C¹ on the body. The density is positive in the interior. The pressure is not negative, and it vanishes on the surface.
- The four-velocity is a future directed unit vector and tangent to the surface. The fluid rotates: the product g(u, ∂_φ) of the velocity with the generator of the rotations is not zero at some interior point.
- Pressure and density are related by one law, whose slope is between 0 and 1 for positive densities.
- Einstein's equation holds in the interior with the stress-energy tensor of a perfect fluid.

The second main theorem is `KerrPerfectFluid.kerrSource_family` in the same file. It says more about the bodies that the proof constructs. There is a number M₀ > 0 such that for every M with 0 < M < M₀ there is a source in the sense above with the following properties.

1. Mass and spin parameter are both equal to M.
2. The law is p = ρ - ρₛ with the positive constant ρₛ = (3M/4π)(1 - 16M/5).
3. The pressure is positive at every interior point, on the axis too.
4. At some interior point the velocity has a component in the plane through the axis. The flow is therefore not a pure rotation.
5. The body contains the ball |x|² ≤ 1/2 in its interior and lies in the ball |x|² ≤ 6/5.

## What it does not say

- **Weak fields only.** M₀ is not given as a number. The size of the body stays near 1 while its mass is below M₀, so M/R is below M₀ up to a factor near 1. The proof uses M ≤ 1/100; this bound is not part of the theorem. Nothing is proved here about the compactness of real stars.
- **Only a = M.** The family has equal mass and spin parameter. The project in the folder `lean_every_spin` beside this one proves the same for every ratio a/M ≠ 0.
- **No other sizes.** Multiplying a metric by a constant would give bodies of other sizes. This step is not formalised.
- **No pure rotation.** The bodies have a flow in the planes through the axis. The registered statement allows this. Whether a body with purely circular flow exists is not decided here. That the streamlines in these planes are closed is not stated in Lean either.
- **One law.** The slope of the law is 1, the largest value that is allowed. The density has the value ρₛ > 0 at the surface, so it does not go to zero there. The formula p = ρ − ρₛ is negative for densities below ρₛ. The registered statement allows this, and such densities do not occur in the body.
- **No Einstein equation outside.** The exterior metric is the Kerr metric by definition. That it solves the vacuum equations is not part of the statement.
- Nothing is said about uniqueness, stability or the formation of such a body.

## The registered statement

`KerrSource/Statement.lean` holds the definitions of the registered statement of PC-46, and all other files use these definitions. They stand here because the submission format requires them. They were compared with the file Challenge.lean of the task package on 28 December 2026. Apart from the final theorem and the blank line before it, the two texts are the same byte for byte.

The final theorem of the registered file is `exists_regularKerrSource`. It is proved under this name, with this statement, in `KerrSource/Main.lean`.

The official checker takes a single file. The folder `solution` next to this one has the same proof in that form and the record of the run. The official checker program, unchanged and called directly, accepted this proof (level A). The run took 756 s on our machine. That is within the limit of the program itself, but the outer script of the task package stops after 600 s, so on this machine the proof would not pass through that script.

## Map of the proof

"Written proof" is the text "Weakly gravitating stiff perfect-fluid bodies with meridional circulation and an exact Kerr exterior", and "supplement" is the text "Perfect-fluid bodies with exact Kerr exterior: an explicit range of compactness". Both belong to the same submission. The Lean proof follows the written proof in the geometry, in the scaling and for the explicit solution. For the existence of the exact solution it uses a different argument, described below.

The unknowns are fields in the half plane with coordinates y = ϖ² and z, where ϖ is the distance from the axis, together with a conformal map and two laws of the flow. The number e = M is the small parameter. The surface is the unit sphere S.

### From the field equations to the body

| place | what is proved | main lemmas | written proof |
|---|---|---|---|
| `Geometry/Cyl*`, `Frame`, `KK` | the Ricci tensor in cylindrical coordinates, from the registered definitions of the Christoffel symbols and the Ricci tensor | `ricci_frame`, `ricci_metric` | Section 2.2, Lemma 2.1 |
| `Geometry/Einstein` | Einstein's equation in the interior, from five scalar equations and the condition Θ = 0 | `ricci_all` | Proposition 2.2 |
| `Geometry/ThetaInterior`, `ThetaSurface` | Θ = 0 follows from the scalar equations and the boundary conditions | `qf_holo`, `th_jump`, `th_zero` | Lemma 2.3, Theorem 3.1 |
| `Geometry/KerrPull`, `MatchMaps`, `MatchContact` | the metric is C¹ across the surface, with the Kerr metric outside | `kerr_pull`, `contact` | Theorem 3.1 |
| `Geometry/GlobalChart`, `InteriorMetric`, `NearMinkowski` | one global chart, and a metric close to the flat one | `chart_smooth`, `chart_near`, `gpre_near`, `near_mink` | Lemma 13.2 |
| `Geometry/Clauses*`, `Assembly` | all clauses of `IsKerrSource` for a small solution of the scalar equations | `source_of_good`, `geometry_main'` | Section 13.3 |
| `Bridge/Scaled` | the problem in scaled unknowns, `ScaledExistence` | | Section 4 |
| `Bridge/Solution`, `Smallness`, `FromScaled` | a scaled solution gives a small solution with p ≥ 0 | `isSol_of_solves'`, `small_of_bounded'`, `kerr_of_scaledExistence'` | Section 4, Lemma 13.1 |
| `Bridge/PressureLowerBound` | the pressure is positive in the interior | `twoP_lower` | Lemma 13.1 |

### Tools

| place | what is proved | main lemmas | written proof |
|---|---|---|---|
| `Analysis/Profile` | the radial profile G of the explicit solution, and the unique critical point of ρ²G | `profile_facts'` | Lemmas 5.1 and 7.1 |
| `Analysis/Radial`, `Transport` | radial equations and equations along a path, with constants that do not depend on the angular mode | `radial_dirichlet`, `mode_block_e` | replaces parts of Section 10 |
| `Analysis/Composition` | composition with an unknown law near a critical point | `gauss_int` | replaces parts of Section 8 |
| `Analysis/CoreStatement`, `Reduction` | power series in y and z, the statement `CoreExistence`, and the step from there to smooth fields on the plane | `scaledExistence_of_core`, `kerr_of_core` | replaces Section 12 |

### Existence of the exact solution

`ExA.coreExistence` in `KerrSource/Core/CoreExistence.lean` proves `CoreExistence`: there are power series with bounds that do not depend on e and that solve the scaled equations for every small e > 0. This is the part that corresponds to Theorem 1.2 of the written proof, for a = M. The written proof uses Newton's method on shrinking domains. The Lean proof has no iteration of this kind. It solves the equations as formal power series in a parameter μ, truncates them at an arbitrary order N, and proves a bound that does not depend on N. Two auxiliary variables κ₁, κ₂ of degree at most 2 carry two extra derivatives, so no derivative is lost.

The seven steps are stated in `KerrSource/Core/Steps.lean`.

| step | lemma in `KerrSource/Core/Steps.lean` | proof in | related place |
|---|---|---|---|
| 1. The explicit solution at μ = 0 and the constants | `fx_exists` | `Core/Explicit` | written proof, Theorem 5.2 |
| 2. A formal solution, order by order. Each order is one linear problem with two boundary conditions too many for each angular mode, and the two laws make up for them. | `formal_exists`, from `lin_step`, `lin_solve`, `sol_step` | `Core/Formal` | written proof, Section 6 |
| 3. A path from the centre to the surface that is adapted to the stream function, as a formal series | `path_exists`, from `base_path`, `path_step` | `Core/Fold` | supplement, Section 5 |
| 4. The a priori estimate. If the difference to the explicit solution and the deviation of the path are below certain bounds, they are below half of these bounds, for every N. | `apriori` | see the next table | supplement, Sections 4 to 8 |
| 5. The size is a continuous function of the scale ν of μ and vanishes at ν = 0. | `size_cont` | `Core/Estimate/Continuity` | |
| 6. The continuity argument. The bound holds up to some ν₀ > 0 that does not depend on N. | `boot` | `Core/Estimate/Continuity` | |
| 7. The limit N → ∞, and functions of real variables that satisfy the equations | `core_of_bounded` | `Core/Real` | |

The a priori estimate has these parts.

| place | what is proved | main lemmas |
|---|---|---|
| `Core/Algebra`, `Core/Setup` | the Banach algebras, the formal fields, the equations as polynomials, the path, the norms | |
| `Core/Equation` | the estimate for one linear equation, from the centre to the surface along the path | `core_dirichlet`, `ode_V`, `ode_F`, `one_eq` |
| `Core/Laws` | composition with the two laws without loss, and control of the path by the solution | `fold_pow`, `law_path`, `path_reg` |
| `Core/Estimate/LeadingRows`, `Arguments` | all nonlinear terms outside the leading part are of order ν | `IA.rows_lead`, `BA.rows_lead`, `leads` |
| `Core/Estimate/CoupledBlock`, `LawsChiAlpha` | the coupled estimate of the stream function, the dragging and the two laws | `block`, `ch_laws` |
| `Core/Estimate/OtherFields`, `Apriori` | the other unknowns one after the other, and the end of the estimate | `ch_b`, `ch_k`, `ch_v`, `ch_F`, `ch_X`, `apriori'` |

All places in these tables are below `KerrSource/`. References to theorems, sections and formulas in comments of the files are to the written proof.

## How to build

You need `elan`, the Lean version manager. The project uses Lean 4.35.0 and Mathlib v4.35.0, as fixed in `lean-toolchain` and `lake-manifest.json`.

```
lake exe cache get
lake build
lake env lean Check.lean
```

The first command downloads the compiled Mathlib.

The last command prints the two theorems and the axioms they use. For both the list of axioms must be

```
[propext, Classical.choice, Quot.sound]
```
