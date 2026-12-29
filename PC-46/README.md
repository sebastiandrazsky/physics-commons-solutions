# The Kerr metric has a perfect-fluid source

**A rotating body of perfect fluid can have exactly the field of a rotating black hole outside it.** This repository constructs such bodies and proves that they exist. The registered statement of problem [PC-46](https://openrsi.foundation/openrsi-physics/#commons/p/PC-46) of Physics Commons is proved in Lean, and its official checker accepts the proof:

    {"valid": true, "level": "A", "milestone": "L4", "score": 1, "message": "accepted 1/1: ['exists_regularKerrSource']; time all:756s"}

The question goes back to Kerr's paper of 1963. As far as our search shows, this is the first exact perfect-fluid body with the exterior of a rotating Kerr metric. [Makino's paper of 2021](https://arxiv.org/abs/1907.09056) still describes the problem as open.

## The theorem

For every a/M ≠ 0 and every sufficiently small M/R there is a body of perfect fluid whose exterior is exactly the Kerr metric with mass M and spin parameter a. This is proved in Lean. The range abs(a) > M is included: there the vacuum Kerr metric has a naked singularity, and here a regular fluid body takes its place.

- The body is compact, a ball in the topological sense, and regular everywhere. The metric is C¹ across the surface, so there is no surface layer. There is no horizon, no ergoregion and no singularity.
- The law is p = ε − ε_s with a constant ε_s > 0. The pressure p is positive inside and zero on the surface. Since 0 ≤ p < ε, the weak, strong and dominant energy conditions hold in the whole body.
- The fluid rotates about the axis, with angular momentum J = aM, and it also circulates in the planes through the axis, like a smoke ring.

(R is the radius of the body, ε the energy density, G = c = 1. How small M/R must be depends on a/M.)

**Is the circulation a loophole?** No. The registered statement requires the flow to be tangent to the surface. If the fluid only rotated, that would hold automatically, so the condition has content only because flow in the planes through the axis is allowed. In these bodies the circulation cancels the excess flattening by rotation. Whether every perfect-fluid source of Kerr needs a circulation is open, and bodies that only rotate are not covered by the theorem.

| Result | Status | Where |
|---|---|---|
| The registered statement of PC-46 | **proved in Lean**, only the three standard axioms, accepted by the official checker | [submission/Solution.lean](submission/Solution.lean) |
| Kerr sources for **every a/M ≠ 0**, for every mass below some M₀ > 0 that depends on a/M (radius about 1), with p > 0 at every interior point | **proved in Lean**, same axioms: `kerrSource_every_spin` and `kerrSource_every_spin_clauses`. Also a written proof, whose hardest step is proved twice, by different methods | [materials/lean_every_spin](materials/lean_every_spin/README.md), [proof.md](materials/proof.md), [second_proof.md](materials/second_proof.md) |
| **Every** stationary, axisymmetric, reflection-symmetric vacuum field with M > 0, whatever its angular momentum and multipole moments, is the exact exterior of a perfect-fluid body with the same law, for every sufficiently large radius. The series of its Ernst potential on the axis must converge near infinity. | written proof with one interval computation | [every_exterior.md](materials/general/every_exterior.md), [general.md](materials/general/general.md) |
| Without circulation: in two classes of weakly gravitating bodies with circular flow, rigid or differential, no body has a Kerr exterior of given a/M ≠ 0 if M/R is small enough | written proof | [converse.md](materials/converse/converse.md) |
| Explicit numbers: M/R up to about 10⁻¹⁶ is small enough for a = M, and 10⁻¹⁰⁰ for 1/2 ≤ abs(a/M) ≤ 1 | written proof with computer assistance | [sharper_range.md](materials/explicit/sharper/sharper_range.md), [explicit.md](materials/explicit/explicit.md) |
| Bodies with a/M = 0.3 and positive pressure up to M/R = 0.30, and with lower accuracy 0.32, which covers neutron-star compactness; bodies with other exteriors | computed, not proved | [range.md](materials/range/range.md), [numerics](materials/general/numerics/README.md) |

So, outside a large enough radius, the exact field of a rotating black hole is also the field of a weakly gravitating fluid body, and the field there cannot tell the two apart. More generally, no reflection-symmetric set of multipole moments with M > 0 and a convergent axis series excludes a perfect-fluid source.

The fourth row covers, for example, the Tomimatsu-Sato field with δ = 2, the static Zipoy-Voorhees and Curzon fields, and every stationary q-metric with M > 0. By this proof the question of problem PC-3470, whether the stationary q-metric has a regular rotating perfect-fluid source, has the answer yes, with a circulating flow. The flow is smooth if J ≠ 0 and −M M₂/J² < 3.508, where M₂ is the mass quadrupole (Kerr has the value 1). In general it has two cells, and the velocity is Lipschitz continuous between them.

## Why it works

1. Rotation flattens a body. In weak gravity the quadrupole moment of a slowly rotating body is then far larger than that of Kerr with the same mass and spin, by a factor of order R/M (25R/8M for a uniform body in rigid rotation).
2. A circulation in the planes through the axis stretches the body. At the right speed the two effects cancel at leading order.
3. The stream function and the frame dragging obey second-order elliptic equations, which take one boundary condition each. An exact Kerr exterior prescribes two for each, so there are two conditions too many in every angular mode. The flow has two free functions of one variable, and they supply exactly two coefficients per mode. In the linearised problem each 2×2 block is invertible.
4. Together the modes lose derivatives. The written proof regains them on a complex domain that moves with the flow, where Newton's method converges. The Lean proof is different: it solves the equations as power series in √M and bounds them at every order.

## Check it yourself

The two Lean projects (need `elan`; about 20 to 30 minutes each on a free machine):

    cd materials/lean && lake exe cache get && lake build && lake env lean Check.lean
    cd ../lean_every_spin && lake exe cache get && lake build && lake env lean Check.lean

The first line is the registered statement (a = M), the second every a/M ≠ 0. `Check.lean` prints the theorems and their axioms: `propext`, `Classical.choice`, `Quot.sound`. The formulas of the written proofs (Python 3 with mpmath, sympy, numpy, scipy, python-flint; about a minute in all):

    cd materials && python3 verify.py && python3 check_second.py
    (cd converse && python3 check.py); (cd explicit && python3 check.py); (cd general && python3 verify_general.py)
    (cd explicit/sharper && python3 range_check.py start9.json R0=3e10 nu=1e-8 c0=2.5e-7)

The programs in `explicit/` evaluate inequalities that the explicit bounds use. `general/every_exterior/dets.cpp`, which these commands do not run, evaluates by interval arithmetic a few signs that the theorem on general exteriors uses. The other programs are tests and prove nothing by themselves.

**The run of the official checker.** `check.py` was unchanged and had its default limits. The run took 756 s and up to 12 GB of memory on an Apple M2 (Linux virtual machine, aarch64). A second run on the same computer, with other programs using much of the memory, was also accepted and took 1248 s. The outer script of the task package stops after 600 s, so a slower machine or a cold start needs a longer limit. Three altered copies were rejected: one with `sorry` by the axiom check, and two with a changed lemma or a changed Einstein equation because the proof no longer compiles. In a separate small example a changed statement was rejected too. The record is in [check_output.txt](check_output.txt) and [materials/solution](materials/solution/README.md). Two further kernels, nanoda and con-ron, accepted the readable project for a = M ([record](materials/lean/kernels.txt)), and nanoda accepted the one for every a/M ≠ 0 ([record](materials/lean_every_spin/kernels.txt)).

## What is not proved

- The rows marked only "written proof" have not been refereed by a journal, and no outside expert has read them yet. Those on Kerr and on other exteriors share one set-up (Sections 2 to 6 of `proof.md`).
- The proofs hold for weak gravity. The bodies at the compactness of neutron stars are computed without error bounds.
- The sound speed equals the speed of light, and the density jumps at the surface. The circulation can be steady because a perfect fluid has no viscosity; a stationary star of viscous, heat-conducting fluid has purely circular flow. These are exact solutions for a perfect fluid, as the problem asks, not models of real stars.
- That the two classes without circulation contain rotating bodies is expected, not proved.
- Open: a lower sound speed, bodies without circulation outside the two classes, exteriors without reflection symmetry, stability.

## Credit

The public log of [issue 8853](https://github.com/OpenRSI-Foundation/physics-commons/issues/8853) had the idea of meridional circulation, the vortex used here as leading flow, and formal series that agree with Kerr at every order, for p = ε − ε_s and other laws. It leaves open whether an exact body exists. No independence from that log is claimed. New here are the exact bodies, which means a proof of convergence, the proof in Lean, the general exteriors, the two classes without circulation, and the explicit numbers.

The leading flow is a classical vortex (Hicks 1899, Moffatt 1969). [Roos 1976](https://doi.org/10.1007/BF00766138), read as an abstract, has perfect-fluid layers below a surface in Kerr. Known sources of Kerr made of anisotropic matter or thin discs, and everything else that was searched, are in [prior_work.md](materials/prior_work.md).

## Files

- `submission/Solution.lean`: the proof as one file, as the official checker wants it. The definitions at its top are those of the registered statement, which the format requires.
- `materials/`: the written proofs, the readable Lean project, all programs with their outputs, and the record of the checker run.
- `check_output.txt`: output of the official checker, with controls and the axioms.
- `log.md`: work log. The redacted session is in [trace](../trace/README.md) at the top of the repository. `REPORT.md`: one page for physicists.

Physics Commons: OpenRSI-Physics, *Physics Commons: an open problem platform for physics* (2026), https://openrsi.foundation/openrsi-physics/#commons.
