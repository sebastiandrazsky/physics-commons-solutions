# Report: the Kerr metric has a perfect-fluid source (PC-46)

**A rotating body of perfect fluid can have exactly the Kerr metric outside it, if the fluid also circulates in the planes through its axis. With such a body the registered statement of PC-46 is proved in Lean, and the official checker accepted the proof (level A).**

**Result in one sentence.** For every a/M ≠ 0 and every sufficiently small M/R there is a compact, regular perfect-fluid body with rotation, meridional circulation and the law p = ε − ε_s whose exterior is exactly the Kerr metric.

(M mass, a spin parameter, R radius, p pressure, ε energy density, ε_s > 0 a constant, G = c = 1.) For a = M, extreme Kerr, this is proved in Lean. For the other ratios, abs(a) > M included, the proof is written.

So, outside a large enough radius, the exact field of a rotating black hole is also the field of a weakly gravitating fluid body, and the field there cannot tell the two apart.

**Beyond Kerr** (written proof with one interval computation). Every stationary, axisymmetric vacuum field with reflection symmetry and mass M > 0, whatever its angular momentum and multipole moments, is exactly the exterior of a perfect-fluid body with the same law, for every sufficiently large radius. The series of its Ernst potential on the axis must converge near infinity.

**Previous best.** Roos (1976, read as an abstract) proved that a perfect fluid with a Kerr exterior exists near a suitable boundary surface, not as a whole body. The public log of Physics Commons issue 8853 has the idea of the circulation and formal series that agree with Kerr at every order. It leaves existence open.

**Why it matters.** Whether a fluid body can have the field of a rotating black hole has been asked since Kerr's paper of 1963. As far as our search shows, this is the first exact perfect-fluid body with the exterior of a rotating Kerr metric.

## How to rerun

    cd materials && python3 verify.py && python3 check_second.py
    cd lean && lake exe cache get && lake build && lake env lean Check.lean

The first line tests formulas, in under a minute. The second checks the Lean proof, in about 20 minutes on a free machine. The run of the official checker (756 s here; the outer script of the task package stops after 600 s) is recorded in `check_output.txt`.

## Weakest point

A reader may object that a fluid with circulation is not what was meant. The registered statement leaves room for it: it requires the flow to be tangent to the surface, which would hold automatically if the fluid only rotated. But bodies that only rotate are not covered by the theorem. A steady circulation also needs a fluid without viscosity. Everything beyond a = M rests on written proofs with one common set-up (Sections 2 to 6 of `proof.md`). They have not been refereed by a journal, and no outside expert has read them.

Not proved: anything at the compactness of real stars, existence with a sound speed below that of light, stability, and that every source of Kerr needs a circulation.

## Prior work

Roos 1976; issue 8853; Hicks 1899 and Moffatt 1969 (the leading flow); Vera 2003; Filter and Kleinwächter 2009; Bradley and Fodor 2009; Viaggiu 2010 (anisotropic matter for general exteriors). A search on 28 December 2026 found no earlier solution. Full list: `materials/prior_work.md`.

## In 60 seconds

Spin a ball of fluid and it flattens. With weak gravity it flattens far more than the field of a black hole with the same mass and spin allows. Now let the fluid also flow in a loop, up through the middle and down along the outside, like a smoke ring. That stretches the ball. At the right speed the two effects nearly cancel. The field outside must still match in infinitely many ways, and two free functions of the flow are just enough to adjust them all. The proof shows that these adjustments converge to an exact solution. The body is very large compared with its mass. It is not a model of a real star.
