# Classical jellium has equilibrium configurations that are not BCC

**Part (b) of problem [PC-4303](https://openrsi.foundation/openrsi-physics/#commons/p/PC-4303) is false: three-dimensional classical jellium has infinite equilibrium configurations that are not a body-centred cubic (BCC) lattice.** For every integer N there is one that is not a crystal with at most N charges per cell. The theorem is fully proved in Lean.

Part (a), whether BCC has the lowest energy per unit volume, stays open.

## The question

Jellium is a set of equal point charges that repel each other with 1/r, in a uniform background of opposite charge. It is the standard model of a Wigner crystal. In an infinite equilibrium configuration any two charges are at least a fixed distance apart, the potential solves the Poisson equation with the background on all of R³, and no change in any bounded region lowers the energy at a fixed chemical potential. [Lewin](https://arxiv.org/abs/2202.09240) conjectured in 2022 (Conjecture 38) that these configurations are exactly the optimal lattices. PC-4303(b) asks for a proof that each of them is a rotated and shifted BCC lattice.

**Why it matters.** No change in a bounded region, however large, lowers the energy of these configurations, and still they are not BCC. So a theorem that singles out the BCC crystal needs a further hypothesis. The result is not evidence against Wigner crystallization.

## The theorem

There are constants δ > 0, R, C and K such that for every N there is an infinite equilibrium configuration X with potential Φ for which:

- Two charges are at least δ apart, and every point of space has a charge within distance R. The proof gives δ = 1/7 and R = 303/2.
- The density is one: the number of charges in a ball of radius r ≥ 1 differs from 4πr³/3 by at most Kr².
- The integral of |Φ| over any unit ball is at most C. This fixes Φ up to a constant.
- X is not a crystal with at most N charges per cell. N = 1 excludes BCC and every other Bravais lattice.

The first three items exclude degenerate solutions: large holes, another density, or an outer potential that grows at infinity.

| Result | Status | Where |
|---|---|---|
| The theorem above | **proved in Lean**, only the three standard axioms, accepted by five proof checkers | [statement](submission/lean/Jellium/FinalDefs.lean), [proof](submission/lean/Jellium/Final.lean) |
| Part (b) as worded in the problem, with Lewin's inequality (82) written out, is false; this definition is equivalent to the one in the theorem | **proved in Lean** | [LewinMain.lean](submission/lean/Jellium/LewinMain.lean), `not_partB`, `isLewinEquilibrium_iff` |
| It stays false if the first three items are added to the definition | **proved in Lean** | [Final.lean](submission/lean/Jellium/Final.lean), `not_every_equilibrium_isBCCLattice` |
| The same theorem as a text, with prior work | written proof | [proof.md](submission/proof.md) |
| Bravais lattices only, with better constants (δ = 1/5, R = 6) | second written proof | [second_proof.md](submission/second_proof.md) |
| Numbers in two remarks (Sections 1.4 and 10.3) | computed, not used in the proof | [remarks.py](materials/numerics/remarks.py), [output](materials/numerics/remarks.out) |

## Why it works

1. Put charges on a 3-sphere of radius n in R⁴ and take a set of least energy at a fixed chemical potential. The charges neither cluster nor leave large holes, uniformly in n.
2. Seen from any chosen charge, these sets converge along a subsequence to an infinite equilibrium configuration of flat space as n grows.
3. A finite set on a 3-sphere cannot look like a crystal around each of its points. Otherwise the local pictures would fit together into one map to flat space, because the 3-sphere is simply connected. In the image every point would have a neighbour further to the right, which a finite set does not allow.
4. So each of these sets has a charge around which it does not look like a crystal with at most N charges per cell. X is the limit seen from these charges.

## Check it yourself

The Lean proof (needs `elan`; about 10 minutes on a laptop with 8 cores, after the download of Mathlib):

    cd submission/lean && lake exe cache get && lake build && lake env lean Jellium/FinalCheck.lean

The last command prints the statement and its axioms: `propext`, `Classical.choice`, `Quot.sound`. To judge the statement, read three files with 392 lines in all: `Defs.lean`, `StrongDefs.lean` and `FinalDefs.lean` in `submission/lean/Jellium`.

Five proof checkers (nanoda, lean4lean, leanchecker, con-ron, con-leche) accept the exported proof and reject it when it is attached to a slightly stronger statement. See [check_output.txt](check_output.txt).

The numbers in the remarks (Python 3 with numpy and scipy, less than a minute):

    python3 materials/numerics/remarks.py sphere line

## What is not proved

- Part (a), and the energy per unit volume of X.
- What X looks like. There is one configuration for each N, not a single one for all N, and it may be periodic with more than N charges per cell.
- Realistic constants. R and K are far from optimal.
- The narrower reading of Conjecture 38, about limits of minimizers in containers only, stays open. X is a limit of minimizers on spheres. After issue 6227 the maintainers declined to restrict part (b) to typical bulk limits.
- PC-4303 has no checking program and no registered Lean theorem, so the formal statement is ours. Sections 1, 10.1 and 12 of `proof.md` compare it with the problem and with Lewin's text.
- The written proofs have not been refereed. The Lean proof does not depend on them.

## Credit

New here, as far as searches up to 28 December 2026 show, are the theorem and the obstruction argument on the 3-sphere. The strategy, a local limit at a forced defect, is not new. [Zhang](https://doi.org/10.5281/zenodo.24830703) uses it for a finite-range model on the 2-sphere, and [Millot and Pisante](https://arxiv.org/abs/0804.0128) for the Ginzburg-Landau functional. The challenge in [issue 6227](https://github.com/OpenRSI-Foundation/physics-commons/issues/6227) led to the whole-space wording of part (b) answered here, and notes, as a heuristic, that a two-lobed container might hold a grain boundary. [Issue 9247](https://github.com/OpenRSI-Foundation/physics-commons/issues/9247) shows that certain minimizers on finite cubic tori are not slightly strained BCC lattices. Section 11 of `proof.md` has the full discussion.

## Files

- `submission/`: the two written proofs and the Lean project. `materials/`: the program for the remarks.
- `check_output.txt`: build, axioms, proof checkers and negative controls. `log.md`: work log of the whole project, which covers several problems.

Physics Commons: OpenRSI-Physics, *Physics Commons: an open problem platform for physics* (2026), https://openrsi.foundation/openrsi-physics/#commons.
