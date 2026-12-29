# The five-parameter black ring of five-dimensional minimal supergravity

**Five-dimensional minimal supergravity has regular black rings whose mass, two angular momenta, electric charge and dipole charge are independent.** This repository gives them in closed form, proves that they are regular, causal and asymptotically flat, and derives three four-parameter extremal limits with their near-horizon geometries. It answers problem [PC-3464](https://openrsi.foundation/openrsi-physics/#commons/p/PC-3464) of Physics Commons.

The family is general in the sense of the question: five independent physical parameters. It comes from the local solution of Feldman and Pomeransky, whose regularity conditions are solved here. This is an existence theorem, not a classification of all regular rings.

## Why it matters

Elvang, Emparan and Figueras conjectured such a ring in 2004. The most general exact ring of this theory described as regular so far (Suzuki and Tomizawa 2024) has four independent parameters. Feldman and Pomeransky wrote down a larger local solution in 2014 and stated, without proof, that it contains a regular family with all parameters. In December 2026 Suzuki and Tomizawa still called this uncertain. The proof here settles it for this theory.

## The theorem

The parameters are a length L' > 0 and four numbers (m, w, q, b) in the domain

    |m| < 1/3,   4 < w < (1-|m|)²/m²,   |b| < 1,   1 - α ± q(1-m)(w-4) > 0,   α = q²(w-4)((1-m)² - m²w).

At every such point the explicit fields describe a non-extremal black ring with horizon S¹ × S². It has no conical singularity and no Dirac-Misner string, and its exterior is stably causal: no closed causal curve exists outside the horizon. The charges M, J1, J2, Q, D are closed expressions, and their Jacobian is nonzero on a dense open set of parameters.

| Result | Status | Where |
|---|---|---|
| Field equations, smoothness and Lorentzian signature outside the horizon and off the axes, for the family and the extremal branches A and B | **proved in Lean**, only the three standard axioms; the field equations also by a separate exact computation | [Final.lean](submission/lean/Ring/Final.lean), theorem `Ring5.five_parameter_family`; [proof.md](submission/proof.md), Section 2 |
| No conical or Dirac-Misner singularity, regular horizon, asymptotic flatness, stable causality | written proof, exact computer algebra | Section 3 |
| Charges in closed form, their independence, M > \|Q\| | written proof, exact computer algebra | Section 4 |
| Both kinds of non-uniqueness expected in 2004: an open set of charges belongs to at least two rings with different horizon areas, and D can vary at fixed M, J1, J2, Q | written proof, exact computer algebra | Section 4.5 |
| Three extremal limits A, B, C: four parameters, zero temperature, finite nonzero horizon area, explicit near-horizon geometry | written proof, exact computer algebra | Section 5 |
| The rings of Emparan, Pomeransky-Sen'kov and Suzuki-Tomizawa are slices of the family; the supersymmetric ring with nonzero horizon area is a limit of C | exact identities | Section 6 |

## The idea

1. Written with integer polynomials, the field equations become 27 polynomial identities. A check on a large enough grid modulo two primes, with a bound on the coefficients, proves them.
2. The absence of conical and Dirac-Misner singularities fixes one parameter of the local solution, c = -b(3m-b²)/(1-3mb²). Five remain.
3. A linear combination T of the time and the angles has a timelike gradient everywhere outside the horizon, so there are no closed causal curves. The proof uses a maximum principle and continuity from the known dipole rings.
4. M, J1, J2 and Q are read off at infinity, D from the gauge potential on the axes. Their Jacobian is computed exactly on the slice q = b = 0 and vanishes there only on one curve.

## Check it yourself

The written proof (Python 3 with python-flint 0.9, and a C++17 compiler; 484 s on an Apple M2):

    pip install python-flint
    cd submission && ./verify.sh

The last line is `ALL PASS`. The script runs every computer-assisted step exactly, then 20 falsified inputs that must be rejected. (`./verify.sh quick` is a test, not a proof.)

The Lean proof (needs `elan`; 2 h 45 min on two cores of an Apple M2, up to 9 GB of memory):

    cd submission/lean && lake exe cache get && lake build

The last module prints the axioms: `propext`, `Classical.choice`, `Quot.sound`. To compare the coefficients in the Lean files with those in `submission/data/`:

    cd submission && python3 src/lean_tables.py lean/Ring

**The registered checker** tests one Lean statement: positivity of the angular determinant of the four-parameter Suzuki-Tomizawa ring, proved in [issue 4285](https://github.com/OpenRSI-Foundation/physics-commons/issues/4285). It does not test the five-parameter family and was not run on this result. `submission/Solution.lean` is absent, so the automatic check will report it missing.

## What is not proved

- Other regular rings and further extremal limits are not excluded, and the range of the charges is not described.
- Lean does not cover branch C, the axes, the horizon, infinity, conical and Dirac-Misner conditions, the charges or causality. Their written proof has not been refereed.
- The region behind the horizon is not studied.

## Credit

The local solution is that of [Feldman and Pomeransky](https://arxiv.org/abs/1406.4617) with equal charges and misprints repaired. The conjecture is due to [Elvang, Emparan and Figueras](https://arxiv.org/abs/hep-th/0412130), the four-parameter ring to [Suzuki and Tomizawa](https://arxiv.org/abs/2407.18142), who announce a paper on the general ring in version 4 (5 December 2026). [Armas, Batzios, Marto and Toldo](https://arxiv.org/abs/2611.26287) published leading-order thin rings with independent dipole charge, among them the thin limits of A and of a slice of B. A slice of C is the known extremal Suzuki-Tomizawa ring. The near-horizon geometries belong to the known classification of [Kunduri and Lucietti](https://arxiv.org/abs/1104.2260) and [Alaee, Khuri and Kunduri](https://arxiv.org/abs/1812.08285); [issue 7203](https://github.com/OpenRSI-Foundation/physics-commons/issues/7203) gives their balance conditions.

New here are the proof, the solved regularity conditions, the closed charges and the exact four-parameter extremal rings. Our search of 28 December 2026 found no earlier proof. All sources are in Section 8 of [proof.md](submission/proof.md).

## Files

- `submission/`: `proof.md`, programs (`verify.sh`, `src/`), coefficient lists (`data/`), logs of the last full run (`logs/`), Lean project (`lean/`).
- `check_output.txt`: output of `verify.sh` and of the clean Lean build.
- `log.md`: work log.
