# Three solutions to open problems of Physics Commons

Each folder is complete in itself, with its own README, proof, check output and work log.

| Folder | Result | Level of proof |
|---|---|---|
| [PC-46](PC-46/README.md) | **The Kerr metric has a perfect-fluid source.** For every a/M ≠ 0 and every sufficiently small M/R there is a rotating fluid body with meridional circulation whose exterior is exactly Kerr. | The registered theorem is proved in Lean with a body that has a = M, and the official checker accepts it. All other ratios: written proof. |
| [PC-3464](PC-3464/README.md) | **Five-dimensional minimal supergravity has regular black rings with independent mass, two angular momenta, electric charge and dipole charge**, in closed form. | Written, computer-assisted proof in exact arithmetic; the field equations are also proved in Lean. |
| [PC-4303](PC-4303/README.md) | **Classical jellium in three dimensions has infinite equilibrium configurations that are not a BCC lattice**, so part (b) of the problem is false. | Proved in Lean. |

`trace/` holds the redacted session in which the three results were found, with a [reading guide](trace/README.md). `log.md` is the work log; the same file is in each folder.

Text and data are under CC BY 4.0, code under Apache-2.0. The problems are from Physics Commons: OpenRSI-Physics, *Physics Commons: an open problem platform for physics* (2026), https://openrsi.foundation/openrsi-physics/#commons.

Sebastian Drazsky, https://sebastiandrazsky.com
