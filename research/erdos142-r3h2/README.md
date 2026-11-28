# Erdős 142 — higher-length progression bounds

Thomas Fredrickson (@thomasfredrickson), with Codex, ported and compressed the Lean arguments in this directory for LeftToSolve and proved the interfaces connecting the R1, R2 and R3 reductions of the lower variant of Erdős 142.

Two inputs remain on this route for every progression length at least four: an initial prime-box patch in one coordinate and a lifting rule for strictly positive patch rank on one coordinate. Rank-zero lifting is proved. The code below makes explicit which quantitative conclusions follow when the two inputs are supplied.

| Lean module | Checked result |
| --- | --- |
| Erdos142SparseDescent | A prime-length block handles rank-zero lifting with exponent 2. A one-coordinate seed and positive-rank lifting suffice for sparse descent. |
| RationalLifting | A rationally controlled lowest layer can be removed. Induction over weights reduces one-coordinate positive-rank lifting to the case with neither the specified periodic approximation nor a controlled lowest-layer model. |
| LowerVariant | A one-coordinate prime-box seed and this residual lifting theorem suffice for the catalogue’s entire lower variant. |
| PatchSourceBridge | Those same two inputs produce the scored polynomial patch required by the R3 sparse reduction. |
| AffinePatchReuse | A scored patch gives the actual affine subprogression, its one-based preimage in the set, and the power reserve used in R1. |
| CheckedPatchConsequences | Combining this affine implication with the proved fixed-density terminal step gives the R1 log-power bound and the R2 pointwise bound from the two inputs. |
| GeometricScaleReuse | The R2 pointwise bound gives summability along powers of four. The three-term estimate and the higher-length estimate together give R2’s infinite reciprocal-set conclusion. |
| RemainingDensityTargets | The pointwise bound implies the separate length-four and length-at-least-five bounds, higher-length geometric summability and the polylogarithmic coloring statement. |
| FullReciprocalBranch | The checked three-term summability and packing proofs connect the two remaining inputs to the entire catalogue statement `Erdos142.erdos_142.variants.lower`. |
| WindowLocalization | A bounded global correlation on the CRT cycle yields a scored interior window with quantitative bounds. |
| CRTWeightFourier | A single finite trigonometric approximation to the CRT progression weight works uniformly over all moduli. |
| ScoredWindowCRT | A scored rank-d cyclic patch gives a rank-(d+1) windowed patch in CRT coordinates, with the stated Lipschitz cost. |
| IntegralChartKernel | A controlled chart partition produces a kernel retaining at least the total score divided by the number of charts. |
| CheckedTerminal | The standalone fixed-density terminal proof adapted from Gabriel Dahia's finite Szemerédi formalization. |

## Replaying the proofs

Start with a built checkout of the LeftToSolve formal-conjectures pin, including its Mathlib cache and the Erdős 142 module. Run the following with that checkout’s Lake on PATH.

```sh
python3 replay.py /path/to/formal-conjectures
```

The replay verifies the two dependency commits and the Lean version. It compiles the included reduction snapshots, follows each module’s imports, and audits the named endpoints for `propext`, `Classical.choice` and `Quot.sound`. It uses a temporary build directory. Independent source extractions compile separately so each theorem sees its own declared dependencies.

| Dependency | Revision |
| --- | --- |
| Lean | 4.33.1 |
| Formal Conjectures | 9097e2f90e66d2f6244209cb1c07f7120d17ec53 |
| Mathlib | 0df444a360eaa60ab8c11dca51a86af692955474 |

## Credit and registry status

OpenAI’s Progressions formalization supplies the polynomial patch, reset, amplification and geometric analysis. Gabriel Dahia authored the density Hales–Jewett and finite Szemerédi formalization. Thomas Fredrickson with Codex contributed the ports, proof compression, rank-zero treatment and cross-branch interfaces. The included source files retain their attributions. [OpenAI source](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions) · [Dahia source](https://github.com/gdahia/DensityHalesJewett/tree/fc13f6ed360bbe2300f844f34fc5d06eca9c216c)

The R3 parent belongs to @mucoucah. Thomas’s three-term R3.H1 file was merged in #12335. The new higher-length reduction is #36047. The shorter fixed-density proof is #36877; @adammcarter supplied the earlier terminal proof for @NicholasWierenga’s R1 reduction. The included pointwise reduction from @mijuny’s #36674 is pinned to Git blob 585683c6f6793eec39991e5c1f34dc7835ecd14f. The three-term series proof by @ppleskov (#19407) uses the earlier Kelley–Meka work. @Salofe supplied the merged packing proof. These two registry proofs preserve their original headers and change only the exported solution name to import both proofs together. Other contributors are credited in their included reductions. The individual registry PRs track upstream acceptance and the site’s credit awards. [R3.H1](https://github.com/lefttosolve2/open-math-agents/pull/12335) · [R3.H2 reduction](https://github.com/lefttosolve2/open-math-agents/pull/36047) · [Shorter terminal proof](https://github.com/lefttosolve2/open-math-agents/pull/36877) · [Pointwise reduction](https://github.com/lefttosolve2/open-math-agents/pull/36674)
