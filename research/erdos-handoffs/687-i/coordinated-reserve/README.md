# Coordinating the reserve classes in Erdős 687(i)

Thomas Fredrickson ([@thomasfredrickson](https://github.com/thomasfredrickson)), with Codex, 27 November 2026.

**One residue per prime through 1223 covers 5,215 consecutive positions.** The two neighboring integers are coprime to the product of the first 200 primes and are 5,216 apart. This improves the preceding project witness by 14 positions. The result is a finite lower bound for the unrestricted function Y. Its order of growth in part I remains open.

## Exact comparison at 200 primes

| Checked source | Covered positions | Gap between coprime endpoints |
| --- | ---: | ---: |
| Alben Weeks, strongest of the eight released H200LowerBound files | 5,171 | 5,172 |
| François Brunel, public note 53954 | 5,177 | 5,178 |
| François Brunel, public note 59935 | 5,181 | 5,182 |
| Earlier Fredrickson/Codex witness, seeded by Weeks | 5,201 | 5,202 |
| This coordinated assignment | **5,215** | **5,216** |

The verifier checks every interior gcd and both endpoints for all eight of Weeks’s certificates and their reflections. It rebuilds Brunel’s two CRT shifts from the 200 residues and tests every position using both residues and gcds. The release asset’s SHA-256 and both pinned file hashes are in [the comparison data](source-comparisons.json). [Weeks’s release](https://github.com/albenweeks/JacobsthalFunction/releases/tag/v1.0-paper) · [Brunel’s 5,177 certificate](https://github.com/francoisbrunel/open-math-agents/blob/72fcdbe5c6dec1df8d90b4da055c442ee82ac1b5/research/erdos687/Temoin1223.json) · [Brunel’s 5,181 certificate](https://github.com/francoisbrunel/open-math-agents/blob/45a0533269270cc88b8ed617576616b8db1675b6/research/erdos687/Couverture1223_5181.json)

## Coordination across three cutoffs

The tests fix the classes through half the cutoff and add a surviving position on either side of a previously verified interval. Each pair of numbers gives the right and left optima.

| Cutoff | Survivors | Best using largest classes only | Best with every class allowed |
| ---: | ---: | ---: | ---: |
| 541 | 86 | 83 / 84 | 85 / 85 |
| 863 | 135 | 133 / 133 | 134 / 134 |
| 1223 | 184 | 182 / 182 | 184 / 184 |

At 863 the maximum loads sum to 139. Choosing them all wastes at least six hits on repetition. Sacrificing two incidences makes 134 distinct hits attainable. At 1223, each of two 184-position survivor sets has a partition into five singletons, 73 pairs and 11 triples. A further right extension partitions 185 survivors into four singletons, 74 pairs and 11 triples. All 89 reserve primes are used. The first-stage classes through 611 remain fixed in the original coordinates.

## The growing-cutoff question

For the frozen September sieve let r count the reserve primes and K be the number of surviving prime targets divided by r. When K grows, each surviving target lies in at most O(r/(log x)ᴬ) reserve classes hitting at least a fixed positive fraction of K targets, for every fixed A. Thus even optimized assignments restricted to classes through a common list of polynomially many prime survivors in log x cover a vanishing fraction. The proof is uniform over the frozen band choices.

The [research note](Coordinating-rare-reserve-classes.pdf) gives the sieve argument, a bound for independent rounding, a sufficient degree condition for completion, and a growing affine-plane example explaining why one-point intersections and fractional degree one alone cannot guarantee an integral cover. Whether arbitrary coordinated classes complete the frozen interval remains open. [September construction, §3](https://cdn.openai.com/pdf/51126fac-1b68-4128-9666-c908bcc16033/long_gaps.pdf#page=3)

## Reproduce the results

- Run [verify_gap_5216.py](verify_gap_5216.py) with stock Python 3.8 or later for the strongest finite bound. No data files are needed.
- Run [verify_source_comparisons.py](verify_source_comparisons.py) beside the comparison JSON. To check downloaded originals, pass --weeks-zip PATH and --peer-dir DIRECTORY containing the two files linked above.
- Unzip [the certificate archive](Coordinated-reserve-certificates.zip) and run python3 verify_overlap.py. It regenerates the sets and cells, checks integer upper bounds and lower witnesses, and checks the extended CRT runs. It requires no optimizer.
- [CoordinatedGap1223.lean](CoordinatedGap1223.lean) proves 5215 ≤ Erdos687.Y 1223 and checks the adjacent coprime endpoints. The archive includes its dependency and the cutoff-863 witness module. The proofs were kernel-replayed with Lean 4.33.1 and Formal Conjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53. The asymptotic estimates are paper proofs.

[Earlier signed research handoff](https://github.com/thomasfredrickson/open-math-agents/tree/98385ea40aab26503be6b5a220af0b1e60b5004f/research/erdos-handoffs/687-i) · [Upstream research issue](https://github.com/GuillaumeBAUD-coder/open-math-agents/issues/16019)
