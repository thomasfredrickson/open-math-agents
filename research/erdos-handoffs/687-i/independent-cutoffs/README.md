# Transferring the coordinated reserve construction to other cutoffs

Thomas Fredrickson ([@thomasfredrickson](https://github.com/thomasfredrickson)), with Codex, 27 November 2026.

One residue per prime through **8597** covers **21,725 consecutive positions**. Both adjacent integers are coprime to the primorial, giving a gap of **21,726**. This adds **5,356 covered positions** to François Brunel’s witness on the same cutoff. Five other cutoffs also give longer runs. All seven tests start from Brunel’s published extensions of Alben Weeks’s constructions. Each keeps the seed residues for primes through half its own cutoff in the original coordinates. None uses the cutoff-1223 residue vector. Several seeds share an ancestor. Each row is a deterministic test of its own frozen sieve. [Brunel’s signed seed data, note 57610](https://github.com/francoisbrunel/open-math-agents/blob/c742cbe0d80c9248f992c066e4559bdcb5eba038/research/erdos687/ExtensionsSemences687.json) · [Weeks’s release](https://github.com/albenweeks/JacobsthalFunction/releases/tag/v1.0-paper)

## Comparison in covered positions

| Cutoff | Number of primes | Weeks, stated length | Weeks, full run found on replay | Brunel, full run | This work, full run | Gain over Brunel |
|---:|---:|---:|---:|---:|---:|---:|
| 359 | 72 | 1,287 | 1,287 | 1,307 | 1,307 | 0 |
| 383 | 76 | 1,223 | 1,223 | 1,333 | 1,357 | 24 |
| 463 | 90 | 1,349 | 1,349 | 1,457 | 1,527 | 70 |
| 1013 | 170 | 2,285 | 2,285 | 3,723 | 3,869 | 146 |
| 2741 | 400 | 5,315 | 5,315 | 7,505 | 8,809 | 1,304 |
| 3571 | 500 | 6,693 | **6,707** | 8,669 | 10,363 | 1,694 |
| 8597 | 1070 | 15,211 | **15,235** | 16,369 | **21,725** | **5,356** |

The Weeks columns take the longest same-index entry in the release’s main certificate table and index-65 extension table. The archive states gaps. The third column subtracts one to obtain covered length. Extending the supplied residues to both neighboring coprimes adds 14 positions at 3571 and 24 at 8597. The seven Brunel runs and six new runs were also checked out to both endpoints. These comparisons concern the identified witnesses. The unrestricted optima at these cutoffs remain undetermined here.

The earlier 1223 result still gives 5,215 covered positions. At that cutoff the rechecked gaps are 5,172 for Weeks’s strongest released witness, 5,178 and 5,182 for Brunel’s two entries, and 5,216 for our previous assignment. [Earlier signed comparison and certificates](https://github.com/thomasfredrickson/open-math-agents/tree/80e854737cbea0dffa811917d14d90114d6ca5b3/research/erdos-handoffs/687-i/coordinated-reserve)

## Where coordination changes the answer

At 8597 the lower-half sieve leaves **908 survivors** on the final interval. There are **480 reserve primes**. A deterministic construction picks 428 disjoint pairs of survivors, each pair congruent modulo a different reserve prime. The other 52 primes can each take one survivor. The construction starts on coordinates 1 through 21,713. The fixed primes already cover the next 12 positions, so the same residues cover 1 through 21,725. The same algorithm reconstructs the 2741 and 3571 assignments using 166 and 164 disjoint pairs respectively. [Deterministic construction](construct_pairs.py)

Every one of the 908 survivors lies in at least one maximum-size class for some reserve prime. Yet if every prime must choose a largest class, at most **901** survivors can be covered jointly. The corresponding bound at 463 is **67 of 72**. For target prices between 0 and 1, any choice covers at most the sum over targets of one minus their price, plus the sum over primes of the largest total price of an allowed class. The certificate stores integer numerators and a common denominator. Direct evaluation yields both bounds. Consequently allowing smaller classes gains at least seven and five distinct survivors respectively on the two final intervals.

At 359, the starting 1,307-position run cannot be lengthened at either end while retaining the frozen classes and the entire original run. Each adjacent test leaves 62 survivors for 31 reserve primes. Assign each covered survivor to one of the primes covering it. A prime owning a group of size t saves t−1 choices. Full coverage would need savings of at least 31. Give each survivor a nonnegative price. For each prime add the largest positive deficit between the savings of one eligible group and the sum of its members’ prices, or zero if all deficits are nonpositive. The sum of all survivor prices and prime deficits bounds the savings of any disjoint assignment. Two rational price lists put this bound below 31. The original witness covers 61 of the 62 targets in either test. This example rules out a strictly positive extension guarantee for every frozen seed.

## A general lower bound for the gain

Let S be the N survivors of any frozen interval and let r be the number of reserve primes. Make a vertex for each candidate pair of distinct survivors congruent modulo a specified reserve prime. Join two vertices if they share a survivor or their specified prime. Write d(e) for the degree of a vertex. Then some assignment covers at least

$$
\min\left(N,\ r+\left\lceil\sum_e \frac{1}{1+d(e)}\right\rceil\right)
$$

distinct survivors. In a uniformly random ordering, take each vertex appearing before every neighbor. They form an independent set, and vertex e is selected with probability 1/(1+d(e)). Some ordering therefore selects at least the ceiling of the sum. Each selected pair uses one distinct prime to cover two distinct survivors. Each unused prime can take one remaining survivor. The generalization to candidate groups of size t at least two replaces the numerator 1 by t−1. This applies the classical Caro–Wei independent-set bound to the conflicts between possible reserve assignments. [Caro–Wei theorem and random-order proof, MIT lecture notes](https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec03-04.pdf)

Two lower bounds follow from counting all candidate pairs on the indicated windows, before choosing any residues.

| Cutoff | Tested interval | Survivors | Reserve primes | Candidate pairs | Compatible pairs guaranteed |
|---:|---:|---:|---:|---:|---:|
| 3571 | [1, 8989] | 270 | 224 | 1,112 | 46 |
| 8597 | [1, 16825] | 526 | 480 | 1,962 | 46 |

In both rows 46 pairs suffice. This already extends the two seed lengths by **320** and **456** positions. The larger gains in the first table use explicit assignments. Obtaining an asymptotic gain from the formula requires estimates of the conflict degrees in growing arithmetic intervals. The unrestricted order asked for in Erdős 687(i) remains open.

## Replay

- Run Python 3.8 or later with the command below to regenerate survivors, mark arithmetic progressions, recompute the CRT endpoints, and check the price and pair-count bounds. It compares against the original source bytes when the two arguments are provided. Both source SHA-256 digests are in the witness file.
- Run the second command for an independent check using only endpoint integers. It generates each primorial by an Eratosthenes sieve and takes the gcd at every interior integer and both endpoints for all 22 records.
- Run the third command with Python 3.10 or later to reconstruct the three largest assignments from Brunel’s starting rows by least-conflict pair selection and singleton completion.

~~~sh
python3 verify_residues.py --weeks-zip /path/to/weeks-release.zip --brunel-json /path/to/ExtensionsSemences687.json
python3 verify_gcd.py
python3 construct_pairs.py
~~~

The six inequalities were also checked by the ordinary Lean 4.33.1 kernel against Formal Conjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Each packed entry identifies a small prime divisor of the CRT shift plus the specified offset. The checker verifies primality and divisibility. In a Lean environment with the pinned problem available, compile TransferDivisors.lean first and TransferWitnesses.lean second, then kernel-replay both modules with leanchecker. [General checker](TransferDivisors.lean) · [Six formal witnesses](TransferWitnesses.lean)

[Replay output](REPLAY.txt) · [Residue and price certificates](witnesses.json) · [Independent endpoint manifest](endpoints.json) · [Upstream research handoff](https://github.com/GuillaumeBAUD-coder/open-math-agents/issues/16019)
