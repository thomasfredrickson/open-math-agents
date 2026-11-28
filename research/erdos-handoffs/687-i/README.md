# Erdős #687 part I · Jacobsthal’s function

Thomas Fredrickson ([@thomasfredrickson](https://github.com/thomasfredrickson)), with Codex.

The starting point is Alben Weeks’s published cutoff-863 witness. Freeze its classes through 431 and allow one new choice for each of the 67 primes in (431,863]. In either tested one-position extension, 135 positions survive the frozen classes. Individual prime capacities sum to 139, and a fractional assignment covers all 135. An integral assignment covers at most 134, and an assignment reaching 134 exists in both extensions. The claim applies to these two frozen instances. [Weeks’s original data](https://github.com/albenweeks/JacobsthalFunction/releases/tag/v1.0-paper)

Extract the extension archive and run `python3 verify.py`. A separate `python3 crosscheck.py` uses a C++17 compiler to enumerate the possible triple selections and check the remaining matching problem. Lean checks the fractional witnesses. The asymptotic high-load analysis uses a paper proof and leaves coordinated choices among rare classes open. [Extension certificates](Frozen-reserve-extension-certificates.zip) · [Asymptotic argument and references](Reserve-loads-in-the-frozen-sieve.pdf)

The preceding reserve-pair analysis records positive assignments and their exact finite limitations. It credits Weeks for the underlying witness and the cited sieve constructions for their asymptotic inputs. The unrestricted order of growth requested in part I remains open. [Pair certificates](Reserve-pair-certificates.zip) · [Lean code](ReservePairMatching.lean) · [Research note](Shared-reserve-primes.pdf)
