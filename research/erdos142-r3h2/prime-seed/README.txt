Erdős 142 · the one-coordinate prime seed
Thomas Fredrickson (@thomasfredrickson) with Codex · 28 November 2026

Result on the registry pin

For each k ≥ 3 there is a C ≥ 6 such that, for b = (p+2)^C, every
eligible input of modulus exp(b) ≤ N ≤ exp(b²/512) has a polynomial
patch with gain ξ = 1/2, cost at most b, and score at least exp(−b).
The patch uses only linear coordinates. The proof also works for a
composite interval length. See prime_seed_moderate_moduli in
PrimeRadixBound.lean. Taking k = s+2 gives the requested length for
each s ≥ 2 within this modulus range.

The full prime seed for unbounded N and k ≥ 4 still has an explicit
hypothesis in Lean 4.33.1. ResidualPrimeSeed.lean proves an equivalence
to the remaining case, prime_seed_iff_residual, and connects that case
and positive-rank lifting to the exact R3.H2 patch-source child in
source_of_residual_and_lifting.

How the finite-range patch works

For q ≥ 8 and m ≤ q^d, map n in [0,m) to the d residues of n/q^j modulo
one, for 1 ≤ j ≤ d. For distinct n,n', some coordinate separates them
by at least 1/q modulo the integers. Otherwise successive divisibility
forces q^d to divide n−n'. Partition the torus into 8^d charts and take
one carrying at least 8^(−d) of the positive part of the signed score.
A Lipschitz tent around the selected sample points equals one there and
zero at every other input. Its Lipschitz constant is q. The resulting
patch on all integers has period q^d. See exists_periodic_radix_patch in
RadixPatch.lean.

The fixed-density theorem puts the fraction of nonzero weights below
one half when N exceeds its k-dependent cutoff. Consequently the mean
of max(0,f−3α/2) is at least α/4. Set d = floor(b/8) and q = 2^d.
The inequality log N ≤ b²/512 guarantees N ≤ q^d. Both d+log(2+q)
and the negative logarithm of the retained score fit b. This establishes
the score itself for the original real-valued f.

Average density on arbitrary moduli

For any d,q with q ≥ 8 and d+log(2+q) ≤ b, let R be any union of
residues modulo q^d. If the average of f−(1+ξ)α on R, with zero
outside R and normalized over the full input interval, is at least
8^d exp(−b), there is a patch of cost ≤ b and score ≥ exp(−b).
There is no upper bound on the input modulus. The proof applies the
periodic interpolation theorem to the pushforward of the signed weights.
See prime_patch_of_residue_average in ResidueAverages.lean.

For any fixed T, the residual theorem requires only p > T, modulus
exp(b²/512) < N below the fixed-density cutoff for density exp(−p),
and strict failure of every affordable residue-average test above.
The exponent C and gain ξ must still be uniform in p, N and f.
The construction supplies no general inverse estimate on those inputs.
In particular, enlarging C as a function of p would change the target.

A terminal route and the distinction between the published statements

For every p ≥ 2 it suffices to have one interval length
1 ≤ M ≤ exp((p+2)^B) on which every k-AP-free subset of [0,M)
has density strictly below exp(−p)/2, with B fixed in p. A weighted
prime input of mean α has at least αN support points. Dividing its
representatives into complete length-M blocks gives a block of
density ≥ exp(−p)/2. This proves prime_seed_of_one_scale in
PrimeTerminal.lean. Dahia's fixed-density theorem supplies an M
separately for each p. Its checked statement does not bound M at this
quasipolynomial scale.

The manuscript's Theorem 1.1, formula (1.2), directly yields the full
seed as an on-paper consequence. Choose A from (1.2) for k and a natural
D ≥ A. Take C = 2D+2. Since p ≥ 2 and log(1/α) ≤ p, the seed side
condition gives log N ≥ (p+2)^C ≥ A(2+log(1/α))^A. Translate the support
to [1,N]. Its density is ≥ α, so (1.2) gives a nonconstant progression,
contradicting the premise. ManuscriptThreshold.lean checks the entire
deduction with the quoted interval threshold as its only hypothesis.
The manuscript derives its density bound through an absolute increment,
so using its final theorem this way assumes the published proof.

The pinned Lean model exports an extremal upper bound with saving
exp(−c(log log N)^(1+η)). At N near exp((p+2)^B), that saving is
exp(−O((log p)^(1+η))). It does not supply the exp(−p)/2 threshold in
the one-scale argument. The model's compiled density statement and the
paper's stronger bound must be distinguished when replaying the proof.
Manuscript (1.2)
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/00-introduction.tex#L10-L22
Pinned Lean density statement
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Model.lean#L31-L38

The original counting route

OpenAI's exists_absolute_crt_patch specializes directly to Fin 1. It
uses exists_absolute_crt_window and exists_scored_windowed_crt_patch.
The former obtains a positive global test from a counting contradiction.
Its Fourier-weighted counting theorem uses a niltest upper comparison
to control centered products. Passing to a single coordinate removes
the CRT product but leaves the k slopes on (x,h). The checked localization,
Fourier approximation and window transport in the companion apply after
their respective inputs have been supplied.
Prime patch
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Polynomial/AbsoluteCRTPolynomialPatch.lean#L12-L33
Global score
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Lattices/AbsoluteCRTWindow.lean#L115-L144
Cyclic counting
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Fourier/FourierWeightedCounting.lean#L16-L34
Window conversion
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Lattices/ScoredCRTWindowPatch.lean#L14-L33

Three-term input

PrimeTriples.lean extracts the quantitative Kelley–Meka count for the
one-based representatives where f ≥ α/2. For one absolute C, b = (p+2)^C
and N ≥ exp(2b), this set has at least exp(−b) N² ordered triples
a+c=2b' and strictly more than N such triples. At most N are diagonal.
This proves the entire exact seed at k=3. At the requested longer lengths
it guarantees nonconstant triples in the heavy set and does not guarantee
their extension to the required length.

Replay and credit

With a built checkout of the registry Formal Conjectures revision and
the pinned companion source directory, run

  python3 replay.py /path/to/formal-conjectures /path/to/erdos142-r3h2

The optional --lean argument selects an explicit Lean 4.33.1 executable.
The script checks the Formal Conjectures and Mathlib git revisions and
the eleven companion source hashes, compiles the dependencies and these
modules into an empty temporary directory, then audits the named endpoints.
verification.txt contains the resulting declarations and axiom lists.

OpenAI supplied the polynomial patch formalism and its general proof.
Gabriel Dahia supplied the finite Szemerédi proof. The counting theorem
is due to Zander Kelley and Raghu Meka. The verified three-term input
comes from plby/lean-proofs at 8822f7dd, based on LeanAPAP and AddCombi,
through Thomas Fredrickson's R3.H1 port and @ppleskov's R2 reuse.
Thomas Fredrickson with Codex supplied the registry ports and the
new terminal, periodic interpolation, and prime-seed transfers here.
Frozen companion and dependency sources
https://github.com/thomasfredrickson/open-math-agents/tree/98cdfd89528ce7d548d3daeaa8820a04815d4d98/research/erdos142-r3h2
