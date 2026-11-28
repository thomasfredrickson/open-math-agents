# Passing prescribed colorings through the two-table Ramsey construction

Thomas Fredrickson ([@thomasfredrickson](https://github.com/thomasfredrickson)), with Codex. This follow-up concerns Erdős problem 77. It gives conditions for preserving specified inputs, an obstruction at full extremal sizes for independent random directions, and exact finite checks. [Previous signed two-table construction](https://github.com/thomasfredrickson/open-math-agents/tree/271bef1000a01b15a7bf1d9893baec2f744ee402/research/erdos-handoffs/77/two-tables) · [Upstream research handoff](https://github.com/GuillaumeBAUD-coder/open-math-agents/issues/16019)

## What passes and what fails

Let $M_q=R(q+1,q+1)-1$. A coloring has *cap* $q$ if both its red and blue cliques have at most $q$ vertices. Take a prescribed coloring $H$ on $h$ labels, and a coloring $G$ on $m$ columns. Each column induces $H$, and each set of copies of a single label induces $G$. Choose tournaments $U$ on the columns and $V$ on the labels. For $i\ne j$ and $x\ne y$, color the edge between $(i,x)$ and $(j,y)$ red exactly when the directions from $i$ to $j$ and from $x$ to $y$ agree. The direction between a pair of columns selects one of two opposite label tables.

- **An entire prescribed input can pass.** Every cap-$q$ coloring on at most $2^{2q/3}$ labels admits $\lfloor2^{q/8}\rfloor$ full copies at output cap $3q$, for large $q$. At the tighter cap $2q$, a computable condition on the number of cliques through each vertex permits an entire input of classical random-graph order and loses only $O(\log q)$ bits against the square of that benchmark.
- **Independent random directions fail on full extremal inputs.** Put $k=p+q+1$. A red clique with all row and label coordinates distinct appears with high probability once the expected number of such matches tends to infinity. When both dimensions are exponential in $q$, the threshold area up to a fixed relative error is $(k/e)2^{(k-1)/2}$. The product $M_pM_q$ exceeds it for every sufficiently large $q\le p\le2q$. The forbidden clique uses no edge prescribed by either input.
- **Directly encoding a copy of the same input on both axes also fails.** Any two linear orders used to turn the same coloring into the two tournaments force a monochromatic transversal of size at least $\lceil\sqrt n\rceil$ on $n$ common vertices. At cap $O(\log n)$, even allowing a vanishing fraction of orientation edits cannot rescue this encoding.
- **Exact extremal examples.** Two copies of $C_5$ pass at cap 4 on all $5\cdot5=25$ vertices. Exactly 160 of the $2^{20}$ labeled tournament pairs succeed. For the next unequal pair, with $C_5$ and Paley(17) prescribed and cap 5, 840 of 1,024 labeled column tournaments are impossible for **every** label tournament. Eight symmetry classes remain undecided here.

All logarithms below are base two. The asymptotic claims have written proofs. The finite witness has a Lean kernel proof, and the finite exclusions have independent executable checks.

## 1. Keeping all the edges of a given input

We use the forest estimate from the previous handoff. Represent a set of grid cells by its incidence graph on occupied columns and labels, with one edge per cell. A monochromatic set must be a forest. For $k$ cells, $r$ columns, $s$ labels and $d=r+s-k$ components, write

$$
D=\binom r2+\binom s2-\binom d2.
$$

With all four objects $H,G,U,V$ sampled independently with fair edge bits, a fixed forest is monochromatic in a prescribed color with probability at most $2^{-D}$. In the proof, exposing a new label costs one bit per old label, and exposing a new column costs one per old column. Starting a new component costs one bit per old coordinate less one per old component. [Forest and exposure proof, pp. 2–3](https://github.com/thomasfredrickson/open-math-agents/blob/271bef1000a01b15a7bf1d9893baec2f744ee402/research/erdos-handoffs/77/two-tables/Ramsey-two-tables.pdf)

### Uniform transfer without a clique-count hypothesis

Fix $H$ of cap $q$ and sample $G,U,V$. In a forest, each label pair queried inside one column is distinct from those in every other column. Repetition would create a four-cycle. If its column degrees are $a_i$, the fixed support therefore has target-color probability at most $2^{-D+\sum_i\binom{a_i}{2}}$. Indeed, sampling $H$ afresh contributes exactly the independent factor $2^{-\sum_i\binom{a_i}{2}}$ to the remaining constraints. A possible support has $a_i\le q$. Consequently

$$
\sum_i\binom{a_i}{2}\le \frac q2\sum_i(a_i-1)=\frac q2(k-r).
$$

Put $k=3q+1$, $m=\lfloor2^{q/8}\rfloor$ and $h\le2^{2q/3}$. The exponent saved after paying for all choices of occupied coordinates is

$$
E=D-ar-bs-qk/2,\qquad a=-3q/8,\quad b=2q/3.
$$

Using $r+s=k+d$, expand

$$
4E=k^2+2kd-d^2-2k-2(a+b)(k+d)+(r-s-a+b)^2-(a-b)^2-2qk.
$$

Drop the square. The remaining quadratic is concave in $d\in[0,k]$. At $0$ and $k$, after division by $q^2$, its limits are respectively $95/576$ and $4271/576$. Thus $E\ge q^2/32$ eventually. For each of at most $k^2$ types $(r,s)$ the remaining support-count factor is at most $\binom{rs}{k}\le(ek)^k$. A union bound over both colors tends to zero. The random $G$ also has cap at most $2q$ with high probability by the elementary first moment. This proves the first transfer statement, including for an entire extremal $H$ whenever $M_q\le 2^{2q/3}$.

### A checkable equal-scale transfer condition

For a coloring $F$ on $n$ vertices and a color $c$, count the ordered extensions of a fixed first vertex $v$ to a $c$-clique of order $t$. Let $L_F\ge1$ be any number for which this count is at most

$$
L_F^{t-1}n^{t-1}2^{-\binom t2}
$$

for every $v,c$ and $2\le t\le q$. For larger $t$, a cap-$q$ input has zero extensions. The condition uses only the prescribed coloring.

Here is why the factor suffices. In each tree of a fixed incidence forest, root at a label, and assign labels down the tree. When reaching a column with $a_i$ neighboring labels, one is already assigned. Fill its other $a_i-1$ positions by rooted extensions. Ignoring collisions between different branches only increases the bound. The number of admissible assignments on the label side is at most

$$
h^s L_H^{s-d}2^{-\sum_i\binom{a_i}{2}}.
$$

This follows from $\sum_i(a_i-1)=k-r=s-d$. The row side has the analogous bound $m^r L_G^{r-d}2^{-\sum_x\binom{b_x}{2}}$ when $G$ is also prescribed. If $G$ is sampled fairly, averaging gives that bound with its factor $L_G$ replaced by 1. The two powers of 2 are exactly the factors for the two axes when sampled independently, since a forest repeats no within-axis pair. The remaining tournament probability depends only on the incidence pattern, by exchangeability. Counting labeled patterns on $[r]\times[s]$ and dividing out their $r!s!$ enumerations bounds the expected number of bad $k$-sets by

$$
2\sum_{r,s}\frac{\binom{rs}{k}}{r!s!}\,m^r h^s L_G^{r-d}L_H^{s-d}2^{-D}.
$$

Sum over possible forests only, or use all $1\le r,s\le k$ with $1\le d=r+s-k\le\min(r,s)$ and $rs\ge k$. A value below one certifies existence for the given inputs.

For example, let $k=2q+1$, $\log h=q/2+O(\log q)$ and $L=q^{O(1)}$ bound the rooted factors being used. Keep the entire $H$ and take

$$
m=\left\lfloor\frac{2^q}{256^2 L^2h}\right\rfloor.
$$

One may prescribe any cap-$q$ coloring $G$ of this size meeting the same test, or sample $G$ fairly. In the latter case $G$ has cap $q$ with high probability if, in addition, $m\le q2^{q/2}/256$; the output-cap estimate itself needs no such extra condition. For the estimate write $256hL=2^{q/2+\gamma}$, so $256mL\le2^{q/2-\gamma}$ and $\gamma=O(\log q)$. The two identities and estimates needed in the sum are

$$
4[D-q(r+s)/2]=(d-1)(k-d)+(r-s)^2,\qquad \frac{\binom{rs}{k}}{r!s!}\le 81^k k^{-d}.
$$

The latter follows from $\binom{rs}{k}\le(ek)^k$ and $r!s!\ge(k/(2e))^{r+s}$. Completing the square gives $\gamma(s-r)-(r-s)^2/4\le\gamma^2$. The entire sum is at most $2k^2(81/256)^k2^{\gamma^2}=o(1)$. Before any further restriction of the column set, the total log order is $q-2\log L-16+o(1)$. If a sampled column coloring must itself have cap $q$, clipping $m$ to the extra bound above costs at most $O(\log q)$ additional bits in this regime. Whether arbitrary extremal inputs meet the size and rooted-count hypotheses remains open here. The verifier finds $L_F=1$ works for both $C_5$ and Paley(17).

## 2. A sharp random obstruction independent of the prescribed colors

Choose independent fair tournaments on $m$ rows and $h$ labels. Let $X$ count red $k$-cell transversals, one cell per occupied coordinate. Each corresponds to a size-$k$ partial injection $f$ from rows to labels, on which the tournaments agree. With $(n)_t=n(n-1)\cdots(n-t+1)$,

$$
\mu=\mathbb EX=\frac{(m)_k(h)_k}{k!}\,2^{-\binom k2}.
$$

**Threshold.** Suppose $k\to\infty$ and $m,h\ge2k$. If $\mu\to0$, then $\Pr(X>0)\to0$. If $\mu\to\infty$, then $\Pr(X>0)\to1$. When $\min(m,h)\gg k^2$, the two conclusions apply respectively below $(1-\eta)(k/e)2^{(k-1)/2}$ and above $(1+\eta)(k/e)2^{(k-1)/2}$ in the area $mh$, for each fixed $0<\eta<1$. Below this threshold, other types of monochromatic sets can still obstruct the full grid.

**Proof.** The first assertion is Markov's inequality. For the second, fix two matches $f,g$. Represent each edge agreement as an equation between a row-pair bit and a label-pair bit, with a sign fixed by the ordering of its endpoints. Each match contributes a matching on these *pair variables*. Their union consists of paths and alternating cycles, allowing a pair of parallel edges. On a path the equations have full rank. Each cycle saves at most one equation; inconsistent signs give joint probability zero.

Let $T=g^{-1}\circ f$ where defined on row vertices. A pair of row vertices lies on an alternating cycle exactly when its unordered pair returns to itself under an iterate of $T$. In that case both endpoints are periodic, even if they first return in exchanged order. On the set $S$ of periodic vertices, $T$ is a permutation $\pi$. The alternating cycles correspond exactly to the $o_2(\pi)$ orbits of $\pi$ on the unordered pairs of $S$. The ratio of the joint probability to the product of the two marginal probabilities is at most $2^{o_2(\pi)}$. If $|S|<2$, the ratio is one.

For $t=|S|\ge2$, choose $S$ from the $k$ vertices of $f$. Prescribing $\pi$ fixes $g$ on $S$ with a specified image and bijection. A uniform $k$-match has this restriction with probability $(k)_t/[(m)_t(h)_t]$. Dropping the requirement that $S$ be the entire periodic set gives the upper bound

$$
\frac{\operatorname{Var}X}{\mu^2}\le\sum_{t=2}^k c_t A_t,\qquad
 A_t=\frac{(k)_t^2 2^{\binom t2}}{t!(m)_t(h)_t},\qquad
 c_t=\sum_{\pi\in S_t}2^{o_2(\pi)-\binom t2}.
$$

The constants $c_t$ are bounded and tend to one. A permutation moving $j$ vertices fixes at most $\binom{t-j}{2}+j/2$ unordered pairs. Each nontrivial pair orbit loses at least half its size from the orbit count. Thus $\binom t2-o_2(\pi)\ge j(t-2)/4$. There are at most $t^j$ such permutations. Summing $[t2^{-(t-2)/4}]^j$ for $j\ge2$ bounds the nonidentity contribution by $o(1)$.

Put $P=mh$ and $P_0=k2^{(k-1)/2}$. As $m,h\ge2k$,

$$
A_t\le\left[\frac{4e k^2}{tP}2^{(t-1)/2}\right]^t.
$$

If $P\ge32eP_0$, then the terms with $t\ge k/2$ are at most $4^{-t}$ and those with $t<k/2$ sum to $o(1)$. Otherwise, $\mu\to\infty$ implies $P\ge P_0/e$ eventually by the first moment. For $t\le3k/4$ the last display again sums to $o(1)$. Above $3k/4$ and below $k$, the exact ratio

$$
A_{t+1}/A_t=\frac{(k-t)^2 2^t}{(t+1)(m-t)(h-t)}\ge\frac{2^{3k/4}}{kP}
$$

tends uniformly to infinity because $P<32eP_0$. Consequently the high tail is at most $(1+o(1))A_k=(1+o(1))/\mu$. Chebyshev's inequality completes the proof. The area form follows by Stirling's formula. An exhaustive $4\times4$, $k=3$ calculation gives $\mathbb EX=12$ and $\mathbb EX^2=153$, both by direct enumeration and by signed pair orbits.

The undirected analogue concerns maximum common induced subgraphs of independent random graphs. Chatterjee and Diaconis proved two-point concentration for equal-order fair graphs. Surya, Warnke and Zhu treated general fixed edge probabilities. The calculation above uses fair tournament directions, a rectangular grid and affine edge signs. [Chatterjee and Diaconis](https://arxiv.org/abs/2108.04323) · [Surya, Warnke and Zhu](https://arxiv.org/abs/2305.04850)

## 3. Reusing the same coloring in the directions

For a symmetric edge coloring $J$ and a vertex order, orient each increasing red pair forward and each increasing blue pair backward. This *order-lift* is a natural way to encode $J$ as a tournament.

Suppose the two encoded colorings agree on $n$ identified vertices, up to complementation, with arbitrary separate orders. On the identity matching of those vertices the product comparison depends only on whether the two orders agree, up to a global color swap. Erdős–Szekeres gives a monotone subset of size at least $\lceil\sqrt n\rceil$. One proof assigns each vertex the lengths of the longest increasing and decreasing subsequences ending there. The pairs of lengths are distinct. Thus exact self-reuse at output cap $K$ requires $n\le K^2$. In particular restricting one axis to a subset of the same extremal input still leaves at most $4q^2$ columns at equal scales.

**Stability under edits.** For every fixed $C$ there is $b_C>0$ such that, for large $n$, a cap-$C\log n$ output requires at least $b_C n^2$ changed orientation comparisons on these $n$ matched vertices relative to the two unedited order-lifts. This also covers two approximately identical input colorings after identification.

To see this, the Erdős–Szemerédi density theorem gives $\eta>0$ such that graphs of cap at most $2C\log z$ on $z$ sufficiently large vertices have both edge-color densities at least $\eta$. On a set of size divisible by four, split each order into its two halves. In the resulting two-by-two array, either the two diagonal cells or the two off-diagonal cells both have size at least one quarter. Keep that many vertices in each of the selected cells. Iterate for $d$ levels, starting with $4^d\lfloor n/4^d\rfloor$ vertices. The $2^d$ resulting blocks each have size $\lfloor n/4^d\rfloor$, and every two blocks are separated in both orders. Apply Erdős–Szekeres to the induced orders of the blocks. For fixed $s>2/\eta$, choose fixed $d$ with $2^{d/2}\ge s$. There are $s$ blocks on which all between-block comparisons have one color in the unedited matching. In their union $Z$, the other color has density at most $1/s$. Since $|Z|$ is a positive constant fraction of $n$, the desired cap is at most $2C\log|Z|$ eventually. The edited matching needs at least $(\eta-1/s)\binom{|Z|}{2}$ changed comparisons. Every comparison changed on the matching requires an edit on one of the corresponding axis pairs. [Erdős and Szemerédi, *On a Ramsey type theorem*](https://doi.org/10.1007/BF02018669)

A second natural coupling can encode $H$ exactly on the identity matching. Choose $U$ fairly and set $V(i,j)=U(i,j)$ on red input edges, reversing it on blue ones. The matching now induces $H$ exactly. But row indices in one half and label indices in the other half use disjoint random edge variables. They give independent fair tournaments on two sets of size $\lfloor n/2\rfloor$. At $n=M_q$, the threshold in Section 2 still forces a red $(2q+1)$-transversal with high probability. This obstruction applies even when $H$ is also kept on both axes.

## 4. Two finite extremal tests

Use low-to-high bits for unordered pairs $01,02,03,04,12,13,14,23,24,34$. A one points from the smaller index to the larger one. $C_5$ has red cyclic distances $\pm1$, and Paley(17) has red nonzero quadratic-residue differences. These graphs have full extremal orders $M_2=5$ and $M_3=17$. The first equality follows from the elementary proof of $R(3,3)=6$. The second uses $R(4,4)=18$ and the Paley coloring. [Greenwood and Gleason, *Combinatorial relations and chromatic graphs*](https://doi.org/10.4153/CJM-1955-001-4)

**Both axes $C_5$.** The pair of tournament masks $(6,298)$ has exactly 75 red and 155 blue four-cliques, and zero five-cliques of either color. Every column and every same-label fiber induces $C_5$. Across all 1,048,576 labeled tournament pairs, 160 have cap 4, 80,080 have a five-clique in exactly one color, and 968,336 have one in both. In all 160 successes neither axis tournament is an order-lift of its $C_5$. The census uses only the ten dihedral symmetries for row reduction and restores every orbit's multiplicity.

**Five-cycle columns with 17 Paley labels.** Here $G=C_5$, $H=\mathrm{Paley}(17)$, and the requested output cap is 5. The successful five-by-five column mask 6 cannot be reused with *any* label tournament. On a transitive red triangle, number the labels $0,1,2$ in forward tournament order. The following six cells are red under column mask 6:

$$
(1,2),\ (2,1),\ (2,2),\ (3,0),\ (3,1),\ (4,0).
$$

Every tournament on the Paley labels contains a transitive red triangle. The red neighbors $1,2,4,8,9$ of label zero form a red five-cycle in the displayed order. If each triangle through zero and a rim edge were cyclic, the five directions from zero would alternate around an odd cycle. This is impossible. The same proof applies to any inner coloring with a red odd wheel and that column mask.

**Extent of the obstruction.** Up to the transformations $i\mapsto ai+b\pmod5$ and global tournament reversal, the 1,024 possibilities for $U$ have 34 classes. For $a=\pm2$ the column relabeling swaps the colors of $C_5$. A nonsquare multiplier on the Paley labels swaps the other prescribed coloring as well, and reversing one tournament implements the global color swap on generic edges. Reversing both tournaments preserves all generic edges. These operations preserve feasibility.

For ten classes the transitive-red-triangle test alone gives a six-clique. For sixteen more, the certificate gives a subset of 7–11 Paley labels and forbidden orientations on four labels at a time. Each forbidden orientation comes with six explicit cells of one color in the associated 5-by-4 subgrid. A reverse-unit-propagation proof derives a contradiction from these local clauses. The checker reconstructs the clauses from Paley adjacency and verifies every template and proof step. Together the 26 exclusions cover **840 labeled column tournaments** independently of the choice of $V$. The other 184 fall into classes with representatives $40,41,42,44,76,105,152,153$. Their feasibility on the full grid is unresolved in this work.

## 5. Consequence for the diagonal limit

For the Füredi–Ruzsa near-subadditivity criterion, a sufficient graph inequality is

$$
\log M_{p+q}\ge\log M_p+\log M_q-f(p+q)\qquad(q\le p\le2q)
$$

for all sufficiently large comparable inputs, where $f$ is nonnegative, nondecreasing and $\sum_n f(n)/n^2<\infty$. Apply their theorem to $-\log M_n$. This would give existence of the exponential limit. Its value is a further question. [Füredi and Ruzsa, Theorem 5](https://arxiv.org/abs/1810.11723) · [Erdős problem 77](https://www.erdosproblems.com/77)

Write $\Delta_{p,q}=\log M_p+\log M_q-(p+q)/2$. For independent fair directions to give cap $p+q$ with probability bounded away from zero, with both input dimensions exponential, the area must be $O((p+q)2^{(p+q)/2})$. A scheme retaining area at least $M_pM_q 2^{-f(p+q)}$ with that success probability therefore needs

$$
f(p+q)\ge \Delta_{p,q}-\log(p+q)-O(1).
$$

The elementary random-coloring lower bound $M_t\ge c t2^{t/2}$ makes this at least $\log q-O(1)$ on comparable inputs. It also makes $M_pM_q$ exceed the transversal threshold by an unbounded factor. A logarithmic loss is summable in this criterion. If the limsup of $\log M_q/q$ exceeds $1/2$, the necessary defect is instead linear on a subsequence at $p=q$. A nondecreasing defect that large makes the series diverge, by summing on disjoint intervals $[2q,4q]$ from a separated subsequence. Conversely, if that limsup equals $1/2$, the same elementary lower bound already gives convergence to $\sqrt2$.

These probability statements leave rare or deliberately designed pairs $U,V$ available. The conditional fixed-input theorem reaches the classical benchmark under its explicit hypotheses. The unconditional cap-$3q$ construction guarantees only $2^{q/8}$ columns, while $M_{2q}\ge2^q$ eventually. Neither supplies the required summable defect for the actual extremal orders. Erdős 77 remains open.

## Reproduction

From the published directory, run the two standard-library programs with Python 3.9 or later and assertions enabled.

```sh
python3 check_prescribed.py
python3 check_paley_extension.py
```

The first checks the full five-cycle census, the explicit witness, the odd wheel, the rooted counts, and both computations of the small transversal moments. The second reads the adjacent compressed certificate file and checks the 840 exclusions without a SAT solver. To replay the kernel proof, use Lean 4.33.1 with Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474` and run `lake env lean /path/to/RamseyPrescribed.lean` in the configured checkout. It verifies both prescribed axes, the exact cap 4 via explicit four-cliques and exclusion of fives, and the finite ingredients of the odd-wheel obstruction. The finite proof traces were produced with Armin Biere and contributors’ [CaDiCaL](https://github.com/arminbiere/cadical). Its outputs are independently verified by the supplied checker. The research extends Thomas Fredrickson's previous handoff with Codex. The Ramsey density, extremal input and convergence results used above are attributed in their respective sections.
