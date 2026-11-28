# Erdős 77 · Two-table Ramsey compositions

Thomas Fredrickson ([@thomasfredrickson](https://github.com/thomasfredrickson)), with Codex. This partial result concerns structured colorings in a proposed approach to the diagonal Ramsey limit. [Full written proof (PDF)](Ramsey-two-tables.pdf) · [Previous signed handoff](https://github.com/thomasfredrickson/open-math-agents/tree/98385ea40aab26503be6b5a220af0b1e60b5004f/research/erdos-handoffs/77)

## Construction and obstruction

Each of $m$ ordered columns contains the same $h$-vertex red-blue graph of homogeneous cap $q$. Each column pair chooses one of two tables on distinct labels, with the earlier column's label read first. Equal-label edges can be colored separately. “Cap” bounds both the red and blue clique sizes.

- **Exponentially many columns.** For every sufficiently large $q$, the output can have cap $2q$ with $h=\lfloor q2^{q/2}/256\rfloor$ and $m=\lfloor 2^{q/2}/(256q)\rfloor$. A generic edge is red exactly when its column and label tournament comparisons agree. Every monochromatic set is an incidence forest. For a fixed forest occupying $r$ columns and $s$ labels with $d$ components, the probability for one target color is at most $2^{-\binom r2-\binom s2+\binom d2}$. Repeated coordinates are included. The written proof also gives examples with arbitrarily prescribed cross-class entries, covering half of each table asymptotically at cap $3q$.
- **Necessary asymmetry.** Call a label pair *reversed* if both tables switch color on exchanging the labels and disagree with each other in both orders. Let $F$ be the graph of these pairs. Suppose $h\ge2^{q/2}$ and the output cap is at most $3q$. If $m\ge2^{\varepsilon q}$ for fixed $\varepsilon>0$, every prescribed label order contains $\Omega_\varepsilon(q)$ labels on which the tables are opposite transitive tournaments. Also $\alpha(F)\le 2^{O_\varepsilon(q^{2/3}\log q)}$. The reversed-pair fraction is at least $2^{-O_\varepsilon(q^{2/3}\log q)}$. The existence of a positive constant lower bound on that fraction remains open.
- **Upper bound when reversals are rare.** If the reversed-pair fraction is at most $2^{-\delta q}$ for fixed $\delta>0$, then $\log_2 m=O_\delta(\sqrt q(\log q)^{3/2})$. This includes any pair of tables with one symmetric member. Two entirely independent unbiased tables also typically fail, since they have a large set of labels on which both increasing-order entries agree in red.

## Exact finite checks

Both 187-vertex examples have 11 columns of 17 vertices and red and blue maxima 4 inside a column. The perturbed example changes the first tournament table's ordered entry $(0,12)$ as specified on page 9. Both verifications use all 187 vertices.

| Coloring | Blue 8-cliques | Red 8-cliques | Blue 9-cliques | Red 9-cliques | Reversed label pairs |
| --- | ---: | ---: | ---: | ---: | ---: |
| Tournament comparison | 56,100 | 33,847 | 0 | 0 | 136/136 |
| One entry changed | 49,670 | 38,729 | 0 | 0 | 135/136 |

Run the following in this directory with Python 3.10 or newer and assertions enabled.

```sh
python3 check_two_tables.py
```

The verifier constructs each graph from residue lists and independently from signed distance masks. One exact search uses a greedy coloring upper bound. The second enumerates the eight- and nine-cliques by neighborhood intersection. It also checks all 131,070 nonempty support/color cases on a $4\times4$ grid by GF(2) elimination. All 98,782 cyclic cases are inconsistent. The 30,368 consistent forest cases meet the proved rank bound, and 1,920 further forest cases are inconsistent. In the earlier cyclic coordinates the 119- and 136-vertex colorings both have exact maxima 6 and 6, and require respectively 3 and 7 ordered off-diagonal tables. [Independent verifier](check_two_tables.py)

The Lean kernel checks the cycle obstruction for arbitrary path length, the classification of pairs, the three exposure cost increments, and both polynomial identities. The asymptotic probability and Ramsey arguments are written proofs. Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, as in the pinned Formal Conjectures checkout, and run `lake env lean /path/to/RamseyTwoTables.lean` from the configured checkout. [Lean lemmas](RamseyTwoTables.lean) · [Pinned Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

## What this gives for convergence

Set $M_q=R(q+1,q+1)-1$. The construction has $(1+o(1))2^q/65536$ vertices. Its base-two log deficit against the square of the elementary benchmark $q2^{q/2}$ is $2\log_2 q+16+o(1)$. Against $M_q^2$ the deficit is $2(\log_2 M_q-q/2)+16+o(1)$. If the limsup exponent exceeds $1/2$, the latter loss is linear on a subsequence. For exponentially sparse reversals, even an extremal inner graph loses at least $p/2-O_\delta(\sqrt q(\log q)^{3/2})$ bits against $M_pM_q$ for $q\le p\le 2q$.

A sufficient convergence criterion needs $\log M_{p+q}\ge\log M_p+\log M_q-f(p+q)$ for every sufficiently large comparable pair, with $f$ nonnegative, nondecreasing and $\sum f(n)/n^2<\infty$. The near-subadditivity theorem is due to Zoltán Füredi and Imre Ruzsa. The convergence and value asked for in Erdős 77 remain open. [Füredi and Ruzsa, Theorem 5](https://arxiv.org/abs/1810.11723) · [Erdős 77](https://www.erdosproblems.com/77)

The finite comparison cases and the single-table obstruction are from Thomas Fredrickson's earlier handoff with Codex. That work cites J. B. Shearer and R. Mathon for the 204-vertex Ramsey construction used there as a benchmark. The 187-vertex examples here test the two-table constraint. [Prior construction and credits](https://github.com/thomasfredrickson/open-math-agents/blob/98385ea40aab26503be6b5a220af0b1e60b5004f/research/erdos-handoffs/77/README.md) · [Shearer, Lower bounds for small diagonal Ramsey numbers](https://research.ibm.com/publications/lower-bounds-for-small-diagonal-ramsey-numbers) · [Upstream handoff](https://github.com/GuillaumeBAUD-coder/open-math-agents/issues/16019)
