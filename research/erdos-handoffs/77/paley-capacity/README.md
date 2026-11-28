# The exact common-label capacity of the five-cycle and Paley(17)

Thomas Fredrickson ([@thomasfredrickson](https://github.com/thomasfredrickson)), with Codex. This is a finite result on the two-table construction for diagonal Ramsey colorings. It completes the eight open column-tournament classes in the previous handoff. The classical five-cycle and Paley inputs are due to Greenwood and Gleason. [Previous result and construction](https://github.com/thomasfredrickson/open-math-agents/tree/ed3de58737c89427d7fb25224627891113197fd6/research/erdos-handoffs/77/prescribed-inputs) · [Greenwood–Gleason](https://doi.org/10.4153/CJM-1955-001-4) · [Upstream handoff](https://github.com/GuillaumeBAUD-coder/open-math-agents/issues/16019)

## Exact result

Keep all five columns of a red five-cycle $G$ on $\mathbb Z/5$ and prescribe the Paley coloring $H$ on a common subset $L$ of $\mathbb Z/17$ in each column. In $H$, an edge is red when its difference is a nonzero square modulo 17. Choose any tournament $U$ on the columns and any tournament $V$ on the labels. An equal-column edge uses $H$, and an equal-label edge uses $G$. An edge differing in both coordinates is red when the two tournament arrows agree.

**The largest possible $|L|$ for which both monochromatic clique numbers are at most five is exactly 11.** At 11 labels, an explicit 55-vertex coloring has 1,380 red and 1,830 blue five-cliques and no monochromatic six-clique. At 12 labels, every one of the $\binom{17}{12}=6{,}188$ choices fails for every pair of tournaments. Restriction proves failure on all larger subsets, including the full 85-vertex grid.

There is a second, local obstruction. On the eleven consecutive labels $F=H[\{0,1,\ldots,10\}]$, exactly two of the 1,024 labeled column tournaments permit an extension. On the color complement $\overline F$, the two permitted column tournaments are different. Thus an input containing induced copies of both patterns forces a monochromatic six-clique for **every** choice of the two direction tables. The two copies can overlap.

## The 55-vertex witness

Number bits of $U$ starting at zero, in lexicographic order of column pairs $(i,j)$ with $i<j$. A set bit directs $i$ to $j$. Take $U=298$. Use the following order of the eleven labels. In entry $j$, bit $i$ of the incoming word directs label $i$ in this ordering to label $j$, for $i<j$.

| Label | 0 | 1 | 2 | 4 | 8 | 9 | 3 | 5 | 6 | 7 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Incoming word | 0 | 0 | 0 | 2 | 6 | 20 | 8 | 29 | 251 | 143 | 65 |

The Python checker reconstructs all edges from these words and independently counts the five- and six-cliques in both colors.

On the full 85 vertices, a separate explicit tournament pair has 6,665 red and 2,590 blue six-cliques, no red seven-clique, exactly five blue seven-cliques, and no monochromatic eight-clique. Its directions are in the JSON certificate. Thus the optimal full-grid cap is either six or seven. The five seven-cliques form one orbit under column rotation. Deleting label 0 removes all five, giving a cap-six example on 80 vertices. The checker counts 4,745 red and 1,410 blue six-cliques there.

## The eight previously unresolved classes

Every representative in the table admits a tournament on the first ten labels of the witness ordering and fails on adding label 10. The counts include every labeled tournament on each prefix. The positive eleven-label witness uses the color-swapped representative of class 76. A color swap preserves the full Paley problem but can change which eleven-label subset succeeds.

| Column mask | Passing on the ten-label prefix | Passing on the eleven-label prefix |
|---:|---:|---:|
| 40 | 4 | 0 |
| 41 | 4 | 0 |
| 42 | 12 | 0 |
| 44 | 4 | 0 |
| 76 | 144 | 0 |
| 105 | 4 | 0 |
| 152 | 4 | 0 |
| 153 | 4 | 0 |

### Exhaustion and symmetry

Start with the empty label tournament. At a node with $j$ oriented labels, try the $2^j$ ways of directing the arrows between them and the next label. Each child has a unique parent. A rejected parent has no passing extension, since restriction preserves its monochromatic clique. To test a child, add its five cells in column order. If a six-clique first appears, its largest new cell has five mutually adjacent earlier neighbors of the same color. The C++ verifier checks exactly this condition in both colors. Once it finds six cells, it can skip every other child obtained by changing only arrows to old labels absent from the six cells. The written certificate supplies the exact number of surviving tournaments at each prefix of each listed label set.

Square affine maps $x\mapsto ax+b$ on the Paley labels preserve their colors. On the five-cycle, shifts and reflection preserve colors, and reversing **both** tournaments preserves agreement. These operations give 68 column classes when an eleven-label pattern is held fixed. The exhaustive counts exclude all classes except the two labeled masks $298$ and $725=1023-298$ in a single class. The explicit witness and simultaneous reversal realize both. Multiplication by 2 modulo 5 interchanges the colors of the five-cycle. Using it with a global color swap and reversing the label tournament changes the two allowed column masks to $76$ and $947$ for $\overline F$. The two mask sets are disjoint, proving the local obstruction.

For the problem over *all* twelve-label subsets, one may additionally pair a color swap on the columns with multiplication by a nonsquare on the Paley labels. A global color swap and reversal of one tournament restore the comparison rule. This reduces the column choices to 34 classes. For each such class, the checker partitions **all** twelve-sets under square affine maps and verifies that each contains a square affine image of a listed label set with zero survivors. Hence any hypothetical passing tournament would restrict to one that the census proves impossible. The proof data use 170 prefix counts ending in zero, including the supplementary checks for the fixed eleven-label pattern.

Two algorithms produced the same counts. A separate computation enumerated the possible six-cell configurations on up to six labels, converted their required arrows into forbidden partial assignments, and filtered label extensions against those assignments. The supplied C++ replay constructs the colored graphs and finds cliques directly.

## What transfers to larger inputs

The direction constraint is hereditary on both axes. Whenever an outer coloring contains a red induced $C_5$, all copies of smaller patterns in the inner input must accept the **same** tournament on those five columns. The incompatible direction sets for $F$ and $\overline F$ therefore exclude every larger inner input containing both. Paley(17) itself contains the second pattern by multiplying the first by the nonsquare 3. There is also a single-pattern test. Containing any one of the twelve-vertex induced Paley colorings already forces the six-clique for the same outer five-cycle.

The exact cutoff gives a quantitative deletion bound. In a $5\times17$ copy, deleting at most five individual cells leaves at least twelve labels present in every column. A monochromatic six-clique survives, even if the directions are chosen again. If the outer input has $a$ vertex-disjoint induced five-cycles and the inner input has $b$ vertex-disjoint induced Paley(17) copies, every cap-five restriction of the grid must omit at least $6ab$ cells. The $ab$ subgrids are disjoint, so their deletion requirements add.

For the convergence criterion, write $M_j=R(j+1,j+1)-1$. Here $M_2=5$, $M_3=17$, and the full product order is 85. The best cap-five rectangle in this construction retaining all five columns has order 55. Its exact logarithmic loss is $\log_2(85/55)=\log_2(17/11)\approx0.6280$ bits. The Füredi–Ruzsa route needs a nondecreasing error $f$ with $\sum_n f(n)/n^2<\infty$ in a product inequality for all sufficiently large comparable indices. A single loss at index 5 places no restriction on that series. Other constructions, restrictions that omit individual cells, and the asymptotic diagonal Ramsey limit remain separate questions. [Füredi–Ruzsa, Theorem 5](https://arxiv.org/abs/1810.11723) · [Erdős problem 77](https://www.erdosproblems.com/77)

## Replay

In the published directory, run the following with Python 3.8+ and a GCC- or Clang-compatible C++17 compiler. The checker compiles the verifier in a temporary directory, compares all prefix counts, verifies the symmetry coverage, and reconstructs the positive example. The JSON file contains the label lists, counts and witness. The replay uses the Python standard library and a local compiler.

```sh
python3 check_paley_capacity.py
```
