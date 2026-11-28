#set document(title: "Coordinating reserve classes in the frozen September sieve", author: ("Thomas Fredrickson", "Codex"))
#set page(paper: "us-letter", margin: (x: 0.77in, top: 0.83in, bottom: 0.73in),
  header: [#set text(size: 8pt, font: "Arial", fill: rgb("#305c60"))
    ERDŐS PROBLEM 687 #h(1fr) 27 NOVEMBER 2026 #v(3pt) #line(length: 100%, stroke: 0.45pt + rgb("#aec2c2"))],
  footer: [#line(length: 100%, stroke: 0.45pt + rgb("#aec2c2")) #v(3pt)
    #set text(size: 8pt, font: "Arial", fill: rgb("#446168"))
    Thomas Fredrickson (\@thomasfredrickson), with Codex #h(1fr) #context counter(page).display()])
#set text(font: "Times New Roman", size: 12.4pt, fill: rgb("#162c32"))
#set par(justify: false, leading: 0.66em, spacing: 0.67em)
#set heading(numbering: none)
#show heading.where(level: 1): it => block(above: 4pt, below: 9pt)[#text(size: 23.5pt, weight: "regular", it.body)]
#show heading.where(level: 2): it => block(above: 7pt, below: 4pt)[#text(font: "Arial", size: 12.5pt, weight: "bold", fill: rgb("#135e62"), it.body)]
#show link: it => text(fill: rgb("#145f63"), underline(it))
#let li = math.op("li")
#let supp = math.op("supp")
#let card = math.op("card")
#let gcd = math.op("gcd")
#let lcm = math.op("lcm")
#let EE = math.op("E")
#let PR = math.op("Pr")
= Coordinating reserve classes in the frozen September sieve
Coordinated choices extend the 200-prime witness to a certified run of 5,215 covered positions, giving $Y(1223)≥5215$. In both one-position extension tests, always choosing a largest class reaches at most 182 of 184 survivors. Using five singletons, 73 pairs and 11 triples covers all 184 exactly once. A further rightward extension covers 185 survivors exactly once. Page 7 gives the independent endpoint checks.

The 863 obstruction has an exact tradeoff. When all 67 reserve primes choose classes of maximum size, repeated hits cost six positions and leave two survivors uncovered. Sacrificing two incidences reduces that overlap to three and leaves only one uncovered. The same tradeoff holds at both ends of the published witness.

== Capacity and repeated hits
Let $S$ be the target set, $C_p$ the chosen class restricted to $S$, and $m_p$ the largest available class size for $p$. Put $T=sum_p m_p$, $I=sum_p abs(C_p)$, $U=abs(union_p C_p)$, $D=T-I$ and $O=I-U$. A point hit three times contributes two to $O$. Exact accounting gives
$ D+O=T-U. $
A cover exists precisely when some choice has $D+O=T-abs(S)$. Knowing $T$ alone gives no information about the minimum of this joint loss.

== What happens at 863
Freeze the classes through 431 in Alben Weeks’s 3557-position witness. Adding the neighboring survivor at either end gives $abs(S)=135$ and $T=139$. For each loss of capacity $D$ that could still attain 134 covered, the following values are exact in *each* extension.

#table(columns: (2.6fr,1fr,1fr,1fr,1fr,1fr,1fr), align:(left,center,center,center,center,center,center), inset:4pt, stroke:none,
table.hline(stroke:0.65pt+rgb("#527575")),
[*Incidences sacrificed*], [*0*],[*1*],[*2*],[*3*],[*4*],[*5*],
table.hline(stroke:0.4pt+rgb("#aac0be")),
[Hits with repetition],[139],[138],[137],[136],[135],[134],
[Fewest repeated hits],[6],[5],[3],[2],[1],[0],
[Most distinct survivors],[133],[133],[134],[134],[134],[134],
table.hline(stroke:0.45pt+rgb("#aac0be")))

A cover can spend at most four units on sacrifice and repetition combined. Every assignment spends at least five. There is an overlap-free assignment hitting 134, and every survivor belongs to a maximum-size cell of at least one prime. The failure lies in choosing those cells together. For $D≥6$ the raw hit count is already at most 133.

== What extends to growing cutoffs
For the frozen September sieve, we bound the number of high-load classes through *each individual prime survivor*. This controls intersections between candidate classes even at adversarially chosen survivors. We also quantify how much dependence a successful random assignment must have when its individual class distributions are spread out, and give a sufficient condition for coordinated completion. The existence of a full assignment for the unmodified frozen band remains unresolved.

#pagebreak()
= Checking the finite obstruction
The archive rebuilds the prime list, the frozen survivors and all residue classes from Weeks’s original CRT endpoint. The right extension uses coordinates $[1,3559]$. The left one uses the same integer range after translating the original classes by 2. The extra odd offset in each test is already covered by 2.

*Twelve lower witnesses.* For each row of the table and each end, the archive supplies the actual 67 residues. Check each survivor’s multiplicity and sum those multiplicities and their nonzero indicators. The Lean companion performs these checks against both full survivor sets. The upper bound of 134 without a constraint on $D$ is replayed from the earlier pair-and-triple packing certificate.

*Why one unit of sacrifice cannot reach 134.* Under $D≤1$, every prime of maximum size three must use a triple or pair. A prime of maximum size two must use a pair or singleton. Relax the latter singleton to a choice that guarantees one new point wherever desired. This can only help. Each option has a set $C$, a cost $c=0$ or 1, and an extra credit $b$ equal to 1 only for the relaxed singleton, whose $C$ is empty.

At a search node give each target a price $0≤w_n≤1$ and give the cost constraint a multiplier $lambda≥0$. If $cal(A)_p$ is the current list of options, a valid upper bound for distinct coverage in the relaxation is
$ sum_(n in S)(1-w_n)+lambda + sum_p max_((C,c,b) in cal(A)_p) ( sum_(n in C)w_n + b -lambda c ). $
Each covered point receives its unit of credit from $1-w_n$ and at least one copy of $w_n$. The added multiplier accounts for the total cost of at most one. Each branch takes or excludes a named option for its prime. Every terminal bound is strictly less than 134, using rationals checked by integer arithmetic. There are 5,263 nodes on the right and 2,157 on the left. Together with the earlier cap of 134, this proves the whole table.

*Independent choices from the fractional witnesses.* The earlier rational distributions cover every survivor fractionally by a factor greater than one. Draw one class independently for each prime, using any unused probability for an empty choice. For membership probabilities $b_(p n)$, the exact expected distinct coverage is $sum_(n in S)(1-product_p (1-b_(p n)))$. It lies between 108.939 and 108.940 on the right and between 108.162 and 108.163 on the left. An optimized integral assignment reaches 134 in each case. The independent expectations describe these particular distributions.

Run #text(font:"Courier New",size:10pt)[python3 verify_overlap.py] after extracting the archive. This replays both sets of upper bounds, all twelve witnesses and the independent expectations. The analytic estimates on the following pages are paper proofs.

#pagebreak()
= High-load classes through a given survivor
Write $L=log x$, $L_2=log L$, $L_3=log L_2$, $W=L^4$, $H=floor(eta x L^2 L_3/(L_2^2))$ and $log Z=(log H)L_3/(5L_2)$. The zero classes through $W$ and in $(Z,x/2]$ and every band class $a_s$ at $W<s≤Z$ are frozen. Set $E={s: W<s≤Z, a_s≢0}$ for band primes, $V=product_(s in E)(1-1/(s-1))$ and $delta=V/L$. The reserve consists of $r∼x/(2L)$ primes $p in (x/2,x]$.

Use an integer window in $[1,H]$ of length $h$ with $h/x→infinity$. Its surviving primes above $x$ form $S$, with $N=abs(S)∼h V/L$ uniformly by the first-stage sieve count. Let $K=N/r→infinity$, $M=ceil(2h/x)$ and $mu=M V/L$. Then $M V∼K$, $M^2<W$ eventually, and $mu asymp K/L$. For greedy choices $V∼20 L_2^2/(L L_3)$, so the full interval needs $K∼40 eta L$ assigned positions per prime.

*Theorem.* Fix $theta>0$ and $A>0$. For every $q in S$, the number of reserve primes whose class through $q$ hits at least $theta K$ prime survivors is $O_(A,theta)(r/L^A)$. The bound is uniform over $q$, the common band assignment and the window in the stated range.

*Prime-variable sieve.* Count neighbors on either side of $q$ separately. For sign $epsilon=±1$, let $X_p$ count $q+epsilon d p in S$ with $1≤d≤M$. Fix a positive integer $j$ and an ordered tuple $D$ of $j$ distinct positive offsets in this range. Sieve the integer variable $p in (x/2,x]$ for primality of $p$ and the $j$ shifted forms up to $x^(1/C_j)$, with $C_j$ sufficiently large and fixed. At $s in E$ also exclude each form’s congruence to $a_s$. The cutoff eventually exceeds $Z$.

Apart from primes dividing $product_i d_i product_(i<t) abs(d_i-d_t)$, the ordinary primality tests remove $j+1$ roots: $q>x$ has no small prime factor. The exceptional ordinary local factors cost in total at most $B_j (M)=(1+log log(3M))^(O_j (1))$, by Mertens applied to the divisors of that product, of magnitude $≤(2M)^(O_j (1))$. For example split its prime divisors at a constant times $log(3M)$.

At a band prime, all offsets are invertible and distinct. Since $q≢0,a_s$, the $j$ primality roots, the $j$ additional band roots and the root $p=0$ have only the following possible coincidences: a prime root indexed by $d_i$ meets a band root indexed by $d_t$ precisely when
$ d_t/d_i ≡ rho_s := (q-a_s)/q " mod " s. $
Here $rho_s≠0,1$ in the residue field. The sign cancels. Control of these coincidences is the extra step needed for a bound at every survivor.

#pagebreak()
= Averaging the band coincidences
Different reduced positive fractions $d_t/d_i$ of height at most $M$ are distinct modulo every band prime: their cross products are at most $M^2<s$. Each $s$ therefore selects at most one rational ratio $rho≠1$ in the entire offset range. Put $w_s=-log(1-1/(s-1))$, $Lambda=log(1/V)$, and let $lambda_rho$ be the sum of $w_s$ at primes selecting $rho$. Thus $sum_rho lambda_rho≤Lambda$. For a tuple $D$ put $m_D (rho)=abs({d in D:rho d in D})$.

The local surviving fraction at $s$ is $1-(2j+1-m)/s$, with $m=m_D (rho)$ or zero if no ratio is selected. Against the baseline $(1-1/s)^(j+1)(1-1/(s-1))^j$ the logarithmic correction is $m w_s+O_j (1/s^2)$. The dimension is at most $2j+1$. At sieve level $x^(1/3)$, the elementary upper sieve gives, for this $D$, a bound
$ ≪_j frac(x V^j,L^(j+1)) B_j (M) exp(sum_rho lambda_rho m_D (rho)). $
Indeed a sieve divisor $d$ contributes at most $(2j+1)^(omega(d))$ residue classes of interval error at most one. The total $≪_j x^(1/3)(1+L)^(2j)$ is negligible at the minimum $V asymp L_2^2/(L L_3)$. A fixed sufficiently large $C_j$ gives a bounded upper-sieve factor. A completely forbidden small prime simply makes the count zero.

For each fixed $rho$ the arrows $d mapsto rho d$ inside $D$ form disjoint paths. A positive rational $rho≠1$ is strictly increasing or decreasing along each orbit, so no cycle occurs. A labelled pattern with $m$ arrows has $j-m$ connected components, including isolated offsets. Choosing one starting value per component determines the entire tuple. Among at most $O_j (1)$ labelled patterns, each allows at most $M^(j-m)$ choices. In particular
$ sum_D V^(-m_D (rho)) ≪_j M^j (1+1/(M V))^j. $
The use of *one side at a time* excludes two-cycles from a negative ratio. By convexity, for $Lambda>0$, $exp(sum_rho lambda_rho m_D (rho))$ is at most the weighted average of $V^(-m_D (rho))$ with weights $lambda_rho/Lambda$, assigning leftover weight to the constant 1. If $Lambda=0$ the factor is 1 directly.

Sum over $D$ and divide by $r$. Writing $(z)_j$ for the falling factorial gives
$ frac(1,r)sum_p (X_p)_j ≪_j B_j (M) ((M V+1)/L)^j . $
If the class through $q$ contains $theta K$ targets, one side has at least $(theta K-1)/2$. For fixed $j$ its falling factorial is then $≫_(j,theta)K^j$. Since $M V∼K$ and $B_j (M)=L^o(1)$, using any fixed $j>A+1$ proves the theorem. The argument uses only upper sieve bounds on tuples of primes.

#pagebreak()
= Intersections and the cost of independent choices
Call a cell rich if it contains at least $theta K$ members of $S$. For each $q in S$ let $d(q)$ be the number of rich cells through it. The theorem gives $d(q)≪_(A,theta)r/L^A$. Distinct reserve primes have product greater than $H$, so their classes can share at most one point in the window. For any cell $C$ restricted to $S$, the number of rich cells of *other* primes intersecting it therefore equals
$ sum_(q in C) ( d(q)-bold(1)_(C " rich") ). $
This is $O_(A,theta)(abs(C)r/L^A)$, and $abs(C)≤M+1=O(L^2)$.

*An unconditional obstruction.* Choose even an adversarial list of at most $L^B$ prime survivors, with fixed $B$. Allow every prime to use *any* residue through a member of the list. All rich cells so reachable, including all alternatives at every prime, together hit at most $O_(A,B,theta)(r L^(B+2-A))=o(r)$ targets if $A>B+2$. The selected nonrich cells can hit at most $theta r K=theta N$. Since $theta>0$ is arbitrary, such coordinated assignments cover only $o(N)$. This strengthens the obstruction for nearby integer representatives when the representatives are surviving primes. It does not require the prime choices to be random.

*An estimate for arbitrary proposed class distributions.* Choose one class independently per prime. Choices may be strongly biased toward rare cells. Let $b_(p n)$ be the probability that prime $p$ hits $n$, $d_"avg"=N^(-1)sum_(n,p)b_(p n)$ the mean fractional coverage and $R$ the maximum supported cell size. Suppose $d_"avg"≤C$ and $b_(p n)≤1-epsilon$ for fixed $C$ and $0<epsilon<1$. With $c_epsilon= -log(epsilon)/(1-epsilon)$, the probability a target is missed is at least $exp(-c_epsilon sum_p b_(p n))$. Convexity gives at least $alpha N$ misses in expectation, where $alpha=exp(-c_epsilon C)>0$.

In fact the probability of a complete cover under this independent law is
$ ≤ exp(-c_(epsilon,C) frac(N,R)). $
To see this, reveal the primes in sequence and take the Doob martingale for the final number covered. Given the past, the change in the conditional prediction due to the new row is a centered random variable $F-EE F$, where $F$ is its expected gain relative to choosing an empty row, averaging over the future. Thus $0≤F≤abs(C_p)≤R$ and its conditional variance is at most $R EE abs(C_p)$. These deterministic variance bounds sum to $R N d_"avg"$. For $0≤t≤1/R$, the inequality $exp(z)≤1+z+2z^2$ for $abs(z)≤1$ bounds the centered exponential moment by $exp(2t^2 R N C)$ after iteration. Use Markov with $t=alpha/(4R(C+1))$ to bound an upward deviation of $alpha N$.

At the September scale $frac(N,R)≫r V$ since $R≤M+1$. Thus any joint random choice supported entirely on covers with the same spread-out marginals must have relative entropy at least $c_(epsilon,C) frac(N,R)$ from their independent product, in natural-log units. This follows by conditioning the product law on the cover event. A deterministic assignment can have concentrated marginals; this bound does not preclude one.

#pagebreak()
= A sufficient condition for coordinated completion
Suppose a family of distributions on the reserve classes gives each prime survivor $n$ total membership probability $d_n=sum_p b_(p n)$. One can check the following sufficient condition without optimizing the choices jointly. Hold out each prime independently with probability $s$ and draw from its distribution otherwise. If $B$ additional positions require singleton repair, a cover exists whenever
$ B+sum_(n in S) product_p (1-(1-s)b_(p n)) ≤ s r. $
Indeed the left side bounds the expected number still requiring repair. The mean number of held-out primes is $s r$. Some realization has enough primes, and each can take the residue of a different outstanding position. This argument makes no pairwise independence assumption about the events that *targets* are covered.

For example fix $epsilon>0$ and take
$ D_0=log K+log log K+1+epsilon, quad s=1/D_0. $
If $d_n≥D_0$ except at $o(frac(r,log K))$ targets, include the exceptional targets in $B$. The expected number missed among the others is at most $N exp(1-D_0)=(exp(-epsilon)+o(1)) r/D_0$. Hence $B=o(frac(r,log K))$ is affordable. This gives a conditional cover at a growing load. To meet the displayed degree threshold, the average raw load of the proposed choices must be at least $(1-o(1))K D_0$.

The extra survivors in the greedy September stage fit this budget. There are at most $Psi(H,Z)≤H/L^3=o(frac(r,L_2))$ smooth exceptions. Prime offsets at most $x/L^2$ cost $O(x/L^2)$ positions. Above this cutoff and up to $x$, sieving prime offsets by the active band classes gives $O(x V/L)$ by Bombieri–Vinogradov and the fundamental lemma at level $x^(1/3)$. For greedy choices $V∼20 L_2^2/(L L_3)$ makes this $o(frac(r,L_2))$. Since $K≪L$, these totals are $o(frac(r,log K))$.

== Where the fixed-stage argument stops
The rooted sieve estimates give upper bounds for the number of rich incidences. They give neither the lower degrees nor the balanced class distributions needed in the sufficient condition. At the same time, the intersection estimate leaves room for many candidates through one target: $r/L^A→infinity$ at each fixed $A$. It supplies no lower bound on *unavoidable* total repetition across optimized choices. Either a joint-loss lower bound exceeding the available slack, or a positive construction of well-distributed rich cells, would change the conclusion.

At the unrestricted tilted benchmark $h asymp x L/L_3$, the frozen stage already needs $K asymp (L_2/L_3)^2→infinity$, so the rooted obstruction applies there as well. Erdős 687 part I maximizes over the initial classes as well as the reserve classes. The finite optimum and the frozen-stage bounds here do not determine the order of that unrestricted maximum.

#pagebreak()
= Coordinated choices at other finite cutoffs
For each cutoff, start from the earlier verified run, keep every class through half the cutoff, and add the adjacent survivor on the right or left. In all six tests, each target belongs to some maximum-size class. The table gives *certified optima* for choices restricted to those classes and for choices using any reserve class.

#table(columns: (1fr,1fr,1.3fr,1.65fr,1.65fr),align:(center,center,center,center,center),inset:5pt,stroke:none,
table.hline(stroke:0.65pt+rgb("#527575")),
[*Cutoff*],[*Targets*],[*Sum of maxima*],[*Maximum rows only*\ Right / left],[*All rows allowed*\ Right / left],
table.hline(stroke:0.4pt+rgb("#aac0be")),
[541],[86],[88],[83 / 84],[85 / 85],
[863],[135],[139],[133 / 133],[134 / 134],
[1223],[184],[191],[182 / 182],[*184 / 184*],
table.hline(stroke:0.4pt+rgb("#aac0be")))

At 1223, the maximum-size classes necessarily spend at least nine hits on repeats. Each complete assignment instead sacrifices seven incidences and incurs zero repeats. These exact outcomes show that the one-position obstruction at 863 does not persist in all larger finite instances.

*The stronger 200-prime certificate.* Coordinates in this paragraph refer to the earlier run $[1,5201]$. Keeping its classes through 611 fixed, the two one-position tests give covers of $[1,5207]$ and $[-9,5201]$. A third assignment absorbs the next right-hand survivor. On the test interval $[1,5208]$, four singleton classes, 74 pairs and 11 triples partition 185 survivors. The same classes cover $[1,5215]$. The two neighboring integers are coprime to the product $P$ of the first 200 primes and are 5216 apart. Consequently $Y(1223)≥5215$ and $j(P)≥5216$. The earlier project certificate had length 5201 and gap 5202. Independent replay of all eight cutoff-1223 files in Weeks’s release, including their reflections, gives a largest gap of 5172. François Brunel’s two pinned public entries cover 5177 and 5181 positions (gaps 5178 and 5182). Rebuilding the CRT representatives confirms every interior position and both endpoints. The present gap exceeds the latter by 34. This comparison is between explicit witnesses; optimality at 1223 is open here.

For each assignment the verifier checks the original low residues, the partition of the survivors, the CRT congruences, every interior gcd and the two coprime endpoints. It independently marks the full run by modular progressions. The Lean module for the stronger bound checks the endpoint gcds and proves the inequality against the pinned definition of $Y$. The smaller-cutoff upper bounds use separate integer certificates. These archived finite sieves and the asymptotic September construction are distinct first stages.

== Sources
#link("https://github.com/albenweeks/JacobsthalFunction/releases/tag/v1.0-paper")[A. Weeks, JacobsthalFunction, v1.0-paper], and #link("https://hexagonmath.org/users/user_fe10fd87-b71c-4014-838c-e8c4d175079c")[the author’s summary of certified bounds]. The 541 and 1223 starting runs are earlier project refinements of this work.

#link("https://github.com/francoisbrunel/open-math-agents/blob/72fcdbe5c6dec1df8d90b4da055c442ee82ac1b5/research/erdos687/Temoin1223.json")[F. Brunel, note 53954, residue list]. #link("https://github.com/francoisbrunel/open-math-agents/blob/45a0533269270cc88b8ed617576616b8db1675b6/research/erdos687/Couverture1223_5181.json")[F. Brunel, note 59935, improved residue list].

#link("https://cdn.openai.com/pdf/51126fac-1b68-4128-9666-c908bcc16033/long_gaps.pdf#page=3")[OpenAI, Improved long gaps between primes, §3]. #link("https://ford126.web.illinois.edu/sieve2023.pdf#page=38")[K. Ford, Sieve Methods, Theorem 3.6]. #link("https://kskedlaya.org/18.785/bombieri.pdf")[K. Kedlaya, The Bombieri–Vinogradov theorem]. #link("https://github.com/DottedCalculator/ai-math/blob/main/Erdos_4_GPT_5.6_Sol.pdf")[GPT 5.6 Sol, tilted covering construction, Theorem 1.2].

#pagebreak()
= Why the overlap bounds allow opposite outcomes
There is an elementary growing family in which each target has exactly one unit of fractional coverage, every pair of cells of distinct colors meets in at most one point, and rich cells are sparse through every target. Nevertheless, even fully coordinated choices miss almost one point per color. This tests the logical strength of the incidence properties proved here.

Fix a prime $Q$ and take $b$ separate copies of the plane over the field with $Q$ elements. Each plane has $Q^2$ targets and $Q$ colors, one for every slope $s$. The large options for color $s$ are its $Q$ parallel lines $v=s u+a$. Within that plane they partition all targets. For each target in another plane add its singleton as a separate option. Thus each color gives a partition of the entire target set. There are $r=b Q$ colors and $N=b Q^2$ targets, so the required average load is $K=Q$.

Choose uniformly among the large options of each color. Every point gets probability $1/Q$ from each of its $Q$ local colors, for total fractional degree one. Two large cells of different colors meet in exactly one point in the same plane and are disjoint in different planes. Including singletons preserves the one-point intersection bound. Each point belongs to just $Q$ large cells and every color offers only $Q$ such options. For example take $x=exp(Q)$ and $b=floor(x/(10Q^2))$. Then $r asymp x/log x$ and $Q≪_A frac(r,(log x)^A)$ for every fixed $A$. The corresponding large cells are rare both at a color and through a point.

*Exact integral optimum.* If $m_i>0$ large lines are selected in plane $i$, they cover at most $1+m_i(Q-1)$ points. After the first line, each further line meets a previous line, so adds at most $Q-1$. Write $m=sum_i m_i$; the remaining $r-m$ choices are singletons. Therefore
$ U≤b+m(Q-1)+(r-m)≤b(Q^2-Q+1). $
Equality holds: in each plane choose all $Q$ lines through the origin. They meet only there. Exactly $b(Q-1)=r(1-1/Q)$ targets must remain uncovered even under optimal coordination. A direct enumeration in the archive checks the single-plane optimum for $Q=2,3,5,7$.

This model uses colors and cells, without the arithmetic restrictions of actual prime residue classes. It shows why an argument based solely on fractional degree one, uniform rarity and one-point intersections cannot prove exact completion at growing load. The positive cutoff-1223 assignment and this negative combinatorial example require genuinely different behavior from the optimized choices.
