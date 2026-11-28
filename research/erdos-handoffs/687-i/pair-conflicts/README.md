# Pair conflicts at growing cutoffs in Erdős 687(i)

Thomas Fredrickson ([@thomasfredrickson](https://github.com/thomasfredrickson)), with Codex, 27 November 2026.

A count of candidate pairs and their conflicts gives a sufficient condition for a longer Jacobsthal covering. On the six previously published intervals, counting every pair falls short. On a growing family it identifies a sharp threshold: fixing residue zero through a fraction $\alpha$ of the cutoff permits a positive proportional extension beyond $x$ exactly for $\alpha<1/3$. A cutoff-rescaling argument isolates the obstacle to improving the unrestricted asymptotic: a first stage that leaves at most two survivors per reserve prime at a super-benchmark length would already give an order improvement by singleton completion at a constant multiple of the cutoff. [Earlier six certificates, with credit to Alben Weeks and François Brunel](https://github.com/thomasfredrickson/open-math-agents/tree/573d8a9a6474d35af4047397c7c206ba82611cd4/research/erdos-handoffs/687-i/independent-cutoffs)

## A sufficient uniform estimate

Let $Y(x)$ be the greatest number of consecutive integers covered by choosing one residue class per prime through $x$. Let a first-stage assignment leave $N$ survivors in an interval of length $H$ and leave $r$ reserve primes free. A candidate is a triple $(p,a,b)$ with $p$ in the reserve and distinct survivors $a<b$ congruent modulo $p$. One can use any specified list of candidates. Two distinct candidates conflict if they need the same prime or share a survivor.

Let $M$ be the number of candidates, $C$ the number of unordered conflicting pairs of candidates, and $D=M+2C$. Some assignment covers all survivors if $N\le r$, or, for $M>0$, if

$$
  N-r \ \le\ \left\lceil M^2/D\right\rceil .
$$

In a random ordering select every candidate preceding all its neighbors. This is an independent set with mean size $\sum_e(1+d_e)^{-1}$, where $d_e$ counts the other candidates conflicting with $e$. Cauchy–Schwarz gives $\sum_e(1+d_e)^{-1}\ge M^2/D$. Each selected pair saves one prime, and unused primes can be assigned individually to the remaining survivors. The conclusion also applies when a chosen residue happens to cover additional positions. [Caro–Wei theorem and ordering proof](https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec03-04.pdf)

Write $\log_j$ for the $j$-fold iterated logarithm and $B(x)=x\log x/\log_3 x$. Here is an explicit target estimate. Find $g(x)\to\infty$ and, for **every sufficiently large** $x$, a first stage on $H=\lfloor g(x)B(x)\rfloor$ and a candidate list. It suffices to prove, for constants $a,b,\eta>0$ with $a/b\ge\eta$ and some positive scale $T=T(x)$,

$$
 N-r\le\eta r,\qquad M\ge arT,\qquad 1+2C/M\le bT.
$$

These imply $Y(x)\ge H$ directly. Verifying them only along a sequence gives the corresponding subsequential conclusion.

### What the first stage would already prove

A completion certified with pairs and singletons can assign at most $2r$ distinct survivors. Whenever $N\le2r$, leave the first-stage classes in place and give each survivor its own prime from the original reserve and $r$ additional primes above $x$. For a reserve $(\alpha x,x]$ with fixed $0<\alpha<1$, the prime number theorem puts the last required prime at $(2-\alpha+o(1))x$. With an arbitrary reserve of at most $\pi(x)$ primes, $(2+o(1))x$ suffices. More generally, groups of bounded size $k$ need at most $(k-1)r$ extra primes.

In particular, suppose the sole estimate $N\le2r$ holds at the target lengths above. For every large real $t$, start at $x=t/3$ and finish by $t$. Since $B(t/3)/B(t)\to1/3$, this already proves $Y(t)/B(t)\to\infty$, even if $g$ grows irregularly. Conflict estimates can save primes at the **given** cutoff. The step that would beat the present order with bounded-size groups is getting so few survivors at those lengths. The finite rescaling statement is kernel-checked. Its singleton-completion proof uses the reductions credited to @JamesSlash and @NicholasWierenga. [Lean reduction](PairBridge.lean) · [JamesSlash’s reduction](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7387) · [Nicholas Wierenga’s reduction](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/3758)

## Tests on the six published intervals

We kept each original lower-half sieve and used its entire final interval, including any extension beyond the discovery window. The list contains every congruent pair for every reserve prime. “Count bound” is $\lceil M^2/D\rceil$. “Degree bound” uses the ceiling of the sharper reciprocal-degree sum. All quantities are exact.

| Cutoff | Covered length | $N$ | $r$ | Pairs needed | $M$ | $C$ | Count bound | Degree bound |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 383 | 1,357 | 61 | 33 | 28 | 118 | 612 | 11 | 12 |
| 463 | 1,527 | 72 | 40 | 32 | 144 | 828 | 12 | 13 |
| 1013 | 3,869 | 141 | 74 | 67 | 474 | 4,658 | 23 | 24 |
| 2741 | 8,809 | 347 | 181 | 166 | 2,289 | 47,039 | 55 | 57 |
| 3571 | 10,363 | 388 | 224 | 164 | 2,204 | 40,555 | 59 | 62 |
| 8597 | 21,725 | 908 | 480 | 428 | 13,105 | 578,815 | 147 | 150 |

All six already have full residue covers. The last three also have explicit disjoint pair selections meeting the indicated requirements. At 8597 there are 428 compatible pairs even though the unfiltered count proves only 147.

There is a structural limit to the count bound. Write $m_p$ for the number of candidates of color $p$, $t_a$ for the number through survivor $a$, $k_{pa}$ for the number using both $p$ and $a$, and $u_{ab}$ for the number using survivor pair $a,b$. Inclusion–exclusion gives

$$
 D=\sum_p m_p^2+\sum_a t_a^2-J,\qquad
 J=\sum_{p,a}k_{pa}^2+\sum_{a<b}u_{ab}^2-M .
$$

Since $\sum m_p=M$ and $\sum t_a=2M$, we have $D\ge M^2/r+4M^2/N-J$. With the actual $J$ in each row, this places ceilings of **13, 16, 27, 62, 73 and 158** on what the count bound could give using perfectly balanced marginal degrees. If $r\to\infty$, $N/r\to K>1$ and $J=o(M^2/r)$, then $M^2/D\le (K/(K+4)+o(1))r$. For $K>\sqrt5-1$ this is strictly below the required $(K-1+o(1))r$. The conclusion is about this aggregate estimate on the chosen list. Selecting a different list can change $J$ and the outcome. [Two exact neighborhood counts](audit.py)

## A growing arithmetic family

For a fixed $0<\alpha<1$, freeze residue zero for **every prime through $\alpha x$**. Allow one arbitrary class for each remaining prime through $x$. Let $F_\alpha(x)$ be the largest integer $h$ for which these choices cover $[2,h]$ in these coordinates. Then $F_\alpha(x)=\Theta_\alpha(x)$ and

$$
 \liminf_{x\to\infty} F_\alpha(x)/x>1\quad\Longleftrightarrow\quad \alpha<1/3.
$$

For the explicit case $F=F_{1/9}$ we obtain

$$
 \frac{87}{79}\ \le\ \liminf_{x\to\infty}\frac{F(x)}x
 \ \le\ \limsup_{x\to\infty}\frac{F(x)}x\ \le\ \frac{307}{123}.
$$

Singleton completion in this family reaches only $(1+o(1))x$: at fixed $h/x$ every composite in the window has a prime divisor through $x/9$ for large $x$, so the survivors are precisely the primes in $(x/9,h]$. Their excess over the reserve is $\pi(h)-\pi(x)$. The lower estimate above proves a positive proportional gain for all sufficiently large cutoffs. The upper estimate applies even when one class is allowed to cover arbitrarily many survivors.

### Positive pair density

Fix $1<\lambda<87/79$ and take $h=\lfloor\lambda x\rfloor$. Put $I=(h/9,h/3]$ and $w=2/9$, so $I$ has width $wh$. Make a candidate for each pair of primes $p,q\in I$ for which $t=q+2p$ is also prime. The color is $p$ and the targets are $q,t$. Every color is a reserve prime. The two target ranges are disjoint since $t>h/3$. The three roles $p,q,t$ determine a candidate from any two roles, and an equality between a color and another candidate’s target causes no conflict.

For this catalog, the linear-equations-in-primes theorem gives the following two asymptotics, with $L=\log h$:

$$
 M\sim \sigma w^2 h^2/L^3,\qquad
 D\sim \sigma^2(2+5/12)w^3h^3/L^5,\qquad
 \sigma=2\prod_{\ell>2,\ \ell\ {\rm prime}}\left(1-(\ell-1)^{-2}\right).
$$

Here are the details of the second moment. Sum the squares of the counts at each $p$, each lower target $q$, and each upper target $t$, then subtract $2M$ to count each self-pair once. The three types of shared coordinate $s$ produce systems of five forms

$$
 s,\ u,\ v,\ au+bs,\ av+bs
$$

with $(a,b)=(1,2),(2,1),(-2,1)$, respectively. The three-form system is the first-moment subsystem. All have Cauchy–Schwarz complexity at most one. For the distinguished shared form, split the others into $\{u,v\}$ and $\{au+bs,av+bs\}$. For a distinguished leaf form, put the shared form and both opposite leaves in one class and its paired leaf in the other. Neither span contains the distinguished form. Thus the unconditional case of Green and Tao’s theorem applies on these fixed dilates of convex polytopes. All form values are comparable with $h$, so removing the von Mangoldt weights divides by $L$ per form up to $1+o(1)$. Prime powers contribute lower order, since each nonconstant form taking a proper prime power restricts one variable to $O(\sqrt h\log h)$ possibilities. [Green and Tao, *Linear equations in primes*](https://annals.math.princeton.edu/2010/171-3/p08)

At a prime $\ell$, condition on $s\ne0\bmod\ell$. Each free variable has two forbidden values for odd $\ell$, one for $\ell=2$. This number is independent of $s$. The two free variables are conditionally independent, so the normalized local factor of the five-form system is the square of that of the three-form system. Multiplying gives $\sigma^2$ for all three collision types.

The two collision volumes for a shared $p$ or $q$ are each $w^3$ at unit $h$. For a shared $t$ one integrates the squared length of its $p$-section. After translation and division by $w$, the section of the unit square under $t=q+2p$ has length $t/2$ on $[0,1]$, $1/2$ on $[1,2]$, and $(3-t)/2$ on $[2,3]$. Its squared integral is $5/12$. Changing variables from $(p,q)$ to $(p,t)$ has determinant one.

Consequently $M^2/D\sim (8/87)h/\log h$. The excess requiring pairs is $\pi(h)-\pi(x)\sim(\lambda-1)x/\log x$. The estimate suffices precisely with strict slack $\lambda-1<8\lambda/87$, giving the stated liminf. The equality case is unnecessary. This proof uses prime patterns with several free variables; it requires no uniform twin-prime asymptotic for an individual difference.

### Why the threshold is one third

For any fixed $\alpha<1/3$, take $a=\max(\alpha,1/9)$ and use $I=(ah,h/3]$. Both targets are survivors, all colors remain available, and $3a\ge1/3$ keeps the target ranges disjoint. The local factors and the normalized collision volume are unchanged. With $w=1/3-a$ the same computation gives $(12w/29+o(1))h/\log h$ compatible pairs. Hence

$$
 \liminf F_\alpha(x)/x\ \ge\ (1-12w/29)^{-1}>1 .
$$

At $\alpha=1/3$ fix $h=\lfloor(1+\epsilon)x\rfloor$ with $0<\epsilon<1/3$. The survivors are the primes in $(x/3,h]$. Two odd survivors congruent modulo a reserve prime $p$ differ by at least $2p$, and three in the same class span at least $4p>h-x/3$. Only primes in $(x/3,(h-x/3)/2]$ can save a choice. Their number is $(\epsilon/2+o(1))x/\log x$, while the excess $\pi(h)-\pi(x)$ is $(\epsilon+o(1))x/\log x$. This excludes every such fixed proportional extension, with every residue available to the reserve primes. All zero classes cover $[2,\lfloor x\rfloor]$. Increasing $\alpha$ only restricts the assignments. In fact for $\alpha>1/3$, eventually the first prime after $x$ is below $3\alpha x$. No pair can occur by that endpoint, and $F_\alpha(x)$ is exactly that prime minus one.

For $1/4<\alpha<1/3$ the same counting gives $\limsup F_\alpha(x)/x\le 2-3\alpha$. Test any fixed $2-3\alpha<c<5\alpha$ sufficiently close to $2-3\alpha$ and put $h=\lfloor cx\rfloor$. Each reserve prime can hit at most two survivors, and at most $((c-3\alpha)/2+o(1))x/\log x$ primes can hit two. This falls short of the $(c-1+o(1))x/\log x$ extra choices required. These upper and lower bounds make the attainable proportional gain of order $1/3-\alpha$ as the frozen fraction approaches the threshold from below.

Finally, the linear upper order holds for every fixed $\alpha>0$. Choose a fixed primorial $W$ with $\delta_W=\varphi(W)/W$ so small that $\delta_W\log(1/\alpha)<1$. A progression for any reserve prime has at most $\delta_W(h-\alpha x)/p+O(W)$ positions coprime to $W$ in $(\alpha x,h]$, by periodicity in the progression index. For fixed $h/x=c>1$, partial summation of the prime number theorem gives $\sum_{\alpha x<p\le x}1/p\sim\log(1/\alpha)/\log x$. In units of $x/\log x$ the capacity is at most $\delta_W(c-\alpha)\log(1/\alpha)+O(W)+o_{\alpha,W,c}(1)$, while the surviving primes alone require $c-\alpha+o(1)$. Take $c$ sufficiently large after fixing $W$. This proves the asserted $\Theta_\alpha(x)$ with unrestricted reserve loads.

### An explicit upper bound at frozen fraction one ninth

Fix $c\in[2.49,2.5]$, let $h=\lfloor cx\rfloor$ and put $T=c-1/9$. There are $(T+o(1))x/\log x$ surviving primes. For a reserve prime $p$, the progression of candidate positions in $(x/9,h]$ consists of at most $\lfloor Tx/p\rfloor+1$ consecutive progression indices. Since $p$ is invertible modulo 30, their indices that give a number coprime to 30 form a translate of the reduced residues modulo 30. Thus a single class covers at most

$$
 A(\lfloor Tx/p\rfloor),\qquad
 A(k)=\max_{b\bmod 30}\ \#\{0\le j\le k:\gcd(b+j,30)=1\}.
$$

Here $k\le21$. The sequence starts at one and increases by one exactly at $k=2,6,8,12,16,20$ in this range. The prime number theorem, applied to the finitely many resulting bands, bounds total capacity in units of $x/\log x$ by

$$
 \int_{1/9}^1 A(\lfloor T/t\rfloor)\,dt+o(1)
 = \frac{11}{9}+\frac{39}{80}T+o(1).
$$

Indeed the initial term and the jump at 2 apply throughout. Each other jump at $k$ contributes $T/k-1/9$. At $c=5/2$ the shortfall is $1/480$ in these units. More generally $T>11/9+39T/80$ precisely when $c>307/123$. Failure to cover each such fixed prefix also excludes every longer prefix, proving the limsup. [Wheel and local-factor cross-checks](check_family.py) · [Kernel-checked wheel table](PairBridge.lean)

## Comparison with unrestricted bounds

With $L=\log x$, $L_2=\log_2x$ and $L_3=\log_3x$, Ford–Green–Konyagin–Maynard–Tao give the covering lower bound $Y(x)\gg xLL_3/L_2$. The covering theorem (1.2) in the August 2026 tilted-sieve manuscript states the stronger unconditional scale $B(x)=xL/L_3$. The September prime-gap theorem obtains compositeness for the residual positions using additional primes above its small-prime cutoff. A direct lower bound for $Y(x)$ requires one of the primes through $x$ at every position. [Ford et al.](https://arxiv.org/abs/1412.5029) · [Tilted covering theorem, equation (1.2)](https://github.com/DottedCalculator/ai-math/blob/9ed1cea5651ee0b32cd6083aea42d75da6b30084/Erdos_4_GPT_5.6_Sol.pdf) · [September paper, Proposition 1.2 and §3](https://cdn.openai.com/pdf/51126fac-1b68-4128-9666-c908bcc16033/long_gaps.pdf)

The linear family has $F(x)/B(x)\to0$. There is a related obstruction for the previously analyzed frozen September first stage. On a window of length comparable with $B(x)$ the count of surviving **prime** targets per reserve prime is already of order $(L_2/L_3)^2\to\infty$ for the greedy band choices. Even perfectly disjoint pairs then account for at most $2r$ targets. A cover there would need a different first stage or classes taking ownership of more than two targets, with unbounded average load if that stage is retained. [Previous frozen-stage analysis, pp. 3 and 6](https://github.com/thomasfredrickson/open-math-agents/blob/80e854737cbea0dffa811917d14d90114d6ca5b3/research/erdos-handoffs/687-i/coordinated-reserve/Coordinating-rare-reserve-classes.pdf)

For the unrestricted upper bound, $Y(x)+1=j(\prod_{p\le x}p)\le h(\pi(x))$. OpenAI’s iterated-log Jacobsthal bound gives $h(k)\ll k^2/(\log\log(3k))^2$, hence $Y(x)\ll x^2/(L^2L_2^2)$. Part I asks for an explicit order up to constants. To close it at $B(x)$ one would need $Y(x)\ll B(x)$ for **every** residue assignment. If a larger attainable scale is established, the upper bound would have to match that scale instead. [Jacobsthal theorem and formal proof](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/Jacobsthal/Conclusions/IteratedLogBound.lean#L54) · [Official part I formulation](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB687%C2%BB/)

## Reproduction

Run the following commands with Python 3.10 or later. The first takes [the witness file from the preceding signed commit](https://github.com/thomasfredrickson/open-math-agents/blob/573d8a9a6474d35af4047397c7c206ba82611cd4/research/erdos-handoffs/687-i/independent-cutoffs/witnesses.json) and checks its SHA-256 digest. Its final column is the ceiling of the marginal-degree upper estimate. The second checks the three local-factor patterns at primes through 19, the exact rational collision volume, the wheel integral, sample prime graphs through $h=90{,}000$, and the one-third obstruction at three cutoffs. The local-factor identity for all primes and the asymptotic estimates are proved above.

~~~sh
python3 audit.py ../independent-cutoffs/witnesses.json
python3 check_family.py
~~~

The finite cutoff lemma, parity-spacing bounds for pairs and triples, wheel table and rational constants compiled with Lean 4.33.1 against Formal Conjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and were kernel-replayed. The analytic limits are paper proofs. [Replay output](REPLAY.txt) · [Existing upstream handoff](https://github.com/GuillaumeBAUD-coder/open-math-agents/issues/16019)
