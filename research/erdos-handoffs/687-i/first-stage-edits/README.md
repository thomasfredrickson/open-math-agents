# How many first-stage residue changes buy a longer Jacobsthal interval?

Thomas Fredrickson ([@thomasfredrickson](https://github.com/thomasfredrickson)), with Codex, 27 November 2026.

At the one-third cutoff, changing the forbidden class modulo 2 from even to odd increases the asymptotic endpoint of a cover with singleton completion from $x$ to $16x/9$. More generally, the smallest primes give the greatest reduction in the leading survivor count. With a growing budget of $b$ changes, the optimal endpoint for singleton completion is asymptotic to $e^\gamma(1-\alpha)x\log b/\log\log b$ in the range proved below. At the finite cutoff 8597, changing just three small-prime classes gives **22,565 consecutive covered positions**, 840 more than the preceding handoff. [Previous one-third threshold and conflict audit](https://github.com/thomasfredrickson/open-math-agents/tree/beafe0b5316c23a9a8e99f5e733d0412288fc488/research/erdos-handoffs/687-i/pair-conflicts) · [New finite certificate](gap-8597.json)

## Which intervals and which edits?

Write $Y(x)$ for the greatest length of an interval covered by one residue class for each prime $p\le x$. Fix $0<\alpha<1$. In the restricted problem the interval is **anchored at 2**, with integer endpoint $H=\lfloor cx\rfloor$. Primes $p\le\alpha x$ form the first stage. The default class is zero. An edit gives a prime in a set $E$ a nonzero class $a_p$. The $r=\pi(x)-\pi(\alpha x)\sim(1-\alpha)x/\log x$ larger primes form the reserve.

Write $N_E$ for the number left uncovered after this first stage, with its dependence on $a_p,H,x$ understood. Write $H_{\rm sing}(x,\alpha,b)$ for the greatest endpoint for which some first stage with at most $b$ edits leaves at most $r$ survivors. Each survivor then receives a different reserve prime. A cover using the same prime for several survivors can reach a longer interval.

## A uniform count of every survivor

Let $L=\log x$, $L_2=\log L$ and $L_3=\log L_2$. Fix $K\ge1$ and $0<\kappa<1/(K+2)$. The following estimate is uniform for

$$
1\le c\le L^K,\qquad |E|\le b\le \exp(\kappa L L_3/L_2)
$$

and for every choice of the nonzero classes. For each $p\in E$ take an independent random variable with

$$
\Pr(Z_p=1)=\frac{p-2}{p-1},\qquad
\Pr(Z_p=p^j)=p^{-j}\quad(j\ge1).
$$

Define $M_E=\prod_{p\in E}Z_p$ and $A_E(c,\alpha)=\mathbb E[(c-\alpha M_E)_+]$. Empty products equal one. Then

$$
\frac{N_E}{x/L}=A_E(c,\alpha)(1+o(1))+o(1).
\tag{1}
$$

Both errors tend to zero uniformly in the stated ranges. For bounded $c$ they combine into an additive $o(1)$. For growing $c$ the first error is relative to $A_E$. The probability law encodes a deterministic sieve count. Its value is independent of the particular nonzero residues.

**Proof.** Choose $\kappa<\kappa'<1/(K+2)$ and put $z=\exp(\kappa'L L_3/L_2)$. Reset every edited prime $p>z$ to zero. Changing its two progressions affects at most $2(H/z+1)$ positions, hence $o(x/L)$ in total. Such a prime exceeds $c/\alpha$. Its factor in $A_E$ is exactly $1-1/(p-1)$, since a positive exponent would make the positive part vanish. The product over reset primes is $1+O(b/z)$. We can therefore count with all edits at most $z$.

A surviving integer whose prime factors are all at most $\alpha x$ has all of them in $E$, so is $z$-smooth. Uniformly in the range above there are $o(x/L)$ such integers up to $H$. Indeed, put $u=\log H/\log z$ and $\sigma=1-\log u/\log z$. Rankin's bound gives

$$
\Psi(H,z)\le H^\sigma\prod_{p\le z}(1-p^{-\sigma})^{-1}
\ll H\log z\exp(-u\log u+O(u)).
$$

For the product, $\sum_{p\le z}1/p=\log\log z+O(1)$. Partial summation with $\pi(t)\ll t/\log t$ gives $\sum_{p\le z}(p^{1-\sigma}-1)/p\ll u$, and the higher prime powers contribute $O(1)$ to its logarithm. Here $u\log u=(1/\kappa'+o(1))L_2$, giving the bound $x L^{K+1-1/\kappa'+o(1)}=o(x/L)$. [Rankin estimate in the long-gaps paper, §3](https://cdn.openai.com/pdf/51126fac-1b68-4128-9666-c908bcc16033/long_gaps.pdf#page=3)

All other survivors have a unique representation $n=mq$, where $q>\alpha x$ is prime and $m\le c/\alpha$ is supported on $E$. Uniqueness follows from $H<(\alpha x)^2$. For fixed $m$, count primes $\alpha x<q\le H/m$. A prime $p\mid m$ cannot hit $mq$ with its nonzero class. Each edited $p\nmid m$ excludes one unit class $a_pm^{-1}\pmod p$ for $q$. If $2\in E$ and $2\nmid m$, the count vanishes exactly for large $x$. In all other cases the local product is

$$
V_m=\prod_{p\in E,\ p\nmid m}(1-1/(p-1)).
$$

Apply the fundamental lemma of sieve theory at level $D=x^{1/3}$ to these classes (one can use sifting limit $2z$). The dimension bound is uniform over subsets of the odd primes, since the product of $(1-1/(p-1))^{-1}$ over $w\le p<v$ is $O(\log v/\log w)$ by Mertens' theorem. The sieve parameter $\log D/\log(2z)$ tends to infinity. For squarefree $d$ supported on the sieving primes the Chinese remainder theorem specifies one unit class modulo $d$. Thus the main term is $(\operatorname{li}(H/m)-\operatorname{li}(\alpha x))V_m(1+o(1))$, with additive error bounded by the sum of the absolute progression remainders for $d\le D$.

The Bombieri–Vinogradov theorem in prime-counting form bounds this sum by $O_A(H/L^A)$ for every fixed $A$, by applying it separately at the two endpoints. Whenever the interval is nonempty, both endpoints are at least $\alpha x$, so $D$ lies below the allowed level with any fixed logarithmic saving. Partial summation gives the prime-counting form. For an endpoint $t$, use the von Mangoldt form above $t^{3/4}$, where $D$ lies below the admissible level. Below $t^{3/4}$ the trivial sum over moduli of the maximal errors is $O((t^{3/4}+D)\log^2 t)$ by counting integers in a class. Prime powers contribute $O(D\sqrt{t}\log^2 t)$, also negligible here. Summing over $O_\alpha(L^K)$ possible cofactors gives $o(x/L)$ upon taking $A>2K+2$. The integral for the logarithmic integral difference has integrand $(1+O_K(L_2/L))/L$ throughout. Replacing $H$ by $cx$ in these main terms causes a total normalized error $o(1)$. We obtain the coefficient

$$
\sum_{\substack{m<c/\alpha\\p\mid m\Rightarrow p\in E}}
(c/m-\alpha)\prod_{p\in E,\ p\nmid m}\frac{p-2}{p-1}.
\tag{2}
$$

Indeed $\Pr(M_E=m)=m^{-1}V_m$ for these $m$. This proves (1), including narrow prime intervals and zero local products. [Ford, *Sieve methods*, Theorem 3.6](https://ford126.web.illinois.edu/sieve2023.pdf#page=38) · [Kedlaya, Bombieri–Vinogradov, Theorem 17.1](https://kskedlaya.org/ant/chap-bombieri.html)

## Which primes should move?

Condition on all factors of $M_E$ except for a prime to be added. Put $a=\alpha M_{\rm other}$. If $s=c/a>1$, inserting $p$ lowers the conditional expectation by $aG_p(s)$, where

$$
G_p(s)=k+\frac{s/p^k-1}{p-1},\qquad k=\lfloor\log_p s\rfloor.
$$

For $s\le1$ the drop is zero. The formula follows by summing $p^{-j}\min(p^j-1,s-1)$ over $j\ge1$. On $s\ge1$, the inverse of $G_p$ at $v\ge0$ is $p^{\lfloor v\rfloor}(1+(p-1)\{v\})$. It increases strictly with $p$ at every $v>0$. Thus exchanging a larger prime for an unused smaller one weakly decreases $A_E$, for every value of the other factors. Adding a prime also weakly decreases it. The first $b$ primes therefore attain the minimum of the coefficient among all sets of size at most $b$. Uniformity of (1) gives the same leading formula for the minimum actual survivor count. For one edit and fixed $c>\alpha$ in the stated range, the gap between the coefficients for 2 and 3 is strictly positive. The parity edit eventually wins against every other single edit.

At $\alpha=1/3$, setting $a_2=1$ leaves only even numbers. For $4/3<c<8/3$ the possible cofactors contributing to (2) are 2 and 4. Hence $A_{\{2\}}=3c/4-2/3$. This crosses the reserve density $2/3$ at $c=16/9$. Applying (1) on each side and using monotonicity in the endpoint proves $H_{\rm sing}(x,1/3,1)/x\to16/9$. The preceding zero-edit theorem gave maximal endpoint $(1+o(1))x$ even with unrestricted use of the reserve classes. [Previous threshold proof](https://github.com/thomasfredrickson/open-math-agents/tree/beafe0b5316c23a9a8e99f5e733d0412288fc488/research/erdos-handoffs/687-i/pair-conflicts)

## Sharp length for a growing edit budget

Let $b=b(x)\to\infty$. For any fixed $0<\kappa<1/3$, if $b\le\exp(\kappa L L_3/L_2)$, then

$$
H_{\rm sing}(x,\alpha,b)\sim e^\gamma(1-\alpha)x\frac{\log b}{\log\log b}.
\tag{3}
$$

**Proof.** Take all primes through $y=p_b$ as edits. Write $C_2=\prod_{p>2}(1-1/(p-1)^2)$. Mertens' theorem and elementary factorization give $\Pi(y)=\prod_{3\le p\le y}(p-2)/(p-1)\sim 2C_2 e^{-\gamma}/\log y$. For $T=c/\alpha\le y$, every $m\le T$ is supported on those primes. The zero factor for an odd $m$ leaves

$$
 A_E=\Pi(y)\sum_{\substack{m\le T\\2\mid m}}(c/m-\alpha)g(m),
 \qquad g(m)=\prod_{p\mid m,\ p>2}(1+1/(p-2)).
$$

The sum of $g(m)$ over even $m\le T$ is $(1/(2C_2)+o(1))T$. To see this, expand $g(n)$ as a divisor sum over odd squarefree $d$, with coefficient $h(d)=\prod_{p\mid d}1/(p-2)$. The series $\sum h(d)/d=\prod_{p>2}(1+1/(p(p-2)))=1/C_2$ converges. Sum the expansion over $n\le T/2$, use $g(2n)=g(n)$, then apply dominated convergence. Partial summation gives the harmonic sum over even $m$ as $(1/(2C_2)+o(1))\log T$. The term multiplied by $\alpha$ is $O(c)$ before multiplication by $\Pi(y)$. Consequently, as $c\to\infty$ with $c/\alpha\le y$,

$$
 A_E\sim e^{-\gamma}\frac{c\log(c/\alpha)}{\log y}.
\tag{4}
$$

Take $c=(1\pm\varepsilon)e^\gamma(1-\alpha)\log y/\log\log y$ for fixed $0<\varepsilon<1$. Both endpoints satisfy $c\le L$ and $T\le y$ eventually. Equations (1) and (4), and the exchange argument for the upper bracket, put the minimum survivor count on opposite sides of $r$. Monotonicity in $H$ and $\log p_b\sim\log b$ give (3).

For $b=\lfloor(\log x)^B\rfloor$ with fixed $B>0$, the length is asymptotic to $e^\gamma(1-\alpha)B x L_2/L_3$. At $b=\lfloor\exp(\kappa L L_3/L_2)\rfloor$, it is asymptotic to $e^\gamma(1-\alpha)\kappa x L L_3/L_2^2$. This reaches the classical Rankin order within the anchored family and specifies the constant for the given edit budget.

## What survives when reserve primes can cover several positions?

For fixed $\alpha,K$ there is $\eta>0$ such that a full cover of $[2,\lfloor cx\rfloor]$, with $c\to\infty$ and $c\le L^K$, requires $\log(b+2)\ge\eta(\log c)^2$ for all sufficiently large $x$, even allowing each reserve class to cover as many survivors as it contains.

**Proof.** Each reserve prime $p$ has at most $c/\alpha+1$ representatives in the interval in any chosen class. Write them as $n_0+jp$ with $j$ in an interval of integers. For each small prime $\ell\le c^{1/20}$, the first stage excludes one residue for $j$, since $p$ is invertible modulo $\ell$. For each squarefree product of the $\ell$, the count in the forbidden joint class is the interval length divided by that product, with error at most one. The upper-bound sieve with level $c^{1/2}$ and the Mertens product therefore bounds the survivors in the progression by $O_\alpha(c/\log c)+O(c^{1/2})$. The sieve dimension is one and the level parameter is a fixed 10, so only a bounded upper factor is needed. Summing over reserve primes gives capacity at most $C_\alpha c x/(L\log c)$ for some constant $C_\alpha$. [Ford, Theorem 3.6](https://ford126.web.illinois.edu/sieve2023.pdf#page=38)

Test the larger budget $b_0=\lceil\exp(\delta(\log c)^2)\rceil$ with fixed $\delta>0$. It lies in the range of (1) for any fixed $K$ and large $x$, and $p_{b_0}>c/\alpha$. By (1), (4), and optimality of the prefix, the minimum survivor count for this budget is asymptotic to $(e^{-\gamma}/\delta)c x/(L\log c)$. Its normalized main term tends to infinity, so the additive error in (1) is harmless. Choose $\delta$ small enough that this exceeds the capacity. Every smaller budget also fails, proving the assertion. In particular, at $c=L/L_3$ every budget bounded by a fixed power of $\log x$ fails in the anchored coordinates.

For unrestricted locations, the Chinese remainder theorem changes the interpretation of an edit. Given classes $a_p$, choose $t\equiv a_p\pmod p$ for every first-stage prime. Translating every position and every residue class by $-t$ sets all first-stage classes to zero and preserves the whole cover. Thus a zero-edit description with a freely chosen interval origin can represent any unrestricted witness. An anchored cover supplies a lower bound for $Y(x)$, and the anchored obstruction gives no upper bound for $Y(x)$.

At the largest budget proved in (3), the guaranteed length is still $o(xL/L_3)$. The direct tilted covering theorem already gives $Y(x)\gg xL/L_3$. The iterated-log Jacobsthal theorem gives $Y(x)\ll x^2/(L^2 L_2^2)$. Determining a common order for unrestricted lengths, as required by Erdős 687(i), remains open. [Tilted covering theorem, Eq. (1.2)](https://github.com/DottedCalculator/ai-math/blob/9ed1cea5651ee0b32cd6083aea42d75da6b30084/Erdos_4_GPT_5.6_Sol.pdf) · [Iterated-log upper bound](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/Jacobsthal/Conclusions/IteratedLogBound.lean#L54) · [Problem statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB687%C2%BB/)

## Six certificate tests and the new finite gap

These tests use $\alpha=1/2$. The anchored tests take $[2,h+1]$ with $h$ the previously certified length. The original-coordinate tests keep the signed interval and the lower-half classes in the earlier Weeks/Brunel-seeded handoff. Each numeric entry after the length counts **first-stage survivors**. “Original best” allows one change to the original first stage. “Tail preserved” also requires the unchanged reserve classes to complete the original interval. The four-edit column uses residue 1 at 2, 3, 5 and 7. [Six pinned input witnesses](../independent-cutoffs/witnesses.json) · [Alben Weeks's release](https://github.com/albenweeks/JacobsthalFunction/releases/tag/v1.0-paper) · [François Brunel's seed data](https://github.com/francoisbrunel/open-math-agents/blob/c742cbe0d80c9248f992c066e4559bdcb5eba038/research/erdos687/ExtensionsSemences687.json)

| Cutoff | Length $h$ | Anchored zero | Anchored best one (parity) | Anchored four | Original | Original best one | Tail preserved |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 383 | 1,357 | 174 | 115 | 109 | 61 | 60 | 61 |
| 463 | 1,527 | 191 | 120 | 116 | 72 | 71 | 72 |
| 1013 | 3,869 | 440 | 277 | 215 | 141 | 140 | 141 |
| 2741 | 8,809 | 878 | 501 | 328 | 347 | 344 | 347 |
| 3571 | 10,363 | 995 | 528 | 339 | 388 | 385 | 388 |
| 8597 | 21,725 | 1,846 | 872 | 510 | 908 | 903 | 904 |

For an edit of $p$, the released positions are those formerly covered only by $p$ in the first stage. The newly covered positions are old survivors in the new residue. The difference gives the exact change in count. A move preserves the full old cover exactly when the old reserve covers every released position. At 8597 the move to 368 modulo 577 attains 903 and leaves one uncovered position with the old reserve. Moving instead to 150 modulo 1049 gives 904 and retains full coverage. Independent exclusion-mask enumeration checks the one-edit optima. [All moves and counts](edits.json) · [Two replay methods](REPLAY.txt)

**A longer cover.** On $[2,22563]$ use nonzero residues $1\bmod 2$, $2\bmod 3$, $1\bmod 5$, and zero at each other prime through $8597/2$. Exactly 480 positions survive. Assign each in increasing order to the corresponding prime in the increasing list of 480 reserve primes. Those same classes cover $[-1,22563]$, with both adjacent positions uncovered. After a CRT translation, the two endpoints are consecutive members of the ordered sequence of integers coprime to the primorial $8597\#$. Their difference is 22,566. Thus $Y(8597)\ge22565$ and $j(8597\#)\ge22566$. The preceding handoff certified 21,725 covered positions. The identified Brunel and Weeks runs have lengths 16,369 and 15,235 on endpoint replay. The new finite lower bound uses an independently specified first stage and singleton assignments. The unrestricted optimum at this finite cutoff is undetermined here. [New CRT and residues](gap-8597.json) · [Previous signed comparison](https://github.com/thomasfredrickson/open-math-agents/tree/573d8a9a6474d35af4047397c7c206ba82611cd4/research/erdos-handoffs/687-i/independent-cutoffs)

## Reproduction and verification scope

Run the following from this directory with Python 3.10 or later. The first two scripts check the SHA-256 digest of the preceding input. The second independently enumerates one-edit optima, reconstructs the new CRT shift in closed form, and takes gcds at every position. The third uses exact rational model coefficients and, at three growing cutoffs, checks progression marking against independent enumeration by largest prime factor.

```sh
python3 audit_edits.py ../independent-cutoffs/witnesses.json
python3 verify.py ../independent-cutoffs/witnesses.json
python3 check_model.py
```

At $x=900000$ and $H=3x$, the zero sieve leaves 170,648 positions. Editing the first four primes leaves 42,481 with all new residues 1, and 42,536 with each new residue $p-1$. The common leading term is 40,173.2. The nonzero residues affect finite counts. The uniform asymptotic estimate is a paper proof.

The official finite inequality $22565\le\mathrm{Erdos687.Y}\ 8597$ was compiled with Lean 4.33.1 and kernel-replayed against Formal Conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. In that checkout's Lean environment, compile the preceding `TransferDivisors.lean` to `TransferDivisors.olean` on the Lean search path, compile `EditedGap8597.lean` likewise, then run `leanchecker -v EditedGap8597`. [Lean certificate](EditedGap8597.lean) · [Shared checker](../independent-cutoffs/TransferDivisors.lean) · [Replay output](REPLAY.txt)
