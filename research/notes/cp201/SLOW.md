# Valuations seen from a slow sequence of times

Unconditional paper deductions about the inclusive sum of divisors. Fix one \(n\ge2\), write \(a_t=\sigma^t(n)\), \(L_t=\log a_t\), \(g_t=L_{t+1}-L_t\), and assume along \(T_j\to\infty\) that \(L_{T_j}/T_j\to c<\infty\). This is the precise obstruction to #410 after extracting a subsequence. The case \(c=0\) is the obstruction to a strictly positive lower exponential rate.

## 1. How much remains visible

Use the uniform time origin and the two-sided stationary limit in PROFILES §2 (local archive). Write \(e_p(s)\) for a coordinate, allowing infinity. Extend \(g(p,e)=\log\sum_{i=0}^e p^{-i}\) continuously at infinity. Each fixed finite sum is continuous and nonnegative. Its empirical expectation is bounded by \((L_{T_j}-L_0)/T_j\), so
\[
 {\bf E}\sum_p g(p,e_p(0))\le c,\qquad
 {\bf E}\sum_{p:e_p(0)>0}1/p\le \frac{c}{2\log(3/2)}.                 \tag{1}
\]
Use monotone convergence after passing to the limit at a fixed cutoff and the minimum of \(p\log(1+1/p)\) at 2. In general the coefficient of \(c\) in the second bound cannot just be dropped by comparing each Euler factor at exponent one.

If the frequency of even terms tends to zero along these prefixes, almost surely 2 is absent and every **finite** positive exponent is even at every integer date. Indeed any odd exponent at an odd prime forces an even successor. An infinite coordinate may still occur. Now the second bound holds with \(c\) itself since \(\log(1+x+x^2)\ge x\) on \(0\le x\le1\) by differentiation.

If \(c=0\), all fixed coordinates vanish almost surely. In the actual prefixes every fixed prime occurs with frequency tending to zero, directly by its gain. The number of dates that are not odd squares is at most twice the number of even dates plus one. The same conclusion holds for the failure of any fixed window of rough odd squares at a uniform origin, with any fixed roughness threshold. Thus to prove exponential growth by parity it suffices to exclude **upper density one** of odd squares. Exclusion of an eventual odd tail alone does not imply this.

## 2. Retaining the finite divisors of a diverging length

Assume now the actual widths \(\omega(a_t)\) are tight along the slow sequence. Enlarge the compactification before taking the limit by the width itself in \(\mathbb N\cup\{\infty\}\) and by bits \(1_{d\mid 1+v_p(a_t)}\) for every fixed prime \(p\), integer \(d\ge1\) and time shift. This is still a countable compact metric product. The shift argument is identical. The sampled width limit \(W_s\) is finite almost surely. All assertions below concern a simultaneous full-measure set at all integer times. One may approximate each such path by actual windows with times tending to infinity. Indeed deletion of any bounded initial times does not change the limit, so it is supported on the intersection of the closures of these tails.

At each site the limiting divisors form exactly the divisor set of a **finite** integer \(D_p(s)\). They contain 1, are downward closed and closed under lcm by finite tests. For any retained \(d\), every prime in \(U_d(p)\) occurs in the finite support at time \(s+1\) by geometric divisibility. With this support and \(p\) fixed, lifting as in PROFILES §1 bounds each valuation by a fixed constant plus \(v_r(d)\). Hence \(p^{d-1}\le U_d(p)\le C d\) with \(C\) allowed to depend on the limiting path, date and prime. This proves finiteness and the lcm gives the assertion. At finite exponents \(D_p=e_p+1\). At infinity \(D_p\) may be 1. Under zero even frequency all these lengths are odd since the actual source and successor are almost surely odd in the limit, and the bit testing divisibility by 2 would imply an even successor for an odd base.

For a fixed receiver \(r\) and \(k\ge1\), divisibility \(r^k\mid U_m(p)=1+\cdots+p^{m-1}\) is impossible for \(r=p\). Otherwise it is equivalent to
\[
             \operatorname{ord}_{r^{k+v_r(p-1)}}(p)\mid m .
\]
Hence each fixed sender's contribution to a fixed receiver stabilizes **exactly** to \(v_r(U_{D_p}(p))\), even at infinite source exponent. This argument uses both the positive and the negative divisibility tests. In particular the finite integer
\[
                 b_s=\prod_p p^{D_p(s)-1}
\]
satisfies \(v_r(\sigma(b_s))\le e_r(s+1)\) for all \(r\). Finite support follows from \(W_s<\infty\). A large exponent cannot in general be replaced by its limiting finite length on the receiving side.

## 3. What a nonzero finite profile requires

If \({\bf P}(b_0>1)>0\), there must be a **fixed pair** \(p\ne r\) of positive joint probability with
\[
 D_p(0)>1,\quad r\mid U_{D_p(0)}(p),\quad e_r(1)=\infty,\quad
 v_r(\sigma(b_0))>D_r(1)-1 .                                        \tag{2}
\]
Otherwise \(\sigma(b_s)\mid b_{s+1}\) almost surely. The strict increase test on \(b_s/(1+b_s)\) in PROFILES would give \(b_0=1\). Any violating prime has infinite receiving exponent, and it has at least one supplier in the finite product. Countability gives a fixed pair.

If \(b_0=1\) almost surely, every visible positive valuation is infinite and has limiting length 1. Its whole supply comes from moving primes since all fixed suppliers contribute zero. In both alternatives an infinite receiving coordinate requires at least one moving supplier sending arbitrarily many copies. Along approximating actual windows only boundedly many sources are available, each fixed source has a stabilized contribution, and we can choose the largest contributor.

Under zero even frequency, such a supplier \(q\) for fixed \(r\) must, on a subsequence, have one fixed odd order \(d>1\) modulo \(r\), and
\[
                v_r(q^d-1)\to\infty,\qquad d\mid 1+v_q(a_t).
\]
Indeed \(v_r(1+v_q(a_t))\le W_{s+1}+1\) eventually on the approximants by the distinct factor argument of PROFILES §1. The case of order one gives only this bounded quantity. Apply lifting in the remaining cases and use \(d\mid r-1\). In particular no prime with \(r-1\) a power of 2 can carry such an infinite exponent. A positive-probability infinite coordinate gives positive limiting upper frequencies of arbitrarily large contributions beyond **every** fixed cutoff, with a common positive lower bound for those upper frequencies by taking a fixed width cutoff on a positive-probability subevent. For a fixed contribution threshold and source cutoff one can also argue by contradiction using convergence to the limiting profile on the compact space. Equivalently, include the maximum individual contribution from beyond each cutoff as an additional compactified coordinate before passing to the limit.

In particular, with tight widths and the controlled inputs of PROFILES §2, the limit is zero. If also \(\log(1+\omega(a_t))\) is uniformly integrable in the time samples, then \(c=0\). Indeed the expected gain from primes above \(Y\) tends uniformly to zero by splitting at width \(K\). Below that width it is at most \(K/(Y-1)\). At all widths it is at most \(\log(1+\omega(a_t))\) by comparing the ordered primes to \(2,3,\ldots\) in the Euler product. Thus (1) has equality in its first comparison. In particular a **bounded-width** slow subsequence with controlled inputs and positive limiting slope is impossible. Zero slope still requires an arithmetic exclusion of the all-escaping rough odd-square windows.

## 4. Infinite support with finite exponents

Drop width tightness. Suppose only that no fixed coordinate is infinite almost surely. For a finite cutoff \(Y\) put \(b_{Y,s}=\prod_{p\le Y}p^{e_p(s)}\), \(X_s=\log b_{Y,s}\), \(G_s=\log(\sigma(b_{Y,s})/b_{Y,s})\). Let \(O_s\) be the log of the part of \(\sigma(b_{Y,s})\) above \(Y\), and
\(I_s=\sum_{p\le Y}(e_p(s+1)-v_p(\sigma(b_{Y,s})))\log p\ge0\).
The finite cylinder proof in PROFILES gives the inequality. Identically
\[
                       X_{s+1}-X_s=G_s+I_s-O_s .
\]
The positive and negative parts of the left side have equal expectations, possibly both infinite. Truncate both \(X\)'s at the same level, use stationarity, then monotone convergence separately on both parts. Thus
\[
                          {\bf E}O_s={\bf E}(G_s+I_s)                 \tag{3}
\]
as extended nonnegative numbers. If either side is finite the other is finite by the same argument. Any nonzero visible profile requires a positive expected outgoing log weight across **every sufficiently large cutoff**, bounded below by the expected gain of a fixed occupied prime. In particular, vanishing expected export along any unbounded sequence of cutoffs forces the zero profile. The finite reciprocal budget (1) alone does not make that export small. This differs from cp028 (local archive), which assumes tight *exact rational* abundance values.
