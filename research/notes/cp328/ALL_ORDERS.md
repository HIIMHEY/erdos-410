# CP328 · A transfer cutoff on every slow subsequence

Solo Codex solver. Unconditional paper argument with [finite checks](CHECKS.md), awaiting independent review. This supersedes the unfinished [draft](TRANSFER.md). The argument splits the target range **before** forming pairs. On each interval a sieve on the second prime controls the Fourier coefficients of the first. The same classification of orders controls both the count of individual hits and the weighted tail of pairs.

## 1. Result

For any integer \(a>1\) set \(L=\log a,\ A=\log L,\ B=\log A,\ S=\{q\text{ prime}:q\mid\sigma(a)\},\ G=\sum_{q\in S}1/q\). Take \(L\) sufficiently large. Fix \(C\ge1\). Let
\[
 F(R)=\sum_{\substack{p^{d_p-1}\parallel a,\ d_p>1\\p\le CL}}
          \sum_{q\le R}v_q(U_{d_p}(p))\log q,\qquad U_d(p)=1+p+\cdots+p^{d-1},
\]
where \(p,q\) are primes. Define
\[
 R_-=\frac{\sqrt{LA}}B,\qquad
 \delta=\frac GB+\frac1{\sqrt{AB}},\qquad
 R_*=\frac{\sqrt L\,A}{\delta}
       =\frac{\sqrt L\,A B}{G+\sqrt{B/A}} .
\]
If \(G\le1/4,\ R\ge R_-\), then uniformly
\[
 \boxed{\displaystyle
     \frac{F(R)-F(R_-)}L\ll_C (R/R_*)^{2/3}+ B A^{-1/4}.}             \tag{1}
\]
Consequently, along **any** sequence with \(L\to\infty,\ G\to0\),
\[
               F(R)=o(L)\quad\text{for }R=o(R_*).                   \tag{2}
\]
In particular (2) holds for **every fixed multiple** of \(\sqrt L\,\log L\,\log\log L\). The old [CP306 (1)(i)](../cp306/PAIR_ENERGY.md) supplies \(F(R_-)=o(L)\) under precisely these limiting conditions, including all multiplicities. See the [CP309 review](../cp309/AUDIT_CP301_308.md). This proves (2) from (1) by monotonicity, also for \(R<R_-\). The pointwise strip estimate (1) has no limit condition on \(G\).

## 2. Initial reductions

Since \(F(R)\le\log\sigma(a)\le L+\log(1+L)\), we can take \(R\le R_*\). Then \(R_*\le\sqrt L\, A^{3/2}\sqrt B\le\sqrt L\,A^2\). Cover \((R_-,R]\) by its intersections with \((Q/2,Q]\), for \(Q=R, R/2,\ldots>R_-\). There are \(O(B)\) intervals. Remove the following terms once across the entire strip.

* The total from \(v_q(U_{d_p}(p))\ge2\) is \(O(LV^{-1/2})\) by [CP303 (1)](../cp303/POWER_TAILS.md), since its \(V=\exp(c A/B)\) with fixed \(c>0\) satisfies \(V^4<R_-,\ CL<LV,\ R_*<\sqrt L V\) eventually.
* At \(h=\operatorname{ord}_q(p)=1\) we have \(q\mid d_p\) and the valuation is \(v_q(d_p)\) by lifting at the odd prime \(q\). Even charging \(\log d_p\) for every such row costs \(O(L A/R_-)\), by \(d_p\ge R_-\) and \(\sum_p d_p\ll L\). The case \(p=q\) never gives a hit.
* Single copies from \(p\le L^{1/6}\) cost \(O(L^{1/6}R_* A)\) by counting all pairs. On the remaining rows \(\sum d_p\ll L/A\).
* For \(h>q^{2/3}\), \(q=1\bmod h\) and \(q<h^{3/2}\) give at most \(\sqrt h\) choices of prime per order. Such a row has \(d_p\ge h\ge R_-^{2/3}\). Its normalized cost relative to its own input is \(O(\tau(d_p)/\sqrt{d_p})\), by summing over the divisors of \(d_p\) and using \(\log p>A/6\). Use \(\tau(d)\ll d^{1/4}\). This is also the elementary order estimate used in [CP306 §2](../cp306/PAIR_ENERGY.md).

After division by \(L\) these costs together are \(O_C(A^{-1})\). Every remaining hit has odd \(h>1,\ h\mid d_p,\ h\le q^{2/3}\). In fact all the remaining \(d_p\) are odd because \(\sigma(a)\) is odd and \(p>2\).

## 3. Distinct pairs on one interval

For each order let \(\mathcal Q_h\) consist of the interval's selected primes \(q\in S\) with \(h\mid q-1,\ h\le q^{2/3}\), and write \(N_h=|\mathcal Q_h|\). Throughout,
\[
                       N_h\ll Q/(\varphi(h) A)                      \tag{3}
\]
by Brun–Titchmarsh, since on a nonempty set \(h\le Q^{2/3}\) and \(\log(Q/(2h))\gg A\). For an integer \(x\) let \(n_h(x)\) be the number of these primes at which \(x\) has exact order \(h\), with the test false for a multiple of the prime.

Take any set of remaining orders all exceeding \(D\ge A^{1/2}\). On actual rows with \(h\mid d_p\) we have
\[
       \sum_{p,h}\varphi(h)\le\sum_p(d_p-1)\ll L/A .
\]
Terms with \(n_h(p)=1\) therefore cost \(O(A^{-1/4})\) after normalization, since \(\varphi(h)\ge\sqrt{h/2}\) by prime powers. When \(n_h(p)\ge2\), use \(n_h(p)^2\le2n_h(p)(n_h(p)-1)\). By Cauchy with the preceding weight, the square of this remaining normalized cost is bounded up to an absolute factor by
\[
 \mathcal J=\frac{A}{L}\sum_h\frac1{\varphi(h)}
      \sum_{\substack{q,r\in\mathcal Q_h\\q\ne r}}N(q,r;h),            \tag{4}
\]
where \(N(q,r;h)\) counts primes \(L^{1/6}<p\le CL\) passing both tests. Enlargement to other inputs takes place after Cauchy. A hit with \(q\in\mathcal Q_h\) need not have valuation one in this enlarged count. This can only increase the bound.

For \(h\le A^{512}\) use [the inverse-frequency estimate (3)](INVERSE_FREQUENCIES.md) on all **integers** through \(P=CL\). We have \(Q^2/P\ge A/(CB^2)\to\infty,\ Q^2/P=o(Q)\) and \(h\le(\log Q)^{513}\) eventually. With (3) above this gives
\[
 \sum_{q\ne r}N(q,r;h)
 \ll_C (L\varphi(h)^2/Q^2) N_h^2+(Q/A) N_h
 \ll_C L/A^2+Q^2/(\varphi(h) A^2).
\]
For any such order set \(\mathcal D\), (4) is thus
\[
             \mathcal J\ll_C B/A+
              \frac{Q^2}{L A}\sum_{h\in\mathcal D}\varphi(h)^{-2}.    \tag{5}
\]
Here \(\sum_{h\le x}1/\varphi(h)\ll\log(2x)\) follows by dyadic summation of \(\sum_{h\le x}(h/\varphi(h))^2\ll x\) proved in [the weight estimate](SHORT_ORDERS.md).

## 4. Choice of the cutoff separately in each family

Let \(z=Q/R_*\le1\). For each of the four families of [short orders, (2)](SHORT_ORDERS.md) choose its \(\rho\), and set
\[
                        D=A\rho\,\delta^{-2} z^{2/3}.
\]
Uniformly \(D\le 2A^2 B\le A^3\). Since \(\rho\ge\delta,\ Q>R_-\),
\(D\ge A^{2/3}\delta^{-1/3} B^{-2/3}\ge A^{1/2}\) eventually.
By [the single-interval estimate and the weight table](SHORT_ORDERS.md), orders in this family up to \(D\) cost
\(O_C(D\delta^2/(A\rho))=O_C(z^{2/3})\) after normalization. For the rest of the family (5) gives
\[
          \mathcal J\ll_C B/A+Q^2\rho/(L A D)=B\,O_C(1/A)+O_C(z^{4/3}).
\]
After taking square roots and restoring the single hits of §3, the interval costs \(O_C(z^{2/3}+A^{-1/4})\) over all four families. The factor accounting for rare orders entered twice, in the first moment and again in the pair sum. Bounding the pair tail by that of **all** orders would lose the second saving.

## 5. Orders above the logarithmic range

The remaining \(A^{512}<h\le Q^{2/3}\) require a uniform strip bound even when \(G\) is fixed. We use [CP306 (3)](../cp306/PAIR_ENERGY.md) directly with a small sieve on the source. Invoking only the limiting conclusion of CP306 (1)(ii) here would require \(G\to0\).

Use the Selberg coefficients of [the inverse-frequency proof §2](INVERSE_FREQUENCIES.md) with support \(Z=h^{1/100}\) and coprimality parameter **one**. Thus the sieve square majorizes primes \(p>L^{1/6}\), \(\sum|\lambda_d|\ll Z^2\), and \(\sum_{d,e}\lambda_d\lambda_e/[d,e]\ll 1/\log h\). For \(v=[d,e]\), sum over integers divisible by \(v\) through \(CL\). All \(q,r\) are prime to \(v\), as \(Z^2<Q/2\). The CRT main term for each pair is \(CL\varphi(h)^2/(vqr)\). The sum of absolute errors for fixed \(v\) is \(O_C(Q^2 A h^{-1/8})\) by CP306 (3), since \(h\le\min(q,r)^{2/3}\). That bound there counts unordered pairs, which only costs a factor two. After summing the coefficients and using (3) of the present proof,
\[
           \sum_{q\ne r}N(q,r;h)\ll_C
             \frac{L}{A^2\log h}+ Q^2 A h^{-17/200}.
\]
Indeed \(-1/8+4/100=-17/200\). In (4) the main terms cost \(O_C(B/A)\), using
\(\sum_{2\le h\le L}1/(\varphi(h)\log h)\ll1+\log\log L\) by dyadic summation. The errors cost
\[
 O_C\left(\frac{Q^2 A^2}{L}
    \sum_{h>A^{512}}\frac{h^{-17/200}}{\varphi(h)}\right)
 \ll_C A^{6-512(17/200)}\ll A^{-30}.
\]
This covers the full tail with room for the single hits. Summing §§4–5 over the intervals uses \(\sum_Q (Q/R_*)^{2/3}\ll(R/R_*)^{2/3}\) and \(O(B)\) copies of the uniform \(O_C(A^{-1/4})\) error. This proves (1).

## 6. Slow bands and entire prefixes

Write \(a_{t+1}=\sigma(a_t)\), \(L_t=\log a_t,\ g_t=L_{t+1}-L_t\) and \(G_{t+1}=\sum_{q\mid a_{t+1}}1/q\le2g_{t+1}\). On each band with \(N\) steps, \(H\le L_t<2H\) at both endpoints and \(M=N/H\to\infty,\ H\to\infty\), or each prefix with \(M=T/L_T\to\infty\), let \(A_t=\log L_t,\ B_t=\log A_t\). For every \(c>0\) fixed the mean normalized transfer vanishes from \(p\le CL_t\) to
\[
 q\le c\sqrt{L_t}\, A_t B_t.
\]
It also vanishes to the possibly larger cutoff
\[
       q\le\eta\,\frac{\sqrt{L_t}\, A_t B_t}{M^{-1}+\sqrt{B_t/A_t}}      \tag{6}
\]
for any positive \(\eta\to0\) along the bands or prefixes. Early dates with undefined logarithms may use arbitrary cutoffs. One may replace \(L_t\) in the output cutoffs by \(L_{t+1}\).

Indeed omit the last step at unit-order cost divided by the window length. On the remaining dates \(G_{t+1}\) averages \(O(1/M)\) by telescoping. The fraction with \(G_{t+1}>1/4\) is \(O(1/M)\), and \(F_t/L_t\) is bounded. The CP306 base cutoff has vanishing mean by its sequential result and this same average gain bound. In detail, for any tolerance there is a fixed large height and fixed small reciprocal cutoff sufficient for CP306 by contradiction. Low heights have negligible frequency since \(a_t\ge a_0+t\), and Markov controls the large reciprocal sums. In (1) the fixed-multiple case follows by concavity and \(\sqrt{B_t/A_t}\to0\). For (6) the ratio to \(R_*\) is at most \(\eta(1+M G_{t+1})\), so the mean of its power \(2/3\) is \(O(\eta^{2/3})\). Use the base cutoff when the requested one is smaller. The error \(B_t A_t^{-1/4}\) tends to zero in mean. Finally \(L_{t+1}/L_t\to1\) uniformly at large height by the harmonic bound, giving the stated substitutions.

By the [CP305 mass inequality](../cp305/TARGET_SIEVE.md), along every such subsequence the upper limit of the mean sum of the input and output log shares at these cutoffs is at most one. In particular, full mean mass through \(CL_t\) would force vanishing mean mass at the output cutoff. Inputs above \(CL_t\) may still supply these primes, and larger outputs can recycle. Neither the positive lower exponential rate for each seed nor the full root limit follows.
