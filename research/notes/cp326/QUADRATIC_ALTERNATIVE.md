# CP326 · A two-step restriction on recycling through small prime factors

Solo Codex solver work, unconditional paper proof with [finite controls](../../experiments/cp326/check_multiplicity.py). Independent review is pending. We use the inclusive divisor sum \(a_{t+1}=\sigma(a_t)\), with \(L_t=\log a_t\) and \(g_t=L_{t+1}-L_t\). All exponents are the full exponents after merging. The positive lower exponential rate and the root limit of Erdős #410 remain open.

The issue in [CP325](../cp325/QUADRATIC_COLLISION_FOREST.md) was that the other copies required at a prime could come from a different scale. We count all those copies at their actual exponents, then track the factors of the remaining quadratic packets one step farther. One consequence concerns arbitrary orbits on which all sufficiently late terms have exponents two and four only. If all their non-rising quadratic bases are \(o(L_t^{3/2})\) uniformly, the seed has a positive lower exponential rate. There is no common prime interval assumption on the quartics or on the rising quadratics. Section 3 gives an estimate with unrestricted exceptions, including arbitrarily high exponents at small primes.

## 1. Counting all receiving copies

Take \(N\) steps with \(H\le L_t<2H\) for \(0\le t\le N\). Write \(\langle b\rangle=N^{-1}\sum_{0\le t<N} b_t\). A share at time \(t\) means the sum of \(e_p\log p/L_t\) over the specified prime powers \(p^{e_p}\parallel a_t\).

* \(w_t\) is the share at \(e_p=2\) with some prime \(q(p)>p\) dividing \(F(p)=p^2+p+1\). These are the rising rows.
* \(n_t\) counts the remaining, non-rising \(e_p=2\) share.
* \(b_t\) counts \(e_p=4\) and \(z_t\) counts all other exponents, so \(w_t+n_t+b_t+z_t=1\).

With absolute constants, writing \(w,n,b,z\) for their time means,
\[
     \boxed{29w+7n\le 9+O((H+1)/N),\qquad
              n+\frac{29}{24}z\ge\frac14-O((H+1)/N).}               \tag{1}
\]
In particular \(w\le9/29+O((H+1)/N)\) with no prime span restriction. A squarefree semiprime \(F(p)\) always contributes to \(w_t\), since \(p^2<F(p)<(p+1)^2\). The earlier factor-four estimate in CP325 also bounds individual steps and supplies a separate squareclass estimate.

**Proof.** Restrict first to \(0\le t\le N-3\) with \(a_t,a_{t+1},a_{t+2}\) coprime to 30. This loses \(O(H+1)\) dates, since a factor \(2,3\) or \(5\) earns at least \(\log(6/5)\) on its outgoing step. The successor is an odd square by parity of its divisor sum. Each quadratic source is \(2\bmod3\), and every factor of \(F(p)\) has order three for \(p\), hence is \(1\bmod3\). Its exponent in \(a_{t+1}\) is even and cannot be two, which would put 3 in \(a_{t+2}\).

The larger prime \(q(p)\) is unique and occurs once by the consecutive squares bound. If two sources below it supplied it, their sum would be \(q(p)-1\), impossible modulo 3. This is [CP239 Q1](../cp239_draft/QUADRATIC.md). Write \(u_t,v_t\) for the sum of \(\log q(p)/L_{t+1}\) over those selected primes of full exponent four and at least six, respectively. Put both sums equal to zero at discarded dates. On retained dates
\[
      w_t L_t\le2(u_t+v_t)L_{t+1},\qquad
      4u_t\le b_{t+1},\qquad 6v_t\le z_{t+1}.                       \tag{2}
\]
A quartic source contributes only to primes \(1\bmod5\) by order five since 5 is absent. Those cannot have exponent four, which would put 5 on the following date. Its outgoing packet is larger than its input. Count all these quartic outputs, the whole quartic part of the successor, and one copy per selected prime in \(v_t\). The last copies came from quadratic sources. Even if a quartic also feeds that prime, the copies are disjoint. Thus
\[
                      b_t L_t+(b_{t+1}+v_t)L_{t+1}\le L_{t+1}.       \tag{3}
\]

Write \(v=\langle v_t\rangle\). Replacing the two denominators costs \(O(g_t/H)\) at each retained date, with sum \(O(1)\). Each time shift costs at most one endpoint per sum. Up to \(O((H+1)/N)\) we obtain
\[
             w\le b/2+2v,\qquad 6v\le z,\qquad 2b+v\le1.              \tag{4}
\]
Hence \(8w+2n\le2+b\) and \(2w+7b\le4\), proving the first bound in (1). Also \(1\le n+z+3b/2+2v\le n+z+3/4+5v/4\), giving the second. Equality is possible in (4) as a system of scalar inequalities at \((w,n,b,z,v)=(9,0,14,6,1)/29\). This is no assertion of existence of compatible factors.

## 2. The size of the missing factor

Set \(M=N/H\ge64,\ J=\log H,\ A=\log N,\ R=\sqrt M\). Fix \(0<\theta<1/2\). For a parameter \(H^{-1/2}\le \eta\le1\) put
\[
 X=H^\theta,\qquad Y=\eta\max(H,N/A),\qquad B=H^{2-2\theta}/J^{18}.
\]
The following three numbers are again time means of shares.
\[
 \begin{array}{c|l}
 D& e_p=2,\ F(p)\text{ non-rising},\ p+1>Y^{3/2}\\
 Z& e_p\ge6,\ p>X\\
 E& p\,e_p\ge B
 \end{array}
\]
Here \(p\,e_p\) denotes a product, distinct from the prime power \(p^{e_p}\). The sets may overlap. Then for \(H\) sufficiently large depending on \(\theta\),
\[
 \boxed{\displaystyle
 \frac14\ \le\ D+
 \left(\frac{29}{24}+6(1/\theta+2)\right) Z+
 \left(\frac{29}{6}+\frac{24 A}{\log M}\right) E+
 O_\theta(\eta+M^{-1/2}+1/J).}                                     \tag{5}
\]
No hypothesis on exponents, width, or largest prime enters (5). The term \(E\) can be dropped if the mean number of copies at \(p\le X\) is \(o(H/A)\), at a cost \(o(1)\) in (5). In particular for fixed bounded exponents it can be dropped with \(O_{\theta,e_{\max}}(1/J)\) cost by the argument below, even if \(A/J\) is unbounded.

**Proof.** Discard the last two source dates and all \(t\) for which any of \(a_t,a_{t+1},a_{t+2}\) has a prime at most \(R\). Each such occurrence costs at least \(1/(2R)\) in log gain and the gain budget is \(H\). The fraction discarded is \(O(M^{-1/2}+1/N)\). We discard only in estimating \(n,z\) on the left of (1), where their shares are bounded by one. Both first states on each remaining triple are odd squares.

Every non-rising row counted in \(n_t\) outside \(D_t\) has at least three prime copies, since even two primes below \(p\) cannot have product greater than \(p^2\). Thus it contributes a copy at some \(q\le F(p)^{1/3}<(p+1)^{2/3}\le Y\). Charge just one per source. Each charged source has size \(2\log p\le3\log Y\le3A\). No receiving prime is charged more often than its full exponent \(f_q\) in \(a_{t+1}\). This gives
\[
             n_t \le D_t+\frac{3A}{L_t}\sum_{q\le Y} f_q .           \tag{6}
\]

There are three ways to pay for these copies.

1. For \(f_q\le4\) their count is at most \(4\pi(Y)\), and also at most \(8Yg_{t+1}\) by the Euler gain at \(q\). If \(H\ge N/A\), then \(A\le 2J\) for large \(H\) and \(\log Y\ge J/2\), giving \(O(\eta)\) in (6) by the prime count in [the order estimate §2](ORDER_AND_MULTIPLICITY.md). If \(H<N/A\), sum the second bound over the retained dates, using \(\sum g_{t+1}\le H\), for the same \(O(\eta)\) mean cost.
2. For \(f_q\ge6,\ q>X\) use \(\log q\ge\max(\theta J,\tfrac12\log M)\). Since \(A=J+\log M\) and \(L_{t+1}/L_t\le2\), these copies in (6) cost at most \(6(1/\theta+2) Z_{t+1}\).
3. For \(q\le X\) use [the order estimate (6)](ORDER_AND_MULTIPLICITY.md) on the **next** step with full source exponents \(f_q\). If \(R\ge X\) this part is empty. Otherwise \(A\le(1+2\theta)J\), so the \(O(H/J^2)\) copy error costs \(O_\theta(1/J)\). The remaining term costs at most \(24 A E_{t+2}/\log M\) since \(L_{t+2}\le2L_t\). This sums over the actual supplies of the small primes, with no extra factor for their number.

For \(z_t\) itself, only exponents at least six remain. Use \(Z_t\) above \(X\) and the first bound of the order estimate (6) below it, costing at most \(4E_{t+1}+O(1/J)\). The nonnegative shifted terms on the retained indices are bounded by the complete sums over \(0,\ldots,N-1\). Inserting these estimates in (1) proves (5). Alternatively pay directly for all copies below \(X\) at times \(t,t+1\), each with cost \(O(A/H)\). This proves the copy-count variant. For bounded exponents the count is \(O_{e_{\max}}(H^\theta)\) on retained dates and it vanishes if \(A>(1+2\theta)J\). This proves the asserted uniform bounded-exponent variant.

## 3. Consequences for residence and growth

On any sequence of bands with \(H\to\infty,\ M\to\infty\), if \(Z=o(1)\) and \(J E=O(1)\), then **at least one quarter** of the mean log size, up to \(o(1)\), must come from the specified non-rising quadratic rows above \(Y^{3/2}-1\) for every allowed \(\eta=o(1)\). Indeed \(A/\log M=1+J/\log M\). The same conclusion follows under \(Z=o(1)\) and the bounded-exponent condition alone. In the opposite direction if \(D=o(1)\) and \(Z=o(1)\), (5) forces \(E\gg_\theta\log M/\log N\). For \(M\ge H^\delta\) with fixed \(\delta>0\) this is a positive constant. For very slowly increasing \(M\) it can tend to zero.

In particular, take any one seed \(n>1\). The following sufficient conditions give \(\liminf L_T/T>0\). For some \(0<\theta<1/2\) and some \(\delta>0\), suppose as \(t\to\infty\) that

* the share at \(e_p\ge6,\ p>L_t^{\theta/2}\) tends to zero,
* the share at \(p e_p\ge L_t^{2-3\theta}\) is \(O(1/\log L_t)\), or the exponents are uniformly bounded,
* the share at non-rising quadratic primes \(p>L_t^{3/2-\delta}\) has upper limit strictly below \(1/4\).

If the conclusion fails, [CP239 R1](../cp239_draft/RESIDENCE.md) gives dyadic bands with \(M\to\infty\), omitting one final date to keep both endpoints in the band. The first two tests imply the hypotheses above since \(L_t<2H\) and \(B/(2H)^{2-3\theta}\to\infty\). Choose \(\eta=1/J\). Then \(Y^{3/2}-1>(2H)^{3/2-\delta}\) for large \(H\) if \(0<\delta\le1\), and a larger \(\delta\) can always be reduced. This contradicts the third test. Under an eventual exponent restriction to two and four and the uniform \(o(L_t^{3/2})\) bound in the introduction, take \(\eta\) tending to zero slowly enough to dominate the uniform ratio to the power \(2/3\) on each such band. This proves that version too.

These statements price two stages of a possible return. They allow very large non-rising quadratic rows, substantial medium or large primes raised to higher powers, or a smaller amount at particularly large values of \(p e_p\). In particular, replacing \(J E=O(1)\) by \(E=o(1)\) in the unrestricted conclusion would lose control of the factor \(J/\log M\). A slow subsequence alone does not give either of those bounds.
