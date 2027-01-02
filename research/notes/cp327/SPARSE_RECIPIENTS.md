# CP327 · How much can enter a small set of large prime powers?

Solo Codex solver, paper proof pending independent review. This addresses a different question from the factor-size estimate in [CP326](../cp326/ORDER_AND_MULTIPLICITY.md). If a prime has accumulated a very large exponent, can many ordinary contributions account for it? The [time argument](EXCESS_FLOW.md) uses the answer without any lower bound on the fraction of other prime powers that are large.

## 1. Sparse columns of one divisor sum

Let \(H\le L=\log a<2H,\ b=\sigma(a),\ \log b<2H\), and \(3\le Y\le C H\) with \(C\ge1\) fixed. For \(p^{e_p}\parallel a\) write \(d_p=e_p+1\), \(U_d(p)=1+\cdots+p^{d-1}\). Set \(F(p,q)=v_q(U_{d_p}(p))\log q\). All sums in \(p\) use occupied primes. Use [CP310 §1](../cp310/STATIC_GRAPH_TWO_THIRDS.md) with both cutoffs \(Y\). Its fixed graph \(G_Y\) has an edge \(p\to q\) for primes at most \(Y\) if \(q\) is odd, \(p\ne q\), \(h=\operatorname{ord}_q(p)>1\), and
\[
                \nu_q(p)\log q>\sqrt{2q}\log Y,\qquad
                \nu_q(p)=v_q(p^h-1).
\]
Every target has at most one such predecessor. For a set \(S\) of \(s\) primes at most \(Y\), put
\[
             R(S)=\sum_{p\le Y}\sum_{q\in S,\ p\to q\notin G_Y} F(p,q).
\]
Here and below \(H^{o(1)}\) in an upper bound permits a factor \(C_{\epsilon,C}H^\epsilon\) for every fixed \(\epsilon>0\). Uniformly over the choice of \(S\), including dependence on the integers,
\[
 \boxed{\displaystyle
 R(S)\ \le H^{o(1)}
 \left((HY)^{1/2}+sY^{1/2}+H^{1/3}s^{2/3}Y^{5/12}\right).}            \tag{1}
\]
One may replace \((HY)^{1/2}\) by \((HY\min(1,s/R))^{1/2}\) if \(S\) contains only primes above \(R\ge 3\), **apart from** a separate cost \(O_C((1+H/R)\log H)\) for lifting. In this version the binary term is absent.

The use of \(s\) matters. For example, when \(Y\) has order \(H\), the second and third terms are power saving for \(s\le H^{3/8-\epsilon}\). In §3 a previous estimate for small primes removes the first term on slow bands. The resulting statement holds for all prime sizes through \(CH\) simultaneously, with no power-rate assumption on the slowdown. There is no assertion that (1) saves a power for the entire set of output primes.

## 2. Proof

The binary and lifting contributions cost \(O_C(Y\log H)\). Indeed odd-prime lifting contributes at most \(\log d_p\) per source after retaining the intrinsic terms at \(1<h\mid d_p\). For odd \(p\) and even \(d_p\) the 2-part costs at most \(\log(p+1)+\log d_p\), and otherwise is zero. In the restricted version an odd lifting term requires \(d_p\ge q>R\), and \(\sum_p d_p\ll H\). The unrestricted cost fits the first term of (1) up to \(H^{o(1)}\). At each odd \(q\), intrinsic contributions with \(2\log Y<\nu_q(p)\log q\le\sqrt{2q}\log Y\) cost at most \(16\sqrt q\log Y\) by [CP310 Lemma 2](../cp310/STATIC_GRAPH_TWO_THIRDS.md), reviewed at [CP322](../cp322/AUDIT_CP310_321.md). This gives the second term.

### Shallow powers and two elementary counts

For the remaining intrinsic terms it suffices to count incidences with \(1<h=\operatorname{ord}_q(p)\mid d_p\). The weight of each retained incidence is at most \(2\log Y\). Take dyadic intervals \(Q/2<q\le Q,\ D\le h<2D\), where \(Q\le 2Y\). Use \(s_Q\) for the number of selected primes in the first interval. Let \(I\) be the incidence count in this box, enlarged to include every intrinsic valuation for counting purposes. Then
\[
          I\le H^{o(1)}\min\left(\frac{s_Q D Y}{Q},\frac{H Q}{D^2}\right).       \tag{2}
\]
At a fixed \(q\) there are at most \(\tau(q-1)\) orders, each with at most \(2D\) roots and \(1+Y/q\) representatives per root. At a fixed source there are at most \(\tau(d_p)\) orders and at most \(Q/D\) primes per order by \(q\equiv1\bmod h\). There are \(O(H/D)\) such sources. The elementary bound \(\tau(k)\ll_\epsilon k^\epsilon\) suffices throughout. For instance absorb \(j+1\) in \(\ell^{\epsilon j}\) for primes \(\ell\ge2^{1/\epsilon}\), and use the finite maxima of \((j+1)\ell^{-\epsilon j}\) at the remaining primes.

### A pair count using only selected targets

Let \(S_h\) be the primes of the box in \(S\) congruent to one modulo \(h\), and \(N_h=|S_h|\). For a positive integer \(x\) let \(n_h(x)\) count \(q\in S_h\) with \(x^h=1\bmod q\). Enlarging exact order to all these roots is harmless. Cauchy on the actual pairs \(p,h\mid d_p\) with weights \(h\), followed by enlargement to all integers, gives
\[
       I^2 \le H^{1+o(1)}\sum_{D\le h<2D,\ h>1}\frac1h\sum_{x\le Y} n_h(x)^2 . \tag{3}
\]
Indeed the first factor is bounded using \(\sum_{h\mid d_p}h\le d_p(1+\log d_p)\). The estimates on the available moduli are
\[
            N_h\le Q/D,\qquad \sum_h N_h\le s_Q H^{o(1)}.             \tag{4}
\]

For two distinct selected primes \(q,r\in S_h\), the number of integers \(1\le x\le Y\) meeting both root tests is
\[
        \ll_C H^{o(1)}\left(YD^2/Q^2+D Q^{1/3}\right).               \tag{5}
\]
Here is the Fourier step, following [CP311 Lemma 3](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md). For the subgroup of order \(h\) in \(\mathbb F_q^\times\), its exponential sum at nonzero frequency is \(O(h^{1/2}q^{1/6}\log^{1/6}(2h))\) when \(h\le q^{2/3}\) by [Shkredov, Theorem 1](https://arxiv.org/pdf/1311.5726#page=2). For \(h>q^{2/3}\), the elementary Gauss bound \(\sqrt q\) suffices for the same estimate. Indeed average the multiplicative characters trivial on the subgroup to obtain its indicator on the units. A nonprincipal Gauss sum has squared modulus \(q\) by writing the two variables as \(ty,y\) and summing first in \(y\). The principal sum has modulus one.

Under the Chinese remainder theorem the Fourier coefficient of the pair of root sets at frequency \(j\bmod qr\) is a product of the two subgroup sums, with frequencies \(j\bar r\bmod q\) and \(j\bar q\bmod r\). The interval sum divided by \(qr\) is at most \(1/(2|j|)\) for \(0<|j|\le qr/2\), by a geometric series. Frequency zero contributes \(\lfloor Y\rfloor h^2/(qr)\). The nonsingular frequencies cost \(O(D Q^{1/3}\log^{4/3}(2H))\), and the nonzero multiples of either prime cost \(O(D^2\log(2H)/Q)\) using the trivial bound on both sums. Since \(D\le Q\) on nonempty boxes, (5) follows. This argument works also when the interval contains complete periods.

The diagonal in (3) costs \(O(H^{o(1)}s_Q Y/Q)\) inside the sum after the \(1/h\) weight. In the other terms use \(\sum_h N_h^2\le(Q/D)\sum_h N_h\) in (5). We get
\[
        I^2\le H^{1+o(1)}
          \left(\frac{s_QY}{Q}+\frac{s_Q Q^{4/3}}D\right).             \tag{6}
\]
The first term contributes at most the first term of (1) after taking the square root, since \(s_Q\le\min(Q,s)\). If every \(q>R\), then \(Q>R\) as well.

### Elimination of both box parameters

For \(Q\ge Y^{3/4}\) take the two bounds in (2) to powers \(2/3,1/3\). This gives \(H^{1/3+o(1)}s_Q^{2/3}Y^{2/3}Q^{-1/3}\). For \(Q\le Y^{3/4}\), either the first term in (6) already suffices up to a factor two, or interpolate the first bound of (2) and the square root of the second term in (6) to powers \(1/3,2/3\). This gives \(H^{1/3+o(1)}s_Q^{2/3}Y^{1/3} Q^{1/9}\). Both are at most \(H^{1/3+o(1)}s^{2/3}Y^{5/12}\). Summing over \(O_C(\log^2 H)\) boxes and restoring the shallow weights proves (1).

## 3. All incoming columns above a mass threshold

Let \(B=H^\beta,\ 0<\beta<1\). At each step choose exactly the columns \(q\le Y\) of full mass \(v_q(b)\log q>B\). Their count is at most \(2H/B\).

* For \(Y=H^\alpha,\ 0<\alpha<1,\ \beta>5\alpha/8\) one has \(R(S)\ll H^{1-c}\) for some \(c=c(\alpha,\beta)>0\) at **every** step. The three exponents are \((1+\alpha)/2,\ 1-\beta+\alpha/2,\ 1-2\beta/3+5\alpha/12\), all strictly below one. For \(\alpha<2/3\) [CP310](../cp310/STATIC_GRAPH_TWO_THIRDS.md) already handles all columns. If \(2/3\le\alpha<8/11\) it suffices even to have \(\beta>2\alpha-1\). Indeed the first interpolation in §2 works for all \(Q\), with \(s_Q^{2/3}Q^{-1/3}\le s^{1/3}\). Its exponent is then at most \((2+2\alpha-\beta)/3<1\), and \(2\alpha-1\ge\alpha/2\) covers the deep term.
* For \(Y=CH\) with \(C\ge1\) fixed and \(\beta>5/8\), take any band \(a_0,\ldots,a_N\) with \(H\le L_t<2H\) and \(M=N/H\to\infty\). Then
\[
      \frac{1}{NH}\sum_{t<N} R_t(S_{t+1})
                   \ll_{\beta,C} H^{-c}+M^{-1/4}+1/N.               \tag{7}
\]
Indeed apply the restricted form of (1) above \(R=H^{7/16}\). Here \(s/R\le 2H^{1-\beta-7/16}\), giving power saving in the first term too. The separate lifting error is power saving. Below \(R\) use [CP305 (1)](../cp305/TARGET_SIEVE.md) with input cutoff \(\max(CH,L_t)\), \(\epsilon=1/32,\ \xi=1/2\). The cutoff ratio to \(L_t\) is bounded, and \(R\le L_t^{1/2-1/32}\). The normalized cost is \(O_C(H^{-1/320}+G_{t+1}^{1/4})\) with \(G_{t+1}=\sum_{q\mid a_{t+1}}1/q\le2g_{t+1}\). Average by concavity on \(t\le N-2\) using the total gain \(<H\). The last step costs \(O(1/N)\) directly. See also [the CP305 audit](../cp309/AUDIT_CP301_308.md).
 
This leaves a gap at and below the indicated thresholds, in particular the shallow regime with many inputs of moderate length. The conclusion is an estimate of total incoming weight. Individual exceptional incidences need not disappear.
