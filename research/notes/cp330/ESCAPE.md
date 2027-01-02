# CP330 · Unconditional escape above a prime cutoff on every long window

Solo Codex solver. Paper proof with [finite controls](CHECKS.md), pending independent review. The inclusive divisor sum is \(a_{t+1}=\sigma(a_t)\), with \(a_0\ge2\). Set \(L_t=\log a_t\) and
\[
 \eta_t(Y)=L_t^{-1}\sum_{\substack{p^e\parallel a_t\\p>Y}}e\log p,\qquad
                 R(x)=c_0\,x^{2/3}/(\log x)^2 .
\]
Use \(R\) only for sufficiently large \(x\). There are absolute constants \(c_0,c_1,c_2>0\) with the following properties.

* For every \(N\)-step segment with \(H\le L_t<2H\) at its \(N+1\) dates, \(H\) large, \(A=\log H\),
\[
           \boxed{\displaystyle
              \sum_{t=0}^{N-1}\eta_t(R(H))\ge c_1 N/A^3-c_2.}          \tag{1}
\]
The dates here are renumbered from the start of the segment. The last date is excluded from the sum. There is no condition on \(N/H\), the seed, parity, width or high valuations.
* For every sufficiently late date \(u\), among the next \(\lceil C(\log L_u)^3\rceil\) dates beginning at \(u\), at least one has a prime factor greater than \(c_3 L_t^{2/3}/(\log L_t)^2\). In fact the sum of the shares above this latter cutoff in that window is at least one. The constants \(C,c_3>0\) are absolute.
* For **every** fixed seed, with \(c_3\) as below and any bounded definition of the cutoff at small heights,
\[
    \boxed{\displaystyle
       \liminf_{T\to\infty}\frac{(\log L_T)^3}{T}
          \sum_{t<T}\eta_t\left(c_3 L_t^{2/3}/(\log L_t)^2\right)>0.}   \tag{2}
\]

[CP321 Theorem 2](../cp321/ZERO_SLOWDOWN_LOCKING_AND_410.md) and [CP323](../cp323/PREFIX_BANDS.md) give a stronger reciprocal first power of the logarithm under polynomial abc for fixed exponents below \(2/3\). The new result is unconditional with a third power, and its cutoff approaches exponent \(2/3\). It controls prime-power **log size** above the cutoff. It leaves open how widely that size is distributed over primes and what gain it produces.

## 1. An explicit bound outside the graph

Use the notation and graph of [the splitting proof](SPLITTING.md). Let \(H\le\log a\le2H\), and
\[
                 H^{3/5}\le Y\le H^{2/3}.
\]
For all such \(a\), write \(V(a,Y)\) for the sum of the actual log transfers to \(q\le Y\) from \(p\le Y\) outside \(G_Y\). We claim
\[
           \boxed{\displaystyle
           V(a,Y)\ll Y^{3/2}+\frac{Y H^{1/3}}{A}+H^{99/100}.}          \tag{3}
\]
In particular the coefficients of the first two terms are independent of how close \(Y\) is to the endpoints. The \(H^{o(1)}\) loss of [CP310 (9)](../cp310/STATIC_GRAPH_TWO_THIRDS.md) or [CP329 (1)](../cp329/SPARSE_AND_ORDER.md) would not on its own suffice at this cutoff.

**Repeated and small terms.** Lifting and the binary part cost \(O(Y A)\) by the row estimate in CP310. Off the graph, intrinsic terms with \(\nu\log q>2\log Y\) cost \(O(\sqrt q\log Y)\) per odd \(q\) by CP310 Lemma 2. Chebyshev's prime bound gives \(O(Y^{3/2})\) in total. For the remaining intrinsic terms, called shallow here, charge at most \(2\log Y\) per pair. They have \(h=\operatorname{ord}_q(p)>1,\ h\mid d_p\), where \(p^{d_p-1}\parallel a\).

If \(q\le H^{2/5}\), at one order \(h\) on one row we may bound the actual intrinsic log size by \(h\log p\) or by \(2(H^{2/5}/h)\log Y\), since \(q\equiv1\bmod h\). The geometric mean and \(\tau(d_p)=H^{o(1)}\) give \(O(Y H^{1/5+o(1)})\) over these rows. Inputs \(p\le H^{1/10}\) give \(O(H^{1/10}Y A)\) in total even by counting arbitrary pairs. For all remaining rows,
\[
               \sum_p(d_p-1)\le20H/A .
\]
At orders \(h>q^{2/3}\) there are at most \(\sqrt h\) candidate primes per order, and \(d_p\ge h>H^{4/15}\). The ratio of the cost to the input is \(O(\tau(d_p)/\sqrt{d_p})\). Thus these cases all fit the last term of (3).

## 2. Counting prime representatives of a large order

For prime \(q\) large and \(q^{9/20}\le h\le q^{2/3},\ h\mid q-1\), uniformly for \(Y\ge q\), we have
\[
     \#\{p\le Y \text{ prime}:\operatorname{ord}_q(p)=h\}
                        \ll \frac{Y\varphi(h)}{q\log q}.             \tag{4}
\]
The size \(\varphi(h)\) counts only elements of exact order. We give details because both powers of the logarithm in the final cutoff depend on the prime restrictions.

Let \(S_j(u)\) be the exponential sum over the order-\(j\) subgroup. For \(j\mid h,\ u\ne0\bmod q\), the coset fourth moment used in [CP329 §3](../cp329/COSET_PAIRS.md) gives
\[
                 |S_j(u)|\ll q^{1/4}j^{3/8}.
\]
Indeed one coset already contributes that value to the fourth power in the bound \(O(q j^{3/2})\). The external estimate is [Shkredov–Vyugin, Statement 5.3 (50)](https://arxiv.org/pdf/1102.1172#page=15). Möbius inversion therefore bounds the exact-order sum by
\[
        \ll \tau(h) q^{1/4}h^{3/8}
              \ll \varphi(h)\,q^{-1/40}
\]
for large \(q\), since \(q^{1/4}h^{-5/8}\le q^{-1/32}\) and \(h/\varphi(h)\le\tau(h)=q^{o(1)}\).

Count multiples of each \(v\) coprime to \(q\) in the order set through \(Y\). Complete periods and a final interval, or additive Fourier inversion on the geometric sums, give
\[
              Y\varphi(h)/(vq)+O(\varphi(h)q^{-1/40}\log q).
\]
The zero-frequency rounding is at most \(\varphi(h)/q\). For the rest, rescaling by \(v\) permutes nonzero frequencies and the interval's normalized Fourier coefficients have sum of absolute values \(O(\log q)\). Apply the single-class Selberg square from [CP328 §2](../cp328/INVERSE_FREQUENCIES.md) with coprimality parameter one and support \(z=q^{1/400}\). It majorizes primes above \(z\). The diagonalized main term is \(O(Y\varphi(h)/(q\log q))\). The absolute errors sum to \(O(z^4\varphi(h)q^{-1/40}\log q)\), since \(v=[d,e]\) and \(|\lambda_d|\le d\). This fits the main bound because \(4/400<1/40\) and \(Y\ge q\). The cost of adding primes through \(z\) also fits since \(\varphi(h)\ge\sqrt{h/2}\). This proves (4). For a comparison with a different sieve level and order range see [CP209 §2](../cp209/SUPPLY.md).

## 3. Balance using the totient as the cutoff

Use dyadic \(Q/2<q\le Q\) descending from \(Y\) and intersect with \(q>H^{2/5}\). Retain \(1<h\le q^{2/3}\). For each order \(h\) with an eligible prime, [Brun–Titchmarsh](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3) gives
\[
            N_h=\#\{Q/2<q\le Q:q=1\bmod h\}
                           \ll Q/(\varphi(h) A),
\]
since \(\log(Q/(2h))\gg A\). If \(h<q^{9/20}\), count \(O(Y\varphi(h)/Q)\) representatives per prime using integers. Including the \(O(A)\) log charge, this costs \(O(Y Q^{9/20})\) on the box since \(h\le Q^{9/20}\). The geometric sum is \(O(Y^{29/20})=O(H^{29/30})\).

For the other orders put \(D=(H Q/Y)^{1/3}\), and split at \(\varphi(h)=D\). There are \(O(D)\) integers with \(\varphi(h)\le D\). Indeed those up to \(D\) are immediate. In \(x<h\le2x,\ x\ge D\), the count is at most \((D/x)^2\sum_{h\le 2x}(h/\varphi(h))^2\ll D^2/x\) by [CP328 §3](../cp328/SHORT_ORDERS.md). Sum over \(x=2^jD\).

For \(\varphi(h)\le D\), the prime-input bound (4) times \(N_h\) and the log charge \(O(A)\) now costs \(O(Y/A)\) per order. For \(\varphi(h)>D\), count \(N_h\) at each actual order on each actual row. Including the log charge, this costs at most
\[
      O\left(Q\sum_p\sum_{\substack{1<h\mid d_p\\\varphi(h)>D}}\frac1{\varphi(h)}\right)
       \ll \frac Q{D^2}\sum_p(d_p-1)
       \ll \frac{H Q}{A D^2},
\]
using \(\sum_{1<h\mid d}\varphi(h)=d-1\). Both bounds are \(O(Y^{2/3}(H Q)^{1/3}/A)\) per box. Their geometric sum is \(O(Y H^{1/3}/A)\). This proves (3).

## 4. From row splitting to the moving cutoff

Use \(Y=R(H)=c_0 H^{2/3}/A^2\) with \(0<c_0\le1\) fixed for the moment. Eventually \(H^{3/5}\le Y\le H^{2/3}\). By (3) the total ordinary charge over \(N\) steps is
\[
                 \ll NH\big((c_0+c_0^{3/2})A^{-3}+H^{-1/100}\big).
\]
Take \(B=1\) in [the splitting inequality (3)](SPLITTING.md). Rows with \(p\le Y,\ m_t(p)<A^5\) cost at most \(Y A^5=o(H)\) per date. The imports from \(p>Y\) cost at most \(H+2H\sum_{t<N}\eta_t(Y)\) by the row sums and total gains. Hence with an absolute \(K\), writing \(E=\sum_{t<N}\eta_t(Y)\),
\[
       N-E-o(N)\ \le\
         K A^3(1+E)+ K N\big(c_0+c_0^{3/2}+A^3 H^{-1/100}\big).
\]
Choose \(c_0\) small enough that \(K(c_0+c_0^{3/2})\le1/4\), then take \(H\) large enough that the two other errors cost at most \(N/4\). Rearranging gives (1), also for a partial band ending at the observed terminal date.

For the local window, set \(H=L_u\), \(N=\lceil C A^3\rceil\) with \(C\) large enough that \(c_1 C-c_2\ge1\). All its dates remain in \([H,2H)\) for sufficiently large \(H\), since until first crossing the single-step log gain is at most \(\log(1+2H)\), and \(N\log(1+2H)<H\). Take \(c_3=2^{-2/3}c_0\). Then \(c_3 L_t^{2/3}/(\log L_t)^2\le R(H)\) over this window. This gives the second assertion, with no assumption on later steps.

For (2), divide the prefix into consecutive windows of this rule starting after a fixed sufficiently large height. Stop when the next window would use a step after \(T\). Every completed window gives at least one in the sum. Both the completed lengths and the remaining length are bounded by \(1+C(\log L_T)^3\), by monotonicity. If \(t_0\) is the fixed initial omission then the sum is at least
\[
                         \frac{T-t_0}{1+C(\log L_T)^3}-1 .
\]
We have \(L_T\to\infty\) since \(a_t\ge a_0+t\), and \(L_T=O_{a_0}((1+T)^2)\) since \(L_{t+1}\le L_t+\log(1+L_t)\le L_t+2\sqrt{L_t}\). Thus the boundary term vanishes after multiplication by \((\log L_T)^3/T\). This proves (2) on all prefixes.

A large prime can carry the required share by a high exponent, and such a prime can be very expensive to detect through reciprocal-prime gain. The new bound does not establish a positive lower exponential rate or the Erdős root limit.
