# CP345 · Changing the initial power costs distinct suppliers

Solo paper result, pending independent review. [Common predecessor across heights](PREDECESSOR_ACROSS_HEIGHTS.md) · [Exact controls](CHECKS.md).

Consider any family of actual three-update segments \(a_0\to a_1\to a_2\to a_3\) under [CP344 (1), (5)](../cp344/THREE_UPDATES.md), with the same terminal prime \(r\) and with \(a_2,a_3\) odd. Keep the fixed exponents \(x,\rho,x_0,\rho_0\) from those hypotheses, with the additional restriction \(\rho_0<1/2\). The initial dominated part is a full power \(r_0^{d_0-1}\), and its residual is \(R_0\). Segments may have different \(r_0,d_0\) and heights \(H\). Use the common \(q^f\) at \(a_2\) from [§1](PREDECESSOR_ACROSS_HEIGHTS.md#1-the-power-is-independent-of-the-height) and set
\[
 M=\log(q^f),\quad A=\log M,\quad w=(1+2(u+\eta))/3 .
\]
Choose fixed exponents \(\max(\rho_0,\eta)<\tau<1/2\) and \(0<\kappa<(1-w)/2\). Define \(K(q,M)\) to be the number of distinct prime divisors of \(q-1\) in \([M^\kappa/3,8M]\). We count distinct initial pairs \((r_0,d_0)\), whether or not their residuals match. All implied constants may depend on the fixed parameters.

## 3. Counting different initial powers

For each fixed initial prime \(r_0\) the number of distinct initial lengths satisfies
\[
    \boxed{\quad
       \#\{d_0\}\ll K(q,M)\log A/A,\qquad
       \#\{d_0\}\ll K(q,M)/A\quad\text{if }r_0=r .
    \quad}                                                       \tag{4}
\]
Across varying initial primes, fix \(0<\xi<\tau\). For each fixed integer \(D\ge M^{1-\tau+\xi}\), the number of distinct pairs \((r_0,d_0)\) with \(D\mid d_0\) is \(\ll_\xi K(q,M)\log A/A\). In particular this bound holds for a common initial length, since \(d_0\gg M/\log M\). The required product of prime divisors of \(q-1\) in (4) increases with the number of distinct lengths. For example \(J\) different lengths at the matching initial prime require its log to be at least \(c J(\log M)^2\).

To define the suppliers counted in the proof, use the full rows \(p^e\parallel a_1\) on odd primes with
\[
       p^e\text{ supplies }q,\quad d_p=e+1\text{ prime},\quad
            d_p\ge M^\kappa/3,\quad m_p=e\log p\ge M^\tau .        \tag{5}
\]
Their entire set of labelled powers is identical across all segments with any one initial pair \((r_0,d_0)\). For the same initial label at different lengths the prime lists in (5) are disjoint.

## 4. Counting after imposing the mass threshold

All the original segment heights are comparable to \(M\), and all four log sizes differ from \(M\) by at most \(M^{\eta+o(1)}\), using (3) of the [predecessor note](PREDECESSOR_ACROSS_HEIGHTS.md) and the three individual gains \(O(A)\). In particular \(M/2\le H\le 2M\) eventually. By [CP344 §6](../cp344/THREE_UPDATES.md#6-many-smaller-rows-and-repeated-orders) all but \(M^{b+o(1)}\) of the log size at \(a_1\) satisfies (5) before the mass restriction, with \(b=\max(2\eta,w+2\kappa,u+\eta)<1\). The threshold \(M^\kappa/3\) is at most \(H^\kappa\) for large \(M\). Each supplier uses at least one of the \(f\) actual arriving copies of \(q\). The mass restriction discards at most \(fM^\tau\le M^{1/2+\tau+o(1)}\) more, because \(\log q\ge M^{1/2-o(1)}\) by CP344 (2). Thus the total omitted mass is at most \(M^{\beta+o(1)}\) for \(\beta=\max(b,1/2+\tau)<1\). Each retained length equals the order modulo \(q\) by CP344 §6. It is at most \(8M\) eventually by the mass bound and \(\log p\ge\log 2\). For any fixed length of this size with \(d_p\ge M^\kappa/3\), equation (10) there bounds the number of distinct retained bases across **all** the segments by \(O_\kappa(1)\). Indeed both log transfers to \(q\) are at least \(0.9\) times their masses, the ratio between two increasing masses is at least \(d_p/12\), and all masses lie in \([M^\tau,3M]\).

Each segment has at least \(c A/\log A\) suppliers in (5), or at least \(cA\) when \(r_0=r\). Here is why the lower count from [CP344 §7](../cp344/THREE_UPDATES.md#7-a-lower-count-by-correcting-successively-smaller-sources) still applies with the mass restriction. If the number \(n\) exceeds \(A\), the claim follows. Otherwise order the candidate masses \(m_1,\ldots,m_{n+2}\) decreasingly, including the initial power, the chosen \(a_1\) rows, and \(q^f\). Take \(\beta<b'<1\) with \(b'>\max(w,\rho_0,\rho,\eta)\) and put \(B_i=M^{b'}+\sum_{j>i}m_j\). The omitted mass over all three steps costs at most \(O(M^{b'})+\sum_{j>i}m_j\) when retaining the first \(i\) rows. Their correction factors \((p-1)/p\) have height in sum \(O(A+\log q+nM^{w+o(1)})=o(M^{b'})\).

Correcting the \(i\) retained gains and removing the other gains from \(a_3/a_0\) leaves the rational
\[
 \prod_{\text{first }i}(1-p^{-e-1})=\Omega_i,\qquad
                 0<-\log\Omega_i\le 2(n+2)e^{-m_i}.
\]
After separating the two endpoint powers, the remaining rational factor has log height \(O(B_i)\), by the omitted mass bound, the endpoint residuals and the correction cost. With different endpoint primes there are at most three logarithms, the first two of heights \(O(A)\) and coefficients \(O(M)\). Thus [Bugeaud, Theorem 1.1 (1.2)](https://arxiv.org/pdf/2209.00275#page=2), as in CP344, gives \(m_i\ll A^3 B_i\). With equal endpoint primes the ratio of those two powers has log height \(O(M^{\rho_0}+M^\rho+A)\) by the full three-step log gain bound. Include it in the remaining rational and use \(1-\Omega_i\ge\exp(-O(B_i))\) from its reduced denominator to obtain \(m_i\ll B_i\). In either case \(B_0\gg M\), \(B_{n+2}=M^{b'}\) and \(B_{i-1}=B_i+m_i\). Iteration proves the two lower bounds on \(n\).

## 5. Reuse and counting across segments

For a row in (5), its mass supplied by the initial packet \(U_{d_0}(r_0)\) is at least
\[
       m_p-\log\sigma(R_0) \ge m_p-O(M^{\rho_0}+A)
                         \ge M^\tau/2 .                          \tag{6}
\]
If an identical initial pair occurs in another segment, its packet still supplies at least \(m_p-O(M^{\rho_0}+A)\) to \(p\). That full row at \(a_1\) must again supply \(q\) because the entire spill off \(q\) is \(M^{\eta+o(1)}=o(M^\tau)\). Its exponent is even by oddness of \(a_2\), and \(q\) takes all but \(o(1)\) of its relative log size. The full order fact of [CP344 §2](../cp344/ONE_PREDECESSOR.md#2-two-elementary-order-facts) fixes the exponent at \(d_p-1\) again. This proves inclusion in (5) for the other segment, and symmetry gives equality. It also makes its full packet to \(q\) identical.

For the same \(r_0\) and different \(d_0,d'_0\), the start log sizes and residuals give
\[
    |d_0-d'_0|\log r_0\le M^{\max(\eta,\rho_0)+o(1)} .
\]
By the coprimality calculation in [the predecessor note](PREDECESSOR_ACROSS_HEIGHTS.md#2-where-those-heights-can-occur), the log gcd of the two initial packets is at most this quantity. If they share a prime in their respective lists (5), (6) gives log gcd at least \(M^\tau/2\), impossible. Each retained base therefore counts toward at most one initial length for a given \(r_0\). In total there are \(O_\kappa(K(q,M))\) such bases. Dividing by the lower count per segment proves (4) and hence the log-product consequence.

Finally suppose \(k\) distinct initial pairs with \(D\mid d_0\) all use a single \(p\) in (5). Their labels \(r_i\) must be distinct by the preceding paragraph. Take the least incoming exponent \(j\) on \(p\) from those \(k\) initial packets alone. Then \(J=j\log p\ge M^\tau/2\) by (6). Each \(r_i^{d_i}=1\bmod p^j\), where \(d_i\) is its initial length. The group killed by \(\operatorname{lcm}(d_i)\) has size at most that integer since \(p\) is odd. Every \(r_i\le(2M)^{x_0}\). For any fixed \(k\), the \((1+\lfloor M^{\tau-\xi/2}\rfloor)^k\) products using exponents between zero and \(\lfloor M^{\tau-\xi/2}\rfloor\) are distinct integers of log size below \(J\) for large \(M\), by unique factorization and the polynomial size of \(r_i\). All are in this same subgroup modulo \(p^j\). On the other hand \(d_i\ll M\), so
\[
  \operatorname{lcm}(d_i)\le D\prod_{i=1}^k(d_i/D)
                   \ll_k M^{1+k(\tau-\xi)} .
\]
A fixed \(k>2/\xi\) gives a contradiction. Thus each possible retained prime can occur in only a bounded number of distinct initial pairs having this common divisor. Counting incidences as in (4) proves the asserted bound for varying initial labels.

The estimates give a common divisor budget for different initial powers, even across different heights and seeds. The entire retained supply may repeat when the initial pair repeats. The arguments do not bound how long a fixed orbit can reuse that same supply or fully cover starting pairs with freely changing labels and no large shared length divisor. The unrestricted exponential rate and full Erdős limit remain open.
