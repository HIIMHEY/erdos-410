# CP345 · A single dominant predecessor across all admissible heights

Solo paper result with [exact controls](CHECKS.md), pending independent review. The [three-update application](DISTINCT_STARTS.md) counts the different initial powers that can rebuild this predecessor. Use the fixed parameters of [CP344 (1)](../cp344/ONE_PREDECESSOR.md#1-statement),
\[
  1/4\le \rho<2/5,\quad v=2(1-\rho)/3,\quad u=1-v,\quad
  v\le x,\quad \eta=\rho+3(x-v)/2<v .
\]
Say that an odd value \(b=\sigma(a)\) qualifies at a prime \(r\) if for some \(H\) we have
\[
         H\le\log a\le 2H,\qquad r\le H^x,\qquad
                 \log(b/r^{v_r(b)})\le H^\rho .                  \tag{1}
\]
We consider sufficiently large \(H\), uniformly over all inputs and admissible \(H\). All logs are natural.

## 1. The power is independent of the height

For every sufficiently large prime \(r\) for which (1) occurs, there is a single power \(q^f\) that is the dominant full row in **every** qualifying input \(a\). This includes different values of \(H\) and different seeds. Its odd length is the prime \(f+1=\operatorname{ord}_r(q)\) from CP344.

To prove this, take two qualifying inputs with heights \(H\le H'\) and largest rows \(q^f\) and \(q'^{f'}\). By [CP344 (2)](../cp344/ONE_PREDECESSOR.md#1-statement), the lengths divide \(r-1\), and the longer-height one satisfies
\[
           H'^{v-o(1)}\le f'+1\le r-1\le H^x .
\]
Thus \(H'\le H^{x/v+o(1)}\). Both leading rows send all but \(O(H^\rho)\) or \(O(H'^\rho)\) of their log size to \(r\), respectively, and each weighs a fixed positive fraction of its input log size or more. The lesser of the two transferred exponents on \(r\) gives a common prime power of log size \(J\gg H\). Both bases are \((r-1)\)-st roots of unity modulo this power, by the full-order conclusion in [CP344 §2](../cp344/ONE_PREDECESSOR.md#2-two-elementary-order-facts).

If \(q\ne q'\), apply the product rectangle of CP344 (4) and its upper bounds on the base logarithms:
\[
        H^2\ll J^2\le 4(r-1)(\log q)(\log q')
                \le H^{x+u+ux/v+o(1)}=H^{u+x/v+o(1)}.          \tag{2}
\]
But \(x<v(1+v)\). In fact \(\eta<v\) gives \(x-v<2(v-\rho)/3\), and
\[
                 v^2-2(v-\rho)/3=(v-1)(v-2/3)>0 .
\]
So \(u+x/v<2\) with a fixed positive margin. This contradicts (2). The common base has the same order modulo \(r\), which fixes its full exponent. If \(r\) lies below any fixed bound, the lower bound \(H^{v-o(1)}\le r-1\) excludes (1) at sufficiently large \(H\).

## 2. Where those heights can occur

Write \(M=\log(q^f)\) for the common power. Uniformly in the choice of (1) we have \(H\asymp M\) and
\[
        M\le\log a\le M+M^{\eta+o(1)},\qquad
  \log\sigma(q^f)\le \log b\le\log\sigma(q^f)+M^{\eta+o(1)}.       \tag{3}
\]
The first interval follows from CP344 (2), and the second follows by applying \(\log\sigma(R)\le\log R+\log(1+\log R)\) to \(R=a/q^f\). In particular all qualifying outputs at a given \(r\) lie near one fixed divisor sum. In addition, for every fixed \(\epsilon>0\) they lie in a union of \(O_{x,\rho,\epsilon}(1)\) log-height intervals of total length \(O_{x,\rho,\epsilon}(M^{\rho+\epsilon})\). To see this, apply [CP343 (2) and (6)](../cp343/STATIC_SUPPLIERS.md) at a common height comparable to \(M\), with a slightly enlarged \(x,\rho\) and threshold power between \(\rho\) and \(\rho+\epsilon\). The proof there only needs the list on \(r\). Each large row comes from a bounded list and has at most one length. The total log size left after choosing those full rows, including the gain to \(b\), is at most \(O(M^{\rho+\epsilon})\). The finitely many subset sums of the possible row masses give the intervals. Along any one orbit there are at most \(O_{x,\rho,\epsilon}(r M^{\rho+\epsilon})\) qualifying dates at this \(r\). Indeed each such date has outgoing gain at least \(1/(2r)\), and their pairwise disjoint gain intervals fit in this union enlarged by \(O(\log M)\).

Two different sufficiently large qualifying primes \(r,s\) cannot have the same full predecessor power \(q^f\). If they did, their qualifying heights would both be comparable to \(M\) by (3), and its one packet would deliver \(M-o(M)\) to each of two distinct primes. Its total log size is only \(M+O(1)\). For different powers at the same base \(q\), their two lengths are distinct odd primes. Their full packets are coprime since
\[
 \gcd(U_d(z),U_{d'}(z))=U_{\gcd(d,d')}(z),\qquad
                       U_d(z)=(z^d-1)/(z-1).
\]
This identity follows from the Euclidean algorithm on \(z^d-1,z^{d'}-1\) and cancellation of the common denominator. If the two power masses \(M,M'\) are comparable, their qualifying values are separated in log size by \(\gg\log q\), since \(|M'-M|\ge 2\log q\) and both errors in (3) are \(o(\log q)\) by \(\eta<1/2\) and CP344 (2). The profile can still occur on many dates with the same predecessor power. These conclusions concern the specified single-prime concentration.
