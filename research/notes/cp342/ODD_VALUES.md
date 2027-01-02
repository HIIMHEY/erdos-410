# CP342 · An odd divisor sum must leave substantial size outside sparse prime sets

Solo paper result, pending independent review. See the [quadratic estimate](QUADRATIC_PROJECTION.md) and [controls](CHECKS.md). For a set \(S\) of primes write \(b_S=\prod_{q\in S}q^{v_q(b)}\) and \(W_S(b)=\log(b/b_S)\). Put \(A=\log H\). We allow moving sets satisfying
\[
         (s+1)\log(s+2)+\sum_{q\in S}\log(1+\log q)=o(A),
                     \qquad s=|S| .                               \tag{4}
\]
All little-oh assertions are uniform with a common rate in (4). This includes arbitrary \(s=o(A/\log A)\) primes at most \(H^x\) for any fixed \(x\), and even a bounded number of primes with \(\log q=H^{o(1)}\).

## 2. The single-row inequality

Consider \(p^e\), \(e\ge2\) even, \(e\log p\le2H\). Write \(P=\log p,\ d=e+1,\ W_p=W_S(\sigma(p^e))\), \(X_p=1+W_p\). For every prime \(\ell\mid d\), the packet contains \(\Phi_\ell(p)\), so [equation (1)](QUADRATIC_PROJECTION.md) gives
\[
                   P\le H^{o(1)}\sqrt{\ell}\,X_p
                         \le H^{o(1)}\sqrt e\,X_p.                 \tag{5}
\]
This is where the exponent being even is used. Separately put \(B=(p-1)\exp(W_p)\), an integer. We have
\[
       \frac{p^d}{B\prod_{q\in S}q^{v_q(\sigma(p^e))}}-1
                           =\frac{1}{p^d-1}>0 .
\]
Use [Matveev, Theorem 9.4 in Bugeaud, Mignotte and Siksek](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf#page=21) in degree one with at most \(s+2\) terms, coefficients \(O(H)\), logarithmic heights \(O(P),O(P+W_p)\) and \(O(1+\log q)\). All arguments are positive, and units and zero exponents can be omitted. The left side is at most \(2\exp(-dP)\), so
\[
               e\le H^{o(1)}(P+W_p).                              \tag{6}
\]
The same proof of (6) applies to odd exponents, including any exponent on the prime 2. The bounds \(dP=O(H)\) and \(\log\sigma(p^e)=O(H)\) justify the coefficient bounds regardless of the size of the selected primes.

Combining (5) and (6), if \(P>X_p\) then \(P\le H^{o(1)}\sqrt P\,X_p\). Consequently, in all even-exponent cases,
\[
               P,\ e\le H^{o(1)}X_p^2,\qquad
             \boxed{\quad eP\le H^{o(1)}X_p^4.\quad}               \tag{7}
\]
Also (5) with \(eP\le2H\) gives
\[
                      P\le H^{1/3+o(1)}X_p^{2/3}.                 \tag{8}
\]
The two uses of logarithms are complementary. One has a coefficient \(e+1\) and a cost involving \(P\). The other has a cost involving \(\sqrt\ell\) and bounds \(P\) itself. The product of the selected heights in each use is subpower by (4).

## 3. Collecting all rows, including exact absorption

Suppose \(a\) has \(\log a\le2H\), and take any subset of its full rows that have even exponent, also allowing the row at 2 with any exponent. Write \(M\) for the sum of their \(e\log p\) and \(W=\sum W_p\). Then
\[
                 \boxed{\quad M\le H^{o(1)}(1+W)^4.\quad}          \tag{9}
\]
In particular, if \(H\le\log a\le2H\) and \(\sigma(a)\) is odd,
\[
                 \boxed{\quad W_S(\sigma(a))\ge H^{1/4-o(1)}.\quad} \tag{10}
\]
Indeed every odd prime then has even exponent in \(a\). These conclusions allow arbitrary merging at the next date, since the outside factors multiply exactly. They also apply to a product of full rows selected inside a larger state, with the size assumption on that product.

Here are details for (9). The binary row costs \(H^{o(1)}(1+W)\) by (6). When \(W_p>0\) it is at least \(\log 2\). Thus on the remaining rows with positive spill, sum (7) using \(X_p\ll W_p\) and \(\sum W_p^4\le W^4\).

For zero spill, both \(P\) and \(e\) are \(H^{o(1)}\) and each row has mass \(H^{o(1)}\). This alone does not control their number. If \(S\) has no odd prime, no such odd row exists. Otherwise discard 2 from \(S\) for this count and denote the new size by \(s\). For each possible \(d=e+1\), split into \(O(1+A)\) intervals \(y\le P<5y/4\), starting at \(y=\log 2\). Write \(f_q=v_q(\sigma(p^e))\). We have \(\sum f_q\log q\ge ey\).

* If \(e\ge2s\), some \(q\in S\) has \(f_q\log q\ge2y\). Fix that \(q\) and take \(j=\lceil2y/\log q\rceil\). All such \(p\) satisfy \(p^d=1\bmod q^j\) and \(p<q^j\). There are at most \(d\) such integers since the unit group modulo an odd prime power is cyclic.
* If \(e<2s\), put \(\Delta=y/(4s)\). As \(e\ge2\), the sum of the floors of \(f_q\log q/\Delta\) is at least \(7s\). Choose integers \(k_q\ge0\) under these floors summing to \(6s\), and set \(j_q=\lceil k_q\Delta/\log q\rceil\). Then \(M'=\prod q^{j_q}\) has \(\log M'\ge3y/2\) and \(p^d=1\bmod M'\). For a fixed vector there are at most \(d^s\) possible residues by the Chinese remainder theorem, each giving at most one such integer \(p\). There are at most \(2^{7s}\) vectors, so this costs \(\exp(O(s\log(s+2)))=H^{o(1)}\). This is the truncation argument of [CP332 §1](../cp332/PRODUCT_THRESHOLD.md#1-a-product-threshold-for-selected-recipients).

The first case costs at most \(sd\) per interval. There are \(H^{o(1)}\) lengths, so the zero-spill contribution is \(H^{o(1)}\). This completes (9).

Taking \(a=a_{t-1}\) for any odd iterate \(a_t\) with \(t\ge1\), one can set \(H=\log a_{t-1}\sim\log a_t\), since \(\sigma(a)/a\le1+\log a\). In particular a growing list of small primes cannot account for all but \(H^{1/4-\varepsilon}\) of its logarithmic size, for any fixed \(\varepsilon>0\) and lists as in (4). The numerical polynomial remainders of [CP341 §2](../cp341/SQUARE_COMPLETION_CLASS_ORDER.md#2-a-square-needs-a-sufficiently-large-remainder) are already excluded on such odd dates once a predecessor is available. CP341 also applies at a starting integer without a predecessor and controls the square class.

The bound counts logarithmic size rather than the sum of reciprocals of the occupied primes. In particular it is compatible with the entire remaining part being on very large bases. The [two-update argument](TWO_UPDATES.md) uses (8) even when the spill is too large to contradict (10).
