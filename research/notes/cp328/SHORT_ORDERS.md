# CP328 · Two bounds for each family of orders

Solo Codex solver. Unconditional paper result, independent review pending. This supplies the small and intermediate orders for [the transfer theorem](ALL_ORDERS.md). The input is the single-prime argument in [CP305 §4](../cp305/TARGET_SIEVE.md) and the exceptional-prime argument in [CP318 §1](../cp318/NARROW_STRIP_BAD_PRIMES.md), reviewed in [CP309](../cp309/AUDIT_CP301_308.md) and [CP322](../cp322/AUDIT_CP310_321.md). We need the earlier **proofs** at intermediate stages. Applying the statement of CP318 to the whole strip would lose a factor \(\log\log L\).

## 1. A single interval

Let \(L=\log a,\ A=\log L,\ B=\log A,\ S=\{q\text{ prime}:q\mid\sigma(a)\},\ G=\sum_{q\in S}1/q\le1/4\), with \(L\) sufficiently large. Throughout \(C\ge1\) is fixed. We use odd integers \(1<h\le A^{512}\). At a prime \(p>L^{1/6}\) with \(p^{d_p-1}\parallel a,\ d_p>1\), the length \(d_p\) is odd since \(\sigma(a)\) is odd. Write \(U_d(p)=(p^d-1)/(p-1)\). A hit of order \(h>1\) at \(q\mid U_{d_p}(p)\) has \(h\mid d_p\), so \(U_h(p)\) divides the packet and has all its prime factors in \(S\).

For an odd prime \(\ell\), put
\[
 C_\ell(Z)=\exp\left(-(\ell-1)
  \sum_{\substack{\ell^3<r\le Z\\r\equiv1\bmod\ell}}\frac1r\right),\qquad
 E_\ell(Z)=(\ell-1)\sum_{\substack{r\in S,\ \ell^3<r\le Z\\r\equiv1\bmod\ell}}\frac1r
\]
with primes \(r\) throughout. Fix a sufficiently small absolute \(\gamma>0\). Write \(Z_k=L^{\gamma/k}\), \(k=\omega(h)\), and
\[
              w(h)=\prod_{\ell\mid h} C_\ell(Z_k)\exp(E_\ell(Z_k))\le1 ,
\]
with the product over distinct primes. For \(Q\) between \(\sqrt{LA}/B\) and \(\sqrt L A^2\), restrict to any subset of \(q\in S\cap(Q/2,Q]\). The log size of the hits at order \(h\) from \(L^{1/6}<p\le CL\), counting each incidence once and dividing by \(L\), is
\[
                            \ll_C w(h)/A.                           \tag{1}
\]

Indeed, for one reduced class modulo such \(q\), [CP305 (6)](../cp305/TARGET_SIEVE.md) bounds the number of eligible prime inputs by \(O_C(Lw(h)/(qA))\). For the precise application take its sieve margin \(1/12\), source cutoff \(X=CL\), auxiliary \(R=X^{5/12}\) and modulus \(m=q\le R^2\). Here \(h<R\), the inputs exceed \(L^{1/24}\), and \(X/q\gg L^{1/3}\). The proof of (6) needs no assumption comparing \(XG^{1-\xi}\) with \(L\). Its forbidden classes at \(r\notin S\) have orders \(\ell\mid h,\ \ell^3<r\le Z_k\). No prime dividing the modulus is omitted from these extra tests. Summing over the \(\varphi(h)\) exact-order classes and multiplying by \(\log q\le A\), use
\[
 \sum_{\substack{Q/2<q\le Q\\q\equiv1\bmod h}}1/q\ll 1/(\varphi(h) A)
\]
by [Montgomery–Vaughan, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3) since \(\log(Q/(2h))\gg A\). This proves (1) with no factor for other intervals.

## 2. Counting the orders and their weights

Put
\[
          \delta=\frac GB+\frac1{\sqrt{AB}},\qquad E_\ell=E_\ell(Z_1).
\]
Call a prime marked if \(E_\ell>1\), and exceptional if \(E_\ell>B/4\). We only use primes up to \(A^{512}\). For large \(L\) the exceptional primes are marked. Partition the orders as follows. The table gives bounds uniform for \(A^{1/2}\le D\le A^3\). In the last two columns the quantities displayed are upper bounds up to absolute constant factors.

| Family \(\mathcal H\) | Criteria | \(D^{-1}\sum_{h\in\mathcal H,\ h\le D}w(h)\) | \(D\sum_{h\in\mathcal H,\ h>D}\varphi(h)^{-2}\) |
|---|---|---|---|
| I | One distinct prime factor, unmarked | \(1/A\) | \(1/B\) |
| II | Two or more distinct prime factors, all unmarked | \(B^4/A^2\) | \(1\) |
| III | A marked factor and a factor that is not exceptional, possibly the same factor | \(B^2/A^{3/4}\) | \(\min(1,GB)\) |
| IV | All factors exceptional | \(G/B\) | \(G/B\) |

In each row one can therefore take \(\delta\le\rho\le2\) so that
\[
 \boxed{\quad\sum_{h\in\mathcal H,\ h\le D}w(h)\ll D\delta^2/\rho,\qquad
         \sum_{h\in\mathcal H,\ h>D}\varphi(h)^{-2}\ll \rho/D .\quad}     \tag{2}
\]
Take \(\rho\) equal to \(\delta\) plus the last entry. Each first bound is \(O(\delta)\). For III the product of the entries is \(O(G B^3/A^{3/4})=O(\delta^2)\) since \(\delta^2\ge2G/(B\sqrt{AB})\) and \(B^{9/2}=o(A^{1/4})\). The other products are also \(O(\delta^2)\).

## 3. Proof of the table

**Full progressions.** For \(3\le x\le A^{512}\) we use
\[
      \sum_{3\le\ell\le x} C_\ell(Z)/\ell\ll\frac{\log x}{\log Z},
      \qquad
      \sum_{3\le\ell\le x} C_\ell(Z)\ll\frac{x}{\log Z}.              \tag{3}
\]
The first bound is [CP304 (2)](../cp304/SIFTED_ANNULUS.md). For the second, retain its top-down replacement with \(b_\ell\) the first power of two at least \(3\log\ell\). The initial terms sum to \(\sum_{\ell\le x} b_\ell/\log Z\ll x/\log Z\) by Chebyshev. At \(s=2^j,\ b_\ell\le s<\log Z,\ t=\min(2s,\log Z)\) the sum of errors is at most \(O(x t(1+s)^{-3}/\log Z)\) by multiplying the reciprocal-weighted [CP304 (3)](../cp304/SIFTED_ANNULUS.md) by \(x t/\log Z\). These errors sum to \(O(x/\log Z)\). This uses the averaged progression error, with no uniform prime number theorem at each \(\ell\).

**Exceptional sets.** For \(\lambda>0\) let \(\mathcal E_\lambda=\{\ell:E_\ell>\lambda\}\) in the indicated prime range. Whenever \(\lambda^2\ge c G B\) for a sufficiently large absolute \(c\),
\[
 \#\{\ell\in\mathcal E_\lambda:\ell\le x\}\ll xGB/\lambda^2,\qquad
        \sum_{\ell\in\mathcal E_\lambda}1/\ell\ll GB/\lambda^2 .       \tag{4}
\]
Here is the extension of [CP318 (6)–(7)](../cp318/NARROW_STRIP_BAD_PRIMES.md) to \(Z_1\) and \(A^{512}\). For two tested primes \(\ell,j\), the reciprocal prime sum on \(r>\max(\ell,j)^3,\ r\le Z_1,\ r\equiv1\bmod [\ell,j]\) is \(O(B/\varphi([\ell,j]))\) by Brun–Titchmarsh and partial summation, since the modulus is at most \(r^{2/3}\) and \(\log\log Z_1\le B\). For nonnegative weights \(c_\ell\) supported on \(\mathcal E_\lambda\), sum \(c_\ell E_\ell\), apply Cauchy with \(1/r\) on \(r\in S\), and expand the square. The off-diagonal factors cancel against the totient and the diagonal costs \(\ell-1\). Thus
\[
 \lambda^2(\sum c_\ell)^2\ll GB\big((\sum c_\ell)^2+\sum\ell c_\ell^2\big).
\]
Absorb the first term and take \(c_\ell=1_{\ell\le x}\) or \(1/\ell\) on the set. We may use (4) at \(B/4\) throughout, and at 1 when \(GB\) is sufficiently small.

**First column of estimates.** In I the weight at \(\ell^j\) is at most \(e C_\ell(Z_1)\). Sum (3) with \(x=D^{1/j}\). The sum of these \(x\)'s for \(1\le j\le\log D/\log3\) is \(O(D)\). In II and III use \(Z_*=L^{\gamma/(800B)}\le Z_k\), since \(k\le512B/\log2\). Each unmarked factor contributes at most \(e C_\ell(Z_*)\), each nonexceptional one at most \(A^{1/4} C_\ell(Z_*)\). The remaining factors are at most one. Sum over multiples of two distinct unmarked primes in II, one nonexceptional prime in III. The reciprocal sum of \(C_\ell(Z_*)\) through \(D\) is \(O(B^2/A)\) by (3). This gives the displayed bounds.

For IV the reciprocal sum of the exceptional primes is \(O(G/B)\). The product \(\prod_{\ell\ {\rm exceptional}}(1-1/\ell)^{-1}\) is bounded. Remove the largest prime factor of each \(h\) in IV. For each remaining product \(m\), (4) gives \(O((D/m)G/B)\) choices for that prime. Sum \(1/m\) using the product, obtaining \(O(DG/B)\) even for unrestricted powers. This counting argument works up to \(A^{512}\).

**Second column of estimates.** For all \(x\ge1\),
\(\sum_{n\le x}(n/\varphi(n))^2\ll x\). Expand the local factors as \(1+c_p\) with \(c_p=(1-1/p)^{-2}-1=O(1/p)\), and bound the sum by \(x\prod_p(1+c_p/p)\). Restriction to multiples of one prime \(\ell\) instead gives \(O(x/\ell)\) by \(n=\ell m\) and \(\ell m/\varphi(\ell m)\le2m/\varphi(m)\). For III, sum this last bound over marked primes using (4) when \(GB\) is small. Otherwise the unrestricted estimate suffices with an absolute constant. For IV each \(h/\varphi(h)\) is bounded by the exceptional Euler product. For I it is at most two, and the prime powers through \(x\) number \(O(x/\log(2x))\) by Chebyshev and the \(O(\sqrt x\log(2x))\) contribution of powers above the first. Summing over \(2^jD<h\le2^{j+1}D\) proves the claimed tails, since \(\log D\ge B/2\).

To recover the **one-interval** estimate (4) of the [exploratory draft](TRANSFER.md) directly, change the exceptional threshold to \((\epsilon/2)B\) in the present (4). All-exceptional orders through \(D\) number \(O_\epsilon(DG/B)\). Summing over just one nonexceptional factor for every other order costs \(O(D A^{\epsilon/2} B^2/A)\) by (3) at \(Z_*\). Multiply by \(O_C(1/A)\) from (1) and use \(B^3\ll_\epsilon A^{\epsilon/2}\). This works for all \(2\le D\le A^2\). The separate tails in (2) give a stronger final cutoff.
