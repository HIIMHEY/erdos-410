# CP328 · Transfer through the square root times a logarithm

Exploratory Codex draft. Not a proved result or a checkpoint claim. The proposed cutoff at \(\sqrt{L\log L}\) is not yet established. In §2, the low-order estimate (4) is asserted from CP318, but CP318's stated bounds do not directly imply it at \(D=A^2\). Resolve this estimate with a valid argument before using the transfer conclusion. The separate inverse-frequency lemma in [INVERSE_FREQUENCIES.md](INVERSE_FREQUENCIES.md) has a plausible proof and an exact positive-kernel reduction, but it still needs a complete paper audit.

## 1. Statement

Let \(a>1\) be an integer, \(L=\log a,\ A=\log L,\ B=\log A\), with \(L\) sufficiently large. Put \(S=\{q:q\mid\sigma(a),\ q\text{ prime}\}\), \(G=\sum_{q\in S}1/q\), and for \(C\ge1\) fixed let
\[
 F(R)=\sum_{\substack{p^{d_p-1}\parallel a\\p\le CL}}
          \sum_{q\le R} v_q(U_{d_p}(p))\log q,\qquad
                  U_d(x)=1+\cdots+x^{d-1}.
\]
Only occupied prime powers are used. Fix \(0<\epsilon<1/2\). Define
\[
     R_-=\frac{\sqrt{LA}}B,\qquad
     \Delta=G+A^{-1+\epsilon},\qquad
     R_*=\sqrt L\, A\sqrt{B/\Delta}.
\]
For \(G\le1/4\) and \(R\ge R_-\), uniformly in \(a,R\),
\[
  \boxed{\displaystyle
     \frac{F(R)-F(R_-)}{L}\ll_{C,\epsilon}
             (R/R_*)^{2/3}+o(1).}                                   \tag{1}
\]
Here the error tends to zero with \(L\) alone for fixed parameters. Thus for \(L\to\infty,\ G\to0\), one has
\[
         F(R)=o(L)\quad\text{whenever }R=o(R_*).                      \tag{2}
\]
In particular \(R=c\sqrt L\,\log L\sqrt{\log\log L}\) works for **any fixed** \(c>0\) regardless of the rate \(G\to0\). The dependence on \(G\) permits a still larger cutoff at faster rates. The old [CP306 (1)(i)](../cp306/PAIR_ENERGY.md) supplies \(F(R_-)=o(L)\) under \(G\to0\), with its [CP309 paper review](../cp309/AUDIT_CP301_308.md). This proves (2) from (1), including smaller \(R\). The notation in (1) means an absolute multiplicative bound depending only on \(C,\epsilon\), plus a uniform vanishing error.

## 2. Preparations and a small-order input

For \(R>R_*\), (1) follows from \(F(R)\le\log\sigma(a)\le L+\log(1+L)\). Otherwise cover \((R_-,R]\) by its intersections with dyadic intervals \((Q/2,Q]\) descending from \(Q=R\). There are \(O(B)\) intervals and
\[
            R_-<Q\le R_*\le\sqrt L\, A^{3/2}
\]
for large \(L\). In particular \(Q^2/(CL)\to\infty\) and \(Q^2/(CL)=o(Q)\) uniformly. The empty strip is harmless.

We may count just single copies with nontrivial order. The **total** contribution with valuation at least two in the strip is \(o(L)\) by [CP303 (1)](../cp303/POWER_TAILS.md). Indeed its \(V=\exp(c_0 A/\log A)\) for fixed \(c_0>0\) satisfies \(V^4<R_-\), \(CL<LV\), \(R_*<\sqrt L V\) eventually. Any order-one hit requires \(q\mid d_p\) by reduction at \(p=1\bmod q\), with valuation \(v_q(d_p)\) by odd lifting. Summed over such primes this costs at most \(\log d_p\) per row with \(d_p>R_-\). Since \(\sum d_p\ll L\), the cost is \(o(L)\). Single copies from \(p\le L^{1/6}\) cost \(O(L^{1/6}R_* A)=o(L)\), even counting all possible incidences. For the remaining occupied rows
\[
                          \sum_p d_p\ll L/A .                         \tag{3}
\]

We detail the estimate needed from [CP318 Theorem 1, §1](../cp318/NARROW_STRIP_BAD_PRIMES.md), [audited at CP322](../cp322/AUDIT_CP310_321.md). In **one** of the above dyadic intervals, the normalized single-copy cost for orders \(1<h\le D\le A^2\) is
\[
                         \ll_{C,\epsilon} \frac{D\Delta}{AB}.         \tag{4}
\]
The one-interval restriction is important. For clarity the derivation follows.

For a prime \(\ell\), put
\[
 W_\ell(Z)=\exp\left(-(\ell-1)
   \sum_{\substack{\ell^3<r\le Z,\ r\equiv1\bmod\ell\\r\ {\rm prime},\ r\notin S}}1/r\right),
 \qquad w(h)=\prod_{\ell\mid h,\ \ell\ {\rm prime}} W_\ell(L^{\gamma/\omega(h)})
\]
with fixed sufficiently small \(\gamma>0\). At order \(h\mid d_p\) all factors of \(U_h(p)\) lie in \(S\). For each reduced residue class modulo \(q\in S\) in the box the number of eligible prime bases is \(O_C(Lw(h)/(qA))\) by the single-prime case of [CP305 (6)](../cp305/TARGET_SIEVE.md). Its progression has length at least \(L^{1/3}\) here. One can use the CP305 sieve with \(X=CL\), margin \(1/12\), modulus \(q\le X^{5/6}\) and \(p>L^{1/6}\). The estimate is a progression count and needs no upper restriction on the other output primes. Also \(G\le1/4\) ensures that \(\sigma(a)\) is odd. Summing over the \(\varphi(h)\) classes and using [Brun–Titchmarsh, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3) for \(q\equiv1\bmod h\) bounds the normalized cost by \(O_C(A^{-1}\sum_{1<h\le D}w(h))\). Here \(\log(Q/h)\gg A\).

To recall the weight estimate, take \(Z_*=L^{\gamma/(3B)}\), below every sieve endpoint since \(\omega(h)\le 2B/\log 2<3B\). Let \(C_\ell\) be \(W_\ell(Z_*)\) with all primes admitted into the sum and put \(E_\ell=\log(W_\ell(Z_*)/C_\ell)\). By [CP305 §2 (3)](../cp305/TARGET_SIEVE.md) and the block sum used in CP318 (5),
\[
                 \sum_{\ell\le D,\ \ell\ {\rm prime}} C_\ell/\ell\ll B^2/A .
\]
Indeed log-dyadic blocks with upper endpoints \(Z_*^{2^{-j}}\) meeting \(\ell\le D\) have \(2^{-j}\le 2\log D/\log Z_*\) and each costs \(O(2^{-j})\). The lower limit \(\ell^3\) only adds primes to the block's defining sum compared with the eighth power of the upper endpoint.

Use \(\lambda=(\epsilon/2)B\). The set of primes \(\ell\le D\) with \(E_\ell>\lambda\) has at most \(O(G B x/\lambda^2)\) members up to \(x\le D\), and reciprocal sum \(O(G B/\lambda^2)\), by CP318 (6)–(7). For these estimates, applying Cauchy with weights \(1/r\) on \(r\in S\) costs \(G\). For the count up to \(x\), the second moment is \(O(B(m^2+x m))\) for \(m\) such primes. This follows by expanding the two congruences at a common \(r>\max(\ell,\ell')^3\), then applying Brun–Titchmarsh at modulus \([\ell,\ell']< r^{2/3}\) and partial summation. With each term instead weighted by \(1/\ell\), the same calculation gives \(O(B(m_1^2+m_1))\) for their reciprocal sum \(m_1\). The quadratic terms absorb since \(\lambda^2/(G B)\to\infty\) uniformly. Removing a largest prime and summing reciprocals of the remaining products now bounds the count of integers above one through \(D\) composed solely of these primes by \(O(G B D/\lambda^2)\), since the reciprocal Euler product is bounded. Every other \(h\) has \(w(h)\le e^\lambda C_\ell\) for at least one prime divisor. Thus
\[
       \sum_{1<h\le D} w(h)\ll D\left(A^{\epsilon/2}B^2/A+G/B\right)
                                     \ll_\epsilon D\Delta/B .
\]
This proves (4) with no extra factor for the number of intervals. The dyadic sum will instead be geometric.
