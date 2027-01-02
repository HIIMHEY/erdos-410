# CP331 · A large outside import with two small Euler gains

Solo unconditional paper argument by Codex, pending independent review. This construction addresses whether the outside supply in [CP331 §3](ASYMMETRIC_INFLOW.md) can be bounded uniformly at a single transition using small reciprocal sums at both ends and a very large receiving exponent. The starts vary.

## 1. An exact family of input and successor states

Fix \(0<\rho<1\). There are infinitely many pairs of distinct odd primes \(p,q\), with \(q\to\infty\), and even positive integers \(F\) with \(F+1\) prime, such that for \(a=p^2,\ b=\sigma(a),\ L=\log a\),
\[
 \begin{gathered}
 q\asymp_\rho L^\rho,\qquad v_q(b)=F,\qquad
 F\log q\gg_\rho L,\qquad p=\exp(L/2),\\
 \sum_{r\mid a,\ r\ {\rm prime}}\frac1r=e^{-L/2},\qquad
 \sum_{r\mid b,\ r\ {\rm prime}}\frac1r\ll_\rho\frac1{\log L}.
 \end{gathered}                                                    \tag{5}
\]
So the two successive gains \(\log(\sigma(a)/a)\) and \(\log(\sigma(b)/b)\) tend to zero. The \(q\)-power in \(b\) comes wholly from \(p\), which lies outside **every fixed polynomial source cutoff** \(L^x\). Its log size exceeds \(L^\beta\) for each fixed \(\beta<1\) eventually.

Choose primes \(q\equiv1\bmod3\) going to infinity. By Bertrand choose an odd prime \(\ell=F+1\asymp q^{1/\rho}/\log q\), and put \(M_0=F\log q\), \(W=\lceil M_0\rceil\). Then \(M_0\asymp q^{1/\rho}\) and \(q<W\) for large \(q\). Let \(P(T)=T^2+T+1\). At \(q\) it has a root of exact multiplicative order 3. The derivative is nonzero there, since \(4P(T)=(2T+1)^2+3\) and \(q\ne3\). Lift that root to \(q^F\) by elementary Hensel lifting. Of the \(q\) lifts modulo \(q^{F+1}\) choose any one other than the unique root modulo \(q^{F+1}\). Its class gives \(v_q(P(p))=F\) exactly.

Choose the smallest power of two \(2^k>4q^F\), and require \(p\equiv-1\bmod 2^k\). For every odd prime \(r\le W\) other than \(q\), require \(p\equiv1\bmod r\) except for \(r=3\), where require \(p\equiv-1\bmod3\). These are reduced classes on coprime moduli, and they prevent every prime \(\le W\) other than \(q\) from dividing \(P(p)\). In particular the values at \(1\) and \(-1\) are 3 and 1, respectively. The full modulus
\[
          M=2^k q^{F+1}\prod_{\substack{3\le r\le W\\r\ {\rm prime},\ r\ne q}}r
\]
has \(\log M=O(M_0)\), by the Chebyshev bound \(\sum_{r\le W}\log r=O(W)\). The Chinese remainder theorem gives a reduced class modulo \(M\). Apply the uniform least-prime theorem of Linnik, in the form stated in [Xylouris, Acta Arithmetica 150 (2011), p. 65](https://www.impan.pl/shop/en/publication/transaction/download/product/83078#page=1). For an absolute \(C,D>0\) it supplies a prime \(p\le C M^D\) in that class. No particular value of \(D\) is needed. Thus \(\log p\ll M_0\). The binary class gives \(p\ge 2^k-1>2q^F\), so \(L\gg M_0\) as well. In particular \(p>q\). We have \(b=P(p)\) by multiplicativity or directly from \(a=p^2\).

Since \(q^F\parallel b\), the first line of (5) follows. All the other primes of \(b\) exceed \(W\). There are at most \(\log b/\log W\) of them, giving
\[
              \sum_{r\mid b,\ r\ {\rm prime}}\frac1r
                       \le q^{-1}+\frac{\log b}{W\log W}.
\]
The usual bound \(0<\log(\sigma(n)/n)\le 2\sum_{r\mid n}1/r\) now gives the two gain limits. Both \(a\) and \(b\) are odd and \(a\) is a square. The construction controls the parity of \(F\), while it leaves the parity of cofactor valuations unspecified.

## 2. Placement near the CP330 cutoff and the immediate continuation

For any fixed \(c>0\) the family can also be arranged with \(q\) below \(cL^{2/3}/(\log L)^2\) and above a positive constant times that cutoff. Choose instead \(\ell\asymp K q^{3/2}(\log q)^2\) by Bertrand with a fixed sufficiently large \(K\), so \(M_0\asymp K q^{3/2}(\log q)^3\). All modulus and gain estimates above hold with constants independent of \(q\). The binary condition yields \(L\ge 2M_0\), and \(L\ll M_0\) with an absolute constant. The function \(L^{2/3}/(\log L)^2\) increases eventually. Its value at \(2M_0\) divided by \(q\) is bounded below by a constant times \(K^{2/3}\) as \(q\to\infty\). The claimed placement follows by first choosing \(K\) and then taking \(q\) sufficiently large.

On the actual following step the marked \(q^F\) contributes precisely \(U_\ell(q)\). Any prime \(r\) dividing it either equals \(\ell\) or has \(\operatorname{ord}_r(q)=\ell\). Indeed \(q\) itself is absent, and in order one reduction of the sum gives \(\ell\bmod r\). Thus \(r\ge\ell\gg L/\log L\). Also \(U_\ell(q)<2q^F<p\), so there is no two-step return from \(p\) through this column to \(p\). These conclusions concern the marked packet. Cofactor packets can add other prime factors or valuations at the third vertex, and no gain bound for that vertex is imposed.

## 3. Consequence for the import test

For \(\rho\) inside the annulus of CP331 §3, the column \(q\) has effective outside input \((F\log q-B)_+\) on this transition. It is \(\gg L\) for \(B=o(L)\), even with the two small gains in (5). Consequently neither a uniform \(o(L)\) estimate nor a uniform bound of the form \(L\,\varepsilon(g(a)+g(b))\) with \(\varepsilon(u)\to0\) can control that term over arbitrary inputs. Here \(g(n)=\log(\sigma(n)/n)\). In particular the \(o(NH/(\log H)^3)\) objective for bands in the [CP330 handoff](../../handover/CONTINUE_AFTER_CP330.md) needs an amortized estimate along actual linked dates, or a replacement that charges the supply to the formation of the outside packets.

The use of reduced congruence classes and Linnik extends the local obstruction method of [CP030](../cp030/arithmetic.md) and [CP031](../cp031/alternative.md). Here the new features are a single even-exponent donor, a selected intermediate prime in a prescribed log-height range, a positive share carried by its high power, and small immediate gains on both states. The construction does not place arbitrarily many such transitions along any one seed.
