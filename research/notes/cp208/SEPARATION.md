# A distinction between a stationary profile and a single slow seed

Unconditional paper results for the inclusive sum. The question is whether the infinite profile mechanism in cp207 (local archive, `research/notes/cp207/STATIONARY.md`) can lead to a slow orbit. It can obey a linear **lower and upper** bound at every occupied prime if the lengths may be products of two primes. This same exponent regime is impossible on an actual tail, even allowing arbitrary composite lengths. No control of first returns is involved.

## 1. A fractional moment for arbitrary lengths

Write \(b(u)=\log u/\log\log u\) for \(u\) sufficiently large. For any prime \(p\), integer \(d\ge2\), \(U=1+p+\cdots+p^{d-1}\), let
\[
                 S(p,d)=\sum_{q\mid U}v_q(U)\frac{\log q}{\sqrt q}.
\]
Uniformly in \(p\), for \(d\) sufficiently large we have
\[
              S(p,d)\ \ll\ \sqrt d\,\log p\ \exp(-b(d)/1000).         \tag{1}
\]
Compare cp136 §1 (local archive, `research/notes/cp136/CLOCK_ESCAPE_AND_BINARY_RENEWAL.md`) on mass in an initial interval and cp185 §1 (local archive, `research/notes/cp185/MOMENT.md`) on the first reciprocal moment. Here each divisor is treated at its own scale before summing.

For an odd \(q\mid U\) with \(k=\operatorname{ord}_q(p)>1\) we have \(k\mid d,\ q\equiv1\bmod k\), and
\[
               v_q(U)=v_q(p^k-1)+v_q(d).
\]
When the order is one only the second term occurs. For odd \(p\) and even \(d\) the binary contribution has valuation \(v_2(p+1)+v_2(d)-1\), with the first term assigned to \(k=2\). Otherwise 2 does not occur. All the terms from \(v_q(d)\) together cost at most \(\log d\).

At each \(k>1\) the first terms together cost at most \(k\log p\) **before weighting**, by divisibility by \(p^k-1\). For large \(k\), recipients above \(k\exp(b(k)/200)\) thus cost at most
\[
                      \sqrt k\,\log p\,\exp(-b(k)/400)
\]
after weighting. For the smaller recipients there are at most \(\exp(b(k)/200)\) possibilities by their progression. Apply [Stewart, Theorem 2, (9)](https://arxiv.org/pdf/1008.1274#page=4) with bases \(p,1\), index \(k\) and valuation prime \(q\). The threshold is uniform since \(\omega(p)=1\), and \(q\nmid pk\). Hence
\[
 v_q(p^k-1)\le q\exp(-b(q)/52)\log p .
\]
After weighting and counting, the cost is
\[
 \ll \sqrt k\,\log p\,\log k\ \exp\!\left(-(1/52-3/400)b(k)\right),
\]
which fits the preceding bound. A bounded range of \(k\) costs \(O(\log p)\).

The divisors \(k<\sqrt d\) cost \(O(d^{1/4}\tau(d)\log p)\) by the crude weighted estimate using \(q\ge k\). For larger \(k\), \(b(k)\ge b(d)/2\), and
\[
    \sum_{k\mid d}\sqrt k\le
       \sqrt d\prod_{\ell\mid d,\ \ell\ {\rm prime}}(1-\ell^{-1/2})^{-1}
                       \le\sqrt d\,\exp(O(\sqrt{\log d})).
\]
For the last bound sum \(O(\ell^{-1/2})\) in increasing order over \(O(\log d)\) primes. Absorb this loss, the small divisors by \(\tau(d)=d^{o(1)}\), and \(\log d\) to prove (1).

## 2. Why actual large exponents cannot persist

Let
\[
       F(a)=\sum_{p^e\parallel a,\ e>0}\frac{e\log p}{\sqrt p},
       \qquad g(p)=p\exp(-b(p)/10000)
\]
for large \(p\), assigning \(g(p)=1\) at the finitely many smaller primes. A full row will be called light here if \(e<g(p)\). This is a comparison between the exponent and its own base. It does not require the length \(e+1\) to be prime or rough.

On a hypothetical odd tail with no light rows, or on any segment satisfying this condition, there is an absolute \(C_0\) with
\[
                   F(\sigma(a))\le\tfrac12 F(a)+C_0.                 \tag{2}
\]
Indeed \(F(\sigma(a))=\sum_{p^e\parallel a}S(p,e+1)\) by addition of valuations, including all mergers. At a nonlight row with \(d=e+1\to\infty\), the ratio of its contribution in (1) to \(e\log p/\sqrt p\) is
\[
                       \ll\sqrt{p/d}\exp(-b(d)/1000)=o(1).
\]
If \(p>d\) and \(p\) is large then \(d\ge g(p)\ge\sqrt p\) and \(b(p)\le 2b(d)\), which gives the uniform conclusion. Only finitely many nonlight pairs lie below the resulting cutoff on \(d\). Sum their maximal contributions to get \(C_0\).

If all late terms have this property then (2) bounds \(F\) on the tail. But each occupied large prime contributes at least \(\sqrt p\log p\,\exp(-b(p)/10000)\to\infty\). All bases are consequently bounded, then so are all exponents, contradicting strict increase. This also excludes the absence of light rows at all sufficiently large primes on an odd tail, since an arbitrary fixed finite set of bases contributes a bounded error in (2) for small \(d\) and satisfies the contraction for large \(d\). Thus light rows occur at unbounded primes. The same argument applies to a proposed slow tail without a parity restriction.

## 3. Exact infinite equality at linear size

There is an absolute \(A>4\) with the following property. For every reciprocal budget \(\epsilon>0\) and cutoff \(B\ge5\) one can arrange every conclusion of cp207 §1 (local archive, `research/notes/cp207/STATIONARY.md`) except the prime-length requirement, replacing that requirement and the size condition by
\[
       Ap<d_p=e_p+1\le 2Ap,\qquad
       d_p\text{ is prime or a product of two distinct primes},\qquad
       P^-(d_p)>B,\quad P^-(d_p)\to\infty .
\]
The order statement is now that every output has **nontrivial** order dividing \(d_p\), possibly a proper divisor. The number of suppliers is still at most \(2+\omega(q-1)\). In particular the constant formal profile has exact incoming equality, small reciprocal weight and arbitrarily rough lengths, though (2) rules out this exponent size on a real tail.

Use the same increasing construction with the same \(A\), changing only the moment at which the new correction base \(r\) receives its full exponent. First make all choices of cp207 §3 (local archive, `research/notes/cp207/STATIONARY.md`) with budget \(\beta/2\). These give a fixed prime \(\ell\mid p-1\), a large prime \(r\), and a factor \(U_\ell(r)\) with the chosen contribution at \(p\) and the two fresh marks. The choice of \(r\) is available arbitrarily far out, with all thresholds fixed before it. Now choose a prime \(k\) in
\[
                         (Ar/\ell,\, 2Ar/\ell]
\]
and assign \(d_r=\ell k\). In particular
\[
                        U_{d_r}(r)=U_\ell(r)\,U_k(r^\ell).
\]
Require \(k>\ell\), \(k\nmid r^\ell-1\), and \(jk+1\) composite for every \(1\le j\le 2\ell\). For fixed \(\ell\), the interval contains \(\gg X/\log X\) primes with \(X=Ar/\ell\). The divisibility removes \(O_\ell(1)\), and cp207 (2) (local archive, `research/notes/cp207/STATIONARY.md`) removes \(O_\ell(X/\log^2X+\sqrt X)\) for the composite requirements. These bounds are uniform once \(r\) is sufficiently large in terms of the current stage.

Each prime \(q\mid U_k(r^\ell)\) gives order \(k\) for \(r^\ell\), since the order-one case would give \(q=k\mid r^\ell-1\). Thus \(q=jk+1>2\ell k>2Ar\) by the choice of \(k\), and its order for \(r\) is \(k\) or \(k\ell\). This keeps the new part disjoint from \(U_\ell(r)\), the old primes and the marks. Its multiplicity at \(q\) is at most \(\ell k\log r/\log q<q\). The new reciprocal cost is small: there are at most \(2Ar\) prime factors and their distinct progression gives
\[
           \sum_{q\mid U_k(r^\ell)}1/q
                 \ll (1+\log(2Ar))/k=o_{r\to\infty}(1)
\]
at this fixed stage. Require this cost below \(\beta/2\) and \(k>B+j_0\) at processing stage \(j_0\). The new children then have the required large divisor of \(q-1\).

Register this **one** composite-length packet in place of the old one. Its full exponent at \(r\) will itself be supplied during the later processing of \(r\). Future ordinary senders avoid every correction base and mark exactly as in cp207. All estimates on initial incoming multiplicities at ordinary primes still hold, since each newly added prime belongs to only this one correction operation before possible ordinary contributions. The two marks still have valuation one in the complete packet. The same dimension count, budget sum, and parity argument prove the remaining assertions. The two parts of a composite-length packet are never treated as independent suppliers.

## 4. Why the potential distinguishes the two settings

The exact fixed point in §3 has infinite \(F\). A finite mean of the reciprocal support, even arbitrarily small, does not make (2) integrable. At its new correction row the long factor sends almost everything far away, while a short proper divisor of the length supplies the required earlier base. Every fixed target sees only finitely many inputs.

There is a further exclusion even **for infinite stationary profiles**. Suppose all positive exponents are finite, all occupied lengths are prime, and \(e_p\ge g(p)\) for all occupied \(p\) beyond one fixed cutoff. Assume a stationary law with exact incoming equality at each coordinate. Then only the unit profile is possible. No prior moment or upper bound on exponents is needed.

Indeed an incoming label \(q\) must be at least the sending length \(d\), by either order or \(q=d\). Consequently all its input bases are at most \(O(q^2)\) since \(d\ge\sqrt p\) at large \(p\). Each sender supplies \(O(q)\) copies by size. Exact equality and stationarity now give \(e_q=O(q^3)\) simultaneously almost surely, with deterministic constants. For \(Y\ge1\) weight log powers by
\[
               w_Y(p)=p^{-1/2}\min(1,(Y/p)^5).
\]
The weighted sum \(F_Y\) is integrable by the cubic bound. In comparing the cutoff factors at \(q\) and \(p\) the ratio is at most \(\max(1,(p/d)^5)\) since \(q\ge d\). Thus (1) gives the same contraction as (2), uniformly in \(Y\). Indeed for large \(p>d\) the extra loss, including the square root, is at most \(\exp(11b(d)/10000)\) using only \(b(p)\le2b(d)\). To keep a strict saving use the sharper \(b(p)\le(3/2)b(d)\) for all sufficiently large such \(p\), since \(d\ge p\exp(-b(p)/10000)\). The loss is then at most \(\exp(8.25b(d)/10000)\). For bounded \(p\) the factor is harmless. Tonelli's theorem permits summation over the exact incoming equality. Hence \(\mathbb EF_Y\le\tfrac12\mathbb EF_Y+O(1)\). Monotone convergence gives finite expected \(F\), forcing finite support almost surely by the cost of each large occupied prime.

For finite supports the bounded increasing function of the represented integer in cp201 §2 (local archive, `research/notes/cp201/PROFILES.md`) forces the unit profile. Thus the prime-length construction in cp207 needs its small relative exponents somewhere, while the present construction uses genuine proper divisors of lengths. Neither is an integer initial condition, and the finite truncations fail at the second step by cp207 §5.
