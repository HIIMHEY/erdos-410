# When primes of comparable size cannot supply a full exponent

Let \(U_d(p)=1+p+\cdots+p^{d-1}\). At each occurrence the length is the full \(d=1+v_p(a_t)\), and a receiving valuation is the sum of all incoming copies. The local arithmetic result below bounds that sum at one specified receiver. It does not assume that different packets factor independently.

## 1. Statements and hypotheses

Fix \(0<\alpha<1\), \(0<\eta\le\alpha\), and positive constants \(c\le C\). Say that an integer satisfies the exponent and length conditions if every occupied prime \(p\) has
\[
    c p^\alpha\le d\le C p^\alpha,
    \qquad \ell\mid d,\ \ell\text{ prime}\quad\Longrightarrow\quad \ell\ge p^\eta.       \tag{1}
\]
No width bound is imposed. For prime lengths comparable to \(p^\alpha\), any fixed \(\eta<\alpha\) is allowed at large \(p\). The lower bound on prime factors also allows composite lengths.

**Classical abc.** At any receiver \(q\to\infty\), the number of copies contributed by all sources \(p\le A q\) obeying the upper bound and the prime-factor condition in (1) is \(o(q^\alpha)\), for any fixed \(A\ge1\). In particular, if \(m,\sigma(m)\) satisfy (1), and \(Q=P^+(\sigma(m))\) is sufficiently large, then \(P^+(m)>A Q\). Therefore an eventually odd orbit cannot satisfy (1) eventually. More generally the length of any late run satisfying (1) through time \(T\) is \(O(1+\log L_T)\), where \(L_T=\log a_T\). If every sufficiently late odd-square term of an orbit satisfies (1), then \(L_T\gg T/\log T\).

**EffectiveABC.** The same conclusions hold with \(A(q)=(\log_3 q)^{1/(2\alpha)}\) in the receiver statement, with sufficiently large arguments. The run bound becomes \(O(\log L_T/\log_4 L_T)\) and the lower growth becomes \(L_T\gg T\log_4 T/\log T\). This uses the external inequality and its rate specified in cp185 §1 (local archive, `research/notes/cp185/PREFIX.md`).

**Unconditional.** For fixed \(A\) one can omit the largest contributor separately at each possible nontrivial order modulo \(q\). A bounded number of deletions suffices and the remaining copies are \(o(q^\alpha)\). For some fixed \(\epsilon>0\), if \(m,\sigma(m)\) satisfy (1) and the largest prime does not fall by a factor of two, there is a contributing \(p\) and an order \(h>1\) dividing its length such that
\[
                 \log\operatorname{rad}\bigl(p(p^h-1)\bigr)<(1-\epsilon)h\log p.       \tag{2}
\]
On every fixed orbit, the combined count through \(T\) of failures of (1) and updates with two states satisfying (1) and an occurrence of (2) is \(\gg T/(1+\log L_T)\) for large \(T\). Here (2) is an arithmetic alternative, with no conjecture required for the implication. All parameters and thresholds are fixed before taking an orbit limit.

## 2. Single copies and repeated copies at one order

Let \(q\) be prime and \(h>1\) divide \(q-1\). An input of order \(h\) satisfying \(q^r\mid p^h-1\) lies among the \(h\) roots of \(X^h=1\) modulo \(q^r\). The roots lift uniquely because \(q\nmid h\). They form a multiplicative subgroup, including at prime powers. Use this last fact only for products of prime inputs, without any exponential sum estimate at modulus \(q^r\).

Let \(A\) be between 1 and a fixed power of \(\log_3 q\), and let \(N_r\) count distinct prime inputs \(p\le A q\) of order \(h\) modulo \(q\) with \(v_q(p^h-1)\ge r\). The upper bound covers arbitrary subsets of such primes. Uniformly if \(h\ge q^\kappa\) for a fixed \(\kappa>0\),
\[
                 N_1\ll_\kappa (A+1)h/\log\log q .                    \tag{3}
\]
Indeed [Bourgain and Konyagin, Theorem 2.1](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/S1631-073X%2803%2900281-4.pdf#page=4) bounds every nonzero additive Fourier coefficient of the order-\(h\) subgroup by \(h q^{-\gamma(\kappa)}\). For each squarefree \(b\) composed of primes up to \(z=\sqrt{\log q}\), count inputs of the form \(p=b u\). In the resulting interval for \(u\), the subgroup is replaced by a coset under multiplication by the inverse of \(b\) modulo \(q\). A complete interval of residue classes contributes \(h\). At the remaining interval the usual geometric sum gives normalized Fourier \(\ell^1\) norm \(O(1+\log q)\). Including the endpoint rounding, the count is \(Ah/b+O((A+1)h q^{-\gamma'}\log q)\), with \(0<\gamma'<\min(\gamma,1)\). Inclusion and exclusion over the primes through \(z\) gives the main term \(Ah\prod_{r\le z}(1-1/r)\ll Ah/\log z\) and error \(q^{o(1)}(A+1)h q^{-\gamma'}\log q\). Add the at most \(z\) primes removed by sieving themselves, which fits (3) since \(h\ge q^\kappa\). The sieve is on integers in one variable after the order condition. It imposes no distribution hypothesis on the primes of the actual state.

For multiplicity at least two, use unordered products of two such primes, allowing repetition. They are distinct by unique factorization, have size at most \(A^2q^2\), and belong to the root subgroup modulo \(q^2\). Each residue contains at most \(1+A^2\) of these integers. Therefore \(N_2=O((A+1)\sqrt h)\), also bounding \(N_3\). For \(r\ge4\), products of three have size at most \((Aq)^3<q^4\), giving \(N_r=O(h^{1/3})\). Finally if there are two distinct primes with valuation at least \(r\), let \(u=\lfloor r/2\rfloor\). Their products \(p_1^i p_2^j\) for \(i+j\le u\) have size below \(q^r\), using \(A<q\), and are distinct. Thus \((u+1)(u+2)/2\le h\), and \(N_r\le1\) for \(r>4\sqrt h+4\). These product bounds permit all the other receiving primes to be arbitrary.

If \(V\) is the largest valuation among the prime inputs being counted, keeping zero when none are present, the sum is bounded by
\[
  V+ O_\kappa\!\left((A+1)h/\log\log q+(A+1)\sqrt h+h^{5/6}\right).    \tag{4}
\]
For all layers above \(4\sqrt h+4\) every entry belongs to the same largest input, so their whole contribution can be placed in \(V\). The intermediate layers cost \(O(\sqrt h\,h^{1/3})\). This removes the need to bound high valuations on a possibly large family of different primes. It is a multiplicative product count at one prime-power modulus. The idea of using three different receiving primes and additive energy gave no improvement here.

## 3. Sum over orders and recover the full receiving valuation

For \(p\le A q\) satisfying the upper bound in (1), \(d\le C A^\alpha q^\alpha<q\) at large \(q\). Hence the order-one case gives no copies and \(v_q(d)=0\). A nonzero contribution is exactly \(v_q(p^h-1)\) for \(h=\operatorname{ord}_q(p)>1\) dividing \(d\). This follows from the geometric sum and lifting the exponent. The base \(q\) itself contributes zero. In particular, a proper divisor of the full length is allowed, with no extra count of the same prime.

Put \(\delta=\alpha/(2(1+\alpha))\). The **entire** contribution from prime inputs \(p\le q^\delta\) is \(O(q^{\alpha/2})\), even without testing their orders. Indeed each valuation is at most \(d\log p/\log q\) by packet size, and one can bound the number of bases by \(q^\delta\). For other sources, the factor condition in (1) implies every prime factor of \(h\) is at least \(q^{\eta\delta}\). The part of \(q-1\) supported on such primes contains at most \(1/(\eta\delta)\) factors counted with multiplicity. It has at most \(2^{\lfloor 1/(\eta\delta)\rfloor}\) divisors, so there are only a bounded number of possible orders. For each, take \(\kappa=\eta\delta\) in (4) and use \(q^\kappa\le h\le C A^\alpha q^\alpha\). The sum of the errors in (4) is \(o(q^\alpha)\) even for the stated growing \(A(q)\). For example the first term after division by \(q^\alpha\) is \(O(A^{1+\alpha}/\log\log q)=o(1)\).

Without any conjecture this proves the assertion after boundedly many deletions. A remaining \(V\) satisfies, for the prime \(p\) supplying it,
\[
   (V-1)\log q \le \log\frac{p^h-1}{\operatorname{rad}(p^h-1)} .        \tag{5}
\]
If (2) fails, the right side is at most \((\epsilon h+1)\log p\). For fixed \(A\) choose \(\epsilon\) small enough in terms of \(c,C,A,\alpha,\eta\), summing over the bounded list of orders and using \(\log p/\log q\le 1+o(1)\). The result is less than \((c/2)q^\alpha\) at large \(q\), even with the errors. Thus when the available range includes every source and the full receiving length is at least \(c q^\alpha\), some (2) holds. The constants in the unconditional time count use \(A=2\).

Classical abc applied to \(1+(p^h-1)=p^h\) gives \(V\le 1+o(h)\) uniformly in this range by (5). Each triple is primitive, and \(h\ge q^\kappa\to\infty\). One can first use any fixed loss in abc, then take it arbitrarily small and use \(\log p\le(1+o(1))\log q\). The effective input in cp185 §1 (local archive, `research/notes/cp185/PREFIX.md`) gives \(V\ll 1+h/\log_3 h\), where \(\log_3 h\asymp\log_3 q\) in our range. The resulting total error after division by \(q^\alpha\) from (5) is \(O(A^\alpha/\log_3 q)=o(1)\) with the stated choice of \(A(q)\). Both versions thus give the full receiving valuation bound when only \(p\le A q\) is counted. In particular if \(d_q\ge c q^\alpha\) and the whole successor has that full length, there is an actual source \(p>A q\). This does not depend on the other output primes or on a guess at the number of suppliers.

## 4. Consequences for a fixed orbit and the profile obstruction

At a state satisfying (1), its largest prime \(P\) has \(\log P\ll 1+\log L_T\) before time \(T\), by the lower bound on its own length. Also \(P^+(a_t)\to\infty\) *along* dates satisfying (1). Indeed a fixed upper bound on that prime leaves only finitely many integers when the exponents are capped by (1), and \(a_t\) increases strictly. Ignoring a bounded initial segment, each consecutive pair satisfying (1) either has \(P_t>2P_{t+1}\) or supplies (2), by §3. Counting maximal runs after marking (2) and failures of (1) proves the unconditional alternative. The same argument under abc excludes every sufficiently late (2) because the core triples have \(h\ge q^\kappa\). In all remaining runs each update subtracts at least \(\log 2\) from \(\log P_t\). For the effective refinement, set \(U\) to an upper bound of order \(1+\log L_T\) on \(\log P_t\). While \(\log P_{t+1}\ge\sqrt U\), each step subtracts \(\gg\log_3 U\). After crossing this cutoff, at most \(O(\sqrt U)\) steps remain, using a fixed lower bound on the decrease. This proves the two run bounds. It also excludes an infinite run, since any finite starting largest prime cannot decrease geometrically forever.

If every sufficiently late odd-square date obeys (1), only \(O(L_T+1)\) dates through \(T\) can break a run. The reason is that an odd nonsquare has even successor, and each even integer gives a log gain of at least \(\log(3/2)\). Dividing the time interval into runs gives \(T\ll (L_T+1)(1+\log L_T)\), or \(T\ll L_T\log L_T/\log_4 L_T\) in the effective case at large \(T\). If \(L_T>T\) the desired bounds already hold. Otherwise the factors in \(L_T\) on the right increase for large arguments and can be bounded by their values at \(T\). This uses the odd-square structure to get a growth conclusion for the specified class, rather than a bound on a polarity-neutral residual.

There is also a statement about stationary equations. For each fixed receiver only inputs of finite size are possible under the prime-factor condition. If \(q\) arises by order one or divides the length, its prime-factor bound implies \(q\ge p^\eta\). Otherwise its order is divisible by some prime at least \(p^\eta\), and divides \(q-1\). Consequently, in a valuation limit of actual windows that satisfy (1) with probability tending to one at each fixed offset, **exact incoming equality** holds. For fixed \(q\) use the clopen tests on the finite range \(p\le q^{1/\eta}\), with the caps on their exponents in (1). This also rules out the escaping fixed-receiver contribution in [cp201](../cp201/SLOW.md). If the widths are tight, cp201 then gives the zero profile unconditionally.

Under abc, an occupied receiver with large \(q\) in such a profile must have some supplying prime \(p>Aq\) at the previous date, with an exact nonzero contribution. A large receiver therefore forces an indefinitely increasing sequence of supplier labels **backward** in time. The required suppliers grow with the receiver; they are bounded in size when the receiver is fixed. A finite actual trajectory has a largest prime on its initial support. The infinite profile need not have one. Cf. cp207 §5 (local archive, `research/notes/cp207/STATIONARY.md`), where correction lengths can stay small relative to their base, and [cp208 §3](../cp208/SEPARATION.md), where a short proper divisor of a composite length bypasses the required prime-factor condition.

For the task's slow-prefix regime the new exclusion reaches arbitrarily small fixed \(\alpha>0\) with (1) imposed. It does not treat arbitrary mixtures of exponent scales. Nor does it control small prime factors of long lengths, or the case of bounded exponents at growing bases. Even density one of the dates satisfying (1) allows a set of breaks as large as \(T/\log L_T\). The run bound alone cannot remove such a set.
