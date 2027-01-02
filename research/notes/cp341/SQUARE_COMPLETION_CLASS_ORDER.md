# CP341 · A class group obstruction to completing a dominant prime power to a square

Solo paper work with [exact controls](CHECKS.md), pending independent review. This gives a direct restriction on an odd square that is almost entirely one prime power. It uses the square class of the omitted packet, even when the omitted product has many suppliers.

## 1. The ideal belonging to a repunit

For an odd prime \(q\) and odd \(d\ge3\), put
\[
       q^d-1=b y^2,\qquad b>0\text{ squarefree},\qquad
       F=\mathbb Q(\sqrt{-b}).
\]
The prime \(q\) splits in \(F\), and either prime ideal above it has class of order exactly \(d\), except at \((q,d)=(3,5)\), where the field is \(\mathbb Q(\sqrt{-2})\) and the order is one. The resulting class number divisibility is the classical Nagell result, as stated in [Cohn, Corollary 1](https://www.impan.pl/shop/publication/transaction/download/product/81995#page=1). The proof below identifies the ideal and handles the units explicitly.

Let \(\gamma=1+y\sqrt{-b}\). The ideals \((\gamma)\) and \((\bar\gamma)\) are coprime: a common prime ideal would divide their sum 2 and also their product \(q^d\). Their norms are \(q^d\), so \(q\) splits and \((\gamma)=\mathfrak q^d\) for one of its two prime ideals. Let \(h\) be the order of \([\mathfrak q]\). Then \(h\mid d\), and \(\mathfrak q^h=(\eta)\) for an algebraic integer \(\eta\). Its norm is \(q^h\). Put \(j=d/h\), which is odd. We have \(\gamma=\zeta\eta^j\) for a unit \(\zeta\).

The unit can be absorbed in \(\eta\) when \(b=1\), since the unit group has order 4 and \(j\) is odd, and when \(b>3\) or \(b=2\), since the units are then \(\{\pm1\}\). For \(b=3\) the only remaining case is \(3\mid j\). Then \(3\mid d\) and \(q\ne3\). The congruence \(1+3y^2=q^d\bmod9\) gives \(3\mid y\), since the left side is 1 or 4 and the right side is 1 or \(-1\). Thus \(\gamma\equiv1\bmod3\mathcal O_F\). In \(\mathcal O_F/3\mathcal O_F\), write \(\eta=u+v\sqrt{-3}\) with \(u,v\in\mathbb F_3\). Its unit norm gives \(u\ne0\), and \(\eta^3=u^3\in\{1,-1\}\). Therefore \(\zeta\equiv\pm1\bmod3\mathcal O_F\), which among the six units forces \(\zeta=\pm1\). Absorb this sign as well.

Now \(\eta^j+\bar\eta^j=2\). The trace \(a=\eta+\bar\eta\) is a nonzero rational integer, since \(j\) is odd. It divides \(\eta^j+\bar\eta^j\), so \(a=\pm1\) or \(\pm2\). It is coprime to \(Q=q^h\), since \(\eta\) is zero modulo \(\mathfrak q\) and \(\bar\eta\) is nonzero there. The ratio \(\eta/\bar\eta\) is not a root of unity, since the two ideals differ. Thus \((\eta,\bar\eta)\) is a Lucas pair in the sense of [Bilu, Hanrot and Voutier](https://oskar-bordeaux.fr/handle/20.500.12278/165491). Its Lucas numbers \(U_i=(\eta^i-\bar\eta^i)/(\eta-\bar\eta)\) satisfy \(U_{2j}=2U_j\). For \(j>1\) this number has no primitive prime divisor: the primes dividing \(U_j\) already occurred, and 2 divides \(U_2=a\) if \(a\) is even and \(U_3=a^2-Q\) if \(a\) is odd. Their theorem forces \(2j\le30\).

Replace \(\eta\) by \(-\eta\) if necessary to take \(a\in\{1,2\}\), with trace at \(j\) now \(\pm2\). For \(j=3,5,\ldots,15\), the power sums satisfy \(V_0=2,\ V_1=a,\ V_i=aV_{i-1}-QV_{i-2}\), so \(V_j\equiv a^j\bmod Q\). Thus \(Q\) is an odd divisor at least 3 of one of the nonzero integers \(a^j-2,\ a^j+2\). The [exact finite enumeration](../../experiments/cp341/check_class_order.py) of these divisors gives only \(j=5,\ a=2,\ Q=3,\ V_j=2\). This has \(q=3,\ h=1,\ d=5,\ b=2\), and its class order is one. In all other cases \(j=1\), so \(h=d\).

## 2. A square needs a sufficiently large remainder

Use \(\operatorname{sf}(n)\) for the squarefree kernel, the product of the primes having odd valuation in \(n\). Suppose \(n=q^e R\), with \(q^e\parallel n\) an odd prime power of positive even exponent, and \(\sigma(n)\) a square. Put \(d=e+1\) and \(k=\operatorname{sf}(\sigma(R))\). By multiplicativity and the square premise, this is also \(\operatorname{sf}(\sigma(q^e))\). Consequently the \(b\) in §1 is \(\operatorname{sf}((q-1)k)\), and
\[
                           b\le(q-1)k\le(q-1)\sigma(R).
\]
The imaginary quadratic class number formula gives \(h_F\ll \sqrt b\log(2b)\). One can use the \(O(\log(2b))\) bound on the Dirichlet value by taking the harmonic sum through the conductor and partial summation on the periodic character of mean zero thereafter. Since \(d\mid h_F\) by §1, except for the one exception,
\[
             \boxed{\displaystyle
                   (q-1)\sigma(R)\gg\frac{d^2}{(\log(2d))^2}.}       \tag{1}
\]
To invert the class number bound, the conclusion about \(b\) is immediate when \(b\ge d^2\); otherwise \(\log(2b)=O(\log(2d))\). The absolute constant in (1) can also cover the exceptional pair, by decreasing it if necessary.

Take one actual orbit \(a_t\), \(H=\log a_t\) at the source date, and fix \(x>0,\ \delta\ge0,\ \lambda>0\) with \(x+\delta<2\). Suppose it has one full odd prime power \(q^e\) of log stock at least \(\lambda H\), with \(q\le H^x\) and \(R=a_t/q^e\le H^\delta\). For all sufficiently large such dates, **one of \(a_t,a_{t+1},a_{t+2}\) is even**. If none are even, both \(a_t\) and \(a_{t+1}\) are odd squares by parity of the sum of divisors. In particular \(e\) is even, and \(d\gg_{x,\lambda} H/\log H\). Since \(d=O(H)\), (1) gives a lower bound \(\gg_{x,\lambda}H^2/(\log H)^4\) for its left side. But \(\sigma(R)\le R(1+\log R)\) gives an upper bound \(O(H^{x+\delta}(1+\log H))\), a contradiction. Equivalently, such overwhelmingly dominant polynomial size powers occur on a proportion tending to zero on any subsequence of zero mean log gain. Each even date pays at least \(\log(3/2)\) and can be the witness for at most three source dates, apart from the two terminal dates without outgoing gains.

This is a profile criterion, with a numerical polynomial bound on \(R\) in the log height \(H\). It allows arbitrary width of the residual factor. It does not cover the larger residuals allowed in CP339–CP340, whose *logarithms* are power-small.

## 3. Reusing a square class

At any dates of an actual orbit where \(a_t\) and \(a_{t+1}\) are odd squares, take a full odd prime power \(q^e\) and \(R=a_t/q^e\). The value \(b=\operatorname{sf}((q-1)\sigma(R))\) determines the field used in §1. If both \(q\) and \(b\) recur, their odd clock \(d=e+1\) is the same: the order of either prime above \(q\) has fixed value in that field. This statement excludes the finite exceptional pair, which can share the field with other parameters. It needs no height closeness assumption.

If \(b\) recurs while \(q\) varies, all nonexceptional clocks from those dates divide the same class number. For example, on a height band suppose each such power has log stock at least \(\lambda H\) and \(q\le H^x\), with \(\log R\le H^\rho\) for fixed \(\rho>0\). Then \(\log h_F = O_{x,\rho}(H^\rho+\log H)\), by \(b\le(q-1)\sigma(R)\). Each clock has \(\log d\gg\log H\). A collection of pairwise coprime clocks in a single such field has size \(O_{x,\rho,\lambda}(1+H^\rho/\log H)\), since their product divides \(h_F\). This comparison is complementary to the [exact packet gcd when one clock changes](../cp341_draft/RADICAL_AND_CLOCK_CONTROLS.md#2-revisiting-one-dominant-prime-with-a-different-clock). The actual orbit can change the square class of its residual, so the class order bound does not itself provide a global time budget.
