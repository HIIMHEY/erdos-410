# Counting the surviving visits

Use the local theorem (local archive). Suppose an actual inclusive orbit is eventually odd with at most two distinct primes per term. This is a structural hypothesis throughout. Fix \(q\), write \(L_t=\log a_t\), and on late visits write \(a_t=q^f r^g\). Lengths are full exponents plus one. A visit with \(g=2\) will be called quadratic here. This refers to the **other** prime. Landau constants may depend on the seed, \(q\), and any fixed cutoffs.

## 1. A counting rule for the single known base

The number of possible \(d=f+1\) for \(t<T\) is \(O(L_T/\log L_T)\) by the prime or prime-square restriction and \(d\le1+L_T/\log q\). A bounded number of full states or of known-delay future states per \(d\) gives this same bound on dates, since the integers strictly increase. This is the code count used in cp202 (local archive), now only at a **fixed** \(q\).

For any fixed \(g\ge4\) this rule applies. The source \(r\) is unknown, but \(U_{g+1}(r)\) has even valuation outside the at most two known labels of \(U_d(q)\). The cp053 bound (local archive), with its audit (local archive), gives \(O_g(1)\) possibilities for \(r\) as in cp202 §2. The size of the omitted prime set alone matters: over the fixed splitting field, allowing primes above two rational primes instead of one changes the rank and squareclass bounds by bounded amounts. There are at least three distinct roots.

For quadratic visits, if \(U_d(q)\) has two prime factors then \(F(r)=r^2+r+1\) is supported on that same known pair. Two linear factors over \(\mathbb Q(\zeta_3)\) have fixed difference, so the ordinary unit equation in ISOLATION §2 (local archive) gives \(O(1)\) possible \(r\), even though the pair varies. This argument uses full support rather than just even valuations, which would leave a Pell equation.

At all remaining late quadratic visits \(U_d(q)=R\) is **prime**. The length \(d\to\infty\) by isolation. Use the fixed-base quadratic argument in ISOLATION §4 to exclude a proper power. The length is prime by the primitive orders. Then the exact rows of the update are
\[
              U_d(q)=R,\qquad F(r)=R^a S^b,
       \qquad a\ge3\text{ odd},\quad b\ge4\text{ even}.                \tag{1}
\]
Indeed \(S\) must occur, and the lone copy at \(R\) needs an odd supplement. Both primes divide \(F(r)\), neither is 3, and both are therefore 1 modulo 3. Neither has full exponent two, which would emit 3. This also explains why we require both powers in (1), including the full \(a+1\) at \(R\) going forward.

## 2. A Pell gap and a necessary divergence

Fix \(d\) in (1). Each \(r\) gives
\[
 X^2-RZ^2=-3,\qquad X=2r+1,\qquad Z=2 R^{(a-1)/2} S^{b/2}.
\]
For two solutions with \(Z_2>Z_1\), \(X_2/Z_2>X_1/Z_1\), and
\[
   1\le X_2 Z_1-X_1 Z_2
   =\frac{3 Z_2}{\sqrt R Z_1+X_1}-\frac{3 Z_1}{\sqrt R Z_2+X_2}
   <\frac{3Z_2}{\sqrt R Z_1}.
\]
As \(R\to\infty\) the logarithmic spacing is at least a fixed multiple of \(\log R\). Since \(\log R\ge(d-1)\log q\), \(\log Z=O(L_T)\) and \(d\ll_q L_T\), the number of dates of (1) for a given large \(d\) is \(O_q(L_T/d)\). No bound on the fundamental unit is needed.

It follows **unconditionally** that for every \(\epsilon>0\)
\[
         \#\{t<T:v_q(a_t)\log q\ge\epsilon L_t\}
                       = O_{q,\epsilon,n}(L_T/\log L_T).             \tag{2}
\]
At nonquadratic visits the local bound \(f\log q\le(1+o(1))\log r\) forces \(g\) bounded in this event, so §1 applies. At (1) the cutoff gives \(L_t\le(d-1)\log q/\epsilon\) right at the date in question. Thus the Pell bound gives only \(O_\epsilon(1)\) possibilities for each length, proving (2). Consequently for uniformly sampled dates **all fixed primes carry zero limiting log-size fraction**, even if the log slope is positive. Indeed \(L_T=O_n(T)\) at bounded width. This is a moving-prime conclusion in the sense of [cp210](../cp210/LOG_PROFILE.md), without assuming zero slope or controlled incoming valuations (local archive).

Here is another unconditional implication. If the number of quadratic visits to \(q\) is not \(o(L_T)\), the sum
\[
                  \sum_{\substack{d\ {\rm prime}\\U_d(q)\ {\rm prime}}}1/d        \tag{3}
\]
**diverges**. Otherwise the counts in (1), divided by \(L_T\), tend to zero after summation: each fixed \(d\) occurs only finitely often by isolation, and the displayed Pell bound gives a summable majorant beyond a fixed cutoff. The split cases already cost \(o(L_T)\). The argument does not assume that ordinary prime values along these repunits are sparse.

If \(\limsup L_T/T>0\), some fixed prime has positive upper frequency. Indeed at width two the combined gain from primes above \(Y\) is uniformly at most \(2/(Y-1)\), and the remaining primes are a finite set. For **each** such positive-frequency prime, either (3) diverges, or there are infinitely many distinct proper powers \(U_\ell(y)=r^{g-1}\) of the exceptional form in ISOLATION §1, with \(g\) unbounded by the fixed-\(g\) count. In the divergence branch coming from frequent quadratic visits we can impose all of (1) on the counted lengths. This is a necessary alternative. No uniformity across all \(q\) has been used.

## 3. A two-date return from a quadratic visit costs \(o(L_T)\)

Fix \(p\), which may equal \(q\). There are at most \(O_{p,q,n}(L_T/\log L_T)\) quadratic visits to \(q\) before \(T\) for which \(p\mid a_{t+2}\). Work in (1). If \(S\) supplies \(p\), its length \(b+1\) is bounded in terms of \(p\). The following elementary use of the unit equation shows that for fixed \(b\ge3\) and fixed \(R\), \(F(r)=R^a S^b\) allows \(O_b(1)\) possible \(r\), uniformly in \(R\) and \(a\).

Put \(\zeta=\zeta_3\). Outside the primes above \(3R\) both \(r-\zeta\) and \(r-\zeta^2\) have valuations divisible by \(b\), since they are coprime there. In the fixed Eisenstein field, the number of possible classes of each element modulo \(b\)-th powers is bounded in terms of \(b\) alone. One can record exponents modulo \(b\) at the at most four omitted places and the unit class, using the Euclidean ring of Eisenstein integers. Adjoin \(b\)-th roots of representatives and a primitive \(b\)-th root of unity \(\xi\). For fixed \(R,b\) there are boundedly many fields of bounded degree. In one such field choose \(A^b=r-\zeta,\ B^b=r-\zeta^2\). The algebraic integers \(D_i=A-\xi^i B\) have fixed product \(\zeta^2-\zeta\), hence are units outside 3. Three different forms \(D_0,D_1,D_2\) have a linear relation with nonzero coefficients from the root differences. Divide by the third term to get a two-variable unit equation, including the coefficients as two further generators. The rank is bounded solely in terms of \(b\). [Beukers–Schlickewei, Theorem 1.1](https://webspace.science.uu.nl/~beuke106/s-units.pdf) bounds the number of ratios \(D_0/D_2\). Each determines \(A/B\), whose \(b\)-th power determines \(r\). This proves the required bound. It would fail as a proof for \(b=2\) because the third form is missing.

Otherwise only \(R\) supplies \(p\), so \(a+2\) is bounded in terms of \(p\). Given \(d\) choose this length and compute the entire packet of \(R\). It supplies the full exponent at \(p\) and the name of the other prime at \(t+2\), since if it were supported only at \(p\) the other packet would have to be a square. The square exception at 3 is absent. The exponent at the known second prime is unique by the fixed-base squareclass lemma (local archive) since \(a_{t+3}\) is a square. Thus \(a_{t+2}\) is recovered up to a bounded list. This finishes the count. The two cases allow sharing of both recipients and always use the full receiving exponents.

## 4. Calibration under the extra hypothesis NL

Assume just the finiteness hypothesis in ISOLATION §5 (local archive). Every visit to each fixed prime is then eventually quadratic. For a fixed finite set, adjacent visits disappear by isolation, and visits two dates apart cost \(o(L_T)=o(T)\) by §3. Deleting those starts leaves separation at least three. The least possible recurrent prime is 11, so the same gain calculation gives
\[
               \limsup_{T\to\infty}a_T^{1/T}\le (11/10)^{1/3}.
\]
If in addition (3) converges for **each** fixed \(q\) with \(q-1\) having a prime factor at least five, then no fixed prime has positive upper frequency. The finite-cutoff argument gives \(L_T/T\to0\) and hence \(a_T^{1/T}\to1\). Both extra assumptions and the existence of the tail must be kept explicit. This is not a construction or an unconditional disproof. Assuming the stronger abc input in cp206 (local archive) would exclude the tail itself.

Even a full proof that all such tails have zero log slope would leave their existence open. Conversely any actual fixed seed with that tail would settle the negative polarity by bounded width alone. The unrestricted positive target needs the root to tend to infinity for each fixed start. These results concern a particular possible obstruction.
