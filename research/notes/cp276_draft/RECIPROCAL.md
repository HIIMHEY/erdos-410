# Cp276. Reciprocal mass pays for regular two-step rows at arbitrary prime span

Solo solver paper result. Independent review pending. This uses the two-step incidence of [cp269](../cp269/TWO_STEP.md), the reciprocal tilt underlying [cp271](../cp271/TILT.md) and [cp274](../cp274/TEMPLATE_FREE_MECHANISMS.md), and the arithmetic tests of [cp243](../cp243/MOD5.md). The consequence in §4 removes the uncontrolled eight-to-nine charge in [cp270](../cp270/DISPERSION.md). The main estimate has no span restriction.

## 1. Statement

Use a chain of full high-to-low-to-high transfers of the inclusive divisor sum, on one temporal parity. High primes have exponent 4, low primes exponent 2. Each nonempty high set at position \(i\) sends all its factors to the low set, and these send all theirs to the next high set. Every receiving column is full from the indicated suppliers. Require all primes above 5, high primes \(1\bmod3\) and different from \(1\bmod5\), low primes \(2\bmod3\) and \(1\bmod5\). These conditions hold on the interior chains of a clean \(\{2,4\}\) segment by the order test in cp269 §2. In order to have both incoming and outgoing tests one may omit the first and last dates.

Write \(G(h)=1+h+\cdots+h^4,\ F(q)=1+q+q^2,\ n_q=\Omega(F(q))\). For each copy of a low prime \(q\) in \(G(h)\) include the entire list of endpoints \(r\) in \(F(q)\), with all multiplicities. Write \(c_h\) for the length of the resulting list. Put
\[
 Z_i=\sum_{h\ {\rm at}\ i}h^{-1},\quad
 D_i=Z_i^{-1}\sum_{h:c_h<8}h^{-1},\quad
 C_i=Z_i^{-1}\sum_{h:c_h<8}h^{-1}\log h,\qquad
 M_i=\sum_h\log h .
\]
For \(m\) such steps and \(B_i\) high primes at position \(i\),
\[
                m\ll 1+M_m+\sum_{i<m} C_i,\qquad
                C_i\le M_i/B_i.                                    \tag{1}
\]
All constants are absolute. In particular the count-eight to count-nine transfers cost nothing extra. Prime packets and changes of width are allowed. More precisely there are absolute \(\epsilon,\gamma>0\) such that whenever \(D_i\le\epsilon\) and \(8(M_{i+1}-M_i)\le\epsilon\),
\[
                          Z_{i+1}\ge (1+\gamma)Z_i .                 \tag{2}
\]
Thus the exceptional rows are localized by their share of a specified measure, even if they are a vanishing fraction by number. This conclusion does not require concentration on exact minimizers.

## 2. Equality in the two-step comparison

Drop the index \(i\) and use primes on sums for the next high date. Every endpoint appears eight times. With \(g_e(p)=\log(U_e(p)/p^e)\) for \(U_e(p)=1+\dots+p^e\), put
\[
       \eta_h=2g_4(h)+\sum_{q\mid G(h)} v_q(G(h))g_2(q),\qquad
       \eta=\sum_h\eta_h=8(M'-M).
\]
The row satisfies \(\sum_{r\ {\rm in}\ h}\log r=8\log h+\eta_h\). All terms are positive. For the mean endpoint reciprocal relative to its source define
\[
       J_h=\frac{h}{8}\sum_{r\ {\rm in}\ h}\frac1r
           \ \ge\ \frac{c_h}{8}\exp\big((1-8/c_h)\log h-\eta_h/c_h\big).
                                                                    \tag{3}
\]
The identity \(Z'/Z=\sum_h J_h/(hZ)\) is exact. For \(c_h=8\), putting \(d_{hr}=\log(h/r)\) gives
\[
 J_h=1-\eta_h/8+\tfrac18\sum_{r\ {\rm in}\ h}(e^{d_{hr}}-1-d_{hr}).
\]

Suppose (2) fails for every choice of constants. Take a sequence with \(\eta,D\to0,\ Z'/Z\le1+o(1)\). All source and intermediate primes tend uniformly to infinity by the gains. Rows above eight have \(J_h\ge(9/8)e^{-\eta}\), eights have \(J_h\ge 1-\eta/8\), deficits have nonnegative contributions. It follows that \(Z'/Z\to1\), that rows other than eights have total source reciprocal \(o(Z)\), and that their endpoint reciprocals also sum to \(o(Z)\), counting each occurrence. Indeed eights alone already contribute \(1-o(1)\) to the ratio once the surplus source mass is negligible. The weighted sum of the nonnegative remainders in the last display divided by \(Z\) tends to zero.

Consequently, after discarding rows of total source and endpoint reciprocal \(o(Z)\), each remaining high row has eight endpoints, all satisfying \(r/h=1+o(1)\) uniformly. For each fixed positive tolerance the strictly positive minimum of the remainder away from zero bounds the source loss, and the displayed identity bounds the endpoint loss. Choose tolerances tending to zero sufficiently slowly. Call these rows regular.

Declare a low prime good if both its incoming copies come from regular rows. Every nongood low prime has at least one copy whose entire endpoint list is discarded. Its other copy has the very same list, so **all** endpoint occurrences of nongood primes cost \(o(Z)\). Removing the regular high rows containing any such prime costs another \(o(Z)\) in both measures, since every endpoint in a regular row has reciprocal \((1+o(1))/h\) and there are eight of them. Call the remaining high rows retained. The definition of good still refers to the original regular rows.

## 3. Arithmetic obstruction to equality

For each good \(q\) all its endpoints are \((1+o(1))h\) for either supplying \(h\). In particular \(n_q\le8\). In fact \(n_q\le3\). Otherwise both suppliers obey \(h\le(1+o(1))\sqrt q\) by the product \(F(q)\). They must be distinct. Sending twice forces \(2n_q\le8\), hence \(n_q=4\) and the entire \(G(h)\) would be \(q^2\), whereas its number of factors is odd by reduction modulo 3. For distinct suppliers \(h,z\), the six odd integers \(1,h,z,h^2,hz,z^2\) are distinct by unique factorization, are below \(2q\) and have fifth power one modulo \(q\). Their residues are distinct by parity, contradicting the degree-five root bound. This is the [cp243 powers test](../cp243/POWERS.md).

Call a good low row small if \(n_q=1\) or 2. At most one small row can supply any given endpoint \(r\), counted with multiplicity. A singleton has \(r=F(q)\equiv3\bmod5\) and is unique by strict monotonicity. A double has distinct endpoints since \(q^2<F(q)<(q+1)^2\), with residues 2 and 4 in some order by the product modulo 5. In a good double \(q/r\to1\) uniformly since the two endpoints are comparable with ratio tending to one. Two distinct such suppliers are in an interval of length less than \(r\), so represent different roots of \(F\) modulo \(r\). Their sum plus one is then an odd multiple of \(r\) asymptotic to \(2r\), impossible.

In every retained row the list of \(n_q\)'s has odd length, entries at most three and sum eight. The total \(s_h\) of entries from small rows is at least two, with equality only for \((2,3,3)\) up to order. Indeed at most two triples occur, and if there are two, the remaining sum two must use an odd number of entries. By the capacity just proved,
\[
        (1-o(1))\sum_{h\ {\rm retained}}s_h/h
            \le 2\sum_{r\ {\rm hit\ by\ a\ good\ small\ row}}1/r
            \le 2 Z'=(2+o(1))Z .
\]
Each small low row occurs twice, which accounts for the factor two. The retained rows have reciprocal sum \((1-o(1))Z\). Thus all but \(o(Z)\) source reciprocal has pattern \((2,3,3)\), and all but \(o(Z)\) target reciprocal is hit by a good small row. The singleton endpoint mass is \(o(Z)\) since none of the dominant rows uses one and their complement has endpoint mass \(o(Z)\). Hence good doubles cover all but \(o(Z)\) of the target reciprocal, and residues 2 and 4 each have mass \((1/2+o(1))Z\) by pairing their endpoints. Residue 3 has mass \(o(Z)\).

Every triple that supplies residue 4 also supplies residue 3, since three factors from \(\{2,4\}\) with product 3 modulo 5 must all be 2. Among good triples all three reciprocals are asymptotically equal, so their total supply to residue 4 is \(o(Z)\) by full column counts at residue 3. Nongood rows cost \(o(Z)\). A good double supplies at most one of the four copies needed at each residue-4 endpoint. This contradicts the positive limiting mass of that class. This proves (2), including when the relevant reciprocal mass occupies very few vertices.

## 4. Summation and the cp270 application

On every step Jensen's inequality applied to \(\log J_h\) in (3) gives
\[
     \log(Z'/Z)\ge -\eta- (\log 8)D - 7C .
\]
For \(c_h\ge8\) only the gain term is needed. For deficits use \(c_h\ge1\). Since \(C\ge D\log2\), (2) now gives absolute \(a,b>0\) such that
\[
                       \log(Z'/Z)\ge a-b(\eta+C).
\]
Indeed outside the hypotheses of (2), \(\eta+C\) is bounded below by a fixed positive number. Summing, use \(Z_m\le B_m\le M_m/\log2\), \(Z_0\ge e^{-M_0/B_0}\), and the gain identity. This gives (1). The last inequality in (1) follows from opposite ordering of \(1/h\) and \(\log h\) by summing their pairwise difference products.

**Corollary.** For every fixed \(8/5<\beta<29/18\), any actual interval \(a_0,\ldots,a_N\) with all exponents in \(\{2,4\}\) and primes in \([P,P^\beta]\) for sufficiently large \(P=P(\text{interval})\) satisfies
\[
                             N\ll_\beta 1+\log a_N .
\]
Take either nonempty interior parity chain and count consecutive two-step rows from tagged dates to tagged dates as in cp270. At least one such chain spans the interval up to a bounded endpoint loss, because each nonempty group propagates between these interior dates. By [cp270 §2 (3)](../cp270/DISPERSION.md), paper checked in [cp272](../cp272/AUDIT_CP269_271.md), the number of steps with any deficit is at most \(9B_{\max}\). Briefly, each seven has two double branches whose endpoints are both nines. At least as many distinct marked doubles as sevens occur by the full low exponent two. Their larger endpoints inject into nines and miss the smallest nine when nonempty. Thus \(E_i=\#9_{i+1}-\#7_i\ge{\bf1}_{\#7_i>0}\), and the exact count \(8(B_{i+1}-B_i)=\#9_i-\#7_i\) telescopes. Each such date costs at most \(\beta\log P\) in (1), and \(4 B_{\max}\log P\le \log a_N\). This proves the corollary without a bound on the number of copies from eights to nines. A missing tag at each end costs only a bounded number of dates.

The estimate is also span-free for arbitrary clean chains with \(\sum C_i=O(1+L_N)\), in particular for those with no deficits. At the full span \(5/3\) the [cp270 control](../cp270/CONTROL.md) has recurring deficits at the smallest high weight, for which \(C_i\) can be large. The [cp246 model](../cp246/MODEL_M5_BARRIER.md) has the same issue. Both illustrate why the unknown term in (1) cannot simply be erased by a count argument. Extending the estimate to changing scales with persistent deficits, and to general exponents, remains open. No unrestricted exponential or root-limit conclusion follows.
