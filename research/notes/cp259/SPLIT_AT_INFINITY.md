# Cp259. Split packets preclude a simple linear family of leading coefficients

Solo paper result, pending independent review. This uses the ordinary factor in [cp243 POWERS](../cp243/POWERS.md), the split and counts of [cp255](../cp255/SPLIT_RANK.md) and the [cp256 correction](../cp256/COUNT_CORRECTION.md). Five consecutive dates of the clean exponent pattern suffice at each application.

## 1. A test on a single date

Work on a finite-shape stationary equality law of vanishing mean log gain. Suppose on dates \(t-1,t,t+1,t+2\) all exponents are two or four. All prime labels at fixed offsets go to infinity in simultaneous samples. Write \(A_t,B_t\) for the numbers of quadratic and quartic sources. A quartic row at \(t-1\) with prime output \(q=G(p)\), \(G(X)=1+X+\cdots+X^4\), marks its quadratic recipient at \(t\). Write \(V_{t-1}\) for the number of marks. All marks are different by strict increase, and the other arriving copy is retained. Write \(F(X)=X^2+X+1\).

Use the usual order restrictions. Each source sends to the opposite exponent whenever the following output of the recipient avoids 3 and 5. To see that all quartics at \(t-1\) are one modulo three we additionally need the incoming date \(t-2\) clean, or the residue condition itself. In the application below all dates are clean. All quadratic recipients are two modulo three. Thus a quartic at \(t-1\) gives an odd number of copies, since \(G(1)\equiv2\bmod3\), and
\[
       R_t:=A_t+V_{t-1}\ge 3B_{t-1}/2,\qquad
       4B_{t+1}\ge R_t.                                             \tag{1}
\]
Here the last count splits the row at a marked \(q\) into
\(F(p-1)\) and \(F(G(p))/F(p-1)\), both integral and greater than one. Their full valuations can be recorded in the stationary sample. The first inequality counts \(2A_t\ge V_{t-1}+3(B_{t-1}-V_{t-1})\).

Take the locus in the quadratic coordinates \(q_i\) at \(t\) with marked predecessor coordinates \(p_i\) adjoined. Suppose it admits the following family on its large positive branch. For all \(v\) in a relatively open positive patch of a linear space \(H\subset\mathbb R^{A_t}\), one has arcs with
\[
                 1/q_i=\tau v_i(1+o(1)),\qquad \tau\downarrow0,      \tag{2}
\]
satisfying all multiplicative identities among the split factors from the equality type, with \(q_i=G(p_i)\) on the positive branch at marks. Assume all restricted coordinate forms are nonzero and pairwise nonproportional. Then
\[
                             R_t\le B_{t+1}.                          \tag{3}
\]
An empty quadratic list is harmless. In particular the property follows from the linear angular descriptions in [SEVERAL_ANGLES](SEVERAL_ANGLES.md) when the marked positive branches obey the split identities on that patch. For the latter, the joint locus projects locally onto the patch by equal dimension and the positive derivative of \(G\) on the samples. The identities then extend by analyticity on a sufficiently small connected positive patch. Projection of the full linear space to the quadratic coordinates preserves independence of each pair of their forms.

To prove (3), a rational row dependence in the ordinary split incidence into the \(B_{t+1}\) recipients, after clearing denominators and changing basis, gives an identity
\[
                \prod_i F(q_i)^{a_i}
                     \prod_{i\ \mathrm{marked}} F(p_i-1)^{b_i}=1
\]
with integers not all zero. At infinity \(\log F(q)=2\log q+o(1)\), and
\[
             \log F(p-1)-\tfrac12\log F(G(p))
                          =-2/p+O(1/p^2).
\]
Indeed \(\log(p^2-p+1)=2\log p-1/p+O(1/p^2)\) and \(\log G(p)=4\log p+1/p+O(1/p^2)\). The leading log and then the constant term of the identity on (2) force
\(\sum_i(2a_i+b_i/2)\log v_i=0\), with \(b_i=0\) off the marks. Distinct linear factors force every coefficient zero. For a single coordinate one can use variation in its scale. Now divide the residual identity by \(\tau^{1/4}\) and take the limit, obtaining \(\sum b_i v_i^{1/4}=0\). A loop around each of the separate coordinate divisors forces each \(b_i=0\) (or use the one-term case). This contradicts the row dependence. No convergence rate in (2) is needed.

## 2. Frequency

On the invariant event that all dates have finite shapes and all exponents are two or four, assume the conditional law has positive probability. Let \(P_t=R_t+49B_t/40\). At dates satisfying (3) one has \(P_{t+1}\ge (6/5) P_t\), since \(R_{t+1}\ge 3B_t/2\) and \(49/40>6/5\). At other dates (1) still gives \(P_{t+1}\ge(49/160)P_t\). Stationarity yields
\[
       \Pr(R_t>B_{t+1})\ \ge\
       \frac{\log(6/5)}{\log(6/5)+\log(160/49)} .
\]
For justification truncate \(\log P\) from above at \(m\) and take the expectation of the increment. It is zero, and the increments are bounded below by \(\log(49/160)\). Fatou gives expectation at most zero for the untruncated increment, sufficient for the bound. No integrability of width is imposed. The same bound holds on every invariant restriction of positive probability.

Consequently a positive frequency of dates must fail the arc test, even allowing arbitrary smooth higher-order corrections in the reciprocal coordinates. In particular full dimension or a complete description by the indicated separate linear angles at every date is impossible. Failure of the test could come from a nonlinear limiting set, different scales, or coincident leading coordinates. The result does not exclude those cases or assert that actual primes can vary freely along arcs. In (1) the extra incoming residue condition matters for isolated windows. For long clean intervals it changes the number of excluded boundary dates by a constant.
