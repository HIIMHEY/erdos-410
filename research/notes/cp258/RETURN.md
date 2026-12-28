# Cp258. A hyperplane at infinity forces matching rows in the transfer product

Solo paper proof. This uses [cp257](../cp257/STATIONARY_ERRORS.md) for the sampling setup and [CYCLOTOMIC_GROWTH](CYCLOTOMIC_GROWTH.md) for the application in Section 5. The key test for matching rows uses the actual packet equations as functions on a real open set. No estimate for the degree of a long history field is needed.

## 1. Setting

Sample a stationary equality law from actual intervals of vanishing mean log gain as in cp257. Restrict to a connected component with finite shapes at every date and strictly positive limiting log masses \(s_{ti}\), normalized to sum to one on the component. The labels at each fixed date go to infinity simultaneously in the actual realizations. Here \(w_t\) denotes the width and \(h\) the common transcendence degree of the single-date tuples. Retain the full shape, leading fractions and equation bits of cp257, recording also the cyclotomic orientations at every fixed index. These are discrete and finite on each fixed pair of shapes. The ordered labels are \(p_{ti}\) and the full exponents \(e_{ti}\). Use the matrices
\[
 F_{t,ij}=m_{tij}/e_{t+1,j},\qquad
 A[t,u]=E_t^{-1}F_t\cdots F_{u-1} E_u,\qquad E_t=\operatorname{diag}(e_{ti}).
\]
Thus \(A[t,t+1]_{ij}=m_{tij}/e_{ti}\). Each earlier tuple is integral over the next, so every finite joint window has dimension \(h\), and its projection to each single-date locus is dominant. Indeed the actual realizations make the equality ideal prime, the inclusion of the single-date coordinate ring is injective, and the full window is integral over the last date. A countable family of tests suffices, including any needed algebraic coefficients by expansion in a rational basis at rational samples.

Call a single date eligible here if \(w_t=h+1\) and on the realizations we have an exact relation
\[
                  \sum_{i\in I} f_i(1/p_{ti})=0, \qquad
                  f_i(0)=0,\quad f_i'(0)=c_i\ne0,                  \tag{11}
\]
where \(|I|\ge3\). We use a countable fixed list of real analytic germs with algebraic coefficients arising from arguments of rational functions as specified below. We require that near the reciprocal origin (11) defines a smooth real hypersurface given also by a polynomial equation with real algebraic coefficients and nonzero differential there. The equation, cleared of denominators, must hold in the equality type. For the cyclotomic application an imaginary part of a product gives the polynomial. One could also use a countable list of separated polynomial equations directly.

**Theorem 4.** Almost surely, at every eligible date \(t\), there exist a later finite date \(u\) and two different members \(i,j\) of its source set \(I\) such that
\[
                      A[t,u]_{i,*}=A[t,u]_{j,*}.                   \tag{12}
\]
In particular all histories for which every one-step transfer has full row rank exclude these dates. One may apply this to each eligible relation separately. Equality in (12) concerns the entire rational rows, and persists on extension of the product.

## 2. Backward convergence without a rate

Put \(P[t,u]=F_t\cdots F_{u-1}\), including identity when \(t=u\), and \(D_t=\operatorname{diag}(s_{ti})\). For \(u\to+\infty\),
\[
                   P[t,u]D_u P[t,u]^T\longrightarrow s_t s_t^T.    \tag{13}
\]
In fact the left side is decreasing in the positive semidefinite order because \(F_uD_{u+1}F_u^T\le D_u\) by Jensen with the column probabilities and \(F_us_{u+1}=s_u\). Its limit \(C_t\) is stationary and satisfies \(C_t=F_t C_{t+1}F_t^T\). The norm \(\|x\|_t^2=\sum_i x_i^2/s_{ti}\) contracts under \(F_t\) by Jensen, as in cp257. Applying it to the columns of a square root of \(C_{t+1}\) gives
\[
                {\rm tr}(D_t^{-1}C_t)\le {\rm tr}(D_{t+1}^{-1}C_{t+1}).
\]
Stationarity gives equality, without a moment assumption, at every date almost surely.

Fix any finite time interval ending at \(b\). Start with a matrix factor \(Z_b Z_b^T=C_b\) and put \(Z_j=F_jZ_{j+1}\) backwards on that interval. Thus \(Z_j Z_j^T=C_j\). Equality for every column in Jensen shows that the row vectors \((Z_j)_{i,*}/s_{ji}\) agree across each edge in the interval. For the finitely many labels at \(t\), take a finite interval containing paths connecting them in the full two-sided graph. Hence \(C_t\) is a scalar multiple of \(s_t s_t^T\). Its entries sum to one, proving (13).

Consequently each column of \(P[t,u]\) tends to \(s_t\) along any sequence of \(u\)'s with the least entry of \(s_u\) bounded below. Indeed subtract \(s_t s_t^T\) in (13) to get the weighted covariance of the columns. For an eligible date we have arbitrarily late such returns to the same width, exponent list and relation, by recurrence. To check this last assertion, partition into countably many tests, including \(\min_i s_{ti}\ge 1/m\) for positive integers \(m\). A stationary event of visits cannot have a finite last visit with positive probability, by translating that last visit. Apply this to every test and time. This argument is not a recurrence bound on actual words.

## 3. Pullback through a fixed return

Fix one such return \(u\). In terminal reciprocal variables \(y_j=1/p_{uj}\), make the analytic change \(z_j=f_j(y_j)/c_j\) on the support and \(z_j=y_j\) otherwise. This change has derivative the identity at zero. At the terminal date the equation is now the hyperplane
\[
                            \sum_{j\in I} c_j z_j=0.
\]
There are both signs since the samples are positive. The part in a sufficiently small positive open cube is nonempty and connected.

Solve the ordinary rows of the entire window backwards using the strictly increasing positive branch of \(U_e\). This is possible analytically on that cube, making the cube small enough for the **fixed window**. Every earlier prime tends uniformly to infinity as the cube shrinks, by finite induction and nonempty rows. The pulled back initial equation (11) holds identically on the positive hyperplane patch. We justify why the integral samples suffice for this assertion.

The joint locus over the rationals has a dense set of the realizing rational tuples, in the sense that after any fixed finite truncation the tail is still Zariski dense. Use finite generation of its prime ideal and eventual failure of each false test. There are arbitrarily late smooth real samples. Indeed the singular locus is a proper algebraic subset in characteristic zero, and the samples eventually avoid it. Equivalently one can use a nonvanishing Jacobian minor over the rationals. At such a sample the joint locus is a smooth manifold of dimension \(h=w_u-1\). Its tangent projects injectively to the terminal tuple, because differentiating the ordinary rows backwards determines all earlier differentials, with \(U_e'(p)>0\). Its image lies in the smooth terminal patch of the same dimension. The inverse function theorem therefore supplies a relatively open subset of that patch on which the initial relation holds for the positive inverse. Real analytic continuation on the connected patch gives the assertion. This does not require all sheets of the algebraic correspondence to be real.

Now let \(z_j=\tau v_j\) with \(\tau\downarrow0\), where \(v\) varies over the strictly positive part of the hyperplane. Then \(y_j\sim\tau v_j\). As \(U_e(x)\sim x^e\), the leading term of the reciprocal of the initial label \(i\) is
\[
                 \tau^{a_i} v^{A_i},\qquad
            A_i=A[t,u]_{i,*},\quad a_i=\sum_j A_{ij}>0.
\]
Here \(v^{A_i}=\prod_j v_j^{A_{ij}}\). All leading constants are one on this branch. Taking the first order in (11), with \(a=\min_{i\in I}a_i\), gives the identity
\[
                        \sum_{i\in I:\,a_i=a} c_i v^{A_i}=0.       \tag{14}
\]

### Separation of the fractional monomials

On the complex hyperplane the restricted coordinate functions are nonzero linear forms with pairwise distinct zero hyperplanes, since at least three coefficients occur in its equation. In a relation among rational powers \(v^b\) holding on a real positive open subset, the sum of the terms in each class \(b\bmod\mathbb Z^{w_u}\) vanishes separately. Indeed the identity extends to holomorphic germs using branches at a positive point. For each \(j\) a loop around a generic point of the divisor \(v_j=0\), avoiding all the other divisors, multiplies the corresponding term by \(\exp(2\pi i b_j)\). Join this small loop to the starting point by a path in the complement, which is path connected by taking paths in complex lines minus finitely many points. Continuing the identity around the loops and averaging their powers against the characters, with a common denominator of the finitely many exponents, proves the assertion.

By (13), along the returns the rows \(A_i\) approach \((s_{ti}/e_{ti})(e_{uj})_j\), with a fixed terminal exponent list. If two row sums agree, the row differences then have sup norm less than one for all sufficiently late returns. Indeed pairs with unequal limiting sums eventually cannot agree, and there are finitely many pairs. Hence any equal-sum rows congruent modulo the integer lattice are identical. In (14) every \(c_i\) is nonzero. There must be two identical rows. This proves Theorem 4. More precisely, among the minimizers each group of identical rows has coefficient sum zero. An equality of two rows cannot be discarded by passing to a later return.

This reasoning also works when a different polynomial identity holds at the initial date. Write it as a polynomial in reciprocal coordinates after clearing a monomial. Among its distinct exponent rows \(b\) with least sum of \(bA[t,u]\), at least two have identical \(bA[t,u]\). The proof is the same finite-pair argument. It is the **terminal** hypersurface that must allow the variations above.

## 4. A prime index gives a smooth equation

For any fixed odd prime \(\ell\), let \(S_\ell\) be the signed ideal matrix of Section 1 of [ANGLE_SUMS](ANGLE_SUMS.md) for all eligible \(\Phi_\ell(p_i)\) at a date in the component. In the realizations all input and output primes tend to infinity. There are no issues at the ramified prime on these fixed windows.

Suppose there is a nonzero integral left relation \(b=(b_{ia})\) on \(S_\ell\). In the notation of the first note, \(\prod R_{p_i,a}^{b_{ia}}\) is a unit with all absolute values one, hence a root of unity. It tends to one and is therefore one eventually. Put
\[
       f_i(y)=\frac1{2i_{\mathbb C}}\sum_a b_{ia}
          \log\frac{1-\zeta_\ell^a y}{1-\zeta_\ell^{-a} y},
          \qquad i_{\mathbb C}=\sqrt{-1}.
\]
Use the analytic logarithm vanishing at zero. The sum of the \(f_i\) vanishes on all late samples, since it tends to zero and its exponential after multiplication by \(2i_{\mathbb C}\) is one. For every nonzero coefficient block \(b_i\), the derivative \(c_i\) at zero is nonzero. Indeed the \(\ell-1\) powers \(\zeta_\ell,\ldots,\zeta_\ell^{\ell-1}\) are rationally independent, by the minimal polynomial. The imaginary part of the product of the numerator factors, using the conjugate numerator for negative powers, is a real polynomial in the reciprocals with algebraic coefficients. Its zero set near zero is exactly the angle equation, with differential \(\sum c_i dy_i\). The equation is a true test by expansion in a rational basis.

There must be at least three distinct source labels in the support. One label is impossible by the derivative. For two labels \(P,Q\), the first terms force \(Q/P\) to tend to \(C=-c_Q/c_P>0\). The same product identity holds at every complex embedding. The ratio of the two derivatives is in \(\mathbb Q(\zeta_\ell)\), and its conjugates all give the same limit. Hence \(C\) is rational and independence of the primitive powers gives \(b_Q=-C b_P\). In particular \(f_Q=-C f_P\) identically. Write \(f_P(y)=c y+a y^2+O(y^3)\). Analytic inversion at zero in \(f_P(1/P)=C f_P(1/Q)\) gives \(Q=CP+B+O(1/P)\) for a fixed real \(B\). Because \(Q-CP\) lies in a fixed discrete lattice, \(Q=CP+B\) exactly eventually.

The identity in \(P\) now holds analytically near infinity by accumulation in the reciprocal variable. Differentiate it. The rational differential of \(f_P(1/P)\) has a nonempty finite pole set consisting of the conjugate pairs \(\zeta_\ell^{\pm a}\) with \(b_{Pa}\ne0\). The affine map \(P\mapsto CP+B\) must permute this set. A positive real affine map permuting a finite set with at least two points has slope one and translation zero, by taking a finite iterate. This contradicts distinctness of the two source primes. This two-label argument uses no codimension bound.

Therefore, whenever \(w_t=h+1\), every such left relation forces a later coincidence (12) among its source labels. When \(w_t=h\), no left relation can exist, by algebraic independence. These assertions concern fixed finite shapes in the stationary law. They do not give a height cutoff uniform over arbitrary relations or matrices.

## 5. Application to changing exponent lists

Assume, on the stationary component under consideration, that at all dates

* the width is a fixed finite \(w\) and each ordinary transfer matrix is nonsingular,
* every \(e_i+1\) is prime, and all suppliers of a given recipient have the same value of \(e_i+1\).

Then almost surely \(h\le w-2\). The same conclusion holds replacing nonsingularity by the absence of equal rows in every \(A[t,u]\). This is an unconditional structural exclusion at arbitrary fixed width. The exponents need not be chosen from a prescribed bounded palette.

Indeed if \(h\ge w-1\), Section 4 and Theorem 4 give full row rank for every \(S_\ell\) at every date. For index \(\ell\) with \(r\) sources and \(s\) recipients, this matrix has \(r(\ell-1)/2\) rows and \(s(\ell-1)/2\) columns, since every recipient splits completely for this index. Thus \(r\le s\). As the recipient sets are disjoint and exhaust the next tuple, equality holds for all indices. Each \(S_\ell\) is now square and invertible. Consequently (1) of the first note holds for every recipient after clearing denominators. At any fixed step all bounds on \(d,k,B\) are finite on the path, and all primes of both dates go to infinity. The last stationary argument of Section 4 of the first note gives a contradiction. The event used here is invariant, so recurrence and (13) continue to apply on it.

For two distinct odd prime values of \(e_i+1\) allowed throughout, the supplier condition is automatic. A prime supplied at index \(\ell\) is one modulo \(\ell\), so receiving exponent \(\ell-1\) would force \(\ell\) at the following date. For three or more values it is a real restriction. Without the no-coincidence condition the argument gives the following necessary alternative for \(h\ge w-1\) and the same prime and supplier hypotheses. Some angular relation must occur, \(h=w-1\), and two of its supporting source rows must coincide after finitely many steps. In particular a singular ordinary matrix must occur. All these claims are about the specified components of the stationary limit.

## 6. Controls and missing steps

The fractional separation in Section 3 fails on \(v_1=v_2\), where the restrictions of the first two coordinate forms have the same zero hyperplane. Section 4 excludes this loss of support for the actual prime-index angle identities. A cone of higher codimension may also identify coordinates. In a formal system, the averaging matrix with all entries \(1/w\) identifies every row immediately, and the coefficient sum can vanish in (14). The leading calculation cannot tell whether differences reappear in the next terms of the inverse branches. The proof has not replaced a product rank by a product of exact differential ranks.

The purely leading switching example in [cp257 Section 3](../cp257/UNATTAINED.md) has all prime lengths, invertible ordinary matrices and a single supplier index at each step. It cannot arise on a stationary component of actual samples with its specified positive masses by Section 5. The argument is independent of whether a least prime fraction is attained. At the other extreme [cp256](../cp256/THREE_CYCLES.md) has varying widths and many potential equations, outside Section 5. The general bottlenecks are angular loci of higher codimension, products with coinciding rows, mixed indices, and the possible escape of every finite shape. Neither growth target is established for general orbits.
