# Cp259. An invertible word cannot return a single angle hypersurface

Solo paper proof for the inclusive divisor sum, pending independent review. This continues [cp258 RETURN](../cp258/RETURN.md) and [TWO_EQUATIONS](../cp258/TWO_EQUATIONS.md). The main change is that the proof works on one finite word, with no mixing, recurrence time, lower bound on log shares, or connectivity. It also works in a larger ambient locus when the displayed angle hypersurface is a full projection and only those variables are used in the backward computation.

## 1. Statement

Let \(w\) be fixed, \(u>0\), and consider a full word of transfers on dates \(0,\ldots,u\), all widths \(w\), with positive even exponents \(e_{ti}\). Write \(E_t=\operatorname{diag}(e_{ti})\). Let \(M_t=(m_{tij})\) be invertible nonnegative integral matrices with column sums \(e_{t+1,j}\). The equations are
\[
 U_{e_{ti}}(p_{ti})=\prod_j p_{t+1,j}^{m_{tij}},\qquad
 U_e(x)=1+x+\cdots+x^e .
\]
Assume \(E_0=E_u\). Let \(f\) be a real analytic germ vanishing at zero with \(f'(0)\ne0\), for which \(\exp(i_{\mathbb C} c f(y))\) is a nonconstant rational function of \(y\) for some nonzero real \(c\). Here \(i_{\mathbb C}^2=-1\). Fix at least three indices \(I\) and nonzero integers \(b_i\) of both signs.

**Theorem.** On the positive branch near simultaneous infinity, the terminal equation
\[
                       \sum_{j\in I} b_j f(1/p_{uj})=0               \tag{1}
\]
cannot imply the same equation at date zero on a relatively open subset of the terminal hypersurface in a sufficiently small reciprocal box. In particular this word cannot be realized in a stationary equality type with dimension \(w-1\) and this equation at both ends. All bounds defining the box can depend on the fixed word.

For the last assertion use the smooth sample argument of cp258 RETURN §3. For clarity, at a late smooth sample the locus of the entire word has dimension \(w-1\) by integrality over the terminal tuple. Its tangent projects injectively onto the terminal tangent, since \(U'_e(p)>0\). The exact rational function identity at date zero holds on the joint locus by clearing denominators and, for the cyclotomic application, expanding algebraic coefficients over a rational basis on rational samples. Near infinity the analytic angle sum tends to zero, so the identity gives zero on the chosen branch. For this consequence use an algebraic equation recorded in the equality type, as in cp258. This produces the required open subset. The analytic theorem itself needs no samples.

## 2. All labels in the relation must have private paths

Make the terminal change \(z_j=f(1/p_{uj})/f'(0)\) on the support and \(z_j=1/p_{uj}\) elsewhere. These variables are asymptotic to the reciprocals. In a sufficiently small positive cube (1) defines the connected hyperplane patch \(\sum_{j\in I} b_j z_j=0\). The positive inverse equations are real analytic there, since for a fixed word all the earlier labels become uniformly large as the cube shrinks. The asserted initial identity would extend to this patch by analytic continuation.

Set
\[
              A=(E_0^{-1}M_0)(E_1^{-1}M_1)\cdots(E_{u-1}^{-1}M_{u-1}),
              \qquad e_0^T A=e_u^T
\]
with \(e_t\) the column of exponents. On \(z=\tau v\) with \(v>0,\ \sum b_jv_j=0\), the first reciprocal on row \(i\) is asymptotic to \(\tau^{a_i}v^{A_i}\), where \(A_i\) is the row and \(a_i\) its sum. This follows at each step from monicity. For \(J\subseteq I\) the minimizers of \(a_i\) on \(I\), it follows that
\[
                    \sum_{i\in J} b_i v^{A_i}=0 .                    \tag{2}
\]
Here and below \(b_j=0\) off \(I\) in hyperplane equations.

Any nonempty subsum vanishing identically in (2) uses at least \(|I|\) terms. Indeed for its index set \(D\) log differentiation along the hyperplane gives
\[
               \sum_{i\in D} b_i v^{A_i} A_i
                    =\lambda(v)(b_j v_j)_j .
\]
The left side cannot vanish by row independence. Its coefficients sum to zero. The right hand directions as \(v\) varies span the space of rows supported on \(I\) with sum zero, of dimension \(|I|-1\). The span of the differences of the \(|D|\) rows therefore has dimension at least \(|I|-1\). This proves \(D=J=I\) and also that the row differences are supported on \(I\).

By the fractional monomial separation of cp258 RETURN §3, (2) separates into subsums with exponents congruent modulo \(\mathbb Z^w\). Indeed complex loops around the coordinate divisors in the hyperplane act by the respective root of unity characters. The divisors are distinct since the support has at least three entries. Averaging over the finitely many powers of the characters separates the classes. The preceding paragraph therefore makes all these row differences integral.

Subtract from the rows on \(I\) their common vector of column minima. The remainders are distinct nonnegative integer rows supported on \(I\), of equal sum at least one. Thus
\[
 \sum_{j\in I} e_{uj}\ \ge\ \sum_{i\in I}e_{0i}\sum_{j\in I} A_{ij}
                         \ \ge\ \sum_{i\in I} e_{0i}.
\]
The ends agree. The restricted rows form a permutation, and no other row can contribute on those columns. A paired initial and terminal index has equal exponent by the column identity.

At any intermediate date, each label leading to a supported endpoint has just one possible initial ancestor, the one assigned to that endpoint. No two such intermediate labels can have the same ancestor, since their columns in the invertible prefix product would be proportional. Each initial label on the support therefore has exactly one path to its assigned endpoint, with one vertex on every date. Along a path each recipient gets its entire exponent from its predecessor. Extra outgoing factors from a path to the exterior are still possible at this stage.

## 3. The exterior factors cannot vary

Fix the exterior terminal variables arbitrarily in their box. All earlier exterior coordinates depend only on these variables, because an exterior vertex has no edge into a path. On the path from \(i\) to \(j\) the equations become
\[
                   U_{d_v}(P_v)=C_v P_{v+1}^{d_{v+1}},
                   \qquad d_0=d_u,\qquad C_v\ge1,
\]
where \(C_v\) is the complete product going to exterior recipients. These products are constant as the supported variables vary.

In the independent angular variables \(\theta_j=f(1/p_{uj})\), the pulled back identity expresses a sum of one-variable functions \(b_i H_i(\theta_j)\) vanishing on \(\sum b_j\theta_j=0\), with \(H_i=f(1/P_0)\). Each function is linear through zero near the one-sided origin. Indeed the gradient is proportional to the normal, any two variables can be varied independently using a third, and the derivatives of their terms divided by their respective normal coefficients must coincide. Thus each derivative is constant on an open interval and hence throughout the connected interval of analyticity. The limiting values at zero are zero. Multiplying the asymptotic equations on the path gives
\[
                  H_i(\theta)=a_i^*\theta,\qquad
                  a_i^*=\left(\prod_{v<u} C_v\right)^{-1/d_0}.
\]
This slope is rational. In fact with \(R(y)=\exp(i_{\mathbb C}cf(y))\), the algebraic function \(R(1/P_0)\) of \(y=1/P_u\) equals the germ \(R(y)^{a_i^*}\) at zero. Around a zero or pole of the nonconstant rational function \(R\) of order \(m\ne0\), continuing the power multiplies it by \(\exp(2\pi i_{\mathbb C}m a_i^*)\). An algebraic function has finitely many branches, so this multiplier has finite order. The argument works for arbitrary fixed real exterior constants.

The slope depends continuously on the exterior variables and is rational for each choice. It is therefore constant on their connected cube. If any path sent even one exterior copy, the product of its \(C_v\)'s would tend to infinity as all exterior reciprocals tend to zero. All the factors are at least one and every exterior label tends to infinity. Thus all \(C_v=1\), including the case of an empty exterior. Now the slope is one and local injectivity of \(f\) gives \(P_0=P_u\). This contradicts \(P_{v+1}^{d_{v+1}}=U_{d_v}(P_v)>P_v^{d_v}\) and \(d_0=d_u\). This proves the theorem.

## 4. Stationary application and limits

Use the stationary equality sampling of [cp257 §2](../cp257/STATIONARY_ERRORS.md), restricted to finite shapes, and a full connected component, or the whole tuple. Do not assume that log shares are positive. The algebraic dimension \(h\) is constant almost surely by integrality and stationarity. At a date of width \(h+1\) a nonzero left relation on a prime-index matrix \(S_\ell\) has the form above. Indeed cp258 TWO_EQUATIONS §2 uses only codimension one to force a single odd quadratic character. Each nonzero coefficient block is a rational multiple of the same vector, since the action on the primitive residues is regular before taking odd parts. Clearing denominators gives the common germ of cp258 RETURN §4. Its derivative is nonzero by independence of primitive powers for prime index. The two-label exclusion there uses no positivity of mass.

On the invariant event \(w_t\le h+1\) at all dates, **there can be no left relation on \(S_3\)**, even allowing mixed prime orders, arbitrary finite exponents and zero limiting log shares. Indeed a first left kernel at this or a later step preceded by square invertible transfers contradicts cp258 TWO_EQUATIONS §3. Without a left kernel the first matrix has at least \(h+1\) columns, so is square invertible. Iterate. Almost surely the same width, exponent list and relation recur, by stationarity of these countably many events. The theorem forbids this finite return. At width \(h\) algebraic independence alone forbids such a relation.

For any prime index a relation in codimension one forces a later ordinary rank loss or a larger width, almost surely. This conclusion needs no angle estimate with a moving coefficient. A relation supported on two variables would invalidate the divisor separation and independent variation. Without invertibility a pair of equal normalized rows can cancel in (2). The proof does not exclude higher codimension, and absence of a left relation alone does not imply exponential growth. No Lean or independent review is claimed.
