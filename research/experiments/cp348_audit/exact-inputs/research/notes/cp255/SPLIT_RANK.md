# Cp255. Independent equations on a positive density of dates with arbitrary width and prime packets

Unconditional solo paper theorem, independent review pending. This uses the factor in [cp243 POWERS](../cp243/POWERS.md), the odd count in [cp243 TWO_SCALES](../cp243/TWO_SCALES.md), the signed valuations of [cp249](../cp249/EISENSTEIN_RIGIDITY_AND_Q5.md) and [Lead 2](../cp251/CODEX_HANDOFF_AS_RECEIVED.md). The new argument splits one packet into two Eisenstein factors **at the next step**. A minor estimate controls how much rank is lost when the two arguments are functions of one variable.

## 1. Statement

Consider any interval \(a_0,\ldots,a_N\) of the actual inclusive divisor-sum map with \(a_0>1\) and all exponents in \(\{2,4\}\). Let \(L_t=\log a_t\), \(A_t,B_t\) be the numbers of quadratic and quartic bases respectively and \(W_t=A_t+B_t\). We use the full merged exponents. No constraints are put on the numbers of factors in a row, the wiring, the width or spectral gaps.

There are absolute constants \(C,D\) with the following property. On at least
\[
                       N/9-C(1+L_N)
\]
interior dates \(t\), the \(A_t\) quadratic primes, allowing the substitution \(q=G(p)\) for each that was a quartic prime output at the last step, satisfy more than \(W_t/100\) explicit polynomial equations with linearly independent gradients at the actual point. Here \(F(X)=X^2+X+1,\ G(X)=X^4+X^3+X^2+X+1\). Each equation has integer coefficients and degree at most \(D\) in **each variable separately**, independent of the width. The equations are determined by the finite signed multiplicities and marked rows as specified below. They use no numerical prime values as coefficients. An equation can involve unboundedly many variables.

Equivalently the local analytic codimension in these \(A_t\) variables is greater than \(W_t/100\) for the exhibited system, with the remaining \(B_t\) coordinates free. Substitution of the local inverse of \(G\) gives the same rank in the quadratic prime coordinates. This is a statement about the date before imposing its future transfers. It does not add codimensions across dates in the history variety.

In particular a hypothetical family with \(L_N=o(N)\) and exponents two or four has such dates with lower frequency at least \(1/9\). The same conclusion holds with exceptional exponents under the logarithmic loss condition in Section 5.

## 2. Counting extra rows

Use a window \(t-2,\ldots,t+2\) with primes greater than \(Y=10^{100}\). All but \(O_Y(1+L_N)\) indices meet this and the endpoint requirement, since a prime below or equal to \(Y\) costs at least \(\log(1+1/Y)\) in the next gain. Take a separate endpoint charge when necessary.

Every output of a quadratic is 1 modulo 3 by order, hence cannot have exponent 2 without forcing 3 on the following date. Similarly every output of a quartic is 1 modulo 5 and cannot have exponent 4. Thus all quartics at \(t-1\) are 1 modulo 3, and all quadratic recipients at \(t\) are 2 modulo 3. The quartic rows at \(t-1\) necessarily have odd output count because \(G(1)=5\equiv2\bmod3\).

Write \(V_{t-1}\) for the number of prime packets \(G(p)=q\) at \(t-1\), each with its own distinct quadratic recipient at \(t\) by monotonicity. Mark these recipients. The **other** copies arriving at marked recipients are included in the count
\[
             2A_t\ge V_{t-1}+3(B_{t-1}-V_{t-1}).
\]
For the same inequality with \(t\) replaced by \(t+1\), the quartic inputs at \(t\) are 1 mod 3 by the incoming transfers and quadratic recipients at \(t+1\) are 2 mod 3 by the date \(t+2\).

A marked \(q=G(p)\) has
\[
 F(q)=F(p-1)J(p),\quad
 J(p)=p^6+3p^5+5p^4+6p^3+7p^2+6p+3.
\]
Both factors exceed one. Moreover in \(\mathbb Z[\omega]\), \(\omega=(-1+\sqrt{-3})/2\), one has \(p-1-\omega\mid G(p)-\omega\), by evaluating at \(p=1+\omega\). Split this full Eisenstein row into \(p-1-\omega\) and its quotient, leaving each unmarked row \(q-\omega\) intact. The split uses no invented prime and keeps all copies, even if the two factors have a common divisor. Their orientations agree wherever both contain a factor above the same rational prime, as \(F(q)\) avoids 3.

We now have \(R_t=A_t+V_{t-1}\) nonempty rows at \(t\), with
\[
       R_t\ge\tfrac32 B_{t-1},\quad A_t\le R_t\le 2A_t,\quad
       4B_{t+1}\ge R_t.                                             \tag{1}
\]
The last inequality counts the split output copies. At high prime-packet density the middle term \(V_{t-1}\) is essential.

For all dates let \(V_{t-1}\) count only prime quartic outputs landing at actual quadratic recipients, with \(V_{-1}=0\). Put \(Z_t=R_t+5B_t/4\). Always \(W_t\le Z_t\le2W_t\). Call a good window a surplus window if
\[
                      R_t-B_{t+1}\ge Z_t/25 .                         \tag{2}
\]
On other good windows,
\[
 Z_{t+1}\ge \tfrac32 B_t+\tfrac54 B_{t+1}
          \ge \tfrac32 B_t+\tfrac54 R_t-Z_t/20
          \ge \tfrac65 Z_t.
\]
On surplus windows we still have \(Z_{t+1}\ge(5/16)Z_t\) by (1). Any remaining step has \(Z_{t+1}\ge Z_t/8\), since each source sends at least one copy and all receivers have exponent at most four. The total signed change of \(\log Z_t\) is bounded above by \(\log(2L_N/\log 2)\). Because \((6/5)^8(5/16)>1\), summing these log estimates shows there are at least \(N/9-O_Y(1+L_N)\) surplus windows.

## 3. Uniformly short integer equations

Fix a surplus window. Write \(A=A_t,\ v=V_{t-1},\ B'=B_{t+1},\ R=R_t,\ Z=Z_t\). Denote the signed matrix of the \(R\) split rows by \(S\), with \(B'\) columns. The column sums of absolute values are four. Put \(k=R-\operatorname{rank}S\ge Z/25\). For a positive integer \(T\), the span of \(\ker S^T\) vectors with integral entries of magnitude at most \(T\) has dimension at least
\[
                      k-\frac{(R-k)\log4}{\log(T+1)}.                 \tag{3}
\]
In fact choose \(R-k\) independent columns. The \((T+1)^R\) points of the integral box \([0,T]^R\) have at most \((4T+1)^{R-k}\) images by the corresponding dot products. Differences within a largest fibre lie in the claimed set. If the fibre has affine dimension \(d\), some \(d\) coordinates determine a point of it, giving at most \((T+1)^d\) points. This yields (3). Taking \(T=4^{200}\) loses at most \(Z/200\) dimensions.

For comparison, the full successive-minima estimate suggested in Lead 2 follows by applying Minkowski's second theorem to the kernel lattice and the central section of the cube \([-1,1]^R\). The section has \(k\)-volume at least \(2^k\) by [Akopyan, Hubard and Karasev, Corollary 2.6, p. 5](https://arxiv.org/pdf/1612.06926#page=5). The lattice covolume is at most the volume of the independent integer columns. Indeed, complete a primitive kernel basis to a unimodular basis of \(\mathbb Z^R\). The complement projects onto the orthogonal space with volume reciprocal to the kernel covolume, and its pairing determinant with the chosen columns is a nonzero integer. The product of the sup norms of \(k\) independent kernel vectors therefore need not exceed \(4^{R-k}\) by Hadamard, or \(2^{R-k}\) when all entries have absolute value at most one. For rank zero take the standard basis. This is the Bombieri–Vaaler argument over the rationals. The proof here uses the elementary (3) and needs no bound on the support of any short vector.

Use independent coordinates \(x_i=q_i\) for unmarked quadratic primes and \(x_i=p_i\) for marked \(q_i=G(p_i)\). For the latter write
\[
       \alpha_i=\alpha(G(p_i)),\quad \beta_i=\alpha(p_i-1),\qquad
       \alpha(y)=\arctan(\sqrt3/(2y+1)).
\]
For unmarked rows use only \(\alpha_i=\alpha(q_i)\). The split angles are \(\beta_i,\alpha_i-\beta_i\) and the unmarked angles are \(\alpha_i\), up to the common sign from \(q-\omega\). Thus a short vector in the split kernel gives
\[
                     \sum_i a_i\alpha_i+\sum_{i\ {\rm marked}} b_i\beta_i
                              =0\bmod\pi/3.                         \tag{4}
\]
Here \(a\) is the vector of unmarked and quotient coefficients, and \(b\) the marked first-factor coefficient minus the quotient coefficient. This invertible change gives \(|a_i|\le T,\ |b_i|\le2T\). The congruence holds with arbitrary width by the unit group and the signed factorisation in [cp253](../cp253/LOCAL_INDEPENDENCE.md).

There is no wraparound issue. Take the imaginary coefficient in the cube of the product of \(q_i-\omega\) and \(p_i-1-\omega\) with these respective signed exponents, using the positive power of the conjugate for a negative exponent. More precisely take the coefficient of \(\omega\) after reducing in the basis \(1,\omega\). The result is a polynomial over the integers vanishing by (4), of individual degree at most \(18T\). Its differential at the sample equals the differential of (4) times a nonzero scalar, since the sine has simple zeros and none of the factors vanishes. Without cubing, an exact zero sum for the short relations also follows whenever \(2T g_t+8T g_{t-1}<\pi/3\), by \(\alpha(y)<1/y\) and \(p-1\ge p/2\). The polynomial version works on every surplus window.

## 4. Gradient rank after imposing the prime-output equations

Let \(V\) be the unsplit signed matrix at the \(A\) quadratic rows and \(W\) the \(v\) rows of first factors \(p-1-\omega\). Then the full coefficient space of (4) is
\[
             \mathcal K=\{(a,b):V^T a+W^T b=0\},\qquad
             \dim \mathcal K=k .
\]
Work over \(\mathbb R\) at the sample. Let \(I:\mathbb R^v\to\mathbb R^A\) insert the marked coordinates in their positions. Since
\[
 \alpha'(x)=-\frac{\sqrt3}{2F(x)},\qquad
 \frac{G'(p)\alpha'(G(p))}{\alpha'(p-1)}
       =\frac{G'(p)}{J(p)}\le 10/Y^3=:\delta,
\]
zero differential first forces \(a_i=0\) at every unmarked coordinate and then \(b=-D I^T a\), where \(D\) is diagonal with these positive ratios. In particular a vector of zero differential is determined by \(a\) and satisfies
\[
                    (V^T-W^T D I^T)a=0.                             \tag{5}
\]

Put \(r=\operatorname{rank}V,\ u=A-r\). A nonzero \(r\)-rowed minor of \(V^T\) has absolute determinant at least 1. Every row in that minor has norm at most 4 and the corresponding perturbation has norm at most \(4\delta\). If the perturbed matrix in (5) loses \(d>0\) ranks below \(r\), expand the original determinant by writing each row as perturbed plus error. A nonzero term needs at least \(d\) error rows. Hadamard and the binomial theorem give
\[
                      1\le(4+8\delta)^r\delta^d\le12^r\delta^d .
\]
Thus \(d\le r/200\le Z/200\), since \(12^{200}\delta<1\). Use \(d=0\) if the rank has not fallen, including \(r=0\). This argument does not require a uniform least singular value.

By (5), the full differential image on \(\mathcal K\) has dimension at least \(k-u-d\). It also has dimension at least \(u\), by restricting to \((a,0)\) with \(V^Ta=0\), since all derivatives of \(\alpha_i\) are nonzero. Its rank is therefore at least \((k-d)/2\). Restricting to the span in (3) leaves at least
\[
              \frac12(Z/25-Z/200)-Z/200=Z/80> W_t/100
\]
independent gradients. Select that many independent rows from the short relations. This proves the statement by the implicit function theorem, including for marked variables since \(G'(p_i)>0\). The polynomial codimension assertion concerns the common zero set of the selected rows near the point.

## 5. Scope and obstruction across time

For arbitrary exponents retain \(A,B,V\) with their literal meanings, and define \(Z_t=A_t+V_{t-1}+5B_t/4+\#\{i:e_{ti}\notin\{2,4\}\}\). Then \(W_t=\omega(a_t)\le Z_t\le2W_t\). On steps outside the clean window test the lower ratio \(1/8\) can be replaced by the loss \((\log(Z_t/Z_{t+1}))_+\). If the sum of one plus this loss over windows with any outside exponent is \(o(N)\), a zero-slope sequence still gives at least \(N/9-o(N)\) surplus windows. For precision, windows truncated by either endpoint can be charged \(O(\log(2+L_N))\) for each of finitely many steps. The fixed small-prime test alone costs \(O_Y(1+L_N)\) when all relevant exponents are two or four. Without control of exceptional exponents the conclusion is open. The elementary estimate (3) also applies at any other quadratic subsystem whose actual column sums are bounded, replacing four by their upper bound.

The point of the split is visible in the formal count \(B_{t-1}=A_t=B_{t+1}=2,\ V_{t-1}=1\). A degree-one vertex and a degree-three vertex bearing a loop have the required output counts \(1,3\). Without splitting, \(A_t-B_{t+1}=0\). Splitting gives \(R_t-B_{t+1}=1\). This tests the counting identity only. The two-field suggestion in the handoff needs a separate justification for an extra three equations per quartic prime output. In a four-conjugate presentation, using the prime row to solve for its four output factors simply removes four variables and four equations if the norm is eliminated. The split here actually gives one more row in the other field.

**Missing step.** On a fixed word one can solve the ordinary monic equations locally backwards over the positive reals. At a given date the local restriction to the quadratic bases has the rank proved here, even after solving the previous quartic prime rows. Pulled back to a common terminal tuple, its differential must be composed with all intervening ordinary logarithmic Jacobians
\[
        \operatorname{diag}\big(U_e(p)/(p U'_e(p))\big)\, (m_{ij}) .
\]
These matrices may destroy directions or align different dates' constraints. Counting equations over many dates does not give a rank sum after pullback. For example arbitrary repetitions of the same projection with an observation of its first coordinate keep rank one for every positive number of observations. This linear example is not a prime orbit. A next test is to control the rank on the actual propagated tangent spaces using the signs or the quotient \(G'/J\). A local count cannot exclude all large-girth models.

## Checks

Run `.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp255/split.py`. The [script](../../experiments/cp255/split.py) and [receipt](../../experiments/cp255/RESULT.json) verify the two factor identities, the derivative formula, the numerical margins and the qualifying quartic prime outputs below source prime 500 with source 1 mod 3. These are one-row checks. The proof of the rank and time estimates uses exact inequalities. There is no Lean submission. Neither growth target has been proved.
