# Cp242. A fixed terminal curve bounds the length of integral families of histories

Solo paper result, pending independent review. Unconditional, subject to the proof in [MORSE](MORSE.md). The original growth targets are open.

## 1. Statement

Fix a curve $C$ over $\mathbb Q$ of ordered prime coordinates at the last date and a positive even exponent list $f$ of matching width. There is a finite $B(C,f)$ with the following property. Take any fixed full transfer word of $b>B(C,f)$ steps, ending in this exponent list. It has only finitely many actual realizations with terminal tuple in $C$ and all dates odd squares coprime to three.

Here a word specifies the complete ordered exponent lists and transfer matrices, as in [cp238](../../../paper/cp238/transfers.tex). The bound on the length is independent of the earlier lists and the matrices. Finiteness per fixed word leaves open a sequence visiting different words with growing exponents. No uniform bound on the number of realizations is asserted. In particular this statement does not require a stationary sequence or tightness of its multiplicities.

More generally we can use positive integer samples of the monic identities with distinct source coordinates at each date, all exponents positive even, provided no row of exponent two supplies a coordinate of exponent two. For actual odd squares coprime to three this follows because a prime factor of $p^2+p+1$ other than three is one modulo three, and a subsequent exponent-two row there would give three at the next date. At the last date the restriction is unnecessary.

## 2. Setup

Suppose there are infinitely many distinct realizations for a fixed word. Pass to one irreducible terminal component and one irreducible component of the full array locus with infinitely many samples. This is possible since the rows are monic backwards, so the array is finite over the terminal curve. A fixed terminal point admits only finitely many earlier tuples. The selected component has dimension one and dominates the selected terminal curve.

A technical issue is that some of the prime coordinates on the selected component may be constant. For the result as stated we handle those separately below. First assume all are nonconstant. Every model used below denotes the smooth projective normalization of the image under the specified coordinates. It satisfies the genus and infinity alternatives of [MORSE §1](MORSE.md). The affine real part means the real points after deleting the places at infinity. It has one or two components, each homeomorphic to an open line. Projections are proper on these affine real parts because the inverse image of infinity is precisely infinity. At least one component contains infinitely many of the positive samples, using the nonsingular points.

For each $u$ let $C_u$ be the model on all dates $[u,b]$. By [MORSE §2](MORSE.md), every source of exponent at least four at time $u$ descends to a regular function on the affine normalization of $C_{u+1}$. This uses all its outputs and a second supplier if the output is one prime to the first power. Any exponent-two label at an internal date $u$ has an incoming supplier of exponent at least four. That supplier is a regular function on the affine part of $C_u$. On the real affine part of $C_u$ the right side of its row cannot vanish, since $U_e(x)>0$ for all real $x$ when $e$ is even. Hence the exponent-two label is nonzero there. This argument uses $u\ge1$.

## 3. Real lifting

Take $b\ge3$. Work on a component $J$ of the real affine part of $C_1$ containing infinitely many samples. All exponent-two inputs at time one are positive on $J$ by §2. Every label at times $2,\ldots,b$ is positive there by the incoming rows and continuity. For these later labels even an incoming exponent-two row is present on $C_1$.

The projection of $J$ onto its terminal component is surjective. To prove this, compose the deletions $C_u\to C_{u+1}$ for $1\le u<b$. On the sample component two points with identical suffix must have identical nonquadratic sources by descent. The quadratic sources agree because they are positive and $U_2$ is strictly increasing on the positive reals. Outside the finitely many exceptional points of the normalization this makes the projection one-to-one on that component. The same argument applies on each intermediate image component, with positivity from the samples. Equivalently one may delete all dates at once, omitting the finitely many terminal images of the singularities of all the intermediate arrays. The nonconstant map between open lines is proper and has at most one preimage in $J$ outside a finite set of values. A proper continuous map between open lines tends to ends at both ends of its domain. If they were the same end, an interval of values arbitrarily far out would have at least two preimages, by the intermediate value theorem. The two different ends give surjectivity.

Choose one fixed real affine point on each terminal component, and lift the appropriate one to $J$. Let $A_u=\prod_i P_{ui}^{e_{ui}}$. For $2\le u<b$,
\[
      A_{u+1}=\prod_i U_{e_{ui}}(P_{ui})\ \ge\
      \prod_i(1+P_{ui}^{e_{ui}})\ \ge\ 1+A_u .
\]
It follows that $b-2\le A_b$ at one of these fixed points. This proves the desired uniform length bound on this curve.

## 4. Constant coordinates

If a source is constant, every coordinate it supplies is constant, by taking values at the positive integral samples. Some other supplier could feed the same constant receiver. In each nonconstant row move such factors into a positive integer coefficient. The identity becomes
\[
                U_e(P)=c\prod_{j} Q_j^{m_j}
\]
over nonconstant receivers, with $c$ a positive integer. The row is still nonempty and no constant row feeds a nonconstant receiver. Thus all merged exponents at the nonconstant receivers are intact. The same observation shows every date contains at least one nonconstant label.

For precision the coefficient makes two changes in the preceding proof. In [MORSE §2](MORSE.md) the degree-one case would now have $U_e(P)=cQ$ and the second nonquadratic supplier would have $U_f(Z)=dQ$ with $c,d>0$ integers. The proof there gives $e=f$ and an affine identity
\[
                    U_e(aX+b_0)=(d/c)U_e(X).
\]
The affine coefficients are rational by equality of rational function fields. Center $U_e$ at $-1/e$ to remove its term of degree $e-1$. The resulting coefficient of degree $e-2$ is $(e+1)/(2e)$, nonzero. Comparing the leading three terms therefore gives $a^2=1$, and $a>0$ because both source coordinates are positive on unbounded samples. Hence $a=1$, $d=c$, $b_0=0$, the same contradiction. For a quadratic second supplier, $cQ$ still has degree two over the quadratic enlarged base. All other descent and sign arguments work with the positive coefficients.

For growth use all labels, including the constants, to form $A_u$. The original full row equations have no extra coefficient and all constants at the samples are positive. Thus §3 still gives $b-2\le A_b$. For each terminal component carrying infinitely many eligible integral points use the fixed points there as in §3, including the constant labels. Take $B$ to be two plus the maximum of the absolute values of the terminal monomial at these points and zero. Other irreducible components admit only finitely many eligible points. This proves §1.

## 5. Consequences

If the terminal curve and list are fixed and $b>B$ is fixed, an infinite sequence of distinct realizations of this length must have the maximum exponent in the window tend to infinity. Indeed for a given bound $E$, the fixed terminal sum of exponents bounds the number of input rows by the nonempty rows and the full column sums. Their exponent sum is at most $E$ times this bound, and repeating for fixed depth leaves only finitely many words. The assertion follows from the theorem. In particular it is enough to control exponents in just this backward window.

On long intervals with vanishing mean log gain, all but a vanishing proportion of fixed windows are odd squares coprime to three by [cp239 R2](../cp239_draft/RESIDENCE.md). When the maximum individual exponent is tight in time, the proportion of visits to each fixed curve at any fixed width tends to zero. For one fixed terminal exponent list take the preceding fixed depth $b>B$. The bounded-exponent windows give finitely many possible terminal values, each visited at most once per interval by strict growth. For each tolerance take $E$ sufficiently large to discard the tail at the $b+1$ offsets by a union bound. Finally allow the terminal exponent list to vary by first discarding the terminal exponent tail itself, leaving a finite list. In contrast to [cp240](../cp240/CURVE_RETURN.md), the total multiplicity and width away from these visits need not be tight.

For a fixed terminal curve and fixed list the [cp240 extra input](../cp240/HIGH_INPUT.md), if assumed, also gives finite possible earlier words on sufficiently rough windows by iterating its predecessor bound this fixed number of times. The result with this input is a finite list of **actual** sufficiently rough windows ending in the family, with no stationarity assumption. There is no unconditional uniformity over all unbounded exponents in this last step.

The argument does not extend just by drawing a line through a higher dimensional terminal locus. Its inverse images may have high genus and need not contain infinitely many integral points.
