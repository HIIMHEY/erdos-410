# Cp259. Several simultaneous angle equations

Unconditional solo paper proof, independent audit pending. This removes the hypersurface assumption of [PRIVATE_PATHS](PRIVATE_PATHS.md) when the full local dimension is accounted for by linear equations in separate angle coordinates. It gives a structural alternative in arbitrary finite width with no assumption of positive limiting log shares. All data below are for one finite word until §4.

## 1. A return to a linear space in angle coordinates

Use the full word, invertible matrices, equal endpoint exponent lists and product \(A\) of PRIVATE_PATHS §1–2. Choose separate real analytic germs \(f_j\) at zero, with \(f_j(0)=0,\ f'_j(0)=1\). Put \(z_j=f_j(1/p_j)\). Use exactly the same choices on the two endpoint dates. Fix a proper real subspace \(H\subset\mathbb R^w\) meeting the strictly positive orthant, such that the coordinate forms on \(H\) are pairwise nonproportional. Put \(C=H^\perp\), \(c=\dim C\), and \(I=\bigcup_{b\in C}\operatorname{supp} b\). For every \(j\in I\) suppose there is a nonzero real constant \(k_j\) for which \(\exp(i_{\mathbb C} k_j f_j(y))\) is a nonconstant rational function of \(y\). No such condition is needed for the other coordinates.

**Return theorem.** The positive inverse of the word cannot carry a relatively open part of \(z_u\in H\) in a sufficiently small positive cube into \(z_0\in H\).

In particular this applies when a stationary equality type of dimension \(\dim H\) has these equations at the two ends, with algebraic identities giving the equations on smooth sample neighborhoods. This follows by the local projection argument in PRIVATE_PATHS. A germ describing the whole local set is needed at the terminal end.

## 2. Counting the coordinates that remain at leading order

Partition \(I\) into the connected components of the hypergraph of minimal nonempty supports of rows of \(C\). Write \(k\) for the number of components. Rows of minimal support span \(C\) by successive cancellation of entries, so \(C\) splits as the sum of its subspaces on the components. The following span has dimension \(|I|-k\):
\[
     W=\operatorname{span}\{(b_j v_j)_j:b\in C,\ v\in H,\ v>0\}.
\]
Indeed a vector \(d\) annihilates this span exactly when the diagonal matrix with entries \(d_j\) preserves \(C\), by symmetry and the open condition on \(v\). Such a diagonal must be constant on each minimal support, since two independent rows on a minimal support would allow cancellation. Conversely every diagonal constant on each component preserves \(C\). Its entries off \(I\) are free. This proves the assertion, including the description of \(W\) as the rows supported on \(I\) with sum zero separately on each component.

Suppose the return exists. By analyticity it holds on the connected positive patch in a small cube. Along \(z_u=\tau v\) the coordinate \(z_{0i}\) is asymptotic to \(\tau^{a_i} v^{A_i}\), where \(a_i\) is the sum of row \(A_i\). For every nonzero \(b\in C\) retain the entries where \(a_i\) is smallest on its support, setting other entries to zero. Let \(C'\) be the span of the retained rows. Then \(\dim C'=c\). To see this, filter \(C\) by vanishing on successive groups of increasing \(a_i\). The projections of each successive space onto its first group have dimensions equal to successive dimension drops. They have disjoint supports and their direct sum is \(C'\). This construction splits over the original \(k\) components and is nonzero on each.

Let \(D\) be the real vector space of all identities
\[
               \sum_i d_i v^{A_i}=0 \qquad (v\in H,\ v>0).
\]
The leading calculation gives \(C'\subseteq D\). For every fixed positive \(v\in H\), logarithmic differentiation along \(H\) gives an injection
\[
              D\longrightarrow \{(b_jv_j)_j:b\in C\},\qquad
                   d\longmapsto\sum_i d_i v^{A_i} A_i.
\]
Indeed division of the image by \(v\) coordinatewise is the gradient normal to \(H\), and injectivity follows from invertibility of \(A\). Thus \(D=C'\), and every displayed injection is onto.

Let \(J\subseteq I\) be the union of supports of \(C'\). The image is spanned, as \(v\) varies, by vectors lying in the span of row differences \(A_i-A_{i'}\) with both indices in \(J\) in the same original component. Indeed split \(d\in C'\) by the original components. Each part separately belongs to \(D\), so the coefficients multiplying the rows on that component sum to zero. This bounds \(\dim W\le |J|-k\). Consequently \(J=I\). This is the step that prevents the smallest-order terms from ignoring some of the original coordinates.

For each \(i\in I\), choose a row \(d\in D\) with \(d_i\ne0\) of minimal support among such rows. Its support is minimal even without the requirement on \(i\), by cancellation, and has at least two entries. All its rows \(A_j\) have the same sum, by the direct sum defining \(C'\). They are congruent modulo \(\mathbb Z^w\) by the loop argument of [cp258 RETURN §3](../cp258/RETURN.md). That argument applies on \(H_{\mathbb C}\) since the restricted coordinate hyperplanes are distinct, and each character class gives an identity in \(D\). They also agree off \(I\). In fact differentiating in a free variable \(v_l,\ l\notin I\), gives a relation with coefficients \(d_j A_{jl}\), which must be proportional to \(d\).

In particular every such \(A_i\) has sum at least one on \(I\). Otherwise a distinct nonnegative row in the same support, with the same sum on \(I\), would be congruent in every entry and equal off \(I\), which is impossible. As in PRIVATE_PATHS the exponent-weighted column sums now force equality for every row and exclude incoming contributions from the exterior. Each row restricted to \(I\) is a unit vector, since two distinct congruent probability vectors have to be distinct unit vectors. Invertibility, or the positive column sums on \(I\) and the number of rows, gives a permutation. The private paths and their matching endpoint exponents now follow as in that note.

## 3. Independent variation and the final contradiction

Fix the exterior variables. On the supported coordinates the return is a permutation followed by separate functions \(z_{0i}=H_i(z_{u,j(i)})\), with \(j(i)\) the endpoint assigned to \(i\). These functions are strictly increasing with positive derivatives on a small positive interval by the ordinary inverse equations. Their derivative matrix carries the restriction of \(H\) to \(I\) onto itself by differentiation and invertibility. Comparing at two points by taking the first derivative matrix times the inverse of the second shows that the diagonal of derivative ratios preserves this subspace. By §2 these ratios agree on each component. Since each component has at least two indices and the corresponding pair of terminal coordinate functions can vary independently on an open set in \(H\), the derivatives are constant there. Analyticity and the limit at zero give \(H_i(z)=a_i^* z\).

The slope on each path is again \((\prod C_v)^{-1/e_{0i}}\) by the normalization of the germs. The same algebraic continuation as in PRIVATE_PATHS §3 now shows \(a_i^* k_i/k_{j(i)}\in\mathbb Q\). Hence all slopes are constant as the exterior varies, and all exterior factors are absent. Each slope is one. For a small positive number \(z\), let \(p_i(z)=1/f_i^{-1}(z)\). Along each path strict gain gives
\[
                       p_{j(i)}(z)^{e_{u,j(i)}}>p_i(z)^{e_{0i}}.
\]
The one-variable identities hold individually on a common small interval, so the same scalar \(z\) may be used in this comparison for every path. The inequalities contradict a cycle of the permutation. This finishes the proof.

## 4. Stationary consequence

Take the finite-shape event in a stationary law of actual intervals of vanishing mean log gain as in [cp257 §2](../cp257/STATIONARY_ERRORS.md). One may use the full tuple or a whole connected component of the two-sided graph. Use a countable list of the above germ and subspace data, with algebraic identities as in §1. A date is called covered here if it has one of these local descriptions with \(\dim H=h\), the algebraic dimension, or if \(h=w\) and there is no equation. This meaning of coverage is local to this note.

At any covered date the ordinary matrix \(M_t\) has **full row rank**, even if rectangular. A left kernel would give a nonzero rational \(b\) and an identity \(\sum_i b_i\log U_{e_i}(p_i)=0\). It holds on the open positive patch by the same smooth sample argument, after clearing powers to use the equality type. At a single date there is no projection issue. On substituting \(z=\tau v\) we get first \(\sum b_i e_i=0\) and then \(\sum b_i e_i\log v_i=0\) for all positive \(v\in H\). Differentiate on \(H\) and take the residue at a generic point of each complex coordinate divisor. Each residue is \(b_i e_i\), so all vanish. Equivalently one can exponentiate after clearing denominators and use distinct linear factors. The full-dimensional case follows from algebraic independence.

Thus, on the invariant event that every date is covered, width is nondecreasing and by stationarity constant. All ordinary transfers are invertible. A date with \(h<w\) would almost surely have a later return to the very same description and exponent list, by countability and stationarity. The theorem forbids it. Consequently **every date has algebraically independent coordinates** on this event. Equivalently, either all dates have full dimension or dates with some constraint beyond these descriptions recur in both directions almost surely. The same proof excludes even a single recurrent covered date of positive codimension on an invariant event of everywhere square invertible ordinary transfers.

A useful example is the space of *all* rational linear relations among the quadratic angles \(\arg(2p+1+i_{\mathbb C}\sqrt3)\) obtained at large samples, with arbitrary free coordinates elsewhere. Normalize this common germ by its derivative at reciprocal zero. The relations give polynomial identities by exponentiation as in cp258. A zero coordinate is excluded by positivity, and proportional coordinate forms would give a two-label rational relation, impossible by [cp258 RETURN §4](../cp258/RETURN.md). Thus if \(h\) equals the dimension left by these linear constraints, the theorem applies. One can include other separate angle families meeting the same hypotheses.

The theorem has no bound on codimension. It does require that the terminal angle patch have full local freedom in its linear subspace. Further independent equations can remove that freedom. In particular a terminal subspace with proportional coordinate forms would permit indistinguishable divisors and would break both the fractional separation and the ordinary rank argument. The paper result gives no frequency estimate for arbitrary actual words, no bound for an unrestricted slow orbit, and no assertion of formal verification.
