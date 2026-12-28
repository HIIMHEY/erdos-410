# Direct ATG stress test beyond diagonal coefficients

**Scope.** An algebraic limitation for any functionals satisfying the local ATG rules. The numerical bound below is proved from the defining rules alone. It does not assume an external Diophantine consequence. None of the orbit theorems requires the existence of the full family of functionals.

The question is whether simultaneous adelic comparison supplies an additional inequality if we keep a common history label and mix it differently at every other site. Use [OpenAI, Simultaneous adelic comparison and arithmetic tensor geometry, Definitions 1.1–1.2 and Theorem 1.3](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L127-L220). The rules needed are additivity on tensor products, monotonicity for integral linear maps at one site, and the direct sum formula at all sites. Every site is a distinct point, with half-perimeter W positive.

## 1. One preserved label suffices for a determinant bound

Let \(A_1,\ldots,A_b\) be integer matrices with n columns each and full column rank, \(b\ge1\). Write \(a_{si}\) for column i at site s. Put
\[
 T=\sum_{i=1}^n [i]_0\otimes a_{1i}\otimes\cdots\otimes a_{bi}.
\]
Let \(D_s\) be the positive gcd of the absolute maximal minors of \(A_s\). These matrices can encode different time horizons or polynomials in all the prime labels. They may depend on the actual orbit and need not be diagonal or simultaneously diagonalizable by integral operations.

The geometric value is \(H(T)=W\log n\), by applying left inverses over the field and the converse maps. For **every** finite local functional over q at scale \(\lambda>0\),
\[
 H(T)-P_{\lambda,q}(T)\ \le\ \frac{\lambda\log q}{n}\sum_s v_q(D_s).
                                                                    \tag{1}
\]
Here \(v_q(q)=1\). No expectation is needed.

At site s keep rows realizing the least q-valuation among the nonzero maximal minors. By operations integral at q make this square matrix upper triangular **without permuting columns**. At each step pivot by a row of smallest valuation among the remaining entries in the pivot column. All elimination ratios are integral at q, and the sum of the valuations of the diagonal entries \(d_{si}\) is \(v_q(D_s)\). Use the same column order at every site.

Take the k-fold product with \(n\mid k\). At every site project onto strings having each symbol exactly \(k/n\) times. In each surviving term the symbol at every transformed site is at most the corresponding symbol at site 0, position by position. The sums of the symbols agree, so **all** strings agree coordinatewise. The projected tensor is an exact shared label of size \(k!/((k/n)!)^n\) multiplied by the scalar \(\prod_{s,i}d_{si}^{k/n}\). The direct sum rule gives its value exactly. Integral monotonicity, division by k, and the limit of the normalized multinomial logarithm give (1).

The same proof with any rational type \(\pi\) gives
\[
 P_{\lambda,q}(T)\ge W\mathcal H(\pi)-
        \lambda\log q\sum_i\pi_i\sum_s v_q(d_{si}),
\]
with \(\mathcal H\) Shannon entropy in natural units. Taking the supremum gives the logarithmic sum of the exponential weights, multiplied by W. In particular the uniform type bound already applies at all scales.

## 2. Why changing placements or local bases alone cannot yield a contradiction

Summing (1) gives an upper bound \((\lambda/n)\sum_s\log D_s\) on the entire loss. For any site a nonzero minor and Hadamard's inequality give \(D_s\le\prod_i\|a_{si}\|_2\). Orthogonality of the preserved labels and the arithmetic-geometric mean inequality then give
\[
 \frac{1}{n}\sum_s\log D_s
 \le\frac1n\sum_i\log\prod_s\|a_{si}\|_2
 \le\log\|T\|_F-\tfrac12\log n.
\]
Thus even the full geometric-to-local comparison budget is automatically met with slack. This proof works for arbitrary integer columns, independently of any divisor-sum equation. It applies also when different row choices minimize at different primes and the unknown functionals are sampled jointly. For \(n=1\) the guaranteed slack is zero.

**Example for the orbit.** Select n distinct input primes, use them as the common label and give a site the Vandermonde columns \((1,p_i,\ldots,p_i^{n-1})\). Another site can instead use \((1,U_i,\ldots,U_i^{n-1})\) if the complete packets \(U_i\) are distinct. Every shared q dividing \(U_i,U_j\) causes a collision there. All these losses fit inside the log determinants of differences. Even many nonorthogonal readings on independent sites retaining the original label do not make the bare height inequality stronger than this budget. The theorem does not prevent use of additional arithmetic upper bounds on differences, a comparison of increments between tensors or information from the loss profile itself.

## 3. Boundary

The preserved label cannot simply be erased from the proof. For n=2 make each of three sites have columns \((1,0)^t,(1,1)^t\) and omit site 0. At k=2 the string \((2,2)\) in the *summation* now contributes to every balanced output, including \((1,2),(2,1),(1,2)\) at the three sites. This is excluded by projection at site 0 in §1. It refutes the projection argument in that setting, not any untagged analogue of (1). Rank-deficient readings also fall outside the hypothesis. A productive next test should quantify the untagged, nonorthogonal case with actual cancellation or use two linked readings with the same local functional. Replacing the label by one of its invertible integral permutations would retain the same limitation.
