# Counting identifications of two fixed curves by their first two local coefficients

Solo solver, paper proof pending independent review. Use [SATURATION](SATURATION.md) and [cp237 RANK](../cp237/RANK.md) for notation. Here \(l\le (\log X)^A+1\), \(H=\log X\). All exponents A,B and all dimension and degree bounds are fixed. The curves themselves can vary with X.

## 1. Hypotheses

Fix two irreducible complex affine curves \(C_-,C_+\) of degree at most D and bounded affine dimension (work in their affine spans). Fix ordered prime-coordinate lists with their exponents as nonconstant affine functions at the initial date on \(C_-\) and at the final date on \(C_+\). Write the products of their full powers as \(A_-,A_+\).

Each candidate has an affine isomorphism \(\phi:C_+\longrightarrow C_-\) induced by an affine isomorphism of the spans. Its middle lists and the two boundary lists, the first pulled back by \(\phi\), are nonconstant affine functions \(P_{ti}\) on \(C_+\). They satisfy all row equations identically. All input exponents are even. Each candidate has at least \(X^\xi\) distinct actual sample points on \(C_+\), for fixed \(\xi>0\), with these primes in \((X,X^B]\) and the full integers at most \(X^B\). The embedding coordinates on \(C_+\) are themselves prime coordinates from the fixed end block, with the same bounds at the samples. This can also be arranged by taking an affine basis among those coordinates. Samples may differ between candidates.

Fix one pole v of a chosen prime coordinate f in the final list on the nonsingular projective model of \(C_+\). Assume, for every candidate, that **every** prime coordinate throughout the middle including both boundary lists has a pole there. The application obtains this from positive transport with a bounded extra suffix. We prove that there are at most \(X^{o(1)}\) possible maps, and at most a bounded number of unlabelled middle words for each map.

## 2. Leading coefficients are arithmetic with bounded degree

Use a single local parameter z at v chosen so \(f=z^{-d}\), with \(d\) its pole order. This is possible in the completed local ring over \(\mathbb C\) by extracting a d-th root of the unit in \(1/f\). For each function P in a candidate write
\[
                 P=\lambda z^{-w}(1+O(z)),\qquad 1\le w\le D .
\]
The pole order bound follows from \([\mathbb C(C_+):\mathbb C(P)]\le D\) by linear section. All Laurent expansions here are formal. Every \(\lambda\) is a nonzero algebraic number of bounded degree and absolute logarithmic Weil height \(O(H)\), uniformly over the candidates and positions.

Indeed there is a nonzero bivariate relation between f and P of degree at most D in each variable. Their irreducible relation has these bidegree bounds by the tower law, as in cp237 RANK §3. Evaluate the grid of monomials \(f^i P^j,\ 0\le i,j\le D\), on the candidate samples. The integer matrix has nonzero kernel and entries at most \(X^{2BD}\). A nonzero integral kernel vector of size \(X^{O(1)}\) follows by maximal minors, using one column outside an independent basis. Its polynomial vanishes identically on \(C_+\), since otherwise it has at most \(2D^2\) zeros there by affine Bézout. In the leading terms of this identity retain the indices of maximum \(di+wj\) with nonzero coefficient. They give a nonzero integer polynomial in \(\lambda\), since distinct such indices have different j. Its coefficients are \(X^{O(1)}\). The degree bound and height bound follow, for example by the root bound on all conjugates and by multiplying the root by the leading coefficient to get an algebraic integer.

## 3. A shared-slot count for leading coefficients

Write \(m_{ij}\) for the full transfer from a date with exponents \(e_i\) to one with exponents \(e'_j\), and use primes on symbols for the next date. The identities give
\[
       e_i w_i=\sum_j m_{ij} w'_j,\qquad
       \lambda_i^{e_i}=\prod_j(\lambda'_j)^{m_{ij}}.                         \tag{1}
\]
Write \(G=\overline{\mathbb Q}^{\,*}/\mu_\infty\) additively, with norm the absolute logarithmic Weil height. It is a rational vector space since roots exist and the quotient is torsion free. The norm facts follow from the product formula, see [Allcock and Vaaler, §1](https://arxiv.org/pdf/0808.1038#page=2). For fixed degree, nonzero classes have norm bounded below by a positive constant. Indeed bounded degree and bounded height give finitely many primitive minimal polynomials by bounding their coefficients via the product of the leading coefficient and the maximum of one and each conjugate modulus, taken multiplicatively. Height zero means a root of unity by applying finiteness to all the powers.
