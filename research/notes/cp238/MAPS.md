# From first corrections to words

Continue [JETS](JETS.md) and [MOVES](MOVES.md), with isomorphisms between the fixed affine curves \(C_+\) and \(C_-\). A place is taken on the corresponding smooth projective model, so it records an individual branch at infinity, even if the affine or projective image is singular. Equivalently use the normalized discrete valuations of the curve field over \(\mathbb C\). See [Stacks, curves and function fields](https://stacks.math.columbia.edu/tag/0BXX).

## 1. The map count

In the chosen parameter z on \(C_+\), the exact row polynomials and positive pole orders imply
\[
 \frac{A_+}{A_-\circ\phi}
   =\prod_{t=0}^{l-1}\prod_i(1+P_{ti}^{-1}+\cdots+P_{ti}^{-e_{ti}})
   =1+Jz+O(z^2)
\]
with J as in MOVES §2. Both numerator and denominator have the same pole order \(s\le bD\). The image place under \(\phi\) is one of boundedly many poles of \(A_-\). Indeed a coordinate function has at most D poles by the degree of its map to the line and there are at most b factors. Choose at each such place a fixed local parameter u. For an image place write \(A_-=a u^{-s}(1+d u+O(u^2))\) with \(a\ne0\). Writing \(u\circ\phi=c z(1+h z+O(z^2))\) gives
\[
             A_-\circ\phi=a c^{-s}z^{-s}(1+(dc-sh)z+O(z^2)).
\]
Thus the leading coefficient of the fixed \(A_+\) determines c up to at most s choices, and J then determines h. Only \(X^{o(1)}\) combinations can occur.

Two maps with the same image place and these same two coefficients coincide. Their quotient is an automorphism \(\alpha\) of the terminal curve, fixing v and acting as \(z\mapsto z+O(z^3)\) on the completed local ring. Its pullback on the affine coordinate ring is locally finite, since it is induced by an affine linear map and polynomials of any given bounded degree span an invariant finite dimensional space. If it is nontrivial in the completion, write
\(\alpha^*z=z+c_k z^k+O(z^{k+1})\) with \(k\ge3,\ c_k\ne0\). For any element with nonzero leading order m, the difference operator \(\alpha^*-1\) raises that order exactly to \(m+k-1\), as the new leading coefficient is the old one times \(m c_k\). If m is positive or is negative and not divisible by \(k-1\), iteration never hits order zero, giving infinitely many linearly independent elements in a finite dimensional space. Thus all nonzero elements of the affine coordinate ring have order divisible by \(k-1\), including those of order zero. Their fractions would too, impossible for a normalized valuation of the function field. Identity on the completion implies identity on the field. This proves the map count without requiring the affine automorphism group to be finite.

## 2. One map and one real component

Fix one map. The curve \(C_+\) in its span has boundedly many connected components of real points. To justify uniformity even if the original ambient word is long, use a bounded coordinate basis from the end list or end block. A degree-D irreducible affine curve in this bounded dimension is set-theoretically cut out by equations of degree at most D. For a point off its projective closure, project to a plane by linear forms so the center avoids the curve and the fiber through that point misses the curve. In ambient projective dimension \(n\ge3\), choose a codimension-two space through the point avoiding the curve by first cutting it to finitely many points with a hyperplane through the point, then avoiding them with a second hyperplane. Choose a codimension-three center inside this space avoiding the point. The projected closed image is a curve of degree at most D by linear sections, or a point, and separates the projected point by an equation of degree at most D. Pull back and dehomogenize. Dimensions one and two are immediate. Take real and imaginary parts on real points. Thus [Milnor's bound on Betti numbers](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Milnor1.pdf#page=1) applies in fixed dimension and degree. Select for each candidate a connected component containing at least a fixed fraction of its samples.

Fix this choice of component. Every P for any candidate is a rational affine form in the fixed end block coordinates on \(C_+\). Indeed its own samples span the affine span, since a proper affine linear cut of the irreducible curve has at most D points unless it contains the curve. The sample entries and the P values are integers, so solve on an affine basis over \(\mathbb Q\). In particular each function is continuous and real on the real points. Every output function is nowhere zero there because \(U_{e+1}(x)>0\) on \(\mathbb R\) for even e, and each output occurs to a positive power in at least one row. It is positive on the chosen component by its own samples. This uses even **source** exponents, available since each next integer is odd and all source primes are odd.

Evaluate one candidate's forms on another's samples in this component. All terminal primes are common integers at that sample. Backward induction shows that all preceding forms are integers there too. Each is rational and satisfies a monic equation with integer coefficients as soon as all following ones are integral. The argument does not assert they are prime at a competing sample.

## 3. Recover the ordered transfers up to coherent permutations

The initial lists agree identically since the map and ordered initial functions are fixed. Suppose the current lists agree up to a fixed permutation including exponents. For candidates A and B use the actual samples of A in the chosen component. Multiplying all the row identities shows that the products of the next lists with their full powers agree there. Each B output y is a positive integer dividing that product, hence
\(y=\prod_i q_i^{\beta_i}\)
for the actual A output primes \(q_i\), with \(\beta_i\ge0\), \(\sum\beta_i\le b\), possibly all zero. The product over these finitely many exponent vectors of \(y-\prod q_i^{\beta_i}\) vanishes identically on \(C_+\), by the growing sample count and Bézout in bounded degree. Irreducibility forces a fixed representation as functions, and nonconstancy excludes the empty monomial. Reverse roles. On B's actual samples the B primes must therefore occur among the evaluated A outputs, all of which are themselves nonempty monomials in those primes. Reversing gives equal widths and the fixed monomials must be single variables in a permutation. Unique factorization of each row at actual samples now identifies the matrices under these permutations and gives the next full exponents. This propagates a single coherent matching to the end, proving at most one unlabelled middle word per map and chosen component. If a convention fixes names at the joins there are at most \((b!)^2\) choices there.
