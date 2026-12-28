# Two interfering histories. A second direct ATG limitation

Continue [TAGGED](TAGGED.md) but **delete** the identifying site and allow cancellation. We give the proof using only the defining rules for the local and geometric functionals, so the implication applies to any choice of comparison laws satisfying them.

Let \(r\ge3\) sites be distinct and have half-perimeter W. Take integers \(x_i,y_i\ge64\), \(x_i\ne y_i\) for each i, and \(\epsilon\in\{1,-1\}\). Let g be any positive common divisor of all entries of the numerator in
\[
 T=\frac{1}{g}\left(\bigotimes_{i=1}^r (1,x_i)^t+
       \epsilon\bigotimes_{i=1}^r(1,y_i)^t\right).
\]
This includes comparing two lists of actual large packets or two chains of large prime powers and their corresponding divisor sums. Coefficients may be almost equal at infinity, and shared divisibility may occur at different primes at different sites.

Write \(d_i=y_i-x_i\). For any functionals as in [the simultaneous comparison](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L160-L220), the sum of losses is at most
\[
 \lambda\left(r\log2+\tfrac12\sum_i\log|d_i|-\log g\right)
 \ \le\ \lambda\log\|T\|_F.                                         \tag{1}
\]
Thus on this family too, simultaneous adelic comparison itself has an independent proof requiring no arithmetic relation among the entries. We do not assert sharpness.

## Finite places

Over the field, invertible maps at the sites give \(H(T)=W\log 2\). At any finite prime q apply at site i the integer matrix with rows \((1,0),(-(x_i+y_i),2)\). The images are \((1,-d_i)^t,(1,d_i)^t\). Up to sign the new tensor is \(2/g\) times the binary parity tensor E, with 1-symbols at site i multiplied by \(d_i\). E has unit entries for all strings of the chosen parity (even for plus, odd for minus), zero elsewhere. Write P for a local functional at q of scale \(\lambda\). Applying the binary Hadamard matrix at every site to E gives the two diagonal entries \(2^{r-1}\) and \(\pm2^{r-1}\), by summing signs. Integral monotonicity therefore gives
\[
 P(E)\ge W\log 2-\lambda(r-1)v_q(2)\log q.
\]

For each k split \(E^{\otimes k}\) by the r Hamming weights, i.e. project at each site onto strings of a given weight. There are at most \((k+1)^r\) blocks. Some block has value at least \(kP(E)-Wr\log(k+1)\), since a direct sum of the blocks folds to the original tensor by integral maps. Flip the bits at every even subset of the sites, on the whole block. Each flip preserves E and gives another weight block of the same value. Tensor together the \(b=2^{r-1}\) resulting blocks, including repetitions. Every site is flipped exactly half the time, so at every site **every** surviving string has weight \(kb/2\).

In that same product of projections from the scaled parity tensor, all the scalings therefore give a single scalar \((2/g)^{kb}\prod_i d_i^{kb/2}\) up to sign. It follows by integral projection, tensor additivity, division by kb and then \(k\to\infty\) that
\[
 H(T)-P(T)\le\lambda\log q\left(r v_q(2)-v_q(g)+\tfrac12\sum_i v_q(d_i)\right).
\]
No inversion of 2 at the binary place is used. This proves the first bound in (1), also after averaging over functionals.

## At infinity

Write A and B for the products of the real vector lengths on the two sides. Let \(s_i,c_i\) be the positive sines and cosines of the angles at the respective sites. Then \(AB\prod_i s_i=\prod_i|d_i|\). Since both slopes are at least 64, \(s=\max_i s_i\le1/64\). Hence
\[
 g^2\|T\|_F^2\ge 2AB(1-\prod_i c_i)\ge ABs^2
      \ge 64^{r-2}\prod_i |d_i|\ge 4^r\prod_i |d_i|.
\]
This includes the minus case with cancellation. It gives the second bound of (1).

The symmetrization is genuinely multi-site, in contrast to the elementary variance computation in SHARED. Its conclusion is a limitation, not an additional growth estimate. The argument does not apply to general sums of three or more untagged histories, variable weights between the two summands, or comparisons of **increments** at fixed local samples.
