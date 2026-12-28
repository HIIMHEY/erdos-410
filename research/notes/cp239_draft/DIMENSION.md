# Uniform dimension estimates for growing height exponents

D1–D3. Unconditional paper arguments. Use the completed [cp238 paper](../../../Erdos410_Uniform_Superpolynomial_Growth.pdf), its numbering, its notation $U_e(p)=1+\cdots+p^e$, and write $h=\log X$ to distinguish this from the dyadic height $H$. All constants below are absolute unless stated otherwise. Here $b$ is a variable integer at least 2. These are new estimates, without a Lean verdict.

## D1. A quantitative coloring

For $0<\eta\le1$, put
\[
 \kappa=\eta/(4b),\quad d=\lceil 8b/\kappa\rceil,\quad
 R=2\binom{b+d}b,\quad J=1+\binom{R+b}b,\quad D=b^J.
\]
For $h\ge (b/\eta)^{C b^2}$ with a sufficiently large absolute $C$, Proposition 4.3 holds for every ordered word of length at most $X^{1/8}$, with at most $X^\eta$ colors, representation ambient dimension $<R$, degree $\le D$, fewer than $J$ exceptional steps on any such representation, and
\[
 \log R\ll b\log(b/\eta),\qquad
 \log J+\log\log(3D)\ll b^2\log(b/\eta),\qquad
 \log D\le\eta h/10.
\]
As in the paper a class must contain two samples differing at every coordinate to infer nonconstancy. A coloring of the whole realization set can be fixed before taking any subsamples.

Here are details replacing the fixed-order derivative constants in [§3](../../../paper/cp238/rank.tex). With log masses $x=e\log p$ the nonlinear part of the equation is $\rho_e(x)=\log(1+\sum_{\nu=1}^e\exp(-\nu x/e))$. On the complex unit disc about the reference mass, both $|\rho_e|$ and $|\rho'_e|$ are at most $20/X$ for large $X$, by summing a geometric series, since $\nu/e\le1$. Use the branch at 1 of the logarithm of this close-to-one argument. At one reverse step, given the perturbation $v$ on the right after multiplication by the column-stochastic matrix, solve
\[
 z=v-(\rho(x+z)-\rho(x)).
\]
For $\|v\|_1\le 1/2$ iteration on the unit ball is a contraction, with solution norm at most $\|v\|_1/(1-20/X)$. The solution is analytic in the input by uniform convergence, and agrees with the real inverse by strict monotonicity. Over all steps the norm growth is $\le 2$ for $X$ large. Hence on the terminal ball of radius $1/4$ every earlier prime divided by its reference value is analytic and bounded by 2. This argument also applies to arbitrary widths and exponents on an $X$-rough segment of this length. Cf. the line perturbation in [cp236](../cp236/DETERMINANT.md).

Use terminal boxes of mesh $X^{-\kappa}$ in the logarithms of the primes. The terminal mass difference $u$ has norm at most $bX^{-\kappa}$. Cauchy's coefficient bound along the complex line through $u$ bounds the error after total degree $d$ by $4(4bX^{-\kappa})^{d+1}\le X^{-4b}$, since $\log(4b)\le\kappa h/3$. The Taylor polynomial is in at most $b$ variables, common to the samples for each coordinate. For a minor of size $R$ with a row of ones allowed, the polynomial part has rank at most $R/2$. In the multilinear expansion at least $R/2$ columns must use the error. The absolute original determinant is at most
\[
        2^R R!\,3^R X^{bR}X^{-2bR}<1.
\]
Thus the integer minor vanishes. The affine rank argument of Proposition 3.1, the section degree estimate of Lemma 4.1 and the simultaneous filtration of Lemma 5.2 apply without asymptotic constants. The number of classes is bounded by $D(2+bhX^\kappa)^b\le X^\eta$. All displayed comparisons follow by increasing $C$ in the hypothesis, using $R\le (C_1 b^2/\eta)^b$, $J\le 1+(R+b)^b$. This locates the first serious dimension cost in the number of monomials and the number of cuts, while the analytic estimate itself is independent of dimension.

## D2. Degree of a curve with many integral samples

Let $0<\zeta\le1$, $b\ge2$, and consider an irreducible complex affine curve $C$ of degree $\Delta$ in $m$ coordinates. Suppose there are $\ge X^\zeta$ distinct integer points with coordinates bounded by $X^b$ in absolute value. Assume $m\le X$, $\Delta\le X^{\zeta/20}$, and $\zeta h\ge C_2\log(2bh)$ for a sufficiently large absolute constant. Then
\[
                         \Delta\le 8(b+2)/\zeta.                    \tag{3}
\]

Choose an integer linear form $f$ with coefficients from $0,\ldots,\Delta$ avoiding all points at infinity of the projective closure in the sense that its homogeneous linear part vanishes at none of them. There are at most $\Delta$ points by a hyperplane section. The product of the corresponding nonzero linear constraints cannot vanish on the entire grid, by interpolation. Then $f$ is nonconstant, since a constant restriction would vanish homogeneously at infinity. The field degree over $\mathbb C(f)$ equals $\Delta$ by both inequalities in the proof of [Lemma 4.2](../../../paper/cp238/geometry.tex) (take the curve itself with this choice of linear form). Pick another integer linear form $g$ with coefficients from $0,\ldots,\Delta^2$ separating the $\Delta$ embeddings over $\mathbb C(f)$, using the same interpolation test on fewer than $\Delta^2$ nonzero linear constraints. For $\Delta=1$ the desired bound already holds. Then $f,g$ generate the field. Their primitive irreducible relation has degree $\Delta$ in $g$ and at most $\Delta$ in $f$, again by Lemma 4.2, so total degree $d'$ lies between $\Delta$ and $2\Delta$. There are at least $X^\zeta/\Delta$ distinct projected points, by the bound on a fibre of $f$. The relation can be scaled to be real. Indeed its conjugate vanishes at the same points of $C$ on substitution, hence identically by Lemma 4.1 since $X^\zeta>2\Delta^2$ (enlarging $C_2$). Irreducibility makes these two equations associates.

Apply Binyamini, Cluckers and Novikov, [Theorem 1, arXiv:2302.04209v2](https://arxiv.org/pdf/2302.04209#page=2), to this real irreducible plane relation. Their coordinates are rational numbers each of height at most $B$, and the constants in $c(d')^2 B^{2/d'}(\log B)^\kappa$ are universal. Here $B=X^{b+2}$ works because $m\Delta^2\le X^2$. Consequently
\[
 \zeta h\le 3\log\Delta+\log(4c)+2(b+2)h/\Delta+
                  \kappa_{\rm BCN}\log((b+2)h).
\]
This implies (3). Only integral points are used. No uniformity in an ambient dimension is assumed of the cited result. On a curve of degree $\Delta$, the span of its affine functions has dimension at most $\Delta+1$, by evaluation at $\Delta+1$ distinct points and Lemma 4.1.

## D3. Padding for an entire prefix

Consider any representation from D1, or an exact one, carrying a realization. Suppose a prefix is followed by $bJ$ connected positive-length segments disjoint in steps in the same word. In a representation already exact it suffices to have $b$ such segments. The closure of the projection to **the entire prefix** is a curve of degree at most the original degree.

Group the segments in order into $J$ groups of $b$, taking the hull within each group. One hull avoids every exceptional step since there are fewer than $J$ and the hulls are disjoint in steps. In the exact case just use one hull. Every vertex at its start reaches all end vertices by Lemma 2.4. By Proposition 5.3 on that hull its whole starting date generates a field of transcendence degree one. Every coordinate on every earlier date is algebraic over that field by successive use of the monic equations for the full rows. Since the coordinates are nonconstant, the prefix field has transcendence degree exactly one. Now apply Lemma 4.2 to its affine projection. If the prefix itself is exact, its exactness descends to its projected curve. In the nonexact case there is no assertion of descended equalities.

This moves the $J$ repetitions in §11 of cp238 entirely to connected padding. Only **one** spanning block is needed at each end. The change is important because each additional spanning block would force another copy of the lower-rank count at the current precision. Algebraicity propagates backwards even across exceptional steps. A claim of propagation of *exactness* in the same way would be unjustified.
