# Bounded rank and approximate rational sizes

Solo solver paper proof, pending independent review. This develops parts A and B of [the original unsealed sketch](HANDOFF.md). It does not require that every prime coordinate vary. We work with the inclusive divisor sum. Each sample comes from a time in a single strictly increasing orbit starting above one.

## 1. Setting and linked contraction

Fix \(B\ge2\), put \(b=\lceil B\rceil,\ H=\log X\), and consider at most \(X^{1/8}\) transitions with all primes \(>X\) and all integers at most \(X^B\), endpoints included. Write \(a_t=\prod_i p_{ti}^{e_{ti}}\) in increasing order of primes. The letter for a step gives the two full exponent vectors and
\[
 m_{ij}=v_{p_{t+1,j}}(U_{e_i+1}(p_{ti})),\qquad
 U_{e+1}(x)=1+x+\cdots+x^e.
\]
Here and below adjacent labels are identified consistently. The column sums are \(e'_j\). All dimensions, exponents and sums of entries in m are at most b. Use the finite alphabet of these letters, without the numerical primes. Let \(h_{ti}=e_{ti}\log p_{ti}\), \(L_t=\sum_i h_{ti}\), \(F_{ij}=m_{ij}/e'_j\), and \(g_{ti}=\log(U_{e_i+1}(p_{ti})/p_{ti}^{e_i})\). Then
\[
 h_t+g_t=F_t h_{t+1},\qquad
 0<g_{ti}\le 2/X,\qquad H<L_t\le BH .
\]
In particular every \(L_t\) differs from the same ambient \(L_*\) (take the first log size) by \(O_b(X^{-7/8})\).

A segment is connected when the undirected layered graph, including both end dates, of the positive entries of its successive matrices is connected. Count segments disjoint in **steps**, allowing adjacent endpoints. If a segment \([t,u)\) contains M such disjoint connected segments, then for probability vectors P,Q at u
\[
 \|F[t,u)(P-Q)\|_1\le C_b\exp(-c_b M).                 \tag{1}
\]
Here \(F[t,u)\) denotes the chronological product. Explicitly start with \(w_u=h_u/L_u\), \(w_j=F_jw_{j+1}\). Then sums are one and \(w_j\ge h_j/L_u\) coordinatewise, so every entry is at least \(1/b\). Set \(y_u=P-Q,\ y_j=F_jy_{j+1}\) and \(z_{ji}=y_{ji}/w_{ji}\). The variance \(V_j=\sum_i w_{ji}z_{ji}^2\) has zero mean in the z variables. The linked two-reading identity [cp236 LINKED (1)](../cp236/LINKED.md) gives
\[
 V_{j+1}-V_j=\sum_{i,k}F_{j,ik}w_{j+1,k}(z_{ji}-z_{j+1,k})^2 .
\]
This is also immediate by expanding the squares. Each positive weight here is at least \(b^{-2}\). On a connected segment split the z values at its right end at a gap at least the range divided by b. Until a row averages both sides they stay on their respective sides in backward order. Some row must mix them by connectivity. Its two incident terms cost at least range squared divided by \(2b^4\), at least \(V_{\rm right}/(2b^4)\). A zero range stays zero. Since \(V_u\le 4b\) and \(\|y_t\|_1\le\sqrt{V_t}\), this proves (1), also for P or Q with zero entries.

## 2. Rank of a matched sample

Fix \(\kappa>0\). Take any number of occurrences of the **same** word in this interval. Suppose each terminal log prime coordinate varies by \(O_b(X^{-\kappa})\) across the occurrences. The integer matrix with one row per occurrence and columns 1 and **all** the prime coordinates at all its dates has rank bounded by a constant depending only on \(b,\kappa\). Fixed implicit constants in the proximity only affect the threshold for X.

To prove this, choose one reference occurrence ending at u. Perturb the terminal log masses independently in a complex polydisk of fixed radius \(1/(4b)\) per variable. Solve backwards by
\[
 h_j(z)+\rho_j(h_j(z))=F_j h_{j+1}(z),\qquad
 \rho_e(x)=\log(1+\textstyle\sum_{\nu=1}^e\exp(-\nu x/e))
\]
acting coordinatewise with the actual e. On the complex 1-neighborhoods of the real masses, \(|\rho_e|+|\rho'_e|\ll_b1/X\), using the logarithm near 1. The change at the earlier date is the fixed point of
\(v\mapsto F_j(h_{j+1}(z)-h_{j+1})-\rho_j(h_j+v)+\rho_j(h_j)\).
If the next change has 1-norm at most 1/2 this contracts the closed unit 1-ball into itself. The iterates converge uniformly to a holomorphic solution with change bounded by \(1+O_b(1/X)\) times the next change in 1-norm. The initial perturbation norm is at most 1/4 and these factors multiply to \(1+o(1)\). For the actual nearby terminal parameters the branch agrees with the samples by strict monotonicity on the real line of \(x+\rho_e(x)=\log\sum_{\nu=0}^e\exp(\nu x/e)\).

Divide each prime column by its reference prime. It is now sampled from a uniformly bounded holomorphic function of at most b variables, by exponentiating the changes divided by the exponents. Taylor polynomials of fixed total degree d have entry errors \(O_{b,d}(X^{-\kappa(d+1)})\) by Cauchy estimates. Choose \(\kappa(d+1)> 3b\). Put \(R=\binom{b+d}d\). The polynomial columns, including 1, span dimension at most R on the sample. In each \(2R\)-row, \(2R\)-column minor, every surviving term of the multilinear expansion therefore uses at least R error columns. After undoing the divisions the absolute determinant is
\(O_{b,d}(X^{2bR-\kappa(d+1)R})=o(1)\).
It is an integer, so vanishes. The dimension bound is independent of the number of columns. This is the multivariate upper determinant argument, with the inverse branches of [cp236 DETERMINANT §1](../cp236/DETERMINANT.md).

## 3. An integral height attached to a group

In a group as in §2, take the complex affine span of the sample rows (omit column 1) and impose every row equation
\(U_{e_i+1}(p_i)=\prod_j q_j^{m_{ij}}\).
In affine coordinates on that span there are at most \(2R\) variables, all prime coordinates are affine forms, and the equations have degree at most b. A basis for the linear span of their polynomials has size at most \(\binom{2R+b}b\) and cuts out the same set. The sum of degrees of irreducible components is bounded by a constant D depending only on \(b,\kappa\), by successively intersecting with those hypersurfaces. This uses the affine Bézout inequality over the algebraically closed field \(\mathbb C\), [Heintz, Theorem 1](https://www.sciencedirect.com/science/article/pii/0304397583900026/pdf#page=13). Discard samples on components carrying at most one sample, at most D losses. On a remaining component V there are two samples differing in the starting prime list by strict growth.

Here are details of the function degrees used on V. With \(s=\dim V\ge1\), choose \(s-1\) common complex linear forms z in the affine coordinates, so that each nonconstant prime coordinate f, and each nonconstant successive partial product in the row equations, is transcendental over \(K=\mathbb C(z)\). Indeed any one of these functions extends to a transcendence basis of \(E=\mathbb C(V)\) using the generating coordinates. In characteristic zero the differentials of this basis are independent, since the remaining finite extension is separable. For that f, independence of \(df,dz_1,\ldots,dz_{s-1}\) is thus a nonzero determinant condition on the coefficients of the z's. Finitely many such conditions hold together since \(\mathbb C\) is infinite (the determinant coefficients may be in E). Independence implies algebraic independence by differentiation, or the same basis argument.

Set \(d(f)=[E:K(f)]\) for these transcendental functions, and zero on constants. For a nonconstant coordinate \(d(f)\le\deg V\). In detail, \((z,f)\) gives a dominant generically finite linear projection. After inverting a nonzero polynomial in \((z,f)\), the coordinate ring of V is generated over the localized polynomial ring by a single primitive element of E, with monic minimal polynomial and invertible discriminant. To see this choose the primitive element as a linear combination of the coordinate generators, express each generator in its power basis and clear the finitely many base denominators, including those for the minimal polynomial. Monic division leaves no other relations by independence over the fraction field. A fiber off these zeros then consists of exactly \(d(f)\) complex points, bounded by the degree by intersecting with affine hyperplanes.

For a nonconstant f, \(d(U_{e+1}(f))=e\,d(f)\), since a polynomial of degree e in a transcendental element gives that extension degree (the powers of f of orders 0 to \(e-1\) are independent over \(K(U_{e+1}(f))\) by degrees modulo e). For a partial product \(fg\) we have \(d(fg)\le d(f)+d(g)\). Nonzero constants as factors or a constant product are immediate. Otherwise take the irreducible relation \(P(f,g)=0\) over K, of bidegree \((a,c)\). The two field degrees of \(K(f,g)\) over \(K(g),K(f)\) are a,c respectively by irreducibility. Substituting \(g=(fg)/f\) and clearing \(f^c\) gives an equation in f over \(K(fg)\) of degree at most \(a+c\), nonzero because the product is transcendental and distinct monomials have distinct pairs of powers after substitution. Multiply by \([E:K(f,g)]\). No coordinate vanishes identically on a component with a sample.

Thus for every row and date of the piece
\[
 e_i d(p_i)\le\sum_j m_{ij} d(q_j),\qquad
 1\le S_t:=\sum_i e_i d(p_i)\le bD .
\]
The lower bound holds at the start since two starting lists differ, and propagates by summing the inequalities. The integral totals are nondecreasing. There are at most bD transitions with any strict inequality. On each stretch of equalities the rational probability vectors \(P_{ti}=e_{ti}d(p_{ti})/S_t\) obey \(P_t=F_tP_{t+1}\).

## 4. Tags on a family of paths

Fix \(C,\delta>0\) and a positive integer r. Assume every r-step segment connected. Consider at least \(X^{\delta-o(1)}\) distinct starting dates with \(l=\lceil C H\rceil\) steps available. We claim that after removing \(o(X^{\delta-o(1)})\) starts (more precisely \(O(X^{\delta/2})\)), there is a fixed finite list of rational vectors, independent of the tolerance \(\eta>0\) below, with this property. For each fixed \(\eta>0\) choose a fixed \(\sigma>0\). Outside a bounded number of intervals of total length at most \(\eta l\) on each remaining path, every date has
\[
                |\log p_{ti}-v_i L_*|\le X^{-\sigma}\quad\text{for all i} .       \tag{2}
\]
The vector v is from the list, positive, and unique for large X. The bound on the number of intervals is independent of X and of the path.

Partition the l steps into a fixed number of nearly equal pieces. Choose the number so large that there are at most \(X^{\delta/5}\) possible words per piece by the fixed alphabet. Independently at each piece group starts by this word and the boxes of side \(X^{-\kappa}\) of its terminal log primes. Choose \(\kappa>0\) so \(b\kappa<\delta/5\). There are \(O_b((1+BH X^\kappa)^b)\) boxes. The total loss from §3 summed over the pieces is \(O(X^{\delta/2})\), including the effect of removing a start if it fails in any piece. Each retained sample can use its original component in each piece. No further deletion from that component is needed.

On a stretch \([t,u)\) of row equalities, compare \(P_t\) to \(h_t/L_t\) by (1) and the actual gains. The latter vector is within \(O_b(l/X)\) in 1-norm of \(F[t,u)h_u/L_u\), by telescoping and normalization. There are at least \(\lfloor(u-t)/r\rfloor\) connected segments. Remove the last \(\lceil\lambda H\rceil+1\) dates of each stretch, including singletons, and allow the endpoints of the pieces. There are boundedly many stretches. Choosing \(\lambda>0\) small enough costs at most \(\eta l\) dates, in boundedly many intervals. On the rest multiply the error by \(O_b(H)\) and use \(L_t-L_*=O_b(X^{-7/8})\). This proves (2) for any sufficiently small fixed \(\sigma>0\), with \(v_i=d(p_{ti})/S_t\). A zero coordinate is impossible there since \(\log p>H\). Use the full finite list of possible positive ratios with numerator at most D and denominator at most bD in dimensions at most b. Uniqueness follows from its fixed minimum separation. Tag every date by the vector satisfying (2) if it exists, and by a special symbol otherwise. All special symbols lie inside the stated intervals. In particular no choice of component or tiling is encoded in a tag.

The use of nonnegative degrees and (1) avoids the additional forward-reachability assertion in the preliminary sketch. In §4 the connectivity assumption is needed only for turning long stretches of conserved degrees into (2).
