# Cp256. Rank across three cycles of the alternating model

Unconditional solo paper argument, independent review pending. This addresses the pullback problem in [cp255 Section 5](../cp255/SPLIT_RANK.md) on growing covers of the exact [cp246 incidence](../../experiments/cp246/verify_m5.py). Only the row lists and weight identities of that model enter. The [cp251 audit](../cp251/AUDIT_CP246_250.md) gives separate limitations on the claims about modular lifts, expansion and necklaces.

## 1. Statement

Use the two phases \(E,O\) of the following model. At each \(E\) date the eight types \(0,\ldots,7\) have exponent four and weights \((3,5,5,5,5,5,6,6)\). Call type 0 an anchor, types 1 through 5 the \(c\)'s and types 6 and 7 the \(d\)'s. At \(O\) the types \(8,\ldots,11\) are \(P\)'s with weight 4 and types \(12,\ldots,19\) are \(Q\)'s with weight 8. All have exponent two. The row lists in order, including every output copy, are
\[
\begin{array}{c|llll}
0\text{ to }3 &(8,9,10)&(8,12,13)&(9,14,15)&(10,16,17)\\
4\text{ to }7 &(11,18,19)&(11,12,14)&(13,15,16)&(17,18,19)\\
8\text{ to }11 &(0,1)&(0,2)&(0,3)&(0,4)\\
12\text{ to }15 &(1,2,6)&(2,3,6)&(3,4,6)&(4,5,6)\\
16\text{ to }19 &(5,1,7)&(1,5,7)&(2,4,7)&(3,5,7).
\end{array}
\]
There are \(M\) copies per type. Each listed incidence is an arbitrary bijection of the copies, possibly changing with the date. Labels at a date are distinct actual primes. The product of their full powers is the integer at that date.

Consider sequences of intervals of \(n\) full cycles with \(M\to\infty,\ L_{2n}=\log a_{2n}=o(n)\). Choose a uniformly random three-cycle window
\[
             E_0,O_1,E_1,O_2,E_2,O_3,E_3.
\]
Assume its undirected graph with a vertex for each dated prime and one edge per transfer copy is locally a tree in the following sense. For each fixed radius the mean fraction of vertices whose ball contains a cycle tends to zero. Here the mean is over windows. This includes repeated fixed covers of growing girth in the **whole** underlying multigraph, counting reciprocal edges as separate. Indeed the time graph then maps locally injectively to that multigraph, so any reduced cycle projects to a reduced closed walk. Large girth of the two separate half-step graphs alone is not the stated hypothesis.

**Theorem.** Impose all ordinary packet equations in the window. Solve them backwards locally over the positive reals as analytic functions of the \(8M\) terminal primes. At each return \(O_r\to E_r\), additionally impose the Eisenstein angle relations from the full integral left kernel of its signed incidence matrix. At the actual point the rank of the combined pulled-back angle differentials is
\[
                              8M-o(M)
\]
on all but \(o(n)\) windows. Equivalently the mean normalized rank deficit tends to zero. For a single sequence of windows it suffices that the local tree condition holds there and that for every fixed \(\epsilon>0\), only \(o(M)\) edges have endpoint values \(\log p/w\) differing by more than \(\epsilon\).

This is a rank result at actual solutions, uniform in the choices of signs. It neither estimates the number of integral points nor proves that an interval as hypothesized exists. One exact terminal direction always survives. No unconditional growth bound for the whole model follows here.

## 2. Actual equations and their limiting matrices

For a source prime \(p_i\) of exponent \(e\), put \(U_e(X)=1+\cdots+X^e,\ F=U_2\). Use log differentials \(x_i=d\log p_i\). The ordinary equations \(U_e(p_i)=\prod_{j\leftarrow i}p_j\) give
\[
             \frac{p_i U'_e(p_i)}{U_e(p_i)}x_i-\sum_{j\leftarrow i}x_j=0.       \tag{1}
\]
All diagonal coefficients are positive, so any terminal variation extends uniquely to (1). Use [cp253 Section 1](../cp253/LOCAL_INDEPENDENCE.md) for the signed prime-ideal multiplicities \(S_{ij}\in\{\pm1\}\) on each return edge. We omit windows containing 3 for now. The signed equations are
\[
 \sum_j S_{ij}\theta_j=-\alpha(p_i)\pmod{\pi/3},\qquad
              \alpha(p)=\arctan(\sqrt3/(2p+1)).
\]
Here and below \(S\) is zero off its support. Introducing free real differentials for the recipient angles exactly imposes all integral left-kernel constraints at first order. In fact a vector is in \({\rm im}_{\mathbb R}S\) if and only if it annihilates the integral kernel of \(S^T\), by rational elimination. We differentiate the analytic equations given by the integer relations with their fixed multiples of \(\pi/3\) at the point. No differentiable choice of prime factors as the bases vary is assumed.

Write \(\ell_i=\log(p_i)/w_i,\ r_i=\exp(4\ell_i)\), and at each recipient set \(y_j=(2/\sqrt3)r_j\,d\theta_j\), using the values at the point as scalars. Since \(\alpha'(p)=-\sqrt3/(2F(p))\), the additional equations become
\[
             \frac{r_i p_i}{F(p_i)}x_i-\sum_{j\leftarrow i}S_{ij}
                         \frac{r_i}{r_j}y_j=0.                                    \tag{2}
\]
There are \(92M\) unknowns, comprising \(32M\) quartic log differentials, \(36M\) quadratic log differentials and \(24M\) angle variables. There are \(60M\) ordinary and \(36M\) angle rows. We prove nullity \(o(M)\) in this enlarged space. Projection to terminal log variables then proves the theorem. A bounded number of vertices labelled 3 in a single window can instead be handled by deleting their incident equations and the corresponding quadratic sources. Use the signed relations on all remaining complete rows. When stating all angle relations at such windows, take the signed matrix on those complete rows avoiding 3. Under the slow interval hypothesis one can simply discard all windows containing 3 by the Euler gain, apart from a possible endpoint.

In a single window satisfying the stated edge condition, replace the diagonal coefficient in (1) by \(e\), the coefficient of \(x_i\) in (2) by 1 on \(P\) and 0 on \(Q\), and the ratios \(r_i/r_j\) by 1. Indeed \(r_i=p_i\) on \(P\) and \(r_i=\sqrt{p_i}\) on \(Q\). Only \(O_A(1)\) vertices have \(p_i\le A\) for any fixed \(A\), by distinctness on each date. By a diagonal choice of thresholds, outside \(o(M)\) rows all entries differ from the replacements by \(o(1)\) uniformly. Degrees are bounded on both sides, so there the operator norm of the difference is \(o(1)\) by the row and column sum bound. Restore the exceptional rows arbitrarily at a cost of \(o(M)\) in rank. Consequently it suffices for the replacement matrices to have only \(o(M)\) singular values below any threshold tending to zero. We count all singular values on the column side, including zeros.

For the interval assertion each row has \(e_i w_i\) slots and distributes them in groups \(w_j\) along the displayed edges. Thus \(s=160M\) slots per phase are conserved. The double absolute-difference estimate of [cp253 Section 4](../cp253/LOCAL_INDEPENDENCE.md) gives
\[
       \sum_{\text{all edges of the interval}}|\ell_i-\ell_j|
                         \le 4s L_{2n}+L_{2n}.
\]
Indeed the dispersion \(s^{-1}\sum_{a,b}|\ell_a-\ell_b|\) on slots loses at least the sum of within-row ordered differences divided by \(s\) on averaging backwards. The row gains change it by at most twice the total gain. Comparing each output to the mean of its row costs at most the within-row sum, and moving the mean to the source costs at most the gain. This proves the bound. Each edge is counted by at most three windows, so the mean edge error per window divided by \(M\) tends to zero. Markov's inequality and a diagonal choice for the radii give the single-window hypotheses outside \(o(n)\) windows. Equivalently, a positive proportion of windows with fixed positive normalized rank deficit would allow a sequence of such windows satisfying both hypotheses.

## 3. A singular-value lemma with internal blocks

For matrices with \(O(M)\) rows and columns, write property (A) for the following condition. For every sequence \(\eta_M>0\) tending to zero, the number of column singular values at most \(\eta_M\) is \(o(M)\). Equivalently any sequence of subspaces on which the norm ratio \(\|Ax\|/\|x\|\) is uniformly \(o(1)\) has dimension \(o(M)\), by the variational characterization of singular values.

Partition the row and column vertices of an integer matrix into blocks of bounded size, allowing singletons. Retain every nonzero outside the diagonal blocks as an individual edge of a multigraph of blocks. Suppose entries and degrees on both sides are bounded, and for each fixed radius only \(o(M)\) vertices have a cycle in that radius, counting parallel edges as a cycle. Suppose there is a matching saturating the columns. In the square submatrix on the matched rows, fix the matching's external edges and remove their endpoints. Require the remaining internal submatrix of each block to be square with nonzero determinant, using determinant 1 for size zero. Then the matrix has (A).

To prove this, let \(A\) denote the square submatrix, of order \(m=O(M)\). Multiply each external entry by an independent random sign, leaving internal entries unchanged. In the multilinear determinant polynomial the coefficient of the product of the prescribed external signs is, up to sign, the product of their original entries and the internal determinants. This is a nonzero integer. Orthogonality on the sign cube gives a choice \(B\) with \(|\det B|\ge1\). The choice is auxiliary and does not alter the arithmetic data. All signings have norm bounded by a fixed \(C>1\).

For every fixed positive integer \(k\),
\[
              {\rm tr}(A^TA)^k-{\rm tr}(B^TB)^k=o(M).
\]
Here the notation denotes traces of matrix powers. In a closed walk of length \(2k\) based in a tree ball of blocks, each external edge is traversed an even number of times. Such terms agree exactly. All other starts together contribute \(o(M)\) by bounded degree. The comparison applies to every fixed polynomial of the squared singular values. Compare the counts near zero using \((1-z/C^2)^k\). For \(0<\delta<1\) at most \(m\log C/\log(C/\delta)\) singular values of \(B\) are below \(\delta\), by the determinant. Thus for any \(\eta_M\to0\) the count for \(A\) at or below \(\eta_M\), multiplied by \((1-\eta_M^2/C^2)^k\), is at most
\[
       m\left(\frac{\log C}{\log(C/\delta)}+(1-\delta^2/C^2)^k\right)+o(M).
\]
First take a limit superior after division by \(M\), then \(k\to\infty\), then \(\delta\downarrow0\). Adding back rows cannot decrease column singular values. This proves the lemma. The use of short walks is related to the matching and adjacency moment comparison in [Abért, Csikvári, Frenkel and Kun, proof of Theorem 4.1](https://arxiv.org/pdf/1405.3271#page=12). The argument here handles fixed internal submatrices and gives the stated conclusion directly.

Two elementary rules will be useful. Uniformly bounded invertible row or column operations with uniformly bounded inverses preserve (A). A block triangular matrix \(\left(\begin{smallmatrix}D&0\\F&G\end{smallmatrix}\right)\) with bounded norm has (A) if both rectangular diagonal blocks do. Indeed take a subspace of vectors \((u,v)\) on which the whole matrix is at most \(\eta_M\) times the input norm. Requiring \(u\) perpendicular to the right singular subspace of \(D\) for values at most \(\sqrt{\eta_M}\) costs \(o(M)\) dimensions. Then \(\|u\|\le\sqrt{\eta_M}\|(u,v)\|\), so projection to \(v\) is injective and \(Gv=o(1)\|v\|\) uniformly. This leaves \(o(M)\) dimensions by (A) for \(G\).

## 4. Three cycles and the matching

In the replacement system put the \(Q\) angle equations first. Their only columns are \(y_c,y_d\) on their own return layer. This block has (A) by Section 3 with singleton blocks. A matching for targets \(1,\ldots,7\), in order, uses rows
\[
                             17,18,13,14,15,12,16 .
\]
The listed edges lift bijectively, and the support is a subgraph of the dated transfer graph. We may thus set these columns to zero for the other diagonal block by the triangular rule. The \(P\) angle equations now give \(x_P=s_P u\), where \(u=y_b\) for the unique anchor \(b\) reached by \(P\), and \(s_P=S_{Pb}=\pm1\). Eliminate this identity block by bounded operations. Retain \(u\) as one column per anchor and return. The remaining matrix has \(59M=(32+24+3)M\) columns and \(60M\) rows. In each cycle \(r\) the rows are
\[
\begin{array}{ll}
 E:&4x_{E_{r-1},j}-\sum_{Q\leftarrow j}x_Q-\sum_{P\leftarrow j}s_P u_{b(P)},\\
 Q:&2x_Q-\sum_{j\leftarrow Q}x_{E_r,j},\\
 P:&2s_Pu_{b(P)}-x_{E_r,b(P)}-x_{E_r,c(P)} .
\end{array}                                                        \tag{3}
\]
The sums use the actual indicated copies. Group the four \(P\) rows at each anchor with the two columns \(x_b,u_b\). Leave all other vertices singletons.

The external graph of these blocks is locally a tree as required in Section 3. Start from the dated transfer graph and contract the four incoming \(P\)-anchor edges at each anchor. Split each remaining \(Q\) or non-anchor \(E\) vertex into its variable and ordinary row joined by an edge, unless it has no row. At an anchor place its outgoing \(E\) row, if present, outside the block joined by the \(x_b\) edge. Initial anchors have no \(u\) and are ordinary split vertices. These are contractions of disjoint stars of bounded size and splittings into trees of bounded size. Every short cycle in the resulting multigraph requires a cycle within bounded distance in the original, since applying these operations to a tree gives a forest. On the exceptional blocks where two \(P\) contributions coincide in one \(E\) row and one \(u\) column, combine their entries, deleting zeros. This only deletes parallel edges. In the matching below the only external \(u\) pivot uses an \(E\) type with exactly one \(P\) output, so cancellation cannot affect it.

Here is a matching of all columns. A path goes backwards from a terminal \(E\) type. A triple \(i,h,j\) with \(h\) a \(Q\) matches the current \(E\) column \(i\) to row \(Q_h\) and the column \(Q_h\) to the preceding \(E\) row \(j\), then continues with that earlier column \(j\). An endpoint \(j\in\{1,2,3,4\}\) matches to its \(P\) row of type \(7+j\). Use the following eight paths:
\[
 (0,8,1),\ (1),\ (2),\ (3),\ (4,14,2),\ (5,16,3),\
 (6,13,6,12,1),\ (7,18,4,14,2).
\]
For the special first path match terminal \(x_b\) to its type 11 \(P\) row and terminal \(u_b\) through type 8 to the preceding type 1 \(E\) row. The latter uses the unique type 8 edge of type 1 and its destination anchor. On the other two returns match each \(u_b\) to its type 11 \(P\) row. All remaining \(Q\) and \(E\) columns match to their own ordinary row. Each list is applied to all sheets, with every used edge a bijection or a composition of bijections. At each depth the paths visit distinct types. The endpoint sets from latest to earliest are \(\{1,2,3\},\{1,2,3\},\{1,2\}\). In particular no endpoint takes a type 11 row. Internal to each anchor block exactly one pivot remains after the external matches, with entry \(-1\) or \(2s_P\). The unused rows are precisely type 10 \(P\) on return 1.

The lemma applies to (3), hence to the entire replacement system. Section 2 now proves the rank claim at the actual points. The sign changes used for comparison need never correspond to an Eisenstein factorisation.

## 5. Hostile controls and remaining gap

Set terminal \(x_b=-1,\ x_c=1,\ x_d=-2\) identically on sheets. Every \(P\) and \(Q\) output sum at the terminal date is zero. All earlier \(x\)'s and all \(y\)'s can therefore be zero, even in the exact system. The variation integrates over the reals by multiplying terminal labels by \(\exp(-t),\exp(t),\exp(-2t)\), respectively. Disconnected copies allow independent variations, so a repeated disjoint union of the base graph loses at least \(M\) ranks despite the matching. This tests the local tree hypothesis. The variations need not preserve primality. Even zero tangent dimension would allow isolated arithmetic solutions, and a different wiring can be used in another window.

The full left kernel is essential to the formulation. The coefficients for a basis need not stay bounded. One can also retain only short equations with a small *fixed* fraction of additional rank loss. Indeed [cp255 Section 3](../cp255/SPLIT_RANK.md) with \(R=12M\) loses at most \(8M\log4/\log(T+1)\) dimensions per return for entries of magnitude at most \(T\). Taking the images of these three subspaces by the pullback loses at most the sum of their codimensions. For each fixed \(\epsilon>0\) choose \(T\) accordingly. Then the pulled-back rank is at least \((8-\epsilon)M\) on all but \(o(n)\) windows. Cubing the signed products as in cp255 gives polynomial equations of individual degree at most \(3T\) in the quadratic primes before solving the ordinary equations. There is no assertion of bounded support or a bound on simultaneous total degree after elimination.

The useful next question is whether congruences or height estimates on the remaining thin sets force a cost per cycle. The result has no hypothesis of a spectral gap, fixed permutations or bounded bead size. It applies to a proposed necklace only if the displayed incidence and the stated tree hypothesis hold. Arbitrary five-role rewiring, arbitrary exponents and unrestricted exponential growth remain open.

## Reproduction

Run `.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp256/routes.py` from the problem directory. The [script](../../experiments/cp256/routes.py) and [matching receipt](../../experiments/cp256/MATCHING.json) check the row lists and balances, every matched column and unused row of (3), all anchor sign choices layer by layer, the terminal null vector and the [cp255 correction](COUNT_CORRECTION.md). The older routing receipts are exploratory counts before the final matching check. The fractional routing in the script is not needed for the proof. The limiting spectral argument and the arithmetic reduction are paper results. No Lean formalisation or independent acceptance is claimed.
