# Cp260. Normalized analytic equations along a slow path with integer weights

Solo paper candidate, independent review pending. This applies [TORUS](TORUS.md) and [CONTRACTION](CONTRACTION.md). It concerns a stationary law extracted from actual inclusive divisor-sum intervals with mean log gain tending to zero. It uses the [cp257](../cp257/STATIONARY_ERRORS.md) setup, including finite shapes, connectedness and positive normalized prime log shares \(u_{ti}=\lim\log p_{ti}/L_t\), with \(L_t\) the component log size. Sampling and limits refer to simultaneous actual realizations, as in that note.

In this note assume also that all ordinary matrices are square invertible and that some fixed positive integer \(S\) makes \(l_{ti}=S u_{ti}\) positive integers at every date. This can be imposed on an invariant part of the law, partitioning by the least possible \(S\) if necessary. Thus \(e_t^T l_t=S\) and \(A_t l_{t+1}=l_t\), where \(A_t=E_t^{-1} M_t\). All lists have bounded entries on each such part. The integer condition is on the limiting fractions, with no hypothesis of closeness to powers at bounded additive distance. By cp257 §3 the ratios to these powers converge to one.

## 1. The normalized germs and their identification

Write
\[
 z_t=a_t^{-1/S},\qquad
 x_{ti}=\log(z_t^{l_{ti}} p_{ti}),\qquad
 H_t=\{x:e_t^T x=0\}.
\]
The samples have \(z_t\to0,\ x_t\to0,\ x_t\in H_t\). Normalize the exact single-date equality locus of dimension \(h\) by these coordinates and take closure at \(z=0\). This is an algebraic construction in \(z,\exp x\). Equivalently take the weighted degeneration of TORUS §2 and slice by \(\prod_j(\exp x_j)^{e_j}=1\) on the local chart. The action \((z,\exp x)\mapsto(cz,c^l\exp x)\) preserves the degeneration and multiplies the slicing monomial by \(c^S\). Hence locally near the identity the degeneration is a product of that slice and a smooth parameter. In particular there is no extra vertical component, the slice has pure dimension \(h\), and its special fiber has pure dimension \(h-1\). At one date the largest-weight filtration is exactly the comparison filtration of TORUS, since all log discrepancies \(x_i\) tend to zero.

Record the local irreducible analytic component \(G_t\) carrying the samples at the normalized origin. More precisely one may add to the stationary sampling all membership bits for representatives in small neighborhoods of the finitely many local components for each possible rational equality ideal, shape, subset of labels and integer scaling. This is a countable collection. There is no decision procedure needed for these bits. Along any realizing sequence the normalized point eventually lies in the chart, on the algebraic locus, and is smooth there. Indeed the exact samples avoid every fixed proper algebraic subset of the irreducible equality locus, and the normalization off \(z=0\) is locally an unramified choice of a root of the total monomial. At smooth points only one local component is present. Thus the eventual membership selects one germ measurably. Make the same choices for joint windows using a common scale at the terminal date. Their normalized charts tend to the origin since component log gains tend to zero on every fixed window.

The actual ordinary inverse carries \(G_{t+1}\) isomorphically onto \(G_t\). Here is the local calculation. In the formula let \(z,x\) denote the later variables and let \(\xi_i=\log(z^{l_{ti}}p_{ti})\) use the later scale on the earlier inputs. With
\[
 g_i=\log\left(1+\sum_{k=1}^{e_{ti}} z^{k l_{ti}}\exp(-k\xi_i)\right)
\]
the equations are
\[
  \xi=A_t x-E_t^{-1}g,\quad
  z_t=z\exp(\textstyle\sum_i g_i/S),\quad
  x_t=A_t x-\sum_i b_{ti}g_i,\qquad
  b_{ti}=\frac{\mathbf e_i}{e_{ti}}-\frac{l_t}{S}.                  \tag{1}
\]
Here \(\mathbf e_i\) is the coordinate vector, and \(b_{ti}\in H_t\). The implicit system for \(\xi\) has identity derivative in its unknowns at \(z=0\). It gives the positive branch on real samples. The normalized map is an ambient biholomorphism since \(A_t:H_{t+1}\to H_t\) is invertible. The whole normalized joint germ carrying the samples is a component of the graph over \(G_{t+1}\) of the same dimension. Indeed the joint locus has dimension \(h\) by integrality, and normalization with common terminal scale has the same product description by the scaling action. Projection is one-to-one on this chart by the implicit system. Its projections must be the selected germs by dimension and membership at late smooth samples. Thus the identification holds as a germ. The same argument applies to an arbitrary fixed word. Each coefficient of positive order in (1), after subtracting the displayed linear terms, is an exponential polynomial with rational frequencies in \(x\) by recursive substitution. The property persists under any fixed composition.

## 2. Why the special planes exist

Use the identifications over arbitrarily long words starting at \(t\). Each irreducible component of the special fiber of \(G_t\), after adjoining the local scaling parameter, gives a local component of the initial locus \(Y_{[t,t]}\) through one. It is contained in \(Z_{t,v}\) for every \(v>t\). Indeed extend it via the inverse chart isomorphisms to the selected joint normalized germ, then undo the slice by the scaling action. The special equations of this whole window are precisely the initials of TORUS §2, since the weights on the whole window realize the comparisons. The logarithmic coordinates of all lifted labels tend to zero at the special origin, so the local components used belong to components through one. Taking the stabilized closure proves the inclusion. By TORUS, \(Z_t\) is a finite union of \(h\)-dimensional subtori. On the local logarithm chart these are rational linear spaces, and slicing removes one dimension because they contain \(l_t\). Equality of dimensions therefore gives a union of rational \((h-1)\)-planes for the special fiber of \(G_t\), as a set. No reducedness of the initial ideal is assumed.

## 3. A smooth graph on the actual branch

Almost surely there are arbitrarily late returns to the very same \(G_t\), exponents and weights by countability and stationarity. By [cp258 RETURN §2](../cp258/RETURN.md), along those returns the matrices \(A[t,v]\) converge to \(l_t e_t^T/S\). Thus on \(H_t\) a sufficiently late return has derivative in the \(x\) variables of spectral radius strictly less than one. No rate is needed. Formula (1) gives a self-map as in CONTRACTION §1 with \(m=\min_{s,i}l_{si}\ge1\). This is a statement about analytic equations on a germ. It does not assert that an actual orbit repeats its word.

Apply CONTRACTION. At every date there is a single rational \((h-1)\)-plane \(D_t\subseteq H_t\), with
\[
             A_t D_{t+1}=D_t,\qquad
             x_t=y_t+N_t(z_t,y_t),\quad y_t\in D_t,                  \tag{2}
\]
in rational linear coordinates using a complement chosen by a fixed rule. The normal function is analytic, is \(O(z_t^m)\) locally, and has exponential polynomial Taylor coefficients in \(y_t\). We use both the complementary representative and its class in \(H_t/D_t\). All these data range over a countable list. They pertain to the actual sample germ even when branches of the special fiber could initially have met at the identity.

## 4. The coefficient at the least weight still visible in the quotient

Suppose some \(b_{ti}\notin D_t\), and put
\[
               m_*=\min\{l_{ti}: b_{ti}\notin D_t\}.
\]
This invariant number may be used after conditioning. Call an occurrence active if \(l_{ti}=m_*\) and \(b_{ti}\notin D_t\). On the quotient let \(\bar A_t:H_{t+1}/D_{t+1}\to H_t/D_t\) be induced by \(A_t\), and use bars on the classes of vectors. Put \(B_t=A_t|_{D_{t+1}}\).

Then every \(N_t\) is \(O(z_t^{m_*})\). Indeed the full Euler corrections from lower labels vanish in the quotient by definition, regardless of their size in the tangent directions. If all lower normal coefficients vanish at every date, at order \(k<m_*\) the coefficient \(P_t(y)\) obeys \(P_t(B_t y)=\bar A_t P_{t+1}(y)\) by (1). At a late return to the same germ this is homogeneous equation (2) in CONTRACTION, with both induced matrices strictly spectrally contracting by the preceding paragraph. Thus the coefficient vanishes. This proves the assertion by induction. Changes of the tangent parameter of positive order in \(z\), and \(z_t/z_{t+1}=1+O(z_{t+1})\), enter no first nonzero coefficient.

Write \(P_t\) now for the coefficient of order \(m_*\), an exponential polynomial. For \(\lambda_{ti}\) the restriction of the \(i\)-th coordinate to \(D_t\), (1) gives
\[
 P_t(B_t y)=\bar A_t P_{t+1}(y)
             -\sum_{i\ \mathrm{active\ at}\ t}
                    \bar b_{ti}\exp(-\lambda_{ti} B_t y).             \tag{3}
\]
In particular an active occurrence need not be absolutely minimal among all primes. The lower-weight terms can move the tangent variables. They have zero normal component. For any active index and an actual sample,
\[
 p_{ti}=z_t^{-m_*}\exp(\lambda_{ti} y_t)+O(1) .
\]
Using this formula across dates requires controlling the changes in both the scale and the tangential parameter. The next argument uses the original log primes, in which the lower-weight contributions must be accounted for again.
