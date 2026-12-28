# A changing schedule separating the two tests

This is a symbolic control inspired by [cp231 §1.2](../cp231/BARRIER_AND_SLOPE.md). It is not an actual orbit. The local residue checks here use the same matrices and residues on every visit for five moduli. No assertion about other moduli, or about all tests from cp231, is made. In particular the leading sizes of cp231 do not by themselves fix integral matrix entries: solving its real-valued equalities for \((m_1,m_2,m_3)\) at \((23,12,3)\) gives \((34572,18492,3216)/35\).

Use the phase exponents \(Q=(2,2,1608)\), \(R=(4,4,12)\) and the following full valuation matrices from Q to R and R to Q:
\[
 A=\begin{pmatrix}2&1&5\\1&2&7\\1&1&0\end{pmatrix},\quad
 B_a=\begin{pmatrix}1&1&a\\1&0&1521-a\\0&1&87\end{pmatrix},
 \qquad a\in\{959,989\}.
\]
The column totals agree with the receiving exponents. Identify the two choices with the digits 0 and 1 of the Thue–Morse sequence respectively. The word is \(B_{a_0},A,B_{a_1},A,\ldots\), with consistent indices. The replay checks nonzero residues of every packet, every row product equality and the order-imposed recipient residues at moduli \(3,5,7,11,13\) with one common choice for both digits.

Normalize real weights to total 176. Write \(D_Q,D_R\) for the diagonal exponent matrices. For R weights
\[
 r=(u,44-3v-u,v),\qquad 22.8\le u\le23.2,\quad2.9\le v\le3.1
\]
put \(q=D_Q^{-1}Ar\) and \(K_a r=D_R^{-1} B_a q\). Both maps preserve the rectangle; their first-coordinate images are disjoint, one below 22.9 and the other above 22.9. This is checked at the four corners by affine linearity. They are invertible. In mass coordinates \(D_R K_a D_R^{-1}\) they are positive column stochastic matrices, so their successive backward products contract by a common factor strictly below one per pair in 1-norm on equal-total vectors. Thus every infinite digit schedule has a unique consistent sequence of normalized nonnegative weights, given by nested images of the full simplex. It lies in the rectangle since one can start in the rectangle at every terminal time. All Q and R coordinates have fixed positive lower bounds.

Every R vector determines the current digit by separation, then the next R vector by inversion. If positive integer weights of bounded total served forever, normalization would give a finite set of R vectors, so a repetition would force eventual periodicity of the digit schedule. The same obstruction applies to arbitrarily long windows of any fixed weight bound in this language: take a subsequential limit with the same bound by diagonal extraction. An eventually periodic limit would force the whole language periodic by uniform recurrence.

For completeness the binary sequence has digit equal to parity of the number of ones in the binary expansion of the position, starting at zero. An eventual period d would force equality at \(2^k-d\) and \(2^k\) for all large k, impossible since the first digit alternates with k by bitwise complementation of \(d-1\) in k bits. This sequence is fixed by \(0\mapsto01,\ 1\mapsto10\). Both third-level images contain every binary pair. Each length-l factor lies in the image of a pair at level j with \(l\le2^j<2l\), hence occurs in each level-\((j+3)\) block and in every factor of length \(32l\). Interleaving the constant A multiplies the recurrence constant by at most a fixed factor. Thus [RECURRENCE](RECURRENCE.md) applies even though [SHARED](SHARED.md)'s weight premise fails.

This control keeps a single forward schedule. Arbitrary choices of digits still admit the real leading sizes and the same five residue tests. By contrast, concatenating \(0^j1\) for \(j=1,2,\ldots\) fails linear recurrence as well as eventual periodicity. It has long constant stretches, so this latter observation alone does not show resistance to tests for shorter subwords. None of the real leading sizes or modular assignments implies exact prime realizability.
