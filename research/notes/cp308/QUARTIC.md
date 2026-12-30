# The relative integer window of total 18

Codex, solo solver. Unconditional paper proof with a finite enumeration, pending independent review. This is a second application of retaining relative heights and using complete cyclotomic rows. The 18-slot argument uses a quartic ideal relation and reduction at 7. It does not require the small absolute log errors used by [cp290 Theorem 3](../cp290/REAL_BOUNDARY_AND_RESULTANTS.md).

## 1. Statement

Let \(a_0>1,\ a_{t+1}=\sigma(a_t)\). Use all full prime powers \(p_{ti}^{e_{ti}}\parallel a_t\) and actual \(m_{tij}=v_{p_{t+1,j}}(U_{e_{ti}+1}(p_{ti}))\), with \(U_d(p)=1+\cdots+p^{d-1}\). Let
\[
 w_{ti}\in\mathbb Z_{>0},\qquad
 \sum_i e_{ti}w_{ti}=18,\qquad
 \sum_j m_{tij}w_{t+1,j}=e_{ti}w_{ti}.                              \tag{1}
\]
There is no sequence of windows \(0\le t\le400\) as above with \(X\to\infty\) and \(p_{ti}=X^{w_{ti}+o(1)}\) uniformly. Consequently (1) alone bounds the number of steps by an absolute constant, uniformly in the initial integer and the terminal log height. See the passage from relative windows to intervals in [WINDOWS](WINDOWS.md).

## 2. Finite reduction

On a hypothetical sequence extract all finite data. The odd square, width, full column, order, power and composite factor tests in [WINDOWS](WINDOWS.md) apply. For a component \(\Phi_j(p)\) of a row of weight \(w\), assigned columns of weights \(v\) have total weighted multiplicity \(\varphi(j)w\). The possibilities for its recipients are disjoint from the other components and each of their full exponents plus one is coprime to \(j\). Whole rows have gcd one. We may weaken some component gcd tests. There is no restriction on the number of distinct primes of equal limiting weight.

Here are the additional filters used by [slots.py](../../experiments/cp308/slots.py).

* If two distinct quadratic suppliers of weights strictly below \(v\) enter one column of weight \(v\), both are smaller than the receiving prime \(q\) for large \(X\). They are the two roots of \(F\bmod q\) and would sum to \(q-1\). Both are \(2\bmod3\) by avoidance of 3 whereas \(q\equiv1\bmod3\). This is impossible.
* Take all suppliers with the same exponent \(e\) and multiplicity at least \(k\) in the column. For each vector of nonnegative powers of these suppliers of total weight **strictly less** than \(kv\), its prime product is below \(q^k\) for large \(X\). Different vectors give different residues by unique factorization and size. Each is killed by \(e+1\) in the unit group modulo \(q^k\). Since \(q>e+1\), reduction and simple lifting give at most \(e+1\) possibilities. Count the vectors including the empty product by adding one geometric series at a time, truncated at \(kv-1\). It suffices for the computation to test \(k\)'s which occur as multiplicities. Both filters deliberately permit equality at the size cutoff.
* For two quadratic rows in order of increasing weight \(x\le y\), if the multiplicities agree modulo two write \(F(p)=g u^2,\ F(r)=g v^2\), with \(g\) the gcd and \((u,v)=1\). If the actual larger prime is \(r\), the integer
\[
           v^2(2p+1)^2-u^2(2r+1)^2=3(u^2-v^2)
\]
has negative sign. Equivalently the positive difference \(u(2r+1)-v(2p+1)\) times the sum is \(3(v^2-u^2)\). Hence \(v\gg p\). If \(x<y\) this forces the exponent of \(v\), namely \(\sum_j (m_{rj}-m_{pj})_+ w'_j/2\), to be at least \(x\). For equal weights the shared odd entries give \(g\ge X^{1-o(1)}\), so **both** square multipliers have exponent at most \(x-1/2\), a contradiction in either ordering. For coordinatewise domination we also retain the stronger [cp230 §1](../cp230/QUAD_RATIO.md) inequality \(y\ge3x\).

The program calls the row enumeration, shape generator and modular functions of [cp290](../../experiments/cp290/verify_integer_s18_s20.py) in memory, replacing the absolute-tolerance column and quadratic tests by precisely the relative tests above. It enumerates every shape of pairs \((e,w)\), every allowed target row of weight \(ew\) and all assemblies filling the column capacities. Sorting rows and columns of identical types simultaneously is justified by taking the least row-major representative. A column inversion decreases this representative at the first differing row. Equal rows within one source type are impossible by monotonicity. The later canonicalization permutes only equal types. The two modular stages forget the assignment of equal types and use the same pruning principle as [WINDOWS](WINDOWS.md), without any additional adjacent linear tests. The bound on radius charges both ends of every joint round twice, including its last check.

The [log](../../experiments/cp308/slots18.log) records 142 shapes, 9,338 matrices, 7,092 after deleting shapes without two-sided support, 223 after the first joint stage and **five** after the second. The radius is at most 104, leaving at least 190 of the original 398 eligible edges. Write
\[
 A=((2,1),(2,2),(6,1),(6,1)),\qquad
 B=((2,1),(4,1),(4,1),(4,1),(4,1)).
\]
With each string denoting a row, [the final list](../../experiments/cp308/s18_1.json) is
\[
\begin{array}{c|l}
 A\to B&00011,\ 00103,\ 03120,\ 21210\\
        &00011,\ 00103,\ 03210,\ 21120\\
 B\to A&0011,\ 0102,\ 0111,\ 1012,\ 1030\\
        &0011,\ 0102,\ 0120,\ 1003,\ 1030\\
        &0011,\ 0102,\ 0120,\ 1012,\ 1021 .
\end{array}                                                        \tag{2}
\]
No ordering of a repeated type is inherited across two steps.

## 3. A forced exceptional residue

Take an interior \(A\to B\to A\). Both incoming matrices force the quadratic prime and at least three quartic primes at \(B\) to equal 1 modulo 7 by order seven. Denote the four quartic primes, in the **outgoing** order, by \(p_1,\ldots,p_4\), the last \(A\) by \(a,b,c,d\), and put \(G=U_5\). The first outgoing row gives \(cd=3\bmod7\). Neither \(c\) nor \(d\) is 1 modulo 7 by the following date. All residues are units and all packets are units. The possible residues are
\[
\begin{array}{c|c|c}
\text{outgoing case in (2)}& (p_1,p_2,p_3,p_4)&(a,b,c,d)\\ \hline
0&(1,3,1,1)&(5,3,2,5)\\
1&(1,1,1,3)&(5,3,5,2)\\
1&(1,1,3,1)&(5,3,2,5)\\
2&(1,1,1,3)&(5,3,2,5)\\
2&(1,1,3,1)&(5,3,5,2).
\end{array}
\]
[quartic.py](../../experiments/cp308/quartic.py) checks the entire table directly by substituting the six nonzero residues in (2). In particular one exceptional row has residue 3. It belongs to the first pair in case 0 and to the second pair in cases 1 and 2.

## 4. Eliminating three columns in the fifth cyclotomic field

Let \(\zeta\) be a primitive fifth root of unity, \(K=\mathbb Q(\zeta)\), \(\tau(\zeta)=\zeta^2\), and
\[
              R_i=(p_i-\zeta)/(p_i-\zeta^{-1}).
\]
Complex conjugation is \(\tau^2\), so \(\tau^2 R_i=R_i^{-1}\). For a Gaussian integer \(s+t\mathrm i\) write \(R^{s+t\mathrm i}=R^s(\tau R)^t\) on this multiplicative group. This is just notation for the Galois action, with \(\mathrm i^2=-1\). It also acts on the antisymmetric finite divisors of these elements.

All four target primes are \(1\bmod5\), since each receives a quartic factor and exceeds 5. They split completely in \(K\). For each column \(q\) choose one prime ideal \(\mathfrak q\) above it. In the basis
\[
 [\mathfrak q]-[\bar{\mathfrak q}],\quad
 [\tau\mathfrak q]-[\overline{\tau\mathfrak q}]
\]
identify a pair of coefficients with one Gaussian integer. Then \(\tau\) multiplies by \(\mathrm i\). The entry of the divisor of \(R_i\) at column \(q\) is \(m_{iq}\) times a Gaussian unit. Indeed exactly one of the four distinct primitive roots becomes \(p_i\bmod q\) at a chosen prime, so the full multiplicity of \(q\) in \(G(p_i)\) lies at one prime in \(p_i-\zeta\). The denominator contributes at its conjugate. There are no other columns by completeness and the norm.

Rotate each of the first two rows by a unit so its \(b\)-entry is 1, and each of the last two so its \(a\)-entry is 1. Subtract within pairs, first minus second, obtaining two divisors supported on \(c,d\) with \(d\)-entries \(D_1,D_2\). The four original \(d\)-multiplicities are respectively
\[
          (2,1,2,0),\qquad (2,0,3,0),\qquad (2,0,2,1).
\]
Thus in case 0, \(D_2\) is twice a unit. In cases 1 and 2, \(D_1\) is twice a unit. Form \(D_2\) times the first difference minus \(D_1\) times the second. In the resulting product \(W=\prod R_i^{C_i}\) the exceptional row of §3 has coefficient **twice a Gaussian unit**. All coefficients are bounded absolutely, with no restriction on which roots occur in the individual columns. The only possible remaining divisor is in column \(c\), with Gaussian coefficient \(E\).

**If \(E\ne0\)**, replace \(W\) by \(W^{\bar E}\) using Gaussian conjugation on the exponent. This isolates the chosen antisymmetric pair at \(c\) with positive multiplier \(k=E\bar E\), a bounded integer. The four inputs and \(c\) all have size \(X^{1+o(1)}\). By [cp258 §2 (2)](../cp258/CYCLOTOMIC_GROWTH.md) at index 5 the log reciprocal of the sum of absolute coefficients divided by their own input primes is at most \((2+\epsilon)\log c/4+O(1)\). The left side is \((1+o(1))\log X\), impossible for \(\epsilon=1\).

Here is a direct verification of the approximation input for this use. Write \(U=W^{\bar E}\). All embeddings of \(U\) are within \(X^{-1+o(1)}\) of 1, by the fixed number and size of the exponents. By pigeonhole on the four basis coefficients in \([0,\lfloor c^{1/4}\rfloor]\) modulo the chosen prime over \(c\), take a nonzero algebraic integer \(\pi\) divisible by that prime with every conjugate \(O(c^{1/4})\). Its ideal equals that prime times an integral ideal of bounded norm. Thus \(z=\pi/\bar\pi\) has absolute projective height \(H(z:1)\ll c^{1/4}\) by the norm of its denominator ideal and absolute value one at infinity. Its valuation at the chosen prime is 1 for large \(c\). The fractional ideal of \(U/z^k\) lies in a fixed finite set. So does \(U/z^k\) itself, by clearing a bounded common denominator and bounding every conjugate. For each embedding \(\sigma\), \(\sigma z\) is therefore within \(X^{-1+o(1)}\) of one of finitely many fixed algebraic numbers, by taking a nearest \(k\)-th root of \(\sigma(z^k/U)\). Take a fixed normal extension containing all these numbers and pass to one fixed choice at each archimedean place. At the place represented by \(\iota\) use the forms \(Z-\iota^{-1}(\alpha_\iota)Y,Y\), with \(\alpha_\iota\) the chosen approximation target for \(\iota(z)\). The product of their normalized ratios at \((z,1)\) is at most \(X^{-1+o(1)}<H(z:1)^{-3}\), since the archimedean weights sum to one. The dimension-two Subspace Theorem gives finitely many projective points, incompatible with the changing prime of valuation 1. See [Evertse and Ferretti, §1.1, (1.1)](https://arxiv.org/pdf/1008.2340#page=2). All forms are fixed on the subsequence, and their determinant is 1.

**If \(E=0\)**, \(W\) is a unit with all conjugates of absolute value one. Such elements in this fixed field form a finite set by bounded integral characteristic polynomials. Since \(W\to1\), it is exactly 1 eventually. Reduce at 7, where all denominators and numerators are units. In \(\mathbb F_7[Z]/(\Phi_5)\) the class \(z\) of \(Z\) has order five, and the ring is a field since 7 has order four modulo 5. When \(p_i\equiv1\bmod7\), \(R_i\) reduces to \(-z\), killed by 10, including all its conjugates. Raising the relation to the tenth power leaves a conjugate or inverse of \(((3-z)/(3-z^{-1}))^{20}=1\). But
\[
                  (3-z)^{20}-(3-z^{-1})^{20}=6+5z+4z^2+z^3\ne0 .
\]
The [exact reduction](../../experiments/cp308/quartic.log) also checks this by the binomial theorem. This last contradiction eliminates every interior \(A\to B\to A\) in (2), proving the relative window claim.

The argument uses the residue of the exceptional **source**, full valuations and the small size of the surviving column. No assertion is made about a step with unspecified additional factors, or about uniformity in an increasing number of columns.
