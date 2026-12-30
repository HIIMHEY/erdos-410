# Four quadratic rows at the relative height boundary

Codex, solo solver. Unconditional paper argument, pending independent review. This uses the signed factorization in [cp249 §1](../cp249/EISENSTEIN_RIGIDITY_AND_Q5.md) and the shared-root idea of [cp253 §2](../cp253/LOCAL_INDEPENDENCE.md). The estimates below need neither Roth's theorem nor a conjecture on radicals. All heights are logarithms to base \(X\) in a limit \(X\to\infty\) along a sequence. In particular \(p=X^{x+o(1)}\) specifies an exponent, and equality of exponents need not mean that the prime ratio is bounded.

## 1. A two-row test for a signed dependence

Use complete factorizations of \(F(p)=p^2+p+1\), with 3 absent, on distinct positive primes \(p\) tending to infinity. All factors \(q\) are \(1\bmod 3\) by order and split in the Euclidean ring \(\mathbb Z[\omega]\), where \(\omega=(-1+\sqrt{-3})/2\). Indeed the polynomial for \(\omega\) has two distinct roots modulo \(q\), and rounding two lattice coordinates gives Euclidean division. Choose a generator above each \(q\) and denote its argument by \(\theta_q\). The factors \(p-\omega\) and \(p-\bar\omega\) are coprime since their difference has norm 3. Thus the multiplicity in the rational factorization goes entirely on one side above \(q\). If \(V_p\) is the row of those multiplicities with the corresponding signs, then
\[
 V_p\theta\equiv-\alpha(p)\pmod{\pi/3},\qquad
 \alpha(p)=\arctan\frac{\sqrt3}{2p+1}.
\]
The ambiguity is the argument of a unit.

Take a bounded number of rows with bounded integer multiplicities. Pass to a subsequence with the signed matrix fixed. Every fixed integer row relation gives the same exact linear relation on their \(\alpha\)'s for all large realizations, since the sum tends to zero. Hence in the support of any nontrivial relation the minimum limiting source exponent is attained at least twice. Otherwise its term dominates, by \(\alpha(p)\sim\sqrt3/(2p)\).

**Pair bound.** Suppose exactly two rows at the minimum \(r>0\) occur, at distinct primes \(a,b\). Write \(h,k\) for their nonzero coefficients. Suppose they share a prime \(q=X^{w+o(1)}\), \(w>0\). If the other rows have exponents at least \(s>r\), then
\[
                         s\le 2r-w/2.                              \tag{1}
\]
In particular those two rows alone cannot give a relation. Sharing any one prime suffices, even in the presence of other shared factors and unequal coefficients.

Put \(A=2a+1,\ B=2b+1\). The two squares are \(-3\bmod q\), so \(B\equiv \epsilon A\bmod q\) for some sign. Set \(D=hB+kA\). If \(\epsilon h+k\ne0\), then
\[
                  q\mid D^2+3(\epsilon h+k)^2.
\]
The integer on the right is positive and \(|D|\gg_{h,k}\sqrt q\) for large \(q\). If \(\epsilon h+k=0\), then \(D=h(B-\epsilon A)\) is a nonzero multiple of \(q\) since \(a,b\) are distinct and positive. The same lower bound follows. On the other hand the exact angle relation and the Taylor remainder at zero give
\[
 \frac{|D|}{AB}=\left|\frac hA+\frac kB\right|
           \ll X^{-s+o(1)}+X^{-3r+o(1)}.
\]
Consequently \(\min(s,3r)\le2r-w/2<3r\), proving (1). With no other rows one may take any \(s\).

## 2. All three forward matrices

Use \(A=(2,2,2,2)\), \(B=(4,4,6)\) for exponent shapes, resetting the letters \(A,B\). Up to separate permutations at equal exponents, the three \(A\to B\) matrices of [cp296 §2](../cp296/THRESHOLD_50_3_AND_ODD_SLOTS.md) have common first two rows and the following last two rows, in the displayed order.
\[
\begin{array}{c|cc|cc}
 &a&b&c&d\\ \hline
 M_0&011&101&032&302\\
 M_1&011&101&120&214\\
 M_2&011&101&122&212
\end{array}
\]
Each string is a row of three multiplicities. Let \(u,v,w\) be the limiting log coordinates of the receiving primes in that order, all at least 1, and assume \(H=4u+4v+6w\le18\). Hence \(w\le5/3\), \(u,v\le2\). Source coordinates are half the row dot products with \((u,v,w)\). The first two are \((v+w)/2,(u+w)/2\). Their packets share the third receiving prime.

Modulo two the four rows are \(011,101,010,100\) up to the last swap. Every three form a basis. This remains true modulo two after any signing, so the four signed rows have an integer relation with **all four coefficients nonzero**, given by their alternating three-row determinants. These coefficients are absolutely bounded. There are no exterior columns in these complete rows.

The last two sources are strictly larger in exponent than either of the first two. For \(M_0,M_2\) their doubled exponents are at least 5 while the first two are at most \(11/3\). For \(M_1\), subtracting the first two doubled exponents from \(u+2v\) gives \(u+v-w,2v-w>0\), and the fourth exceeds the third by \(u-v+4w>0\). By §1 the first two exponents therefore agree and \(u=v=z\), say. Apply (1) with \(r=(z+w)/2\). In \(M_0,M_2\) the third and fourth coordinates are \(3z/2+w>z+w/2=2r-w/2\), impossible. In \(M_1\) the third coordinate is \(3z/2\), so
\[
                    3z/2\le z+w/2,\qquad z\le w,\qquad w\ge H/14. \tag{2}
\]

## 3. Mixed blocks and arbitrary alignments

Consider any \(A\to B\to A\to B\) with the forward matrices of §2 and a middle \(B\to A\) whose exponent-six row sends exactly two unit copies to distinct primes. In particular all three reverse matrices of cp296 have this property. Total limiting height is conserved. Denote the last \(B\) coordinates by \(u',v',w'\). The sum of the two largest doubled coordinates at the second \(A\) is \(3(u'+v')+4w'\) in all three cases. Therefore
\[
          12w\le 3(u'+v')+4w'=3H/4-w'/2,\qquad w<H/16 .
\]
This contradicts (2) at the first \(B\). The estimate uses only the two largest available values, so it permits every permutation at the shared layers. Neither a fixed letter nor equality in the height floor from cp296 is needed.

In particular the audited six-matrix reduction at \(50/3\) already proves unconditional exclusion of that endpoint for 401 dates. This supplies an arithmetic obstruction beyond [cp302 §§1–2](../cp302/REPAIRS.md) and leaves intact the positive-real examples. The same local argument works with any exterior suppliers as long as the four quadratic packets are complete on the three columns, their limiting exponents satisfy the stated bounds, and the middle and final steps give the displayed height inequality.
