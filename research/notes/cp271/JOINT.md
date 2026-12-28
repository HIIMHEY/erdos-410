# Joint cyclotomic pullbacks with an affine column

Solo solver paper work for inclusive sigma, independent review pending. The goal is to bound the number of updates by \(O(1+\log a_N)\). The results here give obstructions to finite words and rank certificates for actual tangent spaces. [Covers](COVERS.md) gives an application to residence. There is no claim for every word.

## 1. The two readings of the same transfer word

Use the full exponents 4 and 2 on a segment avoiding 2, 3 and 5. Restrict to one alternating part and use interior dates with predecessors and successors present, so each high base \(h\) has \(h=1\bmod 3,\ h\ne1\bmod5\), and each quadratic base \(p\) has \(p=-1\bmod3,\ p=1\bmod5\). For clarity, these conclusions use the prime index order test on incoming factors and the exclusion of 3 or 5 on outgoing factors. At endpoints one can instead require these residues and the full transfers explicitly. Write
\[
 G(h)=1+h+h^2+h^3+h^4=\prod_i p_i^{A_{hi}},\qquad
 F(p_i)=1+p_i+p_i^2=\prod_j h_j^{B_{ij}}
\]
on the successive half steps. The last high tuple is a new tuple. Matrix sizes can change. Keep all valuations.

Put \(\omega^2+\omega+1=0,\ \delta=\omega-\bar\omega,\ R(y)=(y-\omega)/(y-\bar\omega)\). At a quadratic date use the signed matrix \(S\) of \(p_i-\omega\) as in [cp255](../cp255/SPLIT_RANK.md). If \(p_i=G(h)\) is a prime output at the preceding date, one may also use the signed row of \(h-1-\omega\) from that splitting, denoted by \(W_i\). This is a factor because \(G(1+\omega)=\omega\). Use the unsplit row and this extra factor, an invertible row change from using the two parts. The extra factor has norm \(F(h-1)\) dividing \(F(p_i)\), with no factor 3. Each marked coordinate has its own high source, since \(G\) is strictly increasing on positive integers.

For every integral left relation \(a^TS+b^TW=0\), with \(b\) supported on the marks, unique ideal factorization gives
\[
 U=\prod_i R(p_i)^{a_i}\prod_{i\ {\rm marked}} R(h_i-1)^{b_i}\in\mu_6. \tag{1}
\]
Indeed the finite valuations cancel and the Eisenstein units are the six roots. There is no bound on coefficients or support. At the sample this relation has logarithmic differential, divided by \(\delta\),
\[
 \sum_i a_i\,\frac{p_i}{F(p_i)}\,d\log p_i+
 \sum_{i\ {\rm marked}} b_i\,\frac{h_i}{F(h_i-1)}\,d\log h_i .          \tag{2}
\]
Here one differentiates the equation with its unit fixed. Ordinary transfers pull back log differentials by
\[
 J=\operatorname{diag}\left(\frac{U_e(s)}{sU_e'(s)}\right)M,\qquad U_e(s)=1+\dots+s^e. \tag{3}
\]
Choose any finite list of observations (2) on the word. Compose each with all maps (3) up to the same terminal tuple. Stack the resulting rational rows to form \(D\). Its rank is exactly the observation rank after ordinary elimination at the sample. No sum of date-wise ranks occurs. In particular the unsplit contribution one step later is \(a^T\operatorname{diag}(1/(2p_i+1))B\).

### The finite-place theorem

All these entries have denominators coprime to 15. For each \(l=3,5\) the following algorithm computes a matrix \(D_l\) and a column \(f_l\) from multiplicities, orientations and residues alone.

* \(D_l\) is the reduction of \(D\) modulo \(l\). Its rank is a lower bound on the actual joint real rank. One can use the algorithm for a selected subset of the observations.
* If \(\operatorname{rank}[D_l\ f_l]>\operatorname{rank} D_l\), the word has **no actual realization** with these residues and orientations. This holds without height, width, mixing, or a nonsingular ordinary transfer hypothesis.
* The unit comparison (5) below applies before the rank test. When using all left relations modulo \(l\), take the reduction of the integral kernel. It may be strictly smaller than the kernel computed after reducing the signed matrix. Full column rank modulo \(l\) is sufficient for equality, by solving for pivot entries using a minor prime to \(l\), then clearing its determinant.

## 2. Computation at 3

Use digits \(x=(h-1)/3\) on high labels, \(y=-(p+1)/3\) on quadratic labels, taken modulo 3. At a high, low, high triple write \(x'\) for the last digit vector. Expansion modulo 9 gives
\[
                     y=B x',\qquad x={\bf1}-A y.                       \tag{4}
\]
Indeed \(F(-1-3y)=1+3y\bmod9,\ G(1+3x)=5+3x\bmod9\). Every row of \(A\) has odd total by reducing the high transfer modulo 3. The product of its low factors is \(-1-3(Ay)_h\bmod9\). These homogeneous matrices are exactly (3) at 3.

For \(r=-1,0\) one has \(R(-1)=\omega,\ R(0)=\omega^2\) and
\[
             R(r+3z)/R(r)\equiv1+3\delta z\pmod{9\delta}.
\]
The identity follows by subtracting 1 in the ratio, which gives \(3\delta z/((r-\omega)(r+3z-\bar\omega))\), with denominator \(1\bmod3\). Distinct elements of \(\mu_6\) stay distinct modulo \(3\delta\). Thus (1) gives the exact unit \(U=\omega^{\sum a_i+2\sum b_i}\), then
\[
                   -a^Ty+\sum_{i\ {\rm marked}} b_i x_{h_i}=0\pmod3.
\]
In particular \(x_{h_i}=1-y_i\) on each mark. Substituting (4) back to the terminal digits gives the affine row \(D_3 X+f_3=0\). Its linear part is exactly the reduction of (2) after (3).

Reducing the same unit at 5 also gives
\[
        \sum_i a_i+\sum_i b_i=0\pmod2,\qquad
        \sum_{h_i=2\bmod5} b_i+2\sum_{h_i=3\bmod5}b_i=0\pmod3.       \tag{5}
\]
Indeed modulo 5 the three values \(R(1),R(2),R(3)\) are \(-\omega,-1,-\omega^2\), respectively. The six roots are distinct there. Equivalently, the vector supported on the extra rows taking values \(1,2,0\) for high residues \(2,3,4\) annihilates the reduced integral left kernel at 3. This is an extra restriction even if the split derivatives cancel after pullback.

## 3. Computation at 5

For a unit \(u\) use the digit \(d(u)=(u^4-1)/20\bmod5\), with division by 4 in the local ring. It is additive under products. Let \([r]\) denote the unique lift of \(r\ne0\bmod5\) with fourth power \(1\bmod25\). It exists by solving one linear equation for the next digit. Then \(u=[r](1+5d(u))\bmod25\). Use \(x=d(h),\ y=d(p)\). Since \(G([r])=1\bmod25\) for \(r\ne1\), and \(G(X)=(X-1)^4\bmod5\), the transfers become
\[
       y=B x'+{\bf1},\qquad x=\Lambda A y,\qquad
       \Lambda_{hh}=(h-1)/(4h)\bmod5 .                                \tag{6}
\]
Here \(d(F(1))=d(3)=4\) and \(F'(1)/F(1)=1\). The two homogeneous matrices again agree with (3).

In the Eisenstein ring localized at 5 set
\[
       \psi(v)=\frac{R(v)^6-1}{30\delta}\pmod5.
\]
The ratio has norm one in the residue field of order 25, so its sixth power is one there. The quotient is fixed by conjugation modulo 5 and belongs to \(\mathbb F_5\). Since \(U^6=1\), the sum of the \(\psi\)'s with coefficients \(a,b\) is zero. Taylor expansion gives
\[
 \psi(p)=y/3,\qquad
 \psi(h-1)=\psi([r]-1)+\frac{r}{F(r-1)}x_h\pmod 5.
\]
The coefficient follows from \(R'/R=\delta/F\). All denominators displayed in the reduced equations are units, as \(F\) has no root modulo 5. Substitution of (6) gives \(D_5X+f_5=0\). This proves the theorem, including the rank assertion by a nonzero minor.

## 4. Direct tensor comparison and its limitation

We use the two-site case of [OpenAI, Simultaneous adelic comparison and arithmetic tensor geometry, definitions and Theorem 1.3](https://github.com/openai/math/blob/0364b3e06d1c/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L123-L265). The [BSD preprint for elliptic curves, lines 884–886](https://github.com/openai/math/blob/main/preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/build/main.tex#L884-L886) points to this technique. We use no BSD theorem or assertion about its verification.

Put the row and column legs at distance one. Clear the denominators of \(D\) by a positive common factor \(m\) prime to 15. Choose one integral column \(f\) lifting \(m f_l\) at both 3 and 5 by CRT. The linked readings are \(T=mD\) and \(T^+=[T\ f]\). For a nonzero integer matrix with positive Smith factors \(s_j\), the geometric and local measurements are
\[
       H(T)=\log\operatorname{rank}_{\mathbb Q} T,\qquad
       \exp P_{\lambda,l}(T)=\sum_j l^{-\lambda v_l(s_j)} .
\]
Indeed integral invertible changes of basis preserve both readings, and the diagonal direct sum rule gives the formula. Use exponential value zero for the zero tensor. At infinite scale the second reading converges to rank modulo \(l\). The gain on appending \(f\) in that limit must vanish at both places, whereas the first reading for \(T\) bounds the joint differential rank from below via any of these limiting local ranks. The point is to retain the affine column through the **same** intervening maps.

More generally the profile determines \(\log_l|\operatorname{im}(T\bmod l^k)|=\sum_j(k-v_l(s_j))_+\), by expanding the polynomial in \(l^{-\lambda}\). Equality of these sizes for the linked readings tests column membership modulo \(l^k\), since one image contains the other. For \(k>1\) one must lift the equations too. Arbitrary CRT representatives of the first digits do not supply that lift.

The absolute height upper bound for the sum of local losses does not by itself forbid a solution. It charges the cleared denominator and the numerator of the entire product. Also a solution modulo \(l\) need not lift. For example \(T=[l^2], f=[l]\) has zero limiting increment and no solution modulo \(l^2\). The obstruction used here has an elementary Smith and finite-field proof, independent of the general existence of adelic functionals. It uses the extra arithmetic of (1), (4), (6). [Cp235](../cp235/TAGGED.md) already explains the weakness of treating the packet columns separately.

[The density count used with cp255 was corrected at cp256](../cp256/COUNT_CORRECTION.md). None of the tests here assumes that density gives independence across dates, or that an isolated point is impossible.
