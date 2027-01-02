# Cp252. Short obstructions for both switching patterns

These are unconditional solo paper proofs for the inclusive divisor sum. The [preserved Antigravity handoff](../cp251/CODEX_HANDOFF_AS_RECEIVED.md) supplied the first inequality, the volume and subset ideas and the SWITCH2 candidate. The second inequality, four-transition argument, and failure of SWITCH2 below are new in this solver phase. The [cp251 verdict](../cp251/AUDIT_CP246_250.md) stands for the earlier submissions. Write \(U_e(X)=1+X+\cdots+X^e\), \(G=U_4\).

## 1. A quartic pair

Let \(x<y\) be distinct odd primes. If \(m=q^k\) for an odd prime \(q\ne5\) and \(k\ge1\) divides both \(G(x)\) and \(G(y)\), then
\[
   \max(xy,x^3)>2m,\qquad m<3xy.                                    \tag{1}
\]
Indeed \(x,y\) have order five modulo \(q\) and \(m\). In the cyclic unit group modulo \(m\), write \(y\equiv x^j\) with \(1\le j\le4\). For the first bound, if \(y\ge m\) we have \(xy\ge3m\). Otherwise \(j\ne1\), and for \(j=2,3\) the nonzero even difference \(x^j-y\) has magnitude at least \(2m\). It must be positive. For \(j=4\) use \(xy-1\).

For the product bound, the cases \(1,2,4\) use respectively \(y-x,x^2-y,xy-1\), all nonzero and of magnitude below \(xy\). In the remaining case, substituting into \(G(x)\) gives
\[
                   m\mid 1+x+x^2+y+xy .
\]
This is positive and below \(3xy\), since \(x^2<xy\) and \(1+x+y<xy\). This step removes the unfavorable cubic term even when \(y\) and \(x\) have very different sizes. Compare [cp247](../cp247/CYCLOTOMIC_SHARED.md) and [cp243](../cp243/CAPACITY.md).

## 2. Four consecutive transfers are impossible for SWITCH

Use the exact column multiplicities and phase exponents in [cp235](../cp235/SWITCH.md). No actual orbit can contain
\[
             R\xrightarrow{B_a}Q\xrightarrow A R
                 \xrightarrow{B_b}Q\xrightarrow A R
              \qquad(a,b\in\{959,989\}).                            \tag{2}
\]
This works for arbitrary binary switching and requires no mixing or conditional expansion lemma.

Use vectors of natural logarithms of the three prime bases in their specified order. Write \(L\) for the final log height. On an ideal backward pair from a later \(R\) vector \((u,w,v)\), put
\[
 x=(2u+w+5v)/2,\quad y=(u+2w+7v)/2,\quad z=(u+w)/1608,
\quad (U,W,V)=((x+y+a z)/4,(x+(1521-a)z)/4,(y+87z)/12).
\]
The first three variables refer to \(Q\), the latter three to the earlier \(R\). These linear maps preserve exponent-weighted total by column sums. For two pairs starting at the final vector and using \(b\) then \(a\), the earlier margin \(x-U-W\) is at least \((2/5)L/176\). To check this, normalize the terminal mass to 176. At the three vertices \((44,0,0),(0,44,0),(0,0,44/3)\) the margins, independent of \(a\), are

| \(b\) | first | second | third |
|---|---|---|---|
|959|512545/1149184|2797245/1149184|31955/12864|
|989|600985/1149184|2885685/1149184|31955/12864|

Each exceeds \(2/5\), so linearity suffices on the full simplex. The earlier handoff's digit-1 margins on its smaller rectangle also check, while the cubic margin can be negative for digit 0.

In the actual backward map each component has the additional subtraction \(g_i/e_i\), where \(0<g_i=\log(U_{e_i}(p_i)/p_i^{e_i})<\log2\). Nonnegativity and mass preservation of the linear maps imply coordinatewise domination by the ideal vector. After three steps the weighted sum of all errors is below \(9\log2\). Thus the actual \(x\) drops by at most \((9/2)\log2\), and the actual \(U,W\) can only drop. The intermediate \(Q\) after \(B_b\) has third prime with valuation \(b\) in the first quartic packet. This prime is 1 modulo 5 by order five, since \(25\nmid G(p)\) for every integer \(p\) (reduce at \(p=1\bmod 5\) and expand modulo 25). Hence it is at least 11, so \(L\ge1608\log11>4824\log2\). Consequently the actual margin exceeds \(\log3\).

The two earlier \(R\) quartic bases are odd. A base 2 would have \(G(2)=31\), which cannot contain \(a\) or \(1521-a\) copies of a prime. The receiving prime at \(x\) exceeds three times the product of the two bases, hence exceeds 5. It divides both quartic packets, contradicting (1). This proves (2). Any alternating run of five transitions contains (2), including when the first transition is \(A\).

## 3. SWITCH2 fails already modulo five

Use \(Q=(2,100), R=(4,12)\),
\[
 A=\begin{pmatrix}1&5\\3&7\end{pmatrix},\qquad
 B_a=\begin{pmatrix}1&a\\1&100-a\end{pmatrix},\qquad a\in\{48,52\}.
\]
The two-step word \(B_a,A\) is impossible. Both \(Q\) primes divide \(G\) and \(U_{12}\). They cannot equal 5 since \(U_{12}\) has no zero mod 5 (order 13 off 1, and value 13 at 1). Thus they both equal 1 mod 5. For the following \(R\) primes \(r,s\), the two rows of \(A\) force
\[
        rs^5=3,\qquad r^3s^7=101=1 \pmod5.
\]
Cubing the first and dividing by the second yields \(s^8=27=2\bmod5\), impossible. More generally, for any modulus and vector of unit outputs, every left kernel vector of the transfer matrix modulo the group exponent imposes the corresponding multiplicative identity on packet residues. Here use \((3,-1)\) modulo 4. This rules out any residue labelling retaining the two prime variables and the displayed powers, even if it changes at every date. Splitting multiplicities among distinct labels on a larger graph changes the question.

There is a valid real switching model. At total 24 put \(r=(6-3v,v)\), \(q=(3+v,(18-2v)/100)\). The new \(v\) is \((q_1+(100-a)q_2)/12\), of slope \((2a-100)/1200\). The two maps send \([0.9,1.1]\) to disjoint subintervals of itself. The handoff's central sizes are not common fixed weights. At these scales the \(R\) suppliers have different orders 5 and 13, so a common prime power in both rows gives independent cyclic subgroups. The elementary one-prime product tests give no cross-relation beyond the separate orders in this case. The failure occurs at the following date.

## 4. General bounds with different exponents

Let \(p_1,\ldots,p_r\) be distinct odd primes, \(r\ge1\), \(m=q^k\) an odd prime power, \(m\mid U_{e_i}(p_i)\) with positive integral \(e_i\). Write \(l_i=\log p_i\), \(M=\log(2m)\) and \(D=\gcd(\operatorname{lcm}_i(e_i+1),\varphi(m))\). One can replace \(D\) by the actual subgroup order. Then
\[
 \prod l_i\ \ge\ \frac{\binom{2r}r M^r}{2^r r! D}.
\]
Indeed \(p_i^{e_i+1}\equiv1\bmod m\). The lattice of exponent relations modulo \(m\) has index at most \(D\) by cyclicity. Its only vector in the open symmetric convex body
\[
 \sum_i l_i\max(u_i,0)<M,\qquad\sum_i l_i\max(-u_i,0)<M
\]
is zero, since the two odd products below \(2m\) would be equal by parity, then have identical prime factorizations. In each orthant with \(j\) positive coordinates the volume is \(M^r/(j!(r-j)!\prod l_i)\), by the product of two simplices. Summing gives \(\binom{2r}r M^r/(r!\prod l_i)\). Half the body injects modulo the lattice up to measure zero by symmetry and convexity, so its volume is at most the index. This proves the claim directly. Compared to the volume of the positive simplex the gain in geometric mean tends to two. The exact discrete [cp243 counting test](../cp243/POWERS.md) can be stronger on particular inputs.

If \(b=\lfloor\log_2 D\rfloor+1\le r\), every \(b\)-subset has product **strictly** above \(2m\) by collision of its \(2^b\) subset products, parity and uniqueness. Averaging over all such subsets gives \(\sum_i l_i>(r/b)M\). For \(r<b\) the subset argument is vacuous.

## Reproduction and scope

Run `.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp252/controls.py` from the problem folder. The [script](../../experiments/cp252/controls.py) and [receipt](../../experiments/cp252/RESULT.json) include both rectangle margins, exact vertex tests, residue enumeration modulo 5 and 13, the real SWITCH2 images, and 8,592 common prime-power incidences on all pairs of odd primes through 2,000 (excluding powers of 5). The general proofs do not require the sample. No conclusion about general width two, width three, exponential growth, or the original root limit follows yet. Independent review pending.
