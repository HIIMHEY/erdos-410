# A three-return exclusion on growing covers

Solo paper result. Independent review pending. This gives an application of the [joint finite-place theorem](JOINT.md) where differential rank alone would allow isolated points. It uses the precise unsigned incidence of [cp256 §1](../cp256/THREE_CYCLES.md), with restrictions on orientations. The [cp251 audit](../cp251/AUDIT_CP246_250.md) of the earlier model applies. No existence of prime realizations or general modular lift theorem is needed.

## 1. A bounded matrix calculation

On the high phase use types 0 through 7 in order, with weights \(3,5,5,5,5,5,6,6\). On the low phase use 8 through 19, the four P's of weight 4 then eight Q's of weight 8. The following lists specify each base matrix by sending one copy to each indicated type. In the second table the last column specifies the signs of \(S\) in that very order.

| High | Low outputs in \(A\) |
|---|---|
|0|8,9,10|
|1|8,12,13|
|2|9,14,15|
|3|10,16,17|
|4|11,18,19|
|5|11,12,14|
|6|13,15,16|
|7|17,18,19|

| Low | High outputs in \(B\) | Signs |
|---|---|---|
|8|0,1|++|
|9|0,2|++|
|10|0,3|++|
|11|0,4|+-|
|12|1,2,6|+-+|
|13|2,3,6|+++|
|14|3,4,6|-+-|
|15|4,5,6|+++|
|16|5,1,7|+-+|
|17|1,5,7|---|
|18|2,4,7|-++|
|19|3,5,7|+-+|

Assume the clean residues of JOINT §1, and for the test at 5 require the high residues \(4,2,2,2,2,2,2,2\bmod5\) in order. Signs can be reversed at any one receiving label on all edges incident to that label. A return refers to one low-to-high transfer. Consecutive returns include the intervening high-to-low step.

For the residue at 3 put \(z=-y\) in JOINT (4), and at 5 put \(z=y\) in JOINT (6). Write \(u=(1^4,0^8)^T\), denoting repeated entries. At either place the latest \(z\) belongs to \({\rm im}\,B\), since \(B(1,0,0,0,0,0,1,1)^T={\bf1}\). The affine map from any return to the preceding one is \(z_{\rm prev}=T z+d\), where
\[
 (T,d)=
 \begin{cases}
   (-BA,u)&(l=3),\\
   (B\operatorname{diag}(3,2,2,2,2,2,2,2)A,{\bf1})&(l=5).
 \end{cases}
\]
In the first formula \(-B{\bf1}=u\bmod3\). These formulas for \(T\) use the low-to-high matrix of the **earlier** return and the intervening high-to-low matrix.

Use the four rows
~~~
-1  2  1 -2   2 0 0 -2 1 0 0 -1
 4 -4 -2  2  -3 1 0  2 0 1 0  1
 0  0  0  0   0 1 0 -1 0 0 1 -1
 0 -1  0  1   0 1 1  0 0 0 0  0
~~~
as \(K\). Direct multiplication gives \(KS=0\). At both places the ranks of \(S,K,B\) are \(8,4,7\), respectively. Thus the angular test is \(Kz=0\). Starting at the latest return with \(z=Ba\), stack the first \(s\) blocks of
\[
        \left[\begin{array}{c|c}
          K B&0\\ K T B&K d\\ K T^2B&K(Td+d)
        \end{array}\right].                                          \tag{1}
\]
At each place, the ranks without and with the last column are \((4,4),(7,7),(7,8)\) for \(s=1,2,3\). In particular:

* On two returns, the homogeneous version forces \(z=0\) on the latest low tuple. The inhomogeneous system on the base is still consistent at each of the two places separately.
* Three returns are inconsistent. To check the last assertion by hand, multiply (1) from the left by \((-1,-1,-1,1,-1,1,-1,0,0,-1,0,0)\) at 3 or \((0,2,-2,1,-2,0,-2,0,0,1,0,0)\) at 5. The result vanishes on the first eight columns and has last entry \(1\) or \(3\), respectively.

At the base level the rank seven is the maximum for these real pullbacks since \(B(-1,1,1,1,1,1,-2,-2)^T=0\). An identical one-step output multiset for types 16 and 17 would already preclude one sheet by strict growth of \(F\). The application is to lifts with variable wiring, where these multisets can differ.

## 2. The covering argument

Use \(M\) sheets per type and replace each indicated incidence by a bijection, possibly changing with time. Call a return selected when its signs can be chosen as in the table on every sheet. There is no condition on quartic orientations. Impose the full exponents, residues and ordinary incidences throughout. Count disjoint triples of consecutive selected returns, allowing arbitrary intervening returns between the triples.

**Theorem.** If the sheets are indexed by \(\mathbb Z/M\) and each edge bijection is a translation in that indexing, the number of disjoint triples is at most
\[
               \min(3^{v_3(M)},5^{v_5(M)})-1 \le \sqrt M-1 .           \tag{2}
\]
Using only the test at 3 gives \(3^{v_3(M)}-1\) without the specified high residues modulo 5. The bound applies with any fixed finite abelian sheet group under translations, with the same orders of its primary subgroups. In particular if all returns are selected, the number of updates is \(O(1+\sqrt M)\). If triples have positive density the corresponding bound has a constant depending on that density. These imply \(O(1+L_N)\) residence, since even one high date has \(L\ge32M\log2\). No expansion or large-girth hypothesis occurs.

**Proof.** Fix \(l=3\) or 5. Write the group as the product of its \(l\)-primary group of order \(m=l^{v_l(M)}\) and a group of order coprime to \(l\). Average each digit over the latter group in \(\mathbb F_l\). The affine constant survives. The unsigned equations project exactly to the smaller cover since every permutation descends with bijective fibers. At a selected return every integral kernel relation on the smaller cover lifts by copying coefficients within fibers. Thus all the angular equations from JOINT hold on that cover too. This projection argument needs the signs at the selected returns. Aggregating a whole fiber over a group of size divisible by \(l\) could erase the affine column.

On the \(m\) sheets, there is a common flag
\[
  0=V_0<V_1=\langle{\bf1}\rangle<\cdots<V_m=\mathbb F_l^m,\qquad
           (P-I)V_j\subseteq V_{j-1}
\]
for all the edge permutations \(P\). For a cyclic group the translation generator \(P\) satisfies \((P-I)^m=0\) and has one-dimensional fixed space. More generally put the constant line first and repeatedly take a fixed line in the quotient. A finite \(l\)-group acting on a positive-dimensional vector space in characteristic \(l\) has nonzero fixed vectors, since the non-singleton orbits have size divisible by \(l\) and zero is fixed. This also proves the flag argument for any family of permutations generating an \(l\)-group.

At each selected return the signed matrix on these \(m\) sheets preserves the flag, with diagonal blocks the base \(S\). It has full column rank modulo \(l\). By JOINT the angular constraints say exactly that the low digit belongs to its image. If that digit is in \(V_j\) type by type then so is its preimage, by injectivity on each higher quotient. Here and below the \(z=-y\) sign at 3 does not matter for image membership.

Process disjoint triples from latest to earliest. Suppose the high tuple immediately after the latest return of a triple lies in \(V_j\) type by type. This is automatic at \(j=m\). If \(j>1\), the affine constants vanish on \(V_j/V_{j-1}\), and every transfer there is the unsigned base transfer. The two latest returns therefore give exactly the homogeneous two-block test (1) in that quotient. The latest low tuple belongs to \(V_{j-1}\). Every earlier tuple then stays in \(V_{j-1}\) by ordinary backward transfer, including across all gaps between triples. At \(j=1\) the whole triple obeys (1) with its nonzero affine column, impossible. This proves the count for one place. The two primary orders have product at most \(M\), proving (2). The proof only needs the common flag after an equivariant projection of fiber size prime to \(l\). For arbitrary bijections, summing over all sheets still rules out even one such triple when either applicable prime does not divide \(M\).

**Rank on the actual terminal tangent space.** For an \(l\)-group of edge permutations on \(M\) sheets, the two selected returns alone have joint real rank at least \(7M\). In the homogeneous system over \(\mathbb F_l\), the terminal high tuples satisfying both tests form a subspace filtered by the sheet flag. In each quotient their images lie in the one-dimensional nullspace of the first two blocks of (1). Its dimension is therefore at most \(M\) by summing the successive dimension drops. The signed matrix has full column rank at \(l\) as above, so these are reductions of genuine integral relations, and JOINT transfers the rank lower bound to the reals. With an intermediate projection as above the same proof only gives \(7m\) from the projected tests. Over unrestricted lifts, the terminal template scaling still survives but the other null directions need not lift.

**More words.** The same proof counts any disjoint windows in which the base signed matrices have full column rank modulo the place, the homogeneous projected tests force the last low digit to zero, and the affine projected tests are inconsistent. The base matrices and signs can vary under these tests. On a full cover with no flag one can also test the full matrices directly. For instance at 3, if \(d\) belongs to the earlier signed image and the two-block homogeneous test forces the later \(z\) to vanish, that conclusion holds in the affine test as well. Two overlapping such pairs with nonzero intervening \(d\) are impossible. This last assertion uses image membership when it is sufficient, or just the reduced integral relations to certify a homogeneous solution.

## 3. Checks and surviving cases

The signs in the table came from a search over matrices with this support. The certificate uses no sampling assumption. [joint.py](../../experiments/cp271/joint.py) gives the literal tables, row operations over both fields and the two displayed annihilators. The [receipt](../../experiments/cp271/RESULT.json) used CPython 3.12.13 from the problem folder with exit 0.
~~~powershell
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp271/joint.py
~~~

One extra check at 2 helps separate the tests. For \(c^TS=0\), put \(b=(h-1)/2\bmod2\) on high recipients. Then \(c^TB/2\) is integral. Dividing each \(p-\omega\) by \(\omega^2\) gives \(1+(p+1)\omega\). The product with exponents \(c_i\) is real by the exact unit at 3 in JOINT. Its norm and reduction modulo \(1-\omega\) give the positive rational \(\prod_j h_j^{(c^TB)_j/2}\), since the normalized factors and all \(h_j\) reduce to 1. The constant coefficient modulo 4 of the normalized product is 1, including for negative exponents. Thus \((c^TB/2)b=0\bmod2\). The ordinary equations give \(ABb={\bf1}\bmod2\) by \(G(h)=1\bmod4\) and odd high row counts. Our \(K\) has rank four modulo 2 and spans the integral relation space locally at 2. The script finds four solutions to these bit conditions. For the real tests of [TILT](TILT.md), the P indicator is column 0 of \(S\), and the Q rows send \((0,-1,2,-5,0,-3,4,3)^T\) to the all-ones vector. Thus the two elementary leading angular tests pass.

The conclusion is genuine arithmetic exclusion of the tested sign windows on the stated lifts. It neither certifies their realizability for shorter windows nor classifies all sign choices. In particular \(S=B\) makes every unsplit angular test \(K B=0\) at these places. At 5 the constant vector also lies in the image. These first residue tests then impose no extra constraint on the ordinary propagation even for long histories. This is a control on these tests, with no assertion that the required factorizations exist.
