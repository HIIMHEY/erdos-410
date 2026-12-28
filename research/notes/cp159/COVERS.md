# Fixed congruences versus exact sizes on the twenty-role pattern

Solo Solver, 12 December 2026. Paper proofs with finite symbolic constructions. Both original polarities remain open.

## 1. What the two results say

The cp093 pattern (local archive) passes the stated mod-30 tests. The cp102 changing-residue computation (local archive) excludes seven states with precisely that incidence pattern modulo 7. Cp158 (local archive) used a related test to force recovery on a scale that depends on the height.

For every fixed positive integer \(M\), a finite cover of the cp093 pattern satisfies every full packet congruence modulo \(L=\mathrm{lcm}(30,M)\), and repeats indefinitely in that symbolic model. At most \(12M^2\) copies of each role suffice. Exponents are exactly two and four. The result allows the width to depend on \(M\). A cover replaces each edge by a bijection between copies of its two roles. The bijections on different edges can differ, so this changes the incidence pattern, exactly the hypothesis held fixed at cp102.

In contrast, even if the incidence matrices can change at each date, actual integer packet equalities of these row types force a strictly smaller prime in at most two updates, starting from a quartic or a two-child quadratic. This rules out every such infinite exact tail. Neither proof changes the exponents at mergers.

## 2. Roles and constraints

Write \(F(x)=1+x+x^2\), \(G(x)=1+x+x^2+x^3+x^4\). Use eight quartic roles \(A_i\), four quadratic roles \(P_j\), and eight quadratic roles \(Q_i\). Copy the following rows from cp093, with \(Q_0=Q_8\).

* \(A_i\) sends one copy each to \(P_{1+((i-1)\bmod 4)},Q_{i-1},Q_i\).
* \(P_j\) sends to \(A_j,A_8\).
* The \(Q_i\) send to triples of A indices \(123,145,167,246,257,367,347,567\), respectively.

Each A column has total four, every other column two. Every cover preserves those sums, since each incoming edge induces a bijection. All rows have distinct children and two rows of the same degree differ, either by projection or by injectivity on one of their common edge types. The same leading logarithmic heights \(h(A)=h(P)=1,h(Q)=3/2\) satisfy \(e h=\sum h_{\rm child}\) on each row. The formal order \(A_8<P<A_{1,\ldots,7}<Q\) preserves the original upward-copy constraints. These are leading heights and a possible order, with no numerical prime assignments. For \(N\) copies their total height is \(64N\). Even the strict row test (1) of cp158 with 14 replaced by any \(D>64N\) holds by scaling all these heights up by a common factor slightly exceeding one.

The cp093 unit residues modulo 30 are \(A_{1,\ldots,7}=7,A_8=19,P=Q=11\). Their row congruences hold because \(G(7)=G(19)=11^3\) and \(F(11)=7\cdot19=7^3\) modulo 30. In particular each target is one modulo the source clock and avoids one modulo its own clock. This only enforces the congruences on the targets. Actual multiplicative orders relative to numerical primes are additional constraints.

## 3. An elementary product set

For a prime \(\ell\ge11\), let \(\chi\) be the quadratic character with \(\chi(0)=0\) and put
\[
 S=\{x\in\mathbb F_\ell^\times:\chi(F(x))=-1\}.
\]
Then \(SS=\mathbb F_\ell^\times\).

Indeed \(\sum_x\chi(F(x))=-1\). Counting \(y^2=F(x)\) is equivalent to factoring \(3=(2y-2x-1)(2y+2x+1)\) into two nonzero field elements, which gives \(\ell-1\) ordered choices. Since \(F(0)=1\) and the roots are the two nonidentity cube roots when present, \(|S|=(\ell+1)/2\) if \(\ell=2\bmod3\), and \((\ell-1)/2\) otherwise. The larger class covers the group by products by cardinality.

In the half-size case \(S^{-1}=S\), since \(F(1/x)=F(x)/x^2\). If \(u\) is missed then \(uS\) is the complement, so \(u^2 S=S\). In the field one has
\[
 \sum_{x\in S}x=1/4,\qquad \sum_{x\in S}x^2=7/16.
\]
To verify this, the two roots have sum and sum of squares both \(-1\). For \(j=1,2\) the sum of \(x^j\) over nonroots is therefore one. With \(m=(\ell-1)/2\), the sum of \(x^j\chi(F(x))\) is the negative of the coefficient of \(x^{\ell-1-j}\) in \(F(x)^m\), by Euler's criterion and the cyclic field power sums. The polynomial after multiplying by \(x^j\) has degree below \(2(\ell-1)\). The coefficients are \(m\) and \(m+\binom m2\), respectively, so the character sums are \(1/2,1/8\). Subtract and halve. The first moment now forces \(u^2=1\). The choice \(u=1\) is impossible. If \(u=-1\), the second moment of the entire group would be \(2\cdot7/16\ne0\), a contradiction.

At \(\ell=7\) use instead \(S=\{x\ne0:F(x)\ne0\}\), of size four out of six, so \(SS\) again covers. Here all units have \(G(x)\ne0\).

## 4. Construct the covers

At each role prepare a list of \(N\) rows. Each row specifies its source residue and requests one residue for each child. For each original edge separately, the multiset of requests must equal the list of source residues at its destination. Matching equal entries then gives a bijection. There is no further conflict between different incoming edges, since one copy is supposed to arrive along **each** of them. This is the elementary matching construction underlying finite graph covers and rational local marginals. See [Vontobel, Introduction and §VI](https://arxiv.org/pdf/1012.0065). All matching needed here is given explicitly.

First work modulo an extra prime \(\ell\ge7\). Let \(D\) be the nonsquares when \(\ell\ge11\), and the full unit group at 7. Let \(H\) be the subgroup whose coset is \(D\), respectively the squares or the whole group, and \(n=|H|\). Inversion preserves \(D\). Every \(a\in D\) has \(G(a)\ne0\), since an element of order five is a square and \(G(1)=5\). For every \(a\in D\), fix \(u_0(a),u_1(a)\in S\) with \(u_0(a)u_1(a)=-G(a)\) by §3.

All lists have the same index \((a,j,b,h)\), running independently over \(D,\{0,1\},D\), and a system of representatives of \(H/H^2\). There are at most \(4n^2\) indices, by cyclicity. The respective rows, writing the source before the arrow, are
\[
 \begin{array}{ll}
 A_i& a\longrightarrow -1,\ u_j(a),\ u_{1-j}(a),\\
 P_i& -1\longrightarrow a,\ a^{-1},\\
 Q_i& q=u_j(a)\longrightarrow b,\ hb,\ F(q)/(hb^2).
 \end{array}
\]
The displayed products are the required packets in the field. Both Q requests have the same distribution as the Q source by exchanging \(j\) and \(1-j\). The P requests are uniform on \(D\). For each fixed \(q\), both \(b,hb\) are uniform on \(D\) and \(hb^2\) is uniform on \(H\). Indeed \(b^2\) is uniform on a coset of \(H^2\) in \(H\), and \(h\) runs through the quotient. Since \(F(q)\in D\), the last child is also uniform on \(D\). This proves all the required multiset identities.

Combine the mod-30 assignment and all extra prime covers by taking products of their index sets, pairing edge permutations coordinate by coordinate and combining residues by CRT. Put \(R=\operatorname{rad}(L)\). This gives a cover modulo \(R\). To pass to \(L\), the reduction kernel \(K\) on units has size \(d=L/R\). Its odd prime components have odd order and the 2-primary component has at most four square roots of one. Indeed for odd \(x\), the two numbers \(x-1,x+1\) have one of their binary valuations equal to one, so \(x^2=1\bmod 2^a\) implies \(x=\pm1\bmod 2^{a-1}\) for \(a\ge2\). Hence \(|K/K^2|\le4\).

Replace every source by all its lifts with equal multiplicity. For each lifted source and each row of two children, choose a uniform lift of the first child and solve for the last by division. Both children are uniform in their required cosets. For three children take fixed lifts \(c_1,c_2\) of the first two, choose \(c_1b,c_2hb\) for \(b\in K\), \(h\) representing \(K/K^2\), and solve for the last. Again each child is uniform by the square-coset calculation. Repeating the two-child choices over the same \(h\) index gives equal list lengths throughout. This uses at most \(4d^2\) further copies. For each \(\ell\ge11\) the earlier multiplier is at most \((\ell-1)^2\), and at 7 it is \(144<3\cdot7^2\). Since \(d\prod_{\ell\mid L,\,\ell\ge7}\ell\) divides \(M\), the total number of copies of each role is at most \(12M^2\).

All lists are finite and the same cover can be used at every date. This construction also works for any finite family of tests by taking their least common multiple. It does not supply a single fixed cover working for all moduli.

## 5. Actual prime sizes force descent

Consider any sequence satisfying the following rules on its full rows at successive dates. All labels are odd primes. The actual exponent at each A is four, and it has exactly one P child and two Q children. Each P or Q has full exponent two and sends to two or three distinct A children, respectively. The outgoing product in each row equals the **integer** packet. The number of roles, incidence and prime labels can change. The label appearing in the source of a row never divides its packet.

From any P label \(p\), one A child is smaller than \(p\), since otherwise both would be at least \(p+2\), contradicting \(F(p)<(p+2)^2\). From any A label \(p\), either its P child is smaller or the P child is at least \(p+2\). In the latter case, suppose neither Q child \(q\) has an A child below \(p\). Its three different A children give \(F(q)\ge p(p+2)^2\). This implies \(q^2>p^3\), because \(q^2\le p^3\) gives \(q\le p^2\) and \(F(q)\le p^3+p^2+1\). The two Q children thus have product greater than \(p^3\). With the P child the packet would exceed \((p+2)p^3>G(p)\). This is impossible.

Starting at any A or P therefore gives a strictly decreasing path of A or P labels taking one or two steps per decrease. A Q can start by taking one step to A. There can be no infinite path under these exact hypotheses. The argument uses no fixed width, no mixing time and no periodicity. The older periodic matrix theorem (local archive) also excludes a fixed repeating matrix. The new local argument applies to changing incidence.

## 6. Scope, reproduction and continuation

The finite construction (local archive) checks the product assertion for every prime from 7 to 500 and constructs covers modulo 30, 210, 330, 390, 930, 720 and 2310. The output (local archive) stores residue lists and edge permutations for 210, and hashes for all cases. For 210 there are 2,880 roles. For 2310 there are 144,000. The modular checks use integers. The proof for general moduli is on paper. The Lean file (local archive) checks the arithmetic inequalities in §5, with the local log (local archive) preserving the first failure and successful repair. The passage from a true orbit to those hypotheses is separate.

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp159/cover.py research/experiments/cp159/COVER.json
wsl.exe -d Ubuntu --exec bash research/scripts/run.sh lake env lean -DwarningAsError=true Research410/Lemmas/CP159Descending.lean
~~~

Run from the problem folder with a fresh JSON destination. Python 3.12.13, standard library, exit zero. The cp157 square example and the prior quartic obstacle (archived logical path `post120/independent/ALTERNATING_SECTOR_POTENTIAL_DIAGNOSIS.md`, S9-C29) do not supply the three specified row types over a tail. In particular nothing here asserts a large factor for every quartic. Retrieve the latter archived source through the context tool using its logical path if absent from disk.

The next question is how many children and grandchildren are needed for a decreasing step at a general prime. The full exponent of each intermediate label, and any repeated copies of the starting prime two dates later, have to be counted. Neither a solution of the original limit nor its negation follows from §5.
