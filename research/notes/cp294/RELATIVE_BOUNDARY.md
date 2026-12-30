# Cp294. Candidate constant bound at the real floor 1/16

Codex solo solver at the operator's stop. Paper argument and exact finite elimination, pending an independent audit. This is a separate proposed repair of [Gemini cp290 Theorem 2 (5)](../cp290/REAL_BOUNDARY_AND_RESULTANTS.md), whose proof at equality was limited by [cp292 §3](../cp292/AUDIT_CP289_291.md). No claim about the two other real weight signs of cp290 Theorem 1 is used or repaired here.

## 1. Relative window

Write \(a_{t+1}=\sigma(a_t)\) for the inclusive divisor sum, \(a_0>1\). The claim is that there is **no sequence** of windows \(a_0,\ldots,a_{400}\) and scales \(X\to\infty\) such that every prime on these dates is at least \(X^{1-o(1)}\) and every integer is at most \(X^{16+o(1)}\). All comparisons are uniform over this fixed window. Passing to a subsequence we can fix the finite exponent lists and transfer matrices and take limits of all the log bases to base \(X\). There is no assumption that ratios of primes at the same limiting weight stay bounded.

Use full exponents \(a=(e_i)\), \(b=(f_j)\) at two successive layers, writing \(p_i,q_j\) for the corresponding primes and \(m_{ij}=v_{q_j}(1+p_i+\cdots+p_i^{e_i})\). All terms are odd for large \(X\), so the terms up to date 399 are odd squares. Every shape used has even exponents of sum at most 16. Use edges \(t=0,\ldots,397\), keeping two following dates after the last target. A single prime at either end of any such edge would have a square packet since the next term is a square. This fails for sufficiently large primes by the power exclusion below. For limiting log coordinates \(x_i,y_j\) we have
\[
 x_i,y_j\ge1,\quad \sum e_i x_i=\sum f_j y_j\le16,\qquad
 e_i x_i=\sum m_{ij}y_j,\qquad \sum_i m_{ij}=f_j.
\]
These follow from unique factorization and the vanishing row gain divided by \(\log X\). In particular, a layer with exponent sum 16 has all coordinates exactly 1 **in the limit**. If the target sum is 16 then \(x_i=\sum_j m_{ij}/e_i\).

### Arithmetic filters

Use the fixed polynomial power exclusion of [cp232 §§11, 13](../cp232/WIDTH2_AND_DEG16.md). For a fixed separable monic polynomial of degree at least 3 and a fixed power \(k\ge2\), its integer values at unbounded positive inputs cannot be \(k\)-th powers infinitely often. The same holds in degree 2 for \(k\ge3\). At degree 2 and \(k=2\) the packet \(F(p)=p^2+p+1\) lies between consecutive squares. The polynomials used here are packets and cyclotomic factors of the finitely many lengths, all separable, and \(k\le16\) suffices by the column sums. Thus rows are nonempty with gcd one, unary rows have one copy, and equal-exponent rows are distinct by strict monotonicity. The same power exclusion applies to \(F(p^3)\) and to \(\Phi_{15}\). This finite use of cp232 needs no uniform theorem in \(k\).

Every receiving prime exceeds every length. The factors \(\Phi_c(p)\) for \(1<c\mid e+1\) have disjoint recipient sets because \(X^{e+1}-1\) is separable modulo the receiving prime. Their respective orders are \(c\). Thus each such recipient is 1 modulo every prime divisor of \(c\), and its full exponent plus one avoids all these primes by roughness one step later. Its whole multiplicity belongs to that single factor. The limiting log mass of the factor is \(\varphi(c)x_i\).

For clarity, the two composite lengths can even be dropped at total height up to \(16+1/2\) in the limiting inequalities. At exponent 14 the other row must have exponent 2. The three factors at indices 3, 5, 15 each need an odd multiplicity, which needs a matching copy from the other row since columns are even. But that row can send at most two copies by \(2x\le16.5-14\).

At exponent 8 all recipients of \(F(p)F(p^3)\) have full exponent at least 4. If there are at most three, one factor is unary, therefore prime. A prime second factor costs at least \(4\cdot6\). A prime first factor costs \(8x\) with \(x\ge1\), leaving exactly two recipients of full exponent 4 each for the second (any increase in these three full exponents pushes the total to at least 18). Let \(6x=m y+n z\) there. The coprime pair \(m,n\le4\) cannot sum to 6. A sum at least 7 gives \(x\ge7/6\) and total at least \(8x+8>16.5\). A sum at most 5 gives \(6x\le5+4(y+z-2)\) and total at least 17. With four recipients all have exponent 4, and the sum of their coordinates above 1 is at most \(1/8\). Each factor needs at least two recipients, since none reaches weight 2. In the second factor \(m+n\le5\) would give \(6x\le5.5\), and \(m+n\ge7\) gives \(2x\ge7/3\). In the latter case the first factor must have at least three copies since two give at most \(2+1/8\). But then \(6x\ge9\) while the second has at most \(8+1/2\) units of weight. This is impossible.

### Height, enumeration and pruning

For any signed row vector \(v\) use
\[
 v\cdot y\le\sum_j v_j+(16-\sum f_j)\max(0,\max_j v_j/f_j).
\]
This follows by allocating the available surplus to the largest positive coefficient per unit of height. The code sometimes increases 16 to 16.001 or adds a positive tolerance. In particular each row has at most \(e_i+16-\sum e_i\) copies. A unary source with exponent \(e_i\) gives its target coordinate a lower bound \(e_i\). Sums of rows need to reach the sums of their source exponents. For two quadratic rows \(m_i,m_j\) with nonzero even entrywise nonnegative difference, the larger packet is \(M^2\) times the smaller with \(M\ge X^{1-o(1)}\). The [cp230 square-ratio theorem](../cp230/QUAD_RATIO.md) gives \((m_i-3m_j)y\ge0\) in the limit. No size comparison between equal-weight suppliers is required.

For successive matrices \(m,n\), a permutation among equal middle exponents must work. With the second rows reordered accordingly, the middle costs \(f_jy_j\) dominate \(f_j\), the unary lower bounds multiplied by \(f_j\), and the row sums of \(n\). Also \(v_{ik}=\sum_j m_{ij} n_{jk}/f_j\) satisfies
\[
 e_i\le v_i\cdot z\le e_i+16-\sum e_i
\]
for final coordinates \(z\). If \(\sum f_j=16\) one can use the exact middle value \(v_i\cdot z=\sum_jm_{ij}\). Apply the signed upper bound and \(z\ge1\) to test these necessities.

[relative.py](../../experiments/cp294/relative.py) uses the cp292 row generator and cp290 final predicate, modular relation and pruning in memory. The two boundary-column predicates are replaced by unconditional acceptance. The quadratic test always uses the comparable-row branch with unknown weights. This removes the absolute comparisons of cp290. Other boundary comparisons use only the limiting equalities above. The row pools enforce the column caps, positive allowed rows, order restrictions and row length bounds. Equal-exponent rows and columns can be sorted simultaneously by minimizing the row-major string over the product of the two permutation groups. The partial prefix ordering and suffix supply bounds cannot delete that representative.

For each tested modulus assign unit residues with unit outgoing packets and test all row products. For prime power modulus of characteristic \(\ell\), a supplier of length a power of \(\ell\) requires the target to be 1 modulo \(\ell\). Keep endpoint multisets of pairs (exponent, residue). Forgetting associations between equal exponents and between moduli relaxes the necessary conditions. A shape or single modulus round drops unsupported endpoints and consumes at most one neighbor each way. A joint round requires adjacent edges with matching residue witnesses at each modulus and compatible heights. New support can require the neighbors themselves to have neighbors, so charge two steps each way per joint round. Regenerating fresh relations imposes only local conditions.

The [run log](../../experiments/cp294/relative.log) records 58 shapes, 13,092 initial canonical matrices, 10,498 after shape reduction, then 3,299 after the first six modulus passes, 1,738 after the first joint pass, 206 after the remaining single passes, and zero after the last joint pass. Even charging each displayed fixed-point round, there are under 100 single rounds and at most 10 joint rounds. Thus 398 eligible edges suffice. A true central edge would survive, proving the candidate exclusion.

## 2. Constant residence

On an actual interval of \(N\) steps suppose \(w_{ti}\ge1/16\), \(\sum e_{ti}w_{ti}=1\) and \(e_{ti}w_{ti}=\sum_j m_{tij}w_{t+1,j}\). Then the proposed conclusion is **\(N=O(1)\)** with no restriction on the layer minima.

Suppose instead \(N\to\infty\). Every disconnected subinterval has a component of mass at most half. The component spans the dates, has constant mass by full column totals and evolves by the same inclusive map on its own. Normalization gives floor at least \(1/8\) there, so [cp280 Theorem 1 part 1](../cp280/SEPARATION_REPAIR.md) bounds the length of such pieces. Greedy shortest connected prefixes therefore give unboundedly many disjoint connected intervals. With \(H=\log a_N\), [cp238](../cp238_work/FINAL_VERIFICATION_AUDIT.md) gives \(\log N=o(H)\).

Use the support propagation of [cp278 §§2–3](../cp278_draft/CONNECTIONS.md) across the last 17 connected intervals. This part uses just the floor. Up to their start \(W\), all \((\log p_i)/w_i\) are at least \(cH\) for an absolute \(c>0\), and the total Euler drift is \(O(N e^{-cH/16})=o(1)\). Take \(H'=\log a_W\asymp H\). There are still unboundedly many disjoint connections from date 400 to \(W\). The weighted standard deviation contracts backwards on each connection by the fixed factor in cp278 §2, starting from \(O(H')\), with total additive loss \(o(1)\). Since each coordinate has mass at least \(1/16\), uniformly on dates 0 through 400 we get \((\log p_i)/w_i=H'+o(H')\). The integers there have height at most \(H'\). Taking \(X=\exp(H'/16)\) contradicts §1. The argument uses the earlier mean and requires only relative closeness. The prior \(O(\log(2+H))\) estimate and the audit remain separate records.

## 3. Reproduction and unfinished follow-up

From the problem directory, PowerShell and the pinned Windows CPython 3.12.13, assertions enabled, standard library only.

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B -u research/experiments/cp294/relative.py > research/experiments/cp294/relative.log
.\computation\.venv\Scripts\python.exe -I -B -u research/experiments/cp294/independent.py 4
~~~

The first command exited 0. Its log includes the SHA-256 of both imported scripts. It also writes peel.json, stitched.json, post.json and last.json alongside itself. Reproduce it in a separate directory as described in the handoff so these originals remain intact.

The second command was interrupted during the first joint pass at the operator's stop (exit 1 after interrupt). The [captured stdout](../../experiments/cp294/independent_partial.log) is partial, ending at 8,687 matrices. This standalone column implementation explores the larger limiting height 16.25 using D=4. It omits both composite lengths, tests gcd one for every row, sorts rows and columns without final orbit minimization, uses integer linear upper bounds with unary lower coordinates, and restarts the relations in a different order. Its joint pass uses the same neighbor support principle with per-modulus matching and a separate test for a feasible permutation. **Inconclusive** for this larger height and for independent reproduction. Inspect the final survivor count on a fresh run, since the program reports it even if nonzero. Only the first run supports §§1–2 here.

Neither unrestricted exponential growth nor the full root limit is established. The interval assumption still needs a uniform positive lower weight. In particular a cloud of many prime powers cannot obey this floor.
