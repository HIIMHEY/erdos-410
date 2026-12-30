# Cp286. Competing quadratic suppliers and both cp281 tables at arbitrary span

Solo solver paper results. Write \(L_t=\log a_t\) on an actual interval \(a_0,\ldots,a_N\) of the inclusive divisor sum, with \(a_0>1\). Here residence means the number of steps possible while specified conditions hold. The estimates below allow arbitrary changes of incidence and have no prescribed span of actual prime sizes. The hypotheses on role weights in §§2–4 are substantive.

## 1. A joint restriction

Let \(r>5\) be prime, \(r\equiv1\bmod3\). Let \(q_1<q_2\) be distinct odd primes, both \(2\bmod3\), with \(r\mid F(q_i)=q_i^2+q_i+1\). Then
\[
 q_2-q_1\ge 6r\quad\text{or}\quad q_1+q_2+1\ge5r.
\]
Indeed modulo \(r\) the roots either agree, in which case the difference is divisible by \(6r\), or sum to \(-1\). In the latter case the quotient of the sum plus one by \(r\) is odd and \(2\bmod3\). In particular **at most one supplier is at most \(2r\)**. If \(q_1<r\), then \(q_2>4r\).

For a clean chain these are the low suppliers and their high targets. This joins the smaller-supplier and near-supplier tests of [cp239 Q1](../cp239_draft/QUADRATIC.md) and [cp243](../cp243/CAPACITY.md). Testing those separately allowed a small supplier and a near supplier at the same target. The joint bound uses distinct primes. In \(F(q)=rs\) the outputs are distinct by consecutive squares.

## 2. A maximum principle for bounded paths

Use arbitrary full exponent \(e_i\) and packet multiplicities \(m_{ij}\), with positive weights \(a\le w_{ti}\le b\) and \(\sum_j m_{ij}w'_{j}\le e_i w_i\). Assume \(e_i\le E\). The weights are auxiliary, unrelated a priori to the sizes. Set \(x_i=\log p_i/w_i\), \(X_t=\max_i x_{ti}\), \(\kappa=a/(Eb)\). The row identity gives
\[
 x_i\le\sum_j \frac{m_{ij} w'_j}{e_i w_i}x'_j.
\]
Every nonzero coefficient is at least \(\kappa\) and the rows sum to at most one. Thus \(X_t\) is nondecreasing. In any block \([t,t+k]\) starting at a maximizing vertex, every descendant \(v\) at distance \(d\le k\) has
\[
 X_{t+k}-x_v \le \kappa^{-d}(X_{t+k}-X_t).
\]
This follows by applying the row inequality to the nonnegative differences from \(X_{t+k}\), including the nonnegative missing row mass times that ceiling.

If such a descendant \(r\) receives two distinct suppliers as in §1 of weights **at most** \(w_r\), then one of them has \(q>2r\), hence \(x_q-x_r\ge(\log 2)/b\). The supplier can come from outside the path, provided it is on a layer of the block used for the maximum. It follows that
\[
                  X_{t+k}-X_t\ge\kappa^k(\log 2)/b .
\]
Consequently the number of disjoint such blocks is \(O_{a,b,E,k}(\log p_{\max})\), with \(p_{\max}\) the largest prime in the interval. The same conclusion holds if the weights decrease superharmonically as above, with no use of full columns.

On the explicit one-copy wirings in [cp281 §4](../cp281/DUAL_SURPLUS_AND_THRESHOLD.md), and **all their finite graph covers**, including arbitrary permutations between successive layers, every block of two high returns (four raw steps) has this property. Use alternating nonempty high and low sets with exponents 4 and 2 in the clean chain, and the exact row weights of §4 below. Every high reaches a vertex of the lightest high role in one return. Each lightest high sends to a double of weight 72 or 17 respectively. One of its two targets of that same weight also receives a supplier of weight 68 or 16 respectively. For 96/59 this is the target of index \(48+i\) for row \(20+i\), also hit by \(12+i\) ([wiring](../../experiments/cp281/verify_cp281.py)). For 23/14 it is \(16+i\) for row \(8+i\), also hit by \(4+i\) ([wiring](../../experiments/cp281/exact_lp_and_controls.py)). Bijections on lifted edges preserve these incoming incidences. A graph with arbitrary rewiring preserving these properties works equally well. We obtain \(N=O(1+\log p_{\max})\), without any growth of the constant with the size of the cover. The duplicate-row argument in [cp284](../cp284/AUDIT_CP280_283.md) need not survive a lift.

## 3. An aggregate bound for arbitrary rewiring

Now require exact row balance and full columns, \(a\le w\le b\) with fixed \(a>0\). The total \(S=\sum_i e_i w_i\) stays constant. For each step, count at any target \(r\) as in §1 the **distinct** quadratic suppliers of weight at most \(w_r\) meeting the residue hypotheses. Sum \((\#\text{such suppliers}-1)_+\) over targets and dates, calling this \(J\). Then
\[
                             J\ll_{a,b} S L_N.                   \tag{1}
\]
To prove it, write \(\mu_i=e_iw_i,\ u_{ij}=m_{ij}w'_j\), \(g_i=\log(\sigma(p_i^{e_i})/p_i^{e_i})\). We have \(\sum_j u_{ij}=\mu_i\), \(\sum_i u_{ij}=\mu'_j\), and the weighted row mean is \(z_i=x_i+g_i/\mu_i\). Use the ordered dispersion
\(D_t=\sum_{i,j}\mu_i\mu_j|x_i-x_j|\).
Jensen on different rows and retaining same-row pairs gives
\[
 \sum_{i,j,l}u_{ij}u_{il}|x'_j-x'_l|\le
 D_{t+1}-D_t+2S\sum_i g_i.
\]
Indeed changing \(x_i\) to \(z_i\) costs at most the last term. The left side bounds \(\sum_{i,j} \mu_i u_{ij}|x'_j-z_i|\) from above. Since \(\mu_i\ge a\), replacing \(z_i\) with \(x_i\) therefore gives
\[
 \sum_{i,j}u_{ij}|x'_j-x_i|
 \le a^{-1}(D_{t+1}-D_t+2S\sum_i g_i)+\sum_i g_i .
\]
This is the unnormalized form of the estimate in [cp278 §2](../cp278_draft/CONNECTIONS.md). Now \(D_N\le2S L_N\), the total gain is \(L_N-L_0\), and \(S\ge a\). By §1 all but at most one counted supplier per target have \(x_q-x_r\ge(\log 2)/b\), each at edge mass at least \(a\). This proves (1). It applies also to an isolated parity chain, using its final height at most \(L_N\).

## 4. Both tables with arbitrary incidence, populations and span

Assume only the nonempty clean alternating chain, full columns, and the following **outgoing weights counted with multiplicity** for one of the two tables. In each table a row label is its weight. All high primes are \(1\bmod3\), all low primes are \(2\bmod3\), and all primes exceed 5. No residue colors beyond these are needed. The right columns give the two-step high outputs, obtained by concatenation.

| High | Low outputs | High outputs after two steps |
|---|---|---|
| 59 | 68,72,96 | 59,61,64,72,72,72,72 |
| 61 | 60,91,93 | 59,59,59,61,61,61,64,64 |
| 64 | 64,96,96 | 59,59,61,61,64,64,72,72 |
| 72 | 96,96,96 | 59,59,59,61,61,61,72,72,72 |

Low rows are \(60\to(59,61), 64\to(64,64), 68\to(64,72), 72\to(72,72), 91\to(59,59,64), 93\to(61,61,64), 96\to(59,61,72)\).

| High | Low outputs | High outputs after two steps |
|---|---|---|
| 14 | 16,17,23 | 14,15,15,17,17,17,17 |
| 15 | 14,23,23 | 14,14,14,14,15,15,17,17 |
| 17 | 22,23,23 | 14,14,14,15,15,15,15,17,17 |

Low rows are \(14\to(14,14),16\to(15,17),17\to(17,17),22\to(14,15,15),23\to(14,15,17)\).

**Conclusion.** Either table forces \(N\ll 1+L_N\) with an absolute constant. The last paragraph gives a version with hypotheses on counts in place of the tables.

In each table all row balances are exact. Write \(B_i,z_i,h_i\) for high width and its count-seven and count-nine populations on return dates \(0,\ldots,m\). The final population may be tagged by role even if no row follows. Full columns imply eight copies of every high target, giving
\[
 8(B_{i+1}-B_i)=h_i-z_i,\qquad 8 z_{i+1}\ge B_i.
\]
The inequality holds because every high row reaches a lightest high. Each count-seven row sends to two doubles giving **three** copies of count-nine targets with low weight at most the target weight. Each double is used at most twice. Thus these targets receive at least \(3z_i/2\) actual qualifying supplier incidences, counted once per low-to-high edge, since no double repeats a target. Hence
\[
 J\ \ge\ \sum_{i<m}(3z_i/2-h_{i+1})
 =\tfrac12\sum_{i<m}z_i+8(B_0-B_m)+h_0-h_m.
\]
Here \(4aB_i\le S\le4bB_i\). Therefore \(J\gg m S-O(S)\) in the sense \(J\ge c m S-C S\), proving the assertion by (1).

More generally the proof works on any clean alternating chain admitting exact bounded weights in \([a,b]\), two-step counts in \(\{7,8,9\}\), at least three such qualifying copies per seven pointing into the next nines through doubles, and \(\sum z_i\ge c m S-C S\). One can even replace this last assumption by the requirement that each high has at least one count-seven descendant within \(k\) returns for fixed \(k\). Count these paths ending at sevens using the upper bound \(8^j\) on the number of paths with multiplicity ending at any vertex after \(j\) returns, then sum over \(1\le j\le k\) and discard the last \(k\) dates. A common balanced choice of weights throughout the segment is necessary for this argument.

## 5. Limits

The [row check](../../experiments/cp286/check_roles.py) recomputes the two-step rows, balances, access to the lightest high and contacts for all rows in these three finite tables. Run from erdos-410 with pinned CPython 3.12.13, command

~~~powershell
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp286/check_roles.py > research/experiments/cp286/ROLES.json
~~~

The [output](../../experiments/cp286/ROLES.json) has contact counts 3, 3, 2, respectively. The check is exact and covers only these tabulated rows. The arbitrary-wiring deduction is on paper.

The proof excludes long prime realizations with extra span slack of both cp281 tables and their lifts. It gives no general increase of the span threshold \(96/59\). The [cp270 table](../cp270/CONTROL.md) has only two qualifying copies per seven. Its far double from weight 49 hits weights 46 and 52, with only 52 qualifying. The [cp246 barrier](../cp246/MODEL_M5_BARRIER.md) has count six, with lower endpoints of smaller weight. In a variable graph, taking weights to be actual log sizes would automatically omit every supplier above its target and would also miss exact conservation by the Euler gains. A further argument needs to force the relevant contacts or control the extent of changes of the weights. No proof of unrestricted exponential growth follows.
