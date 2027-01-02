# Cp253. Local independence of quadratic suppliers and a residence bound without a spectral gap

These are unconditional solo paper results. They extend [cp249, Theorems 1–2](../cp249/EISENSTEIN_RIGIDITY_AND_Q5.md) and the three-term calculation suggested in [the handoff, Lead 3](../cp251/CODEX_HANDOFF_AS_RECEIVED.md). The new step is to square the small integer in that calculation modulo the common recipient. For a different coefficient case we use Roth's theorem. The resulting independence test works with mixed signs, with rough comparability on a logarithmic scale, and with arbitrary external suppliers.

## 1. Angle equations and a consequence of Roth's theorem

Write \(F(p)=p^2+p+1\), \(\omega=(-1+\sqrt{-3})/2\). For a full quadratic row \(F(p)\) coprime to 3, each prime factor \(q\) is 1 modulo 3 by order, and splits in the Euclidean ring \(\mathbb Z[\omega]\). One may see Euclidean division by rounding both lattice coordinates, giving a remainder of squared relative modulus at most \(3/4\). The conjugate factors \(p-\omega,p-\bar\omega\) have no common prime since their difference has norm 3. Fix a generator \(\pi_q\) above each \(q\) and put \(\theta_q=\arg\pi_q\). The matrix \(V\) records signed multiplicities, positive for \(\pi_q\) in \(p-\omega\), negative for its conjugate. Thus
\[
 V_p\theta=-\alpha(p)\pmod{\pi/3},\qquad
 \alpha(p)=\arctan\!\frac{\sqrt3}{2p+1}.
\]
Changing the orientation at a column just reverses that column. Every retained row must be complete.

**Angle separation.** For fixed nonzero integer \(k\) and \(\epsilon>0\), as split primes \(q\) tend to infinity,
\[
            \operatorname{dist}(k\theta_q,(\pi/3)\mathbb Z)>q^{-1-\epsilon}.
                                                                    \tag{1}
\]
Indeed otherwise a subsequence of \(\pi_q=(A+B\sqrt{-3})/2\) approaches one fixed direction of angle \(j\pi/(3k)\) within \(O_k(q^{-1-\epsilon})\). Use the chart \(B/A\) or \(A/B\) in which the denominator has magnitude comparable to \(\sqrt q\). The limiting slope in this chart is algebraic since the direction is a root of unity. Exact equality would make \(\pi_q/\bar\pi_q\) a root of unity, impossible by the distinct ideals. For a rational slope use the elementary inverse-denominator gap. For an irrational slope, these approximations have error \(O_k(|\mathrm{den}|^{-2-2\epsilon})\) in a chart smooth at the direction, contradicting [Roth (1955), Theorem, p. 2](https://doi.org/10.1112/S0025579300000644). The denominators tend to infinity. This gives an ineffective cutoff, uniform for a fixed finite collection of \(k\)'s.

In particular, a fixed finite set of signed rows with source sizes at least \(R^{u+o(1)}\) cannot span over \(\mathbb Q\) a coordinate of a recipient of size \(R^{v+o(1)}\) with \(0<v<u\). Here \(R\to\infty\) and the signed multiplicities must stay bounded. Clear denominators, take angles modulo \(\pi/3\) and apply (1) with \(v(1+\epsilon)<u\). There are only finitely many matrices at bounded dimensions and entries. This argument does not make the cutoff uniform in unbounded determinants.

## 2. Independence of any three partners

Assume a fixed number of full large quadratic rows with primes \(Q\ge R^{8-o(1)}\) and matrix \(V_Q\), and up to three other full rows
\[
             F(P_i)=b\,c_i,\qquad
             b=R^{3+o(1)},\qquad P_i=R^{4+o(1)}.
\]
Here \(b,c_i\) are primes, \(b\) is absent from the large rows, the \(P_i\) are distinct, and all rows avoid 3. We assume a bounded number of columns and bounded multiplicities. Enlarge the large-row matrix by any missing \(c_i\) columns of zeros. The restrictions of the \(c_i\) coordinate functionals to \(\ker_{\mathbb Q} V_Q\) are linearly independent for sufficiently large scale, even allowing repeated \(c_i\) in the initial description.

To prove this assume failure along a sequence and fix the incidence data and signs by extraction. Write \(V_{P_i}=s_i e_b+t_i e_{c_i}\) with \(s_i,t_i=\pm1\). A dependence gives fixed integers \(a_i\), not all zero, with
\[
           \sum_i a_i s_i V_{P_i} = (\sum_i a_i)e_b+\sum_j h_j V_{Q_j}
                                                                    \tag{2}
\]
for fixed integral \(h_j\) after clearing denominators. If \(\sum a_i\ne0\), (1) at \(b\) contradicts the angle error \(R^{-4+o(1)}\). Remove zero coefficients. With \(\sum a_i=0\) the angles are small enough that their congruence is equality, so
\[
                    \sum_i a_i s_i\alpha(P_i)=O(R^{-8+o(1)}).
\]
Put \(X_i=s_i(2P_i+1)\). These are distinct, of absolute size \(R^{4+o(1)}\), and all equal modulo \(2b\). Indeed reduction at \(\pi_b\) identifies \(P_i\) with \(\omega\) for one sign and \(\bar\omega\) for the other, so \(X_i\) always reduces to \(2\omega+1\). They are odd, and \(X_i^2\equiv-3\bmod b\). Taylor expansion with cubic error gives
\[
                        \left|\sum_i a_i/X_i\right|\le R^{-8+o(1)}.   \tag{3}
\]
Two terms are impossible because the gap is at least \(2b/|X_0X_1|\).

For three terms write \(X_0=X,\ X_1=X+2bm,\ X_2=X+2bn\), so \(|m|,|n|\le R^{1+o(1)}\) and \(mn\ne0\). Put
\[
     A=a_1m+a_2n,\qquad E=-XA+2b a_0mn .
\]
After multiplication by \(X_0X_1X_2\), the numerator on the left of (3) is \(2b E\). Hence both \(E\) and \(A\) have magnitude at most \(R^{1+o(1)}\). But
\[
                      b\mid E^2+3A^2 .
\]
This positive integer is less than \(b\) for large \(R\). Positivity follows since \(A=0\) leaves \(E=2b a_0mn\ne0\). This proves independence. In particular there is no need to assume that the \(P_i\) have small relative gaps.

The last argument separately handles relations of zero coefficient sum even if the coefficients vary. For example if \(\sum|a_i|+\sum|h_j|\le R^{\delta+o(1)}\), \(\delta<1/2\), the same proof gives \(|A|,|E|\le R^{1+\delta+o(1)}\), still impossible. The nonzero sum case in (1) has a fixed coefficient restriction.

## 3. An explicit pattern, including cuts

Use the incidence from [the cp249 script](../../experiments/cp249/verify_eisenstein_rigidity.py) at its function check_m5_sign_rigidity. The [cp246 script](../../experiments/cp246/verify_m5.py) uses different connections, including two identical full rows at vertices 16,17. Those two alone would imply equal source primes. The following argument concerns the cp249 connections.

The labels at one transition are sources \(P,Q\) of weights 4,8 and targets \(b,c_0,\ldots,c_4,d_0,d_1\) of weights \(3,5,\ldots,5,6,6\). Labels within a date are distinct primes. The four \(P\) packets are \(bc_i\) for \(i=0,1,3,4\). The eight \(Q\) packets, numbered from zero, are \(c_i c_j d_\ell\) in the order
\[
 (01,0),(12,0),(23,0),(34,0),\qquad
 (02,1),(13,1),(24,1),(40,1).
\]
Delete **any at most two source rows**. No sequence of such retained packets exists with all displayed prime labels \(R^{w+o(1)}\), \(R\to\infty\), for their weights \(w\). Deleted rows impose no equations and any other suppliers are permitted.

First observe that two \(Q\)'s sharing \(c_i,d_\ell\) must have the same relative sign at one and opposite at the other. Agreement at both would give \(c_i d_\ell\mid Q-Q'\). Opposition at both gives \(c_i d_\ell\mid Q+Q'+1\). Both fail by the exponents 11 versus 8 and distinctness. Normalize the coefficient of \(d_\ell\) in each signed row to \(+1\). The coefficients at a shared \(c_i\) in rows of this colour are now opposite.

With all \(Q\) rows present, sum the normalized triangle \(02,24,40\) in colour 1. The result is \(3e_{d_1}\). This is impossible by (1) applied to \(d_1\), regardless of the \(P\)'s.

With one or two \(Q\) rows missing, at least three \(P\) rows remain. The binary rank of the retained unsigned \(Q\) matrix on its seven columns is 5 except at the two deletion pairs \(\{1,6\},\{2,4\}\), where it is 4. For a direct check, the binary kernel equations are \(z_j=z_i+y_\ell\) for each retained edge. Enumerate \(z_0,\ldots,z_4,y_0,y_1\in\{0,1\}\) and count simultaneous solutions. The counts are 4 for all eight single deletions and 26 double deletions, and 8 for the two specified pairs. The [exact script](../../experiments/cp253/incidence.py) checks both this count and elimination over the binary field. Rank at least 5 modulo 2 implies rational rank at least 5 for any signs by the odd minor. Kernel dimension at most two contradicts Section 2.

For deletion \(\{1,6\}\) consider the retained paths \(2,3,4\) of colour 0 and \(2,0,4\) of colour 1. Write \(z_i,y_\ell\) for the corresponding coordinate functionals on the rational kernel. Each path gives
\[
                 \pm z_2\pm z_4+2y_\ell=0
\]
by cancellation at the middle vertex. Thus both \(y_\ell\) belong to the span of \(z_2,z_4\), and so do \(z_0,z_3\) by the individual rows. This contradicts independence of \(z_0,z_3,z_4\). The other pair is its reflection \(i\mapsto4-i\). This covers all deletions.

## 4. A residence estimate with arbitrary exterior wiring

Here is the interval consequence. On dates \(0,\ldots,N\) of an actual orbit suppose all weights are positive integers and conserved,
\[
          \sum_j m_{ij} w'_j=e_i w_i,\qquad s=\sum_i e_i w_i.
\]
Use full valuation matrices, so \(s\) is constant. There is no upper bound on \(s\) or on the number of components. Count a step if it contains at least \(\eta s\) vertex-disjoint retained patterns of Section 3 with the indicated weights and quadratic sources, for a fixed \(\eta>0\). Then
\[
       \#\{\text{counted steps}\}\ll_\eta
                 \frac{1+\log a_N}{\log(2+s)}.                         \tag{4}
\]
In particular an alternating chain with \(M\) copies at each quadratic date, \(s=160M\), with at most two rows per copy rewired arbitrarily on a positive proportion of copies, satisfies \(N\ll 1+L_N/\log(2+M)\) if such dates have positive lower frequency. This includes cyclic shifts in the quartic-to-quadratic direction with the cp249 return template intact and shifts of up to two return rows per block. It requires no translation invariance, roughness or spectral gap. A positive proportion of the copies and dates here means fractions bounded below by fixed positive constants. The constants may depend on these fractions.

For the proof, make \(e_iw_i\) slots of value \(x_i=\log p_i/w_i\) at each prime. Assign the output slots in blocks of \(m_{ij}w'_j\) copies at \(x'_j\) to row \(i\). Their mean is \(x_i+g_i/(e_iw_i)\) with \(g_i=\log(U_{e_i}(p_i)/p_i^{e_i})\). Let \(D_t\) sum absolute differences over all ordered pairs of output slots within the same input row. Averaging the output list within rows decreases \(s^{-1}\sum_{u,v}|x_u-x_v|\) by at least \(D_t/s\) by convexity on cross pairs. Subtracting the drifts changes this quantity by at most \(2\sum_i g_i\). Its value lies between 0 and \(2L_t\). Consequently, as in [cp243 SPREAD](../cp243/SPREAD.md),
\[
     \sum_{t<N} D_t/s\le 4L_N,\qquad \sum_{t<N}g_t=L_N-L_0.
\]
The total of \(|x_i-x'_j|\) over distinct edges of the step is at most \(D_t+\sum_i g_i\), by comparison with the row means and the integer multiplicities.

Each retained graph in Section 3 is connected on the participating labels. Indeed there are at least two edges of each colour and the two colour classes each touch at least three of the five \(c_i\)'s. All five remain incident after at most two deletions. The remaining \(P\) rows attach \(b\). There exist \(\epsilon>0,X_0\) such that if the minimum normalized log in a pattern is \(X\ge X_0\), the range is at least \(\epsilon X\). Otherwise a sequence with \(X\to\infty\) and range \(o(X)\) gives the excluded scales with \(R=\exp X\). A path across that range costs at least \(\epsilon X\) in absolute edge differences.

For large \(s\) at most \(2s^{1/2}\) disjoint patterns can have \(X<(\log s)/16\), since each needs a prime below \(s^{1/2}\) on one of the two dates. On a counted step at least \(\eta s/2\) thus pay \(\gg\log s\) each. Sum the preceding inequalities. For bounded \(s\), steps containing a participating prime below \(\exp(8X_0)\) cost a fixed positive amount of \(g_t\) or \(g_{t+1}\), with the very last step counted separately. The other counted steps cost a fixed positive amount of \(D_t/s+g_t\). This proves (4).

In particular, on a putative zero-slope sequence with such conserved slots the frequency of those patterns must vanish in the sense of (4). Covers of large girth need not retain the patterns. The bound also requires the weight equations throughout the interval, including steps that are not counted. It does not resolve general clean trajectories, general necklaces, or exponential growth.

## Checks and provenance

The calculation uses the supplied three-term idea, the two-scale angle identity of cp249, the [cp251 audit qualifications](../cp251/AUDIT_CP246_250.md) and the independent divisibility, Roth and incidence arguments above. In particular the signature sample from cp249 was not used as a proof. Reducing signs modulo 2 gives the same binary rank for every possible assignment. Three deletions can already leave rank four in 20 of 56 cases, so the displayed rank argument alone does not cover that extension. The triangle and two-path arguments use the exact products, including the colour prime. The topological pattern is a hypothesis, not a consequence of the five role counts.

Run `.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp253/incidence.py` from the problem directory. The [receipt](../../experiments/cp253/RESULT.json) records the rank and connectivity checks plus 63,000 finite integer checks of the numerator and divisibility identities. The proof of the identities is algebraic. Independent paper review pending.
