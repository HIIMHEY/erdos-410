# A real obstruction from reciprocal powers

Solo paper work, independent review pending. This combines [cp246's conserved weights](../cp246/ADAPTIVE_SPREAD.md) and the signed relations of [cp255](../cp255/SPLIT_RANK.md). It compares reciprocal powers at the size of the angles themselves, even when most of their mass is on a vanishing fraction of the primes. Unlike the tests in [COVERS](COVERS.md), it permits arbitrary sheet permutations.

## 1. A relative entropy identity

Use any actual interval or closed component. The full row and column conditions are
\[
    \sum_j m_{ij} w'_j=e_iw_i,\qquad \sum_i m_{ij}=e'_j,\qquad
    S_0=\sum_i e_i w_i=\sum_j e'_j w'_j,
\]
with positive real weights. Put \(x_i=\log p_i/w_i,\ g_i=\log(U_{e_i}(p_i)/p_i^{e_i})\). Fix \(\sigma>0\), set \(Y_i=\exp(-\sigma x_i)\) and \(Z_t=\sum_i e_iw_iY_i\). For each step use the two probability measures on the very same edges
\[
       \nu_{ij}=m_{ij}w'_jY_i/Z_t,\qquad
       \rho_{ij}=m_{ij}w'_jY'_j/Z_{t+1}.
\]
Then
\[
 \mathcal D_t=\sum_{ij}\nu_{ij}\log(\nu_{ij}/\rho_{ij})
     =\log(Z_{t+1}/Z_t)+
        \sigma\,\frac{\sum_iY_i g_i}{Z_t}.                           \tag{1}
\]
This follows by expanding, since \(\sum_j m_{ij}w'_j(x'_j-x_i)=g_i\). In particular
\[
  \sum_t\|\nu_t-\rho_t\|_1^2
       \le 4\sum_t\mathcal D_t
       \le 4\sigma\left(\frac{L_0}{S_0}+
                \sum_t\frac{\sum_i Y_i g_i}{Z_t}\right).              \tag{2}
\]
Indeed \(-\log u\ge 2(1-\sqrt u)\) gives the sum of squared differences of the square roots as a lower bound for the divergence. Apply Cauchy-Schwarz to the sum of the absolute differences. Also \(Z_N\le S_0\) and \(Z_0\ge S_0\exp(-\sigma L_0/S_0)\) by Jensen. For \(w_i\ge m>0\) the second term inside parentheses is at most \((L_N-L_0)/m\). In this case \(\sum_t|\log(Z_{t+1}/Z_t)|\le \sigma L_0/S_0+2\sigma(L_N-L_0)/m\), by (1). The estimate costs no mixing time. The identity holds for unrestricted exponents and for adaptive weights, but using the last bound then needs a lower bound on the weights.

## 2. A joint sign test

Consider fixed finitely many positive weights, with complete quadratic rows and no factor 3 on the relevant transfers. At a chosen step use an integral \(c\) with \(c^T S=0\) for the unsplit signed matrix, and \(\|c\|_\infty\le C\), supported on quadratic sources of weights at least \(\sigma\), where \(\sigma\) is one of the weights. Define the row stochastic transfer \(P_{ij}=m_{ij}w'_j/(e_i w_i)\). Write \(Y_t^*=Y_t/Z_t\). On any sequence of such steps with total one-step gain going to zero, uniformly in the allowed \(c\)'s,
\[
          \sum_{i:w_i=\sigma} c_i Y^*_{ti}=o(1).                    \tag{3}
\]
In fact the exact angle sum with \(\alpha(p)=\arctan(\sqrt3/(2p+1))\) is zero modulo \(\pi/3\). The sum has magnitude at most \(2C\sum_i g_i\) since \(\alpha(p)<1/p\). Thus it is zero as a real number for sufficiently small gain. The minimum prime tends to infinity. At \(w_i=\sigma\), \(\alpha(p_i)=(\sqrt3/2+o(1))Y_i\). At larger weights \(\alpha(p_i)=o(Y_i)\) uniformly by the fixed gap in weights. Sum after division by \(Z_t\), using \(\sum_iY_i^*\le1/m\). The same argument works on the heavier subset alone by choosing a relation supported there and changing \(\sigma\).

Here is a uniform residence criterion on a window of at most \(k\) updates ending at \(v\). Pull back each vector \(c^T{\bf1}_{w=\sigma}\), with the indicator interpreted as a diagonal mask, on the right by \(P_t\cdots P_{v-1}\). If a linear combination with coefficient absolute sum at most \(C'\) of such rows at possibly different dates has every entry at least \(\eta e_{vj}w_{vj}\), count the window. Fix \(C,C',\eta>0\). The number of counted windows of one fixed length is \(O(1+L_N)\) with constants depending only on these fixed data, \(k\) and the finite weights. This holds for arbitrary widths and time order.

To prove it, if all gain and edge differences on the window tend to zero, then (3) holds and
\[
    \sum_i e_i w_i\left|Y^*_{ti}-(P_t Y^*_{t+1})_i\right|
                 \le\|\nu_t-\rho_t\|_1.
\]
The matrices contract the weighted 1-norm by their column identities. Hence each pulled row paired with \(Y_v^*\) gives \(o(1)\) uniformly, which contradicts \(\eta\) after taking the combination. This proves that some gain or edge difference on every counted window exceeds a fixed positive threshold. Apply (2) and charge each step at most \(k\) times. One can sum over the finitely many choices of \(\sigma\). The transfer \(P\) here is the weight conjugate of the leading ordinary map \(M/e\). On a bounded window with vanishing gains its difference from the conjugated exact logarithmic Jacobian is \(o(1)\) in weighted 1-norm, since \(0\le e-pU'_e(p)/U_e(p)\le\sum_{r\ge1}r p^{-r}\le4/p\). The positive vector and (3) come from the values of the angle equations. A rank estimate on arbitrary derivatives would not give this test.

## 3. Necessary conditions on all lifts of the two-phase incidence

Use the unsigned template in [COVERS](COVERS.md) with any number of sheets, any bijections varying in time, and all its exponents and weights. At a low date assume the orientations descend to some base signed matrix \(S\) after independent column reversals. Let \(S_Q\) consist of its last eight rows. Write \(u=(1^4,0^8)^T\). The total number of such dates failing either condition
\[
                  u\in{\rm im}_{\mathbb Q} S,\qquad
                  {\bf1}_8\in{\rm im}_{\mathbb Q} S_Q               \tag{4}
\]
is \(O(1+L_N)\), uniformly in the cover, varying projected signs and wiring. Thus positive density of failures gives exponential residence. No restriction is imposed on the orientations at other dates.

Indeed take \(\sigma=4\) and \(8\) in turn. At each type sum \(Y^*\) over its sheets. Across a single base incidence the two sums differ by at most \(\|\nu-\rho\|_1/w'_j\), since the incidence is bijective. The bipartite graph of the return alone is connected. The P types join 0 to 1 through 4, while the Q types attach 5,6,7 to that component. If the edge difference tends to zero, all the type sums at the two ends agree up to \(o(1)\). On either phase their weighted sum is 1, so each tends to \(1/160\). If (4) fails, choose an integral left relation separating the indicated vector. In the second case extend by zeros on P. The coefficient bound is fixed as there are finitely many signed base matrices. The relation lifts by replication and (3) is impossible. This proves the claim by (2), keeping the gain needed for (3). The same reasoning applies on any fixed connected base with full lifts, separately on each suffix of the ordered weight classes.

For instance if \(S_Q\) has rank seven, the first condition forces all four signs at the anchor 0 to agree, since \(S_Q\) then has only that axis as kernel. The second condition requires that the eight Q equations with unit right side have a simultaneous solution. For an explicit failure of the latter, start with all signs positive and reverse every sign on row 17. Its row is now the negative of row 16. Their angle sum cannot vanish when the gain is small. This elementary case is also detected directly without the weighting. A harder choice passes (4) yet fails the finite joint test in COVERS. The all-positive orientation passes both (4) and the two first-digit tests. Thus these are necessary conditions. Nothing here forces a general orbit to carry bounded conserved weights or a sign pattern descending to the base.
