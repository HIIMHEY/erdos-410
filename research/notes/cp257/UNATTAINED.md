# Cp257. When the infimum is not achieved

Solo paper extension of [STATIONARY_ERRORS](STATIONARY_ERRORS.md). All its restrictions on the stationary component apply. No fixed alphabet, real expansion bound or Diophantine conjecture is assumed.

Write \(u_{ti}=s_{ti}/e_{ti}\), \(\mu=\inf_{t,i} u_{ti}\), and \(\rho\) for the minimum rank over all nonempty finite transfer products on the component. Use the rational rank \(r_0\) of the leading fractions. By the first note \(\min(d,\rho)\ge r\ge r_0\). If \(\min(d,\rho)=r_0\), then the infimum \(\mu\) is unattained. The following alternative also holds on this event. For **every** finite set of labels, and rational numbers \(b_{ti}\) with \(\sum b_{ti} u_{ti}=0\), in the simultaneous realizations
\[
        \sum b_{ti}\log p_{ti} = o(a_0^{-\mu}).
        \tag{3}
\]
Here \(a_0\) is the component integer at the sampled origin. The estimate is pointwise on the limiting paths for fixed tests. The proof does not interpret \(a_0\) as the seed of the original intervals.

## 1. Orders of discrepancies

Record also limits of the logarithms of the absolute errors defining \(D_t\) divided by \(L_t\), for every possible finite basis in the first note. Use \(-\infty\) at zero. Work on the invariant event in question. We have \(Q_t=R_t\), and all these log pairings tend to zero. Fix any positive rational \(b\) and restrict to the invariant event \(b<\mu\). The gains are \(o(a_t^{-b})\), and \(a_{t+1}^b/a_t^b\to1\). Use the rational subspace \(B_t\) from Section 4 of the first note, with \(a_t^b\) in place of \(X_t\). The same preimage argument shows \(\rho\ge r_0+k\).

If \(k>0\), then \(a_t^b D_t\to\infty\). The proof under “The error has a new size” in Section 4 uses only this divergence, the gain estimate, stationarity and the two quotient isomorphisms. It applies verbatim, giving \(d\ge r_0+1\). Thus \(k=0\). In fact every pairing in \(R_t\), multiplied by \(a_t^b\), tends to zero. The finite limits define a stationary homogeneous coset as in Section 3 there. For signed limits, record the signs of pairings, or use the equivalent comparison of the corresponding monomial with one. Applying this for all rational \(b<\mu\) gives
\[
             \lim (-\log D_t)/L_t\ge\mu
\]
when \(D_t\) is nonzero. A zero discrepancy has order \(+\infty\). For \(\mu=0\) the first note already proves (3).

For the endpoint in the case \(\rho=r_0\), some finite product **starting at \(t\)** has rank \(r_0\) almost surely. Indeed if some interval somewhere has this rank, the set of left endpoints of such intervals is unbounded above by stationarity. A finite last one has probability zero by translation. Multiplication by the intervening matrices preserves the minimum rank. Each row in \(R_t\) annihilates this product since its image is exactly \(V_t\). The remaining gains are a finite sum of contributions with orders strictly larger than \(\mu\). This proves (3) at a single date in this case.

For \(d=r_0\), choose \(r_0\) prime coordinates with rationally independent leading fractions. If \(D_t\) is nonzero it satisfies a polynomial relation with these coordinates, as it is a signed rational function of the tuple. The two largest terms give a comparison within fixed factors between \(D_t\) and a rational monomial in the chosen primes. Their powers of \(D_t\) must differ because distinct monomials in the chosen primes have distinct leading fractions. Thus its order \(\lambda_t=\lim(-\log D_t)/L_t\) belongs to the common rational span of the fractions.

If any such order equals \(\mu\), the invariant real number \(\mu\) belongs to that span. This is an invariant event, and Section 3 of the first note shows \(\mu\) is rational there. Partition by its value. On each part all gains are \(o(a_t^{-\mu})\) by nonattainment. The same \(B_t\) argument with \(b=\mu\) forces \(D_t=o(a_t^{-\mu})\), which rules out equality of orders here. Indeed the comparing monomial times \(a_t^\mu\) has zero leading fraction, so tends to one by \(Q_t=R_t\) and (1). This gives the endpoint for \(d=r_0\) as well. Finally transport any finite combination to the last of its dates. Every discarded gain is \(o(a_0^{-\mu})\) in this fixed window. This proves (3).

## 2. Two arithmetic consequences

For any fixed recipient \(q\) of leading fraction \(v\) and suppliers \(p_i\) with \(m_{iq}\ge k\ge1\), let \(D\) be a common multiple of their \(e_i+1\). Consider any set of distinct nonnegative exponent vectors \(b\) with a **common** weight \(\sum_i b_i u_i=z<kv+\mu\). Under the alternative (3) there are at most \(D\) such vectors. In fact the products are distinct positive integers by unique factorization. Their pairwise differences are \(o(a_0^{z-\mu+o(1)})\) by (3), hence smaller than \(q^k\). They are distinct modulo \(q^k\) and killed by \(D\) there, by the full transfer rows. There are at most \(D\) such residues since the units modulo an odd prime power are cyclic. For bounded \(D\) one can instead count roots modulo \(q\) and use unique lifting for large \(q\). Compare [cp243 POWERS](../cp243/POWERS.md), which allows unequal weights up to \(kv\) with its own size condition. The present larger threshold requires a tied weight. It does not give a count for the union of the shells.

There is also an obstruction without a common recipient. If distinct labels \(q_1,\ldots,q_j\) at one date give the entire row
\[
              U_e(p)=\prod_{\ell=1}^j q_\ell^{m_\ell},\qquad
              \sum m_\ell=e,\qquad
              u_p=u_{q_\ell}=u<2\mu
\]
at a step in the limit, then (3) gives \(q_\ell-p=o(\sqrt p)\) in the realizations. Expanding the product and dividing the difference from \(p^e\) by \(p^{e-1}\) gives
\[
                 1+o(1)=\sum_\ell m_\ell(q_\ell-p)+o(1).
\]
The right-hand integer sum is even because all labels are odd, a contradiction. The proof works for every exponent in the finite shapes. If some labels have different leading fractions, closeness to \(p\) need not hold. Both consequences therefore give tests for \(\min(d,\rho)>r_0\).

## 3. Why a minimum cannot simply be assumed

Here is a stationary **symbolic** control with finite shapes. Randomize the phase of alternating exponents 6 and 12, each used on both labels at its date. Independently choose each matrix \(F_t\) with equal probabilities from
\[
       \tfrac16\begin{pmatrix}3&1\\3&5\end{pmatrix},\qquad
       \tfrac16\begin{pmatrix}5&3\\1&3\end{pmatrix}.
\]
All \(m_{tij}=F_{t,ij} e_{t+1,j}\) are positive integers and the column sums are right. If \(s_t=(x_t,1-x_t)^T\), then \(x_t=b_t+x_{t+1}/3\), with \(b_t=1/6\) or \(1/2\). The convergent sum \(x_t=\sum_{k\ge0}b_{t+k}/3^k\) is in \([1/4,3/4]\). The two first-digit intervals are disjoint, so each \(x_t\) has a nonatomic law. Almost surely \(r_0=2\), \(\rho=2\), and the infimum of the leading prime fractions is \(1/48\), approached but never attained. Indeed arbitrarily long constant digit strings starting in the exponent-12 phase occur almost surely by independent disjoint trials, whereas an infinite constant tail has probability zero. This tests only column sums, positive mass transport, stationarity and connectedness. It does not impose the packet equations or primality. In particular it supplies no actual integer orbit. Compare [cp235 SWITCH](../cp235/SWITCH.md) for a more detailed symbolic control and cp252 for its arithmetic exclusion.

The proof leaves open systems with free discrepancy scales, systems satisfying (3) with nonattainment, and infinite or diffuse components. All claims here await independent review.
