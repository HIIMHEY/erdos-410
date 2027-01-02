# CP336 · A depth cutoff on actual replenishment

Solo paper argument, pending independent review. The cutoff uses the strongest eligible supplier for each receiving power on each date. The argument permits arbitrary labels, all merged exponents, and arbitrarily many returns on the band.

Let \(a_0,\ldots,a_N\) be an actual segment with \(H\le L_t=\log a_t<2H\) at all dates. Put \(A=\log H\), \(K_A=A^2(1+\log A)\). Fix \(0<x<2,\ 0<\theta<1-x/2,\ b>3\). Take \(U=H^\theta,\ E=\lceil A^{b+4}\rceil\) and \(H/K_A\le B\le H\). Let \(\mathcal A\) be any fixed set of odd primes up to \(H^x\). For an occupied prime \(p\), use
\[
 m_t(p)=v_p(a_t)\log p,\quad
 P_t(p)=\log U_{1+v_p(a_t)}(p),\quad F_t(p,q)=v_q(U_{1+v_p(a_t)}(p))\log q ,
\]
with zero values for absent rows. The row sum of \(F_t\) is \(P_t\), and the column sum is \(m_{t+1}\).

On step \(t\) inspect the \(q\in\mathcal A\) with \(m_{t+1}(q)>B\). Choose \(p_*(t,q)\) as in [the supplier bound](DEEP_SUPPLIERS.md#1-bounded-lists-of-deep-suppliers) with \(m=2\), among *all* actual rows with \(\log p\le U,\ e_p\ge E\), whether or not in \(\mathcal A\). Put \(Y=F_t(p_*,q)\) for this one supplier's full contribution, including any lifting, or zero if the list is empty. Put \(V\) for the other contributions from that eligible class and \(Z\) for the contributions from \(\log p>U\) or \(e_p<E\). These are dated quantities depending on \((t,q)\), and \(m_{t+1}(q)=Y+V+Z\).

Write \(\psi(z)=(z-B)_+\), and define the remaining import charge by
\[
 J=\sum_{\substack{t<N,\,q\in\mathcal A\\m_{t+1}(q)>B}}
   \left[\mathbf1_{p_*(t,q)\notin\mathcal A}\,\psi(Y)
          +\min\{Z,\psi(m_{t+1}(q))-\psi(Y)\}\right].              \tag{6}
\]
An empty list has zero preferred contribution. The first term is zero in particular if the preferred supplier outside \(\mathcal A\) has full row packet \(P_t(p_*)\le B\). This keeps its input in the actual column without charging the same amount as an import into the excess.

We claim
\[
 \boxed{\displaystyle
 \sum_{t<N}\sum_{\substack{p\in\mathcal A\\ m_t(p)\ge 2B}}m_t(p)
    \ll_{x,\theta,b} K_A\big(H+J+NH/A^b\big).}                    \tag{7}
\]
In particular, if \(N/K_A\to\infty\) on bands of diverging \(H\), the left side divided by \(NH\) tends to zero whenever \(J=o(NH/K_A)\).

**Proof.** At most \(2H/B\le2K_A\ll A^3\) columns are inspected on any one date. Choose a fixed \(k\) with \(\theta+x(1/k+1/2)<1\). Apply (1) and the first-assertion estimate in §2 to those columns and the eligible sources. Thus \(\sum V\ll NH/A^b\). This includes all eligible lifting copies at unselected rows. No restriction on short donors is required for this estimate.

Keep one incoming edge at each inspected column if and only if \(p_*(t,q)\in\mathcal A\). The retained graph may change at every step. For \(p\in\mathcal A\), let \(D_t(p)\) be \(\psi(P_t(p))\) minus the sum of \(\psi(F_t(p,q))\) over its retained children. The nonnegative function \(\psi\) is superadditive, so \(D_t(p)\ge0\). If \(m_t(p)\ge2B\) and none of its retained children exceed \(B\), then \(D_t(p)\ge P_t(p)/2\). If at least two exceed \(B\), then \(D_t(p)\ge B\), by summing the retained amounts and subtracting \(B\) once per child exceeding \(B\). Since \(B\ge H/K_A\) and \(P_t(p)\le L_{t+1}<2H\), this is at least \(P_t(p)/(2K_A)\).

If exactly one retained child \(q\) exceeds \(B\), then \(D_t(p)=P_t(p)-F_t(p,q)\). Apply [CP330 (1)](../cp330/SPLITTING.md#1-the-loss-at-one-row) in its polynomial cutoff version in [CP331 §3](../cp331/ASYMMETRIC_INFLOW.md#3-loss-on-an-annulus-with-the-outside-supply-located). Both \(p,q\le H^x\) and \(m_t(p)\ge2B\gg A^5\), as required. With \(P=P_t(p)\) and \(W=P-F_t(p,q)\) it gives \(W(1+\log(P/W))\gg_x P/A^2\). The increasing function on the left at \(W=cP/K_A\) equals
\[
   cP\,\frac{1+2\log A+\log(1+\log A)-\log c}{A^2(1+\log A)}.
\]
Choose \(c>0\) sufficiently small depending on \(x\), then take \(H\) large. This gives \(D_t(p)\gg_x P_t(p)/K_A\) also in the last case.

For each inspected column,
\[
 \Delta=\psi(Y+V+Z)-\psi(Y)=\min\{V+Z,\psi(Y+V+Z)\}
                           \le V+\min\{Z,\Delta\}.
\]
The identity holds also at equality with \(B\). For the difference between the column potential and its retained incoming potential, add \(\psi(Y)\) precisely when the preferred supplier is outside \(\mathcal A\). Uninspected columns have zero potential and no retained incoming term. Write \(T_t=\sum_{p\in\mathcal A}\psi(m_t(p))\). Since \(\psi\) is 1-Lipschitz, replacing \(\psi(P_t(p))\) by \(\psi(m_t(p))\) in the row sum costs at most \(L_{t+1}-L_t\). Summing all row losses is therefore bounded above by
\[
           T_0-T_N+(L_N-L_0)+J+\sum V\ \le\ 3H+J+\sum V .
\]
Apply the row lower bounds to obtain (7). This uses the same actual column accounting as [CP330 §2](../cp330/SPLITTING.md#2-a-convex-function-for-the-actual-transfers), with the positive part at this higher threshold and the enlarged choice of eligible suppliers.

If the left side of (7) has a positive mean share and \(N/K_A\) grows, the imports in (6) must have mean log size \(\gg H/K_A\). A very large collection of individually light long-exponent rows below \(\exp(H^\theta)\) cannot supply that residual even when they repeatedly rearrange along the same orbit. The allowed residual consists of actual short-exponent inputs, inputs above the base cutoff, and the excess contribution of a preferred outside donor above \(B\). The proof does not bound the repetition of those inputs or charge them to the orbit's Euler gains.

### Check of the logarithmic form used in the row bound

For the row and child in the proof let \(d=e_p+1\), \(f=v_q(U_d(p))\), \(R_0=d\log p\), and \(c=(p^d-1)/q^f\). Then \(\log c=W+\log(p-1)\), and
\[
 0<d\log p-f\log q-\log c=-\log(1-p^{-d})\le 2e^{-R_0}.
\]
In degree one, [Bugeaud, Theorem 1.1 (1.4)](https://arxiv.org/pdf/2209.00275#page=2) applies to the three logarithms with \(c\) last. The first two height parameters are \(\max(1,\log p),\max(1,\log q)\ll_x A\), and \(h_*=\max(1,\log c)\le R_0\). The normalized maximum \(B''\) is \(O(R_0/h_*)\). Indeed \(f\log q\le R_0\), \(d\log p=R_0\), and replacing \(\log p\) or \(\log q\) by one costs at most \(1/\log2\). Thus \(R_0\ll_x A^2 h_*(1+\log(R_0/h_*))\). The increasing subadditive function \(u\mapsto u(1+\log(R_0/u))\) on \([0,R_0]\), with value zero at zero, assigns cost \(O_x(A^2)\) to \(h_*-W\le1+\log(p-1)\). This loss is absorbed because \(P\gg A^5\) and \(P\le R_0\le 2P\). The remaining inequality is \(W(1+\log(P/W))\gg_x P/A^2\), as used above.
