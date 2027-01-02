# CP331 · Inflow into large prime powers across unequal prime ranges

Solo unconditional paper argument by Codex, pending independent review. This note extends the selected-column calculation in [CP329](../cp329/SPARSE_AND_ORDER.md) to source primes beyond the log-height. It then puts the estimate into the [CP330 potential](../cp330/SPLITTING.md). The [companion construction](POINTWISE_OBSTRUCTION.md) shows why some outside inflow cannot be removed by a uniform per-step bound.

## 1. Selected receiving primes

Use natural logs. Let \(H\le\log a<2H\), \(b=\sigma(a)\), and \(\log b\le3H\). Write \(p^{d_p-1}\parallel a\) on occupied rows and
\[
 F(p,q)=v_q(U_{d_p}(p))\log q,\qquad U_d(p)=(p^d-1)/(p-1).
\]
Fix \(x>0\) and \(X=H^x\). Consider \(s\ge1\) selected odd primes \(q\mid b\) in \(Q/2<q\le Q\le 2X\), all \(q\le X\). For \(p\le X\) use the [CP310 graph](../cp310/STATIC_GRAPH_TWO_THIRDS.md) \(G_X\), with an edge \(p\to q\) if the order \(h=\operatorname{ord}_q(p)>1\) and \(v_q(p^h-1)\log q>\sqrt{2q}\log X\). For \(p=q\) there is no transfer. Denote by \(R\) the transfer to the selected primes from \(p\le X\) outside the graph, excluding the whole contribution of graph pairs. Then
\[
 \frac R H \ll_{x,\epsilon} H^\epsilon
  \left(\frac1Q+\frac{s\sqrt Q}H+
        \sqrt{\frac{s X}{H Q}}+
        \frac{s^{2/3}X^{1/3}}{H^{2/3}}+
        \frac{s^{1/2}X^{2/5}}{H^{3/5}Q^{1/10}}\right)              \tag{1}
\]
for every fixed \(\epsilon>0\) and sufficiently large \(H\). The empty set costs zero. The bound retains the selected count in each recipient interval.

For an odd recipient there is an intrinsic part \(\nu\log q\) with \(\nu=v_q(p^h-1)\) for \(h>1\) and \(\nu=0\) for \(h=1\), and a lifting part \(v_q(d_p)\log q\), both used only when \(h\mid d_p\). Lifting needs \(d_p>Q/2\), so costs \(O((H/Q)\log H)\) in total by \(\sum_{p\mid a}d_p\ll H\). For \(2\log X<\nu\log q\le\sqrt{2q}\log X\), CP310 Lemma 2 gives \(O(s\sqrt Q\log X)\).

For the remaining intrinsic terms count order incidences, each costing at most \(2\log X\). On \(D\le h<2D\), \(D\ge2\), let \(n_h(j)\) be the number of selected primes where \(j\) has exact order \(h\). Write \(I_D\) for the incidence count on the occupied pairs \((p,h)\) with \(h\mid d_p\). The residue-class count, summed over the orders dividing \(q-1\), gives
\[
 I_D\ll H^{o(1)} sDX/Q.
\]
Indeed there are \(\varphi(h)\le2D\) exact order residues and at most \(1+X/q\ll X/Q\) representatives per residue. Here \(H^{o(1)}\) in an upper bound permits \(O_{x,\epsilon}(H^\epsilon)\) for each \(\epsilon>0\).

Use Cauchy before enlarging the set of first variables. The total weight \(\sum_{p\mid a}\sum_{h\mid d_p}\varphi(h)=\sum_{p\mid a}d_p\ll H\) gives
\[
 I_D^2\ll H\sum_{D\le h<2D}\frac1{\varphi(h)}
                              \sum_{1\le j\le X}n_h(j)^2.
\]
The diagonal costs \(H^{o(1)}sX/Q\) inside the sum. If \(N_h\) is the number of selected primes with \(h\mid q-1\), the pair main terms cost \(O(X\sum_h N_h^2\varphi(h)/Q^2)\) and hence at most \(H^{o(1)}sX/Q\), since \(N_h\le Q/h\) and \(\sum_h N_h\le sH^{o(1)}\). Apply [CP329 (1)](../cp329/COSET_PAIRS.md) with \(Y=X,\ v=1\) to the pair discrepancies. Its interval length is arbitrary, so there is no hypothesis \(X\ll H\). The result is
\[
 I_D^2\ll H^{1+o(1)}
       \left(sX/Q+sQ/D+s^{3/4}Q^{1/4}\sqrt{X/D}\right).
\]
For bounded \(Q\) the same bound follows by \(n_h(j)\ll1\) and the diagonal count. Minimize against the residue-class count separately for each summand after taking square roots. For the second summand, bound the minimum by the geometric interpolation with weight \(1/3\) on \(sDX/Q\). For the third use weight \(1/5\). These cancel \(D\) and give \(H^{1/3}s^{2/3}X^{1/3}\) and \(H^{2/5}s^{1/2}Q^{-1/10}X^{2/5}\), up to the same loss. The first term uses the square root directly. Sum the logarithmically many order intervals, multiply by \(2\log X\) and add lifting and deep terms. This proves (1).

## 2. A superlinear range for heavy receiving powers

Fix \(0<\alpha\le\omega\le x\) and \(0<\beta<1\). For all selected columns
\[
             H^\alpha\le q\le H^\omega,\qquad v_q(b)\log q>H^\beta
\]
the total ordinary inflow from \(p\le H^x\) is \(O(H^{1-c})\) for some \(c>0\), provided
\[
 \boxed{\quad
 \omega<2\beta,\qquad x<\alpha+\beta,\qquad
 x<2\beta,\qquad 4x<1+5\beta+\alpha .
 \quad}                                                          \tag{2}
\]
The constants depend only on the fixed parameters. Selection after observing \(b\) is allowed. Indeed every interval has \(s\le 3H^{1-\beta}\), even if it contains all the selected columns. Restrict dyadic intervals to the displayed prime range. In (1) the five normalized terms have exponents at most
\[
 -\alpha,\quad \omega/2-\beta,\quad (x-\alpha-\beta)/2,\quad
 (x-2\beta)/3,\quad (4x-1-5\beta-\alpha)/10,
\]
up to the arbitrarily small loss and bounded dyadic factors. Strict inequalities allow both that loss and the sum over prime intervals. No reciprocal-sum hypothesis is used.

For instance take \((\alpha,\omega,x,\beta)=(13/20,9/8,9/8,3/5)\). This covers targets in an interval containing the CP330 escape cutoff for sufficiently large \(H\), with source primes all the way to \(H^{9/8}\). The normalized errors before \(H^{o(1)}\) have exponents at most \(-3/200\), so \(c=1/100\) is admissible. At any fixed exponent cap \(d_p\le E\) all the pairs in this region are outside the graph for large \(H\), since \(\nu\log q<h\log p\le E\log X\). Thus (2) bounds the **entire** inflow from those capped rows into these columns. This application does not require the successor to be an odd square.

## 3. Loss on an annulus, with the outside supply located

Use a fixed set \(\mathcal A\) of primes in \([H^\alpha,H^\omega]\), for example the entire interval, and the same graph \(G_X\) throughout an \(N\)-step band with \(H\le L_t=\log a_t<2H\) at every date including the endpoint. Assume (2). Set \(A=\log H\), \(m_t(p)=v_p(a_t)\log p\), and use \(F_t(p,q)\) for the actual log transfers. For \(H^\beta\le B\le H\), at each \(q\in\mathcal A\) let
\[
  z_t(q)=\sum_{p>X}F_t(p,q)
       +\sum_{\substack{p\le X,\ p\notin\mathcal A\\ p\to q\ \text{in }G_X}}F_t(p,q),
 \qquad
  J_B=\sum_{t<N,\ q\in\mathcal A}\min\{z_t(q),(m_{t+1}(q)-B)_+\}.
\]
In particular when \(\omega=x\) and \(\mathcal A\) contains the full interval, the second sum is only from the one possible graph predecessor below \(H^\alpha\). Let \(V\) be all ordinary contributions from \(p\le X\) to the columns in \(\mathcal A\) with mass \(>B\) at their receiving dates. By (2), \(V\ll NH^{1-c}\).

The CP330 proof now gives
\[
 \sum_{t<N}\sum_{\substack{p\in\mathcal A\\ m_t(p)\ge BA^3}} m_t(p)
     \ll_x A^2(1+\log(2H/B))(H+J_B+V).                             \tag{3}
\]
For a single dyadic mass interval there is a smaller logarithmic cost. For \(H^\beta A^3\le S\le 2H\) take \(B=S/A^3\). Then for sufficiently large \(H\)
\[
 \sum_{t<N}\sum_{\substack{p\in\mathcal A\\ S\le m_t(p)\le 2S}}m_t(p)
                  \ll_x A^2(1+\log A)(H+J_B+V).                    \tag{4}
\]
In (3), if \(J_B=o(NH/A^3)\) and \(N/A^3\to\infty\), the indicated mass has vanishing mean share. The criterion \(J_B\) includes two specific sources of outside supply. No assertion that either is small on an actual orbit follows from (1).

Here are the details of the adaptation. The CP330 row-splitting lemma remains valid for \(p,q\le H^x\) with constants and starting height depending on \(x\). Its proof only uses the size restriction to bound \(\log p,\log q\ll_x A\) in Matveev's height parameters, and to bound \(\log(p-1)+1\ll_x A\) in the cofactor estimate. The error \(O_x(A^2)\) is absorbed since \(m_t(p)\ge BA^3\ge A^5\) for large \(H\). Thus for \(P=\log\sigma(p^e)\) and \(W=P-F_t(p,q)\) its bounds are \(W(1+\log(P/W))\gg_x P/A^2\) and \(W\ge P/A^3\).

For (3) use \(\Phi(u)=u\log^+(u/B)\) on nonnegative \(u\), with the continuous value at zero. For (4) instead use this function up to \(3S\) and the tangent line above \(3S\). Both are convex, increasing and zero on \([0,B]\), so are superadditive. On \([0,2H]\) their Lipschitz constants are at most \(K=1+\log(2H/B)\) and \(K=1+\log(3S/B)\), respectively. For each row \(p\in\mathcal A\) retain only graph children in \(\mathcal A\) and write its nonnegative loss as \(\Phi(P)-\sum_{q\in\mathcal A:\,p\to q}\Phi(F_t(p,q))\). On the indicated rows this loss is \(\gg_x m_t(p)/A^2\) by the calculation in CP330 §2. In (4) all the arguments in the row inequality are at most \(P\le 2S+\log2<3S\), so the formula on that row is unchanged by the tangent continuation.

For the column inequality, write \(m=u+w+z\) with \(u\) its sole possible graph input from \(\mathcal A\), \(w\) its ordinary input from \(p\le X\), and \(z=z_t(q)\). For either function,
\[
   \Phi(m)-\Phi(u)\le
         K w\,{\bf1}_{m>B}+K\min\{z,(m-B)_+\}.
\]
To see this, remove \(w\) first at Lipschitz cost, then integrate the slope over \([u,u+z]\) above \(B\). Its length is at most \(z\) and at most \((m-B)_+\). Sum the row losses as in CP330, replacing \(\Phi(P)\) by \(\Phi(m_t(p))\) at cost at most \(K\) times the Euler gain, which sums to \(<H\). The endpoint term is at most \(2HK\), since \(\Phi(0)=0\). This yields (3) and (4) and accounts for paths or cycles of any length.
