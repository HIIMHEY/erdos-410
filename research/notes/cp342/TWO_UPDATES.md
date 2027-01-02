# CP342 · Two sparse concentrations two steps apart force an even endpoint

Solo paper result, pending independent review. This uses the [single-row upper bound (8)](ODD_VALUES.md#2-the-single-row-inequality) in a range where the one-step restriction (10) alone permits concentration. The argument removes the assumption in [CP338](../cp338/CHANGING_SMALLER_ENDPOINTS.md) that nearly all intermediate stock avoids a specified range of bases, for this two-update setting.

## 4. Statement

Let \(a_0\to a_1\to a_2\) be consecutive iterates, \(H\le\log a_j\le2H,\ A=\log H\). Fix \(x>0\) and \(0<\rho<1\). At \(j=0,2\) choose sets \(S_j\) of primes at most \(H^x\), of sizes \(s_j\), possibly including 2. Suppose
\[
     W_{S_j}(a_j)\le H^\rho,\qquad
                 (1+s_0+s_2)^2\log A=o(A).                         \tag{11}
\]
For all sufficiently large such triples, **\(a_2\) is even**. No matching of primes or exponents at the endpoints is assumed. There is no minimum selected mass, and the entire middle factorization may have unbounded width. In particular the case of a bounded number of endpoint primes is covered for every fixed \(\rho<1\).

This excludes the odd-square middle of [CP340](../cp340/TWO_STEP_SCALE_SPILL.md) in the overlapping range of hypotheses. In fact \(a_2\) odd would allow a middle state that is twice a square as well. We will only require that its odd prime exponents be even.

## 5. Compressing the middle

Suppose \(a_2\) is odd. On the odd rows of \(a_1\), equation (8) with \(S=S_2\) gives
\[
             \log p\le H^{u+o(1)},\qquad u=(1+2\rho)/3<1,
\]
since each individual log spill is at most \(H^\rho\). Fix \(u<\beta<\gamma<1\). All these rows are therefore below the **same** log-base bound \(U=H^\beta\). By [CP339 (3)](../cp339/PREDECESSOR_OF_A_CONCENTRATED_STATE.md#1-a-collective-spill-bound-for-arbitrary-full-exponents), a list of \(O_{x,\rho,\beta,\gamma}(s_2)\) of them carries all but \(O(H^\gamma)\) of their total log size. To check the parameters, remove 2 from \(S_2\) as no odd row contributes it, take \(r=1/2\), choose \(\eta_0<(\gamma-\beta)/2\), and take fixed \(k,m\) with \(x(1/k+1/m)<\eta_0\). The omitted cost there is at most
\[
  4H^\rho+O\big(U\exp(O_k(s_2\log(2+s_2)))+
                 (1+s_2)U(1+\log(1+U))H^{\eta_0}\big)=O(H^\gamma).
\]
For an empty odd list use the whole spill. Include the binary row if present. This is the only compression step. Its use of the actual spill allows arbitrary mergers.

Take the rows of \(a_0\) on \(S_0\) and the just selected rows of \(a_1\) as candidate sources. Let \(n\) be their combined number, counting dates separately. We have
\[
 n\ll 1+s_0+s_2,\qquad
 \sum_{\rm candidates}\log p\le s_0 xA+n H^\beta,\qquad
 \sum_{\rm other\ sources} e_p\log p=O(H^\gamma).
\]
In particular the candidates have total log size at least \(H\) for large \(H\). Their base logs together are power smaller than \(H\). This second fact was unavailable for arbitrary middle bases in the earlier two-update spill argument.

## 6. The full endpoint ratio

Write \(s=s_0+s_2\). We will apply the degree-one logarithmic form estimate to a positive rational \(V\) times a product of at most \(s\) primes at most \(H^x\) with coefficients of size \(O(H)\). As in [CP338 §1](../cp338/CHANGING_SMALLER_ENDPOINTS.md#1-a-return-bound-with-no-matching-of-smaller-endpoint-labels), [Bugeaud Theorem 1.1 (1.2)](https://arxiv.org/pdf/2209.00275#page=2) bounds the negative logarithm of the absolute value of a nonzero real log form by \(K\max(1,h(V))\), where \(h\) is rational log height and \(K=(C_x A)^{s+2}\) with \(C_x\) sufficiently large.

Set \(Q=100(n+1)K\). Partition the range below \(H\) into \(n+1\) consecutive intervals \([T/Q,T)\), \(T=H Q^{-i},\ 0\le i\le n\). One contains no candidate mass \(e_p\log p\). We have
\[
                 (n+1)\log Q=O\big((1+s)^2\log A\big)=o(A)
\]
by (11), so even the lowest endpoint exceeds \(H^{1-o(1)}\) in the sense that its log divided by \(A\) tends to one. Keep all candidates of mass at least \(T\) for the empty interval. Some row is kept because otherwise the candidates together weigh at most \(nT/Q<H\). The mass of all omitted sources at both dates is at most \(nT/Q+O(H^\gamma)\).

For each source write \(G(p,e)=\sigma(p^e)/p^e\). Multiply the exact ratio \(a_2/a_0\) by the inverse gains of all omitted sources and correct every retained source. The result is
\[
  \Omega=\frac{a_2}{a_0}
           \prod_{\rm omitted}G(p,e)^{-1}
           \prod_{\rm kept}\frac{p-1}{p}
         =\prod_{\rm kept}(1-p^{-e-1}).
\]
Thus \(0<-\log\Omega\le2n e^{-T}\), including when a binary source is kept. Expand only the selected endpoint primes from \(a_2/a_0\) into separate logarithms. The remaining rational \(V\) contains the quotient of the endpoint residuals, the inverse gains and the corrections. Its height satisfies
\[
 h(V)\le 2H^\rho+nT/Q+O(H^\gamma+A)+s_0xA+nH^\beta
                                     <T/(4K).
\]
Indeed the sum of the omitted gain heights is at most their mass plus the two full log gains, each \(O(A)\), since \(G(p,e)\) has height at most \(\log\sigma(p^e)\). The other errors are absorbed because \(T/K=H^{1-o(1)}\). The real form has coefficients \(O(H)\) on the selected primes and coefficient one on \(V\), with zeros or unit factors omitted. Consequently
\[
                 T-\log(2n)\le-\log|\log\Omega|
                         \le K\max(1,h(V))<T/4 ,
\]
a contradiction. All identities here use the complete exponents, including at merged middle rows.

## 7. Time consequence and limits

On any prefix starting with a fixed seed, mark dates at which some set of at most \(C(\log L_t)^r\) primes up to \(L_t^x\) leaves log residual at most \(L_t^\rho\), with fixed \(C,x>0,\ 0\le r<1/2,\ 0<\rho<1\). For two marks two steps apart at sufficiently large height apply (11) with \(H=L_t\), slightly increasing \(x,\rho\) while keeping \(\rho<1\). This works since \(L_{t+2}-L_t=O(\log L_t)\). Each such pair forces its own even terminal date. Hence among the first \(N\) source dates there are at most
\[
                    O(1)+(L_N-L_0)/\log(3/2)
\]
such pairs. Consecutive marks also force an even terminal date at large height. Indeed if the successor were odd, all the odd rows at the first date would have even exponent. Apply [CP339 (1)](../cp339/PREDECESSOR_OF_A_CONCENTRATED_STATE.md#1-a-collective-spill-bound-for-arbitrary-full-exponents) to the marked odd rows with the odd marked recipients at the next date, \(U\ll\log L_t\), \(W\le (2L_t)^\rho\), and \(\epsilon,\eta>0\) small enough. This bounds their total size by \(o(L_t)\). The binary row, if any, has size at most \(L_t^{\rho+o(1)}\) by (6). Together the selected rows have size at least \(L_t-L_t^\rho\), a contradiction.

Taking disjoint triples of dates, a triple with two marks contains a pair at distance one or two. Thus the upper density of marks along any such subsequence is at most \(1/3\). There is no corresponding lower density bound. Delays of three and longer can involve additional large bases, and (11) leaves out less concentrated states. Neither a positive lower exponential rate nor the full Erdős limit follows.
