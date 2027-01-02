# CP338 · How long a wide rebuilding route can stay nearly closed

Solo paper argument, pending independent review. A count of the actual traffic into huge primes gives substantially longer return bounds than the [CP337 backward selection](../cp337/REBUILD_WITH_WIDE_INTERMEDIATES.md) allowed. When a smaller receiving column needs just one preferred donor, the width grows by addition. Pricing the loss of original prime copies also allows a route to start and finish on large powers of smaller primes, with changing exponents.

## 1. The parameters and the compressed width

Use an actual route with full powers, selected row sets \(V_j\) and products \(M_j\), and the outside-input and spill sums \(\mathcal I,\mathcal W\) of [CP337 §2](../cp337/REBUILD_WITH_WIDE_INTERMEDIATES.md#2-a-return-through-an-arbitrary-number-of-intermediate-rows). The strict intermediate states are odd squares. At each endpoint choose any nonempty list of odd primes whose full powers have individual log stock at least \(\Theta\). The lists and their exponents may differ. Define the loss of original endpoint stock by
\[
                       \mathcal B=\log\!\big(M_0/\gcd(M_0,M_\ell)\big).
\]
Put \(A=\log H\). Use a smaller-base cutoff \(Y\ge3\) with \(\log Y\le A^{C_0}\) for a fixed \(C_0\), and a huge cutoff \(\log p\ge\Theta\) with \(\Theta\le H\) and \(\log\Theta=(1-o(1))A\). All selected bases, including those at the endpoints, lie in the two permitted ranges \(p\le Y\) and \(\log p\ge\Theta\).

Let \(0<\zeta<\beta<1\) be fixed. Take \(k,m\) to be positive integers bounded by a fixed power of \(A\), with \(m\ge2\), and assume
\[
                    (1/k+1/m)\log Y\ \le\ \zeta A .
\]
Put \(b=m-1\). For \(1\le j<\ell\), let \(d_j\) count **distinct** source rows in \(V_j\) with bases at most \(Y\) that supply any huge base in \(V_{j+1}\). These are actual packet divisibilities. Let \(s_\ell\) be the number of smaller bases at the terminal date and write
\[
 n_*=\sum_{j=1}^{\ell-1} d_j(1+b+\cdots+b^{j-1})
                       +s_\ell\sum_{j=1}^{\ell-1} b^j .
\]
Assume \(\ell=o(A)\) and \(n_*\log(2+n_*)=o(A)\). Then, with
\[
       Q=128(n_*+1),\qquad V_*=\frac{\Theta}{2Q^{n_*+1}},
\]
one has
\[
              \boxed{\displaystyle \mathcal I+\mathcal B>\frac{V_*}{256\ell4^\ell}
                                                   =H^{1-o(1)}.}     \tag{1}
\]
The lower bound holds along any sequence satisfying the displayed growth hypotheses. In particular, it is uniform under any common bounds tending to zero in those hypotheses. For \(\ell=1\) the sum defining \(n_*\) is empty.

**Proof.** At any stage in the backward selection retain all huge bases and the smaller donors to huge retained bases at the next date. The latter number is at most \(d_j\). For the other smaller rows, the proof of [CP337 (1)](../cp337/REBUILD_WITH_WIDE_INTERMEDIATES.md#1-reducing-a-wide-polynomial-size-source-set) works with \(U=\log Y\) and \(E_s=\lceil32(k+1)(s+1)\rceil\), where \(s\) is the number of smaller retained columns at the next date. The long-exponent error is
\[
 O\big(s k m U(1+\log(1+U))\exp(\zeta A)\big)=O(H^\beta)
\]
when \(s\le n_*\). Its per-row log-base and lifting allowances are absorbed exactly as in CP337. The short-exponent CRT error with \(\eta=1/8,\ D=E_s+1\) has logarithm \(O((s+1)\log A)\). This is \(o(A)\), since \(n_*\log(2+n_*)=o(A)\) implies \(n_*\log A=o(A)\): split at \(n_*=\sqrt A\). The short-exponent argument thus also leaves an error \(O(H^\beta)\). This gives a choice of at most \(bs\) smaller retained sources besides the \(d_j\) donors to huge bases. The total mass of discarded rows on this step is at most four times their available spill bound plus \(O(H^\beta)\).

If \(s_j\) counts the smaller retained rows at a strict intermediate date \(j\), then \(s_j\le d_j+b s_{j+1}\). Unrolling bounds \(\sum_{j=1}^{\ell-1}s_j\le n_*\). At the terminal date \(s_\ell\le n_*\) if \(\ell\ge2\), so the bound justifies the use of \(s\le n_*\) in every backward step. When the receiver set is empty the smaller sources can all be discarded at a cost bounded by their spill alone.

Suppose the right side of (1) is an upper bound for \(\mathcal I+\mathcal B\). With \(\Delta=\log(M_\ell/M_0)\), the endpoint rational has height \(\mathcal B+\max(0,\Delta)\) and \(\Delta\ge-\mathcal B\). The exact identity (4) of CP337 gives
\[
       \mathcal W\le\mathcal I+\mathcal B+O(\ell A),\qquad
       h(M_\ell/M_0)\le\mathcal B+\mathcal I+O(\ell A).
\]
At each date the spill into discarded next rows is at most their full log stock, in addition to the original step spill. The backward mass recurrence of CP337 therefore bounds total discarded stock by
\[
                 \ell4^\ell\big(\mathcal W+O(\ell H^\beta)\big)
                      \le V_*/128
\]
for large \(H\). Here \(V_*=H^{1-o(1)}\), while \(\ell4^\ell=\exp(o(A))\), so the error is \(o(V_*)\). Select a vacant interval \([U_0/Q,U_0)\) among the \(n_*+1\) geometric intervals between \(V_*\) and \(\Theta/2\), using the log stocks of the at most \(n_*\) retained intermediate smaller rows. Discard those below \(U_0/Q\). The total discarded stock is then at most \(U_0/64\). Every retained row has stock at least \(U_0\), including those at the endpoints, and every huge base has log size at least \(2U_0\).

Apply the correction \((p-1)/p\) to the Euler factors of the retained smaller source rows, including those at the start. The corrected rational \(\Omega\) is different from one by [CP337's parity and positivity argument](../cp337/REBUILD_WITH_WIDE_INTERMEDIATES.md#2-a-return-through-an-arbitrary-number-of-intermediate-rows). Its log height is at most the endpoint height, the original \(\mathcal I+\mathcal W\), twice the discarded log stock, and \(O(\ell A+(n_*+H/\Theta)\log Y)\) for discarded gains and the corrections. The latter term accounts for at most \(2H/\Theta\) starting rows. This combined bound is at most \(U_0/4\) for large \(H\), since \(\mathcal I+\mathcal B\le V_* /(256\ell4^\ell)\) and \(\ell\ge1\). The real logarithm is at most \(O((\ell H/\Theta+n_*)e^{-U_0})\) in absolute value by the corrected factor formula at the smaller bases and the huge-base cutoff at the others. The number multiplying \(e^{-U_0}\) is \(\exp(o(A))\). Comparing with \(|\Omega-1|\ge \exp(-U_0/4)\) gives a contradiction. This proves (1).

## 2. Three delay and size ranges

In the examples \(\Theta=\lambda H/A^\gamma\) with fixed \(0<\lambda\le1,\ 0\le\gamma<1\). We have \(s_\ell\le2H/\Theta\) because those terminal rows have stock at least \(\Theta\), and \(d_j\le2H/\Theta\) because every counted packet has log size at least \(\Theta\).

* For \(Y=H^x\), \(0<x<2\), choose \(m=2\) and \(k\) large enough that \(x(1/k+1/2)<\zeta<1\). Then \(b=1\) and \(n_*=\sum j d_j+(\ell-1)s_\ell\ll_\lambda \ell^2 A^\gamma\). Thus (1) applies throughout
  \[
                            \ell\le\frac{A^{(1-\gamma)/2}}{(\log A)^2}.
  \]
  This length is a power of \(A\) up to logarithms, compared with the logarithmic length in the general bound of CP337.
* In the same base ranges, if only \(J\) of the receiving dates can have any traffic from smaller bases into huge selected recipients, then \(n_*\ll_\lambda (J+1)\ell A^\gamma\). It suffices that
  \[
                            \ell\le\frac{A^{1-\gamma}}{(J+1)(\log A)^2}.
  \]
  For a run through entirely smaller bases strictly between huge endpoints, only the final update can contribute to \(J\) in this count. The first update need not be counted because the backward selection stops at the prescribed starting bundle. For \(\gamma=0\) and bounded \(J\), the permitted delay is thus within logarithmic factors of \(A\).
* For \(Y=\exp(A^{1+\nu})\) with fixed \(\nu>0\), choose \(k,m\asymp_\zeta A^\nu\) large enough for the root-product condition. For fixed \(2\le\ell\le L_0\), \(n_*=O_{\lambda,\zeta,L_0}(A^{\gamma+\nu(L_0-1)})\). The exponent improves to \(\gamma+\nu(L_0-2)\) if all terminal bases are huge, since the last sum is then absent. The size hypothesis holds when the relevant exponent is less than one. The smaller-base class then extends above every fixed power of \(H\).

The near-reunion count of [CP337 §§3–4](../cp337/REBUILD_WITH_WIDE_INTERMEDIATES.md#3-counting-reunions-in-one-actual-descendant-family) applies with (1) in any of these ranges if \(\mathcal B\le H^{1-\delta}\) on every block, for the same \(\delta\) as the starting residual stock bound. Both costs are then absorbed by \(H^{1-\epsilon}/2\) for any fixed \(0<\epsilon<\min(\delta,1)\). In the accounting with intermediate bases omitted, \(d_j\) may be bounded using all actual smaller suppliers into the huge descendant rows at the next date, before the trimming. Trimming sources or targets cannot increase that count.

## 3. What a changing huge inventory must do

Fix \(0<x<2\), set \(Y=H^x,\ \Theta=\lambda H\), and use the first delay range with \(\gamma=0\). Put \(L_*=\lfloor A^{1/2}/(\log A)^2\rfloor\). On a full \(N\)-step band, use one actual descendant family as in CP337 §3. Consider dates whose huge inventory is nonempty and whose remaining descendant stock is at most \(H^{1-\delta}\) for fixed \(\delta>0\). Here the inventory records each huge prime and its full exponent. Let \(D\) count these dates, \(P\) the number of distinct inventories seen on them, \(G=L_N-L_0\), and \(M_{\rm mid}\) the total stock in the intermediate base range as in CP337 §4. For \(0<\epsilon<\min(1,\delta)\), the same budget gives, for large \(H\),
\[
 D\ \le\
 P\left(2+\frac{N}{L_*}+\frac{G}{\log(3/2)}
                        +4H^\epsilon+2H^{\epsilon-1}M_{\rm mid}\right).       \tag{2}
\]
For each inventory consider successive appearances among the specified dates. The intervals are disjoint in steps for that inventory. The first date costs one, and at most \(N/L_*\) successive gaps exceed \(L_*\). Each shorter gap returns the full inventory, so the bound (7) of CP337 applies by the extended length estimate in (1). Sum over the \(P\) inventories to get (2). Neither the parity condition nor a base gap is required for the raw orbit in this count, since \(G\) pays the even dates and \(M_{\rm mid}\) records the dropped stock.

For example, if \(D\gg N\), \(N/(L_*H^\epsilon)\to\infty\), \(G=o(N/L_*)\) and \(M_{\rm mid}=o(NH^{1-\epsilon}/L_*)\), then \(P\gg L_*\). If the inventories use \(J_0\) distinct huge primes in total, \(P\le\binom{J_0+B}{B}\) with \(B=\lfloor2/\lambda\rfloor\), since the sum of their exponents is at most \(B\). Thus \(J_0\gg L_*^{1/B}\) in that regime. This addresses changing labels by forcing diversity under stated hypotheses. It gives no lower bound on Euler gain from the new labels themselves.

**A dominant prime can change its exponent.** Instead, consider the dates on which one odd prime \(p\le Y\) or \(\log p\ge\Theta\) carries stock at least \(\Theta\) in the descendant family, with remaining stock at most \(H^{1-\delta}\). Sort the dates into classes by that prime alone. For two successive dates in the same class the endpoint loss \(\mathcal B\) is at most the terminal residual. Indeed the full descendant product is nondecreasing, so the decrease of \(e_p\log p\) is at most the increase in residual stock. Thus (2) holds with \(D\) counting these dominant dates and \(P\) counting dominant labels, regardless of how often each exponent changes. The labels can be polynomial size.

With \(\Theta=\lambda H\) and a bounded number \(P\le P_0\) of dominant labels per band, this gives a conditional Euler gain bound. If the dominant dates have proportion at least a fixed \(\alpha>0\), choose a fixed delay bound exceeding \(2P_0/\alpha\). For that delay (1) costs a uniform positive fraction of \(H\), since \(d_j,s_\ell\) and the length are bounded. The same accounting now gives \(D\le P_0[O(1)+N/L+G/\log(3/2)+O(M_{\rm mid}/H)]\) for this fixed \(L\). On bands of growing length with \(M_{\rm mid}=o(NH)\), it follows that \(G\gg N\). The labels need not be the same across bands. This condition neither assumes nor proves that one power dominates on many dates of the unrestricted orbit.
