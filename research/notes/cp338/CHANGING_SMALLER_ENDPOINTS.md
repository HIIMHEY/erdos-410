# CP338 · Rebuilding on different polynomial size prime labels

Solo paper argument, pending independent review. Large powers on polynomial size primes can change labels without making the endpoint ratio an integer. The backward selection still controls the spill. A logarithmic form then handles the endpoint primes separately from the rational that records the actual outside supply.

## 1. A return bound with no matching of smaller endpoint labels

Use the actual band, endpoint stock cutoff, size ranges, odd-square interiors and backwards traffic parameters of [the corridor estimate](LONGER_RETURN_CORRIDORS.md#1-the-parameters-and-the-compressed-width). Write \(s\) for the number of primes of nonzero valuation in \(M_\ell/M_0\). Assume all these primes are at most \(Y\). Thus smaller endpoint labels and their exponents may change freely, while any huge labels common to the two ends have their full powers matched. Put
\[
       L_-=\big(\log(M_0/M_\ell)\big)_+,\qquad
       K_H=A^{(C_0+4)(s+1)} .
\]
In place of the old width hypothesis assume \((n_*+1)(s+1)\log A=o(A)\), still with \(\ell=o(A)\). Define \(Q=128(n_*+1)K_H\) and \(V_*=\Theta/(2Q^{n_*+1})\). Then
\[
                 \boxed{\displaystyle
                      \mathcal I+L_->\frac{V_*}{256\ell4^\ell K_H}.}       \tag{3}
\]
This is \(H^{1-o(1)}\) uniformly under common size and length bounds tending to zero in the hypotheses. When \(\Theta=\lambda H,\ Y=H^x,\ x>0\) are fixed macroscopic and polynomial cutoffs and the length is bounded, the right side is at least \(cH/A^D\) for some fixed \(c>0,D>0\) depending only on the length bound, \(x,\lambda\). For this fixed-length assertion, any fixed \(x>0\) is allowed, by taking a bounded number \(m-1\) of preferred suppliers large enough. There is then a fixed bound on \(s\) since each endpoint row weighs at least \(\lambda H\).

**Proof.** Suppose the left side is at most the right side. By the identity (4) of CP337, \(\mathcal W\le\mathcal I+L_-+O(\ell A)\). The backwards selection in [§1](LONGER_RETURN_CORRIDORS.md#1-the-parameters-and-the-compressed-width) applies since its proof did not use the choice or equality of endpoint labels. It gives at most \(n_*\) smaller retained intermediate rows and total discarded stock at most
\[
                       \ell4^\ell\big(\mathcal W+O(\ell H^\beta)\big)
                                     \le V_*/(128K_H).
\]
Indeed \(K_H=H^{o(1)}\), \(V_*=H^{1-o(1)}\), and the error from the iteration is \(H^{\beta+o(1)}\), with fixed \(\beta<1\). Find a vacant interval \([U/Q,U)\) among the \(n_*+1\) successive ratio-\(Q\) intervals between \(V_*\) and \(\Theta/2\), using the smaller retained intermediate stocks. Remove smaller intermediate rows of stock below \(U/Q\). The total stock removed by both procedures is at most \(V_*/(128K_H)+n_* U/Q\le U/(64K_H)\). All retained source stocks are now at least \(U\).

As in CP338 §1, correct smaller source Euler factors by \((p-1)/p\), keep the huge factors unadjusted, and let \(\Omega\) be the resulting product. The parity argument gives \(\Omega\ne1\). Its real logarithm satisfies
\[
              0<|\log\Omega|\ll (\ell H/\Theta+n_*) e^{-U}.
\]
The corrected stock identity writes \(\Omega=(M_\ell/M_0)\eta\), where \(\eta\) is the product of the remaining spill divided by the remaining outside inputs, times all the correction factors. As before, the trimmed spill increases by at most the removed stock and the trimmed imports by at most that stock plus \(O(\ell A)\). The correction heights are \(O((n_*+H/\Theta)\log Y)\). Hence
\[
               h(\eta)
                   \le \mathcal I+\mathcal W+2U/(64K_H)
                       +O(\ell A+(n_*+H/\Theta)\log Y)
                   \le U/(4K_H)
\]
for sufficiently large \(H\). In the last inequality the first terms use the supposed bound on \(\mathcal I+L_-\), and all the polylogarithmic and \(H^{o(1)}\) costs are \(o(V_*/K_H)\).

Write \(\log\Omega=\sum_q z_q\log q+\log\eta\), where the sum is over the \(s\) distinct prime labels in the reduced endpoint quotient. The integer coefficients have absolute values \(O(H)\). Each prime height is at most \(\max(1,\log Y)\le A^{C_0}\) for large \(H\). By [Bugeaud, Theorem 1.1 (1.2) in degree one](https://arxiv.org/pdf/2209.00275#page=2),
\[
                     -\log|\log\Omega|\le K_H\max(1,h(\eta)).
\]
In fact the constant in (1.2) is exponential in the number of logs at degree one, and its coefficient factor is \(O(A)\), so both fit inside \(K_H\) for large \(H\). Omit the cofactor if it is one. If the sum of prime terms is empty, keep the cofactor; the form is nonzero. All logarithms here are real logarithms of positive rationals. The upper bound becomes \(U/4\), since \(V_*/K_H\to\infty\). The accuracy bound gives \(-\log|\log\Omega|\ge U/2\) for large \(H\), a contradiction.

## 2. An actual-band criterion allowing arbitrary replacement of smaller labels

Use one full descendant family \(D_t^{\rm desc}\) on a height band \([H,2H)\) as in [CP337 §3](../cp337/REBUILD_WITH_WIDE_INTERMEDIATES.md#3-counting-reunions-in-one-actual-descendant-family). Fix \(\delta>0,\ 0<\lambda\le1\), and \(x>0\). Observe dates at which a nonempty bundle of odd primes at most \(H^x\) carries all but \(H^{1-\delta}\) of the log stock of the descendant family, and each power in the bundle has stock at least \(\lambda H\). Choose one such bundle at each observed date. The bundles need not share any labels or exponents. Let \(D_{\rm obs}\) count the observed dates, \(G=L_N-L_0\) the gain on the band, and \(M_{\rm mid}\) the total stock of intermediate bases of the descendant family with \(p>H^x\) and \(\log p<\lambda H\), summed over the strict interior dates of the band.

For any fixed integer \(L\ge1\), some constants \(C,D>0\) depending only on \(L,x,\lambda,\delta\) give
\[
         D_{\rm obs}\le 2+N/L+\frac{G}{\log(3/2)}
                              + C A^D(1+M_{\rm mid}/H).             \tag{4}
\]
To see this, use intervals between successive observed dates. At most \(N/L\) of their gaps exceed \(L\). The remaining intervals are disjoint in steps. As in CP337 §4 an even date pays for every interval with an interior date that is not an odd square, at cost at least \(\log(3/2)\) except at a possible terminal date \(N\).

For the other intervals start and finish with the chosen endpoint bundles and retain the descendant family at intermediate dates, omitting the intermediate size rows to enforce the size ranges in §1. The original log descendant stock is nondecreasing. Thus the real loss \(L_-\) is bounded by the terminal residual \(H^{1-\delta}\), even if the prime labels are disjoint. Trimming the first set adds at most \(H^{1-\delta}+O(A)\) to the imports; dropping the intermediate size rows adds at most their full log stock plus \(O(LA)\). The lower bound (3) is at least \(cH/A^D\) for every one of these fixed-length intervals. The endpoint errors are \(o(H/A^D)\), so the interval costs at least \(cH/(2A^D)\) in actual outside input plus intermediate size stock. All intervals together use at most \(2H\) of the same descendant budget and at most \(M_{\rm mid}\) of the interior stock. This proves (4).

For example, on bands with a fixed positive fraction of observed dates, \(N/A^D\to\infty\), and \(M_{\rm mid}=o(NH/A^D)\), equation (4) forces \(G\gg N\) by taking \(L\) a fixed constant large enough for that fraction. In using this implication choose \(L\) first, then use its resulting exponent \(D\). It is valid when the descendant family is the full orbit. Conversely, frequent such concentrations on a slow band require total intermediate size stock \(\gg NH/A^D\) in this range of band lengths. The unrestricted orbit has not been shown to admit the required concentrations or to avoid the intermediate size range.
