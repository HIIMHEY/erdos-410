# Outgoing rank after a low column exceeds the copy cap

Solver continuation on 8 December 2026. This applies the original sigma packet factorization to the terminal columns left by cp134. It gives a necessary property of the remaining low-hit paths, independently of the eventual sign of the fixed-seed growth mean.

## 1. A uniform high-clock escape estimate

For an actual prime packet \(p^{h-1}\), \(h\ge3\), its normalized outgoing log share at primes \(\le Z\) is denoted \(\pi_{\le Z}(p,h-1)\). For \(2\le Z<h\) there are absolute \(C_1,C_2\) such that
\[
 \pi_{\le Z}(p,h-1)
 \le C_1 (2+\log\log h)^{C_2}
    \exp\!\left(-\frac{\log(h/Z)}{2+\log\log h}\right)
      +\frac{\log h}{(h-1)\log p}. \tag{1}
\]
Here \(p=2\) is permitted. Both the inequality and the terminal-copy comparison below concern the actual full exponent.

To prove the order restriction on each baseline valuation, write \(R_h(p)=\sigma(p^{h-1})\). The odd recipients of nontrivial active order \(d\) have \(d\mid h\), \(d\mid q-1\), and hence \(d<q\). By the exact factorization of \(p^d-1\), the baseline \(v_q(p^d-1)\) lies in \(\Phi_d(p)\): no cyclotomic factor from a proper divisor of \(d\) can contain \(q\) because its order is exactly \(d\). The \(q=p\) output is zero. If \(p\) is odd, assign the binary baseline \(v_2(p+1)\) to \(d=2\), where the entire factor is \(\Phi_2(p)=p+1\). If \(p=2\), there is no binary output. Thus all baseline log mass into primes \(\le Z\) is at most
\[
 \sum_{\substack{d\mid h\\ 2\le d\le Z}} \log \Phi_d(p)
 \le \log(p+1)\sum_{\substack{d\mid h\\d\le Z}}\varphi(d).
\]
The size bound follows from the monic factorization over primitive complex roots and \(|p-\zeta|\le p+1\) for every root. The total remaining clock log mass is at most \(\log h\) by the LTE split of S9-C48, independently of how many primes are counted. Divide by \(D(p,h-1)\ge(h-1)\log p\). The ratios \(\log(p+1)/\log p\le2\) and \(h/(h-1)\le3/2\) reduce the baseline term to an absolute constant times the normalized totient sum.

For the latter sum take \(U\) uniformly distributed in \(\{0,\ldots,h-1\}\) and \(G=\gcd(U,h)\), including \(G=h\) at \(U=0\). There are \(\varphi(d)\) choices with \(h/G=d\) for each \(d\mid h\). Set \(w_h=2+\log\log h\) and \(s=1/w_h\in(0,1/2)\). Then
\[
 \mathbb E G^s
 =\frac1h\sum_{a\mid h}a^s\varphi(h/a)
 \le\sum_{a\mid h}a^{s-1}
 \le\prod_{\ell\mid h}(1-\ell^{-1+s})^{-1},
\]
where \(\ell\) ranges over primes. In the product logarithm each term is \(O(\ell^{-1+s})\), uniformly because \(s\le1/2\). For \(\ell\le U_0=\log h\), \(\ell^s\le e\), and the ordinary prime upper bound and dyadic summation give a sum \(O(1+\log(1+\log U_0))\). For \(\ell>U_0\) there are at most \((\log h)/\log 2\) terms; their sum is \(O(U_0^s)=O(1)\). Small fixed \(h\) can be covered by enlarging constants. The product is therefore \(O(w_h^{C_2})\). Markov's inequality at \(G\ge h/Z\) proves (1). No small-divisor independence is used.

## 2. Consequence at the original cap

Use \(u=\log P\), \(v=5+\log u\), \(L=u/v^{1+\rho}\), \(Y=e^L\), as in cp132, with \(\rho>0\) fixed before the bands vary. Consider a low actual receiving prime \(p<Y\) whose full log stock exceeds the copy-cap threshold \((P-1)/Y^4\). This applies in particular if even a selected incoming subcolumn exceeds that threshold. The full exponent at the receiving row satisfies
\[
 h-1 > \frac{P-1}{Y^4\log Y}.
\]
Choose \(Z=P/Y^6\), so \(Z>Y\) for all sufficiently large \(P\). At the last display's lower bound \(h_0=(P-1)/(Y^4\log Y)\) one has
\[
 \log h_0-\log Z \ge L,\qquad \log h_0 \asymp u .
\]
Indeed the difference equals \(2L-\log L+\log(1-1/P)\). For all larger \(h\) the bound in (1) is uniform. In the variable \(x=\log h\), the derivative of
\[
 \frac{x-\log Z}{2+\log x}
\]
is at least \(1/[2(2+\log x)]\) for all sufficiently large \(x\), since \(\log Z\ge0\). Multiplying its decreasing exponential by \((2+\log x)^{C_2}\) still gives a decreasing function past a fixed absolute threshold. The clock term is \(O((1+\log h)/h)\), likewise decreasing and much smaller at \(h_0\) than the main displayed scale. Therefore all these oversize low rows satisfy
\[
 \pi_{\le P/Y^6}(p,h-1)
 \ll_\rho v^{C_2}e^{-cL/v}                                      \tag{2}
\]
for an absolute \(c>0\). Except for this small path fraction, their very next supplier prime exceeds \(P/Y^6=P^{1-o(1)}\). There is no statement about which of those primes later returns to low stock. In particular the ceiling on the previously selected terminal copies is not used to compute this dispatch; the true full received exponent is used.

## 3. Charge the exceptional short rebound at the parent threshold

Fix a source band \([P_j,P_j^2)\) with the original cutoff \(Y_j\). A root whose first original stop below \(Y_j\) is at an oversize low row may be followed for its next exact update. Select only the portions with next label at most \(P_j/Y_j^6\), which (2) bounds by \(\epsilon_j=O(v_j^{C_2}e^{-cL_j/v_j})\) conditional on the first stop. Projection into the original unsuccessful mass uses a single original root tag and its true stopped history. It does not charge a later newly born mass. The extra one-step horizon is at most \(2T\) for \(T\ge1\).

For origins with \(e\le E_j=\exp(c L_j/(2v_j))\), the sum of weighted injections \(g\,e\log p\) in this band is \(O(T E_j u_j)\). This follows from \(g\le1/(p-1)\), \(\log p<2u_j\), and the ordinary prime upper bound integrated across \([P_j,P_j^2)\), which gives a uniform weighted sum \(\sum 1/(p-1)=O(1)\). Thus, after dividing by the original full-stock threshold scale, the selected contribution is bounded by
\[
 O\!\left(T\,v_j^{C_2+1+\rho}\exp[-c L_j/(2v_j)]\right).
\]
It is summable across \(j\). The exact threshold subtraction from cp132 can add this loss class to the low-copy class without double counting. If several selected events overlap, only their union is used or their separate bounds are added as an upper bound.

The surviving high-stock low-hit paths with this origin range almost always go straight back to a high prime scale, in the precise probability-weighted and charge sense above. They can then leave that scale, revisit the birth band, or hit a different large low block. No estimate here controls the repeated chronology of those events. Nor has either required asymptotic polarity been obtained.

Dependencies: the LTE split in S9-C48 and latest original-source check of the size/order argument against cp030/clock-export-review.md; cp134 TERMINAL_COPY_CAP.md for the exact amount \( (P-1)/Y^4\); cp132 DEEP_TRIAL_LOSS.md for the original-scale projection and threshold. The gcd moment controls the whole prime list simultaneously. Its scope concerns one actual dispatch, not independence across dates.


## 4. Why the saturated passage cannot be compressed by trimming foreign copies

The proposed next step was to let high-stock low receiving rows pass through a modified first-return trial. The existing one-date packing proof S9-C05 uses an exact deterministic rough map on its active full rows. It obtains that exactness from the no-outside-supplier consequence of small variance in S9-C01. The argument there needs the log weight of even one incoming copy to be at least \(\log Y\). A retained low label \(p<Y\) loses that premise, even if its merged block is very large.

One might try to let a few outside copies remain and approximate the departure from the selected exponent. This does not preserve its prime factors. For \(R_j(p)=1+\cdots+p^{j-1}\) the exact identity
\[
 R_{h+k}(p)=R_k(p)+p^kR_h(p)
\]
gives
\[
 \gcd(R_{h+k}(p),R_h(p))=\gcd(R_k(p),R_h(p)).
\]
For \(k\ge1\) their common log mass can therefore be at most \(\log R_k(p)\le k\log p+\log2\), even when they are both enormous. At \(k=1\) the packets are coprime. In the exact cp134 fixture \(131771^2\), the supplier \(241663\) contributes twelve binary copies, while the full receiving exponent is sixteen. The hypothetical packet from the selected twelve is 8191; the actual packet from sixteen is 131071. Their gcd is one. The finite source and replay retain the other four copies at the merge.

This is the first unsupported inference in that compression proposal. Keeping the old variance proof and replacing a saturated low packet by the contributed rough state is invalid. The escape estimate of §§1–3 always used the actual merged exponent and survives. A possible continuation is to use the actual two-step kernel through an unchanged full low row, then find a shared charge for repeated excursions. Any such proof has to track the dated receiving stock and the probability of continued visits in the birth band, with the low rows retained as real states. It cannot use the old exact rough-cycle packing argument without a replacement for its deterministic state hypothesis.
