# CP335 · Returning mass after cancelling matching prime copies

Solo unconditional paper results, pending independent review. Let \(a_{j+1}=\sigma(a_j)\), and use natural logarithms. A positive lower exponential rate and the full Erdős #410 limit remain open.

## 1. The reduced product across a block

Take \(N\ge1\) genuine steps with \(H\le\log a_j<2H\) for \(0\le j\le N\). Choose a set \(V_j\) of occupied primes at each date, with the full exponent of each chosen prime. Define
\[
  M_j=\prod_{p\in V_j}p^{v_p(a_j)},\qquad
  S_j=\prod_{p\in V_j}\sigma(p^{v_p(a_j)})\quad(j<N).
\]
Let \(D_j\) be the part of \(S_j\) supported on \(V_{j+1}\), let \(C_j=S_j/D_j\), and let \(I_{j+1}=M_{j+1}/D_j\). The last quantity is an integer. Its valuations are exactly the copies supplied from outside \(V_j\) into \(V_{j+1}\). In particular, the input and output of a merged row use its actual full exponent. Empty sets give the product one.

Because \(S_j/M_j=(M_{j+1}/M_j)(C_j/I_{j+1})\), the following identity holds in positive rational numbers:
\[
 \boxed{\displaystyle
 R=\frac{M_N\prod_{j<N}C_j}{M_0\prod_{j<N}I_{j+1}}
   =\prod_{j<N}\prod_{p\in V_j}
     \frac{\sigma(p^{v_p(a_j)})}{p^{v_p(a_j)}}.}                  \tag{1}
\]
Write \(G=\log R\). If any source is selected then \(G>0\). At an exact return \(M_N=M_0\), the endpoint factor disappears. One can cancel all matching labelled prime copies between total imports and exports before estimating \(R\). This permits more cancellation than a chronological matching of the copies.

Suppose there is a selected source and each selected **source** has \(\log p\ge U\) with \(0<U\le2H\). There are at most \(2H/U\) per date. Each contributes at most \(2/p\) to \(G\), so
\[
                   0<G\le (4NH/U)\exp(-U).                       \tag{2}
\]
Each of the two unreduced products in (1) has log size at most \(T=2H(N+1)\). Explicitly, \(C_j\mid a_{j+1}\) and \(I_{j+1}\mid a_{j+1}\). Thus \(h(R)\le T\) for rational log height \(h(A/B)=\log\max(A,B)\) in lowest terms. If \(R=A/B\) and \(G\le1\), then \(B\ge1/(\exp(G)-1)\ge1/(2G)\), since \(A-B\ge1\). In particular an exact return with arbitrarily matched spill must have unmatched imports of total log size at least \(U-\log(8NH/U)\) when (2) is at most one. On any exact return, if every import is matched, \(R\) is an integer greater than one and the selected sources pay at least \(\log 2\) of real gain. These conclusions allow intermediate dates to keep or add any eligible recipients.

## 2. A few polynomial size primes cannot account for the residual

Fix \(x,\theta>0\) with \(\theta\le1\), and suppose \(H^\theta\le U\le2H\), \(N\le\exp(U/4)\), and there is a selected source. Let \(\mathcal S\) be any set of \(s\) primes at most \(H^x\), even one chosen from the actual block. Define
\[
 V=R\prod_{q\in\mathcal S}q^{-v_q(R)},\qquad W=h(V),\qquad
 u_T(z)=z(1+\log(T/z)),\quad 0<z\le T .
\]
Here \(W\) measures the log height that survives both exact cancellation in (1) and removal of \(\mathcal S\). It includes the uncancelled endpoint factor if the endpoint powers differ. There is a constant \(C_x\ge1\) such that at sufficiently large \(H\)
\[
 \boxed{\displaystyle U\le C_x(C_x\log H)^s
                       u_T(\max(1,W)).}                           \tag{3}
\]

By (2), \(-\log G\ge U/2\) for the given \(N,U\) once \(H\) is large in terms of \(\theta\). For \(V\ne1\) use [Bugeaud, Theorem 1.1 (1.4)](https://arxiv.org/pdf/2209.00275#page=2) on
\[
              G=\sum_{q\in\mathcal S}v_q(R)\log q+\log V,
\]
with \(V\) last. The field degree is one, the last coefficient is one, and the real form is strictly positive. Omit zero coefficients. The rational height factors for \(q\) are \(\max(1,\log q)\ll_x\log H\), and \(|v_q(R)|\max(1,\log q)\le T/\log 2\). The last height factor is \(\max(1,W)\le T\). Hence the normalized coefficient factor contributes at most a constant times \(1+\log(T/\max(1,W))\), and the dimension constant is exponential in at most \(s+1\). If \(V=1\), use (1.2) on the surviving prime logs. Its coefficient bound contributes \(O(1+\log T)=O(u_T(1))\). An empty form is excluded by \(G>0\). The proof gives (3) also when \(s=0\).

For \(N\le H^m\) with fixed \(m>0\), \(\log T=O_m(\log H)\). For bounded \(s\), (3) forces
\[
                      W\gg_{x,\theta,s,m}
                              U/(\log H)^{s+1}.                 \tag{4}
\]
More generally, for fixed \(0<\epsilon<\theta\), if \(s\le(\theta-\epsilon)\log H/\log\log H\), then \(W\ge H^{\epsilon-o(1)}\), uniformly in the selection. In fact \((C_x\log H)^s\le H^{\theta-\epsilon+o(1)}\), and \(u_T(z)\le O_m(z\log H)\) for \(z\ge1\). In particular the reduced \(R\) cannot be supported on just those \(s\) polynomial size primes. Bounds (3)–(4) allow any raw amount of spill and return supply with the same labels. They strengthen the cancellation step of [CP334](../cp334/TWO_STEP_SPILL.md) for paths whose selected sources are all very large. CP334 includes smaller starting sources and has different endpoint hypotheses.

## 3. Several routes cannot balance by compensating for one another

Consider any finite family of blocks as in §1, each of length at most \(K\ge1\), in the same band \([H,2H)\) and with a common source cutoff \(U\). Each block selects at least one source. They may come from one fixed orbit. For block \(i\), let \(R_i\) be its reduced ratio in (1). Suppose a fixed \(\mathcal S\) as in §2 and a fixed set \(\mathcal R\), disjoint from \(\mathcal S\), together contain the support of every \(R_i\). Suppose \(\log r\ge V_0>0\) for \(r\in\mathcal R\). Write
\[
   z_i=(v_r(R_i))_{r\in\mathcal R},\quad
   d=\dim_{\mathbb R}\operatorname{span}\{z_i\},\quad
   T_0=2H(K+1),\quad B=\max\{2,2T_0/V_0\},\quad
   Q=(d+1)B^d .
\]
Since \(h(R_i)\le T_0\), \(\|z_i\|_2\le\|z_i\|_1\le2T_0/V_0\le B\). Assume the two numerical conditions
\[
 \log(4HKQ/U)\le U/2,\qquad
             (C_x\log H)^s\log(6T_0Q)<U/2,                       \tag{5}
\]
where \(H\) is large and the constant \(C_x\) may be enlarged. Then there is a real linear functional \(w\) on \(\mathbb R^{\mathcal R}\) with \(w(z_i)>0\) for every block. When \(s=0\), both conditions may be omitted, since taking weights \(\log r\) already gives \(w(z_i)=\log R_i>0\).

**Proof.** If zero were in the convex hull, choose a convex representation of it with minimal support \(k\). The augmented columns \((z_i,1)\) on that support are independent. Otherwise a nonzero dependence of sum zero allows changing the nonnegative coefficients until one first becomes zero. Hence \(k\le d+1\). Choose \(k\) independent coordinate rows of the augmented matrix, including the last row, which is nonzero. Solve that square system with right-hand side zero except one in its last row. By Cramer's rule and expansion at that row, multiplying by the absolute determinant gives positive integer weights \(c_i\) with \(\sum c_i z_i=0\) and
\[
       1\le\sum c_i=|\det|\le kB^{k-1}\le Q.
\]
Each minor is bounded by Hadamard since its columns are coordinate restrictions of the \(z_i\). This applies when \(k=1\) with the empty minor equal to one. Then \(R_*=\prod R_i^{c_i}\) is supported on \(\mathcal S\) and \(0<\log R_*\le(4HKQ/U)e^{-U}\le e^{-U/2}\). If \(s=0\) this contradicts \(R_*=1\). Otherwise apply Bugeaud (1.2) to the remaining prime logs. Their log heights are \(O_x(\log H)\), and the product \(R_*\) has height at most \(T_0Q\). Thus \(-\log(\log R_*)\le(C_x\log H)^s\log(6T_0Q)\), contradicting (5). Zero lies outside the finite convex hull. Its closest point to zero gives a separating functional by scalar product, strictly positive on the hull.

For example, take fixed \(K,\lambda,x,s\), with \(U,V_0\ge\lambda H\). The conditions hold for \(d\le cH/(\log H)^s\) with a sufficiently small fixed \(c>0\). Indeed \(B=O_{K,\lambda}(1)\), \(\log Q=O_{K,\lambda}(d+\log(d+1))\), and the term from \(\log T_0\) is \(o(H)\) after multiplication by \((C_x\log H)^s\). Thus even a real mixture of such blocks cannot have zero aggregate exchange on the prime labels outside \(\mathcal S\). A block may run at very small gain and may move large amounts. Two routes that precisely compensate for one another on those labels are excluded along with longer compensating collections.

One consequence concerns a reservoir described by actual valuation counts \(u_i\in\mathbb Z_{\ge0}^{\mathcal R}\), if an ordered list of these blocks satisfies \(z_i=u_{i+1}-u_i\). The functional strictly increases along the list. If each \(u_i\) has total count at most \(b\), there can be at most \(\binom{|\mathcal R|+b}{b}-1\) blocks, by counting the possible distinct vectors. This consequence requires the displayed identification of the outside exchange with the reservoir change. When omitted rows transform one prime label to another, their net output must be included to justify that identification. The argument leaves open repeated returns with diffuse nets, with new uncompensated labels, or with substantial conversion through smaller bases.

## 4. Following spill through massive powers of smaller primes

The preceding base cutoff would omit a massive merged power at a smaller base. Assume the selection has at least one source and each selected source has odd base. Give each selected source \(p^e\) one of two treatments. Leave it as it is when \(\log p\ge U\), or multiply its Euler factor by \((p-1)/p\) when \(e\log p\ge U\). The two rules can overlap. Let \(E\) denote the product of all the added factors and \(J=\sum_{\rm adjusted}\log p\). Its height is at most \(J\le2HN\). The adjusted terms in \(\Omega=RE\) are exactly \(1-p^{-(e+1)}\); the other terms are the original Euler factors. Each selected power has log size at least \(U\), and so
\[
                       0<|\log\Omega|\le(4NH/U)e^{-U}.             \tag{6}
\]
For the strict inequality, the product on the right side of (1) has odd denominator before reduction, so \(v_2(R)\ge0\). If a factor was added, \(v_2(\Omega)=v_2(R)+\sum_{\rm adjusted}v_2(p-1)>0\). If none was added, \(R>1\) by (1). This also proves nonvanishing of any nonempty product of such corrected ratios with positive integer weights. Whenever an adjusted term occurs in the product the \(2\)-adic valuations add without a negative term. With none, every factor is greater than one. The real logarithms in a mixture need not have a fixed sign.

Use \(W\) for the height of the residual of the **original** \(R\) outside \(\mathcal S\), as in §2. Group that rational residual times \(E\) as the last factor in the logarithmic form for \(\log\Omega\). Its height is at most \(W+J\), even when it shares prime labels with \(\mathcal S\). The prime coefficients are unchanged. With \(T_1=4H(N+1)\), \(W+J\le T_1\). The proof of (3) gives
\[
                  U\le C_x(C_x\log H)^s
                         u_{T_1}(\max(1,W+J))                   \tag{7}
\]
for the same \(U,N\) range. If the last factor is one use (1.2), as before. In particular for polynomial length blocks, \(W+J\gg U/(\log H)^{s+1}\) for fixed \(s\). For adjusted bases \(p\le H^x\), \(J\le 2xNH\log H/U\). At \(U\ge\lambda H\) for fixed \(\lambda>0\), this yields the same lower bound for \(W\) alone whenever \(N=o(H/(\log H)^{s+2})\) and \(s\) is fixed.

It is possible to remove any restrictions on the bases if the selected powers are massive and the block is short. Fix \(0<\lambda\le1\), \(x>0\) and \(0<\epsilon<1\). Suppose every selected source has \(e\log p\ge\lambda H\). For \(A=\log H\), if
\[
                          N(s+1)\log A=o(A),                       \tag{8}
\]
then for all sufficiently large such blocks with odd selected bases
\[
                                   W\ge H^{1-\epsilon}.            \tag{9}
\]
There are at most \(2N/\lambda\) selected rows. Divide the exponent interval \([1-\epsilon/2,1-\epsilon/4)\) into \(m=\lfloor2N/\lambda\rfloor+1\) equal half-open intervals. One interval \([u,v)\) contains no exponent \(\log(\log p)/A\) from the selected rows. Leave the bases with \(\log p\ge H^v\) as they are and adjust those with \(\log p<H^u\). These exhaust the selected rows. Use \(U=H^v\), which is at most \(\lambda H\) eventually. Now \(J\le (2N/\lambda)H^u\). In (7) use \(u_{T_1}(z)\le O(zA)\), since (8) gives polynomial length. Under (8), \((v-u)A=\epsilon A/(4m)\) dominates \((s+1)\log A+\log N+1\). Therefore the term from \(J\), multiplied by \(C_x(C_x A)^s O(A)\), is \(o(H^v)\). If \(W<H^{1-\epsilon}\), its term is \(H^{1-\epsilon+o(1)}=o(H^v)\) since \(v\ge1-\epsilon/2\). The constant height one has the same bound. This contradicts (7). The argument applies to arbitrary actual merged exponents and to different selected powers at the endpoints. At identical endpoints (9) concerns only the net exchange, and it still holds when all intermediate spill that becomes another massive row is included.

In particular, at identical endpoints the total omitted log mass over all \(N+1\) dates exceeds \(H^{1-\epsilon}/2\) eventually. Indeed set \(b_j=a_j/M_j\). Then \(C_j\mid b_{j+1}\), \(I_{j+1}\mid\sigma(b_j)\), and \(\log\sigma(b_j)\le\log b_j+\log(1+2H)\) by the reciprocal divisor sum. Thus \(W\le h(R)\le\sum_{j=0}^N\log b_j+N\log(1+2H)\). Apply (9) with \(s=0\) and use (8) to absorb the last term.

## 5. Compensating returns with unrestricted source bases

A second application of the gap argument extends §3. Keep its common sets \(\mathcal S,\mathcal R\), vectors \(z_i\), and assumed support of the unadjusted \(R_i\). Require every block to have at least one selected source, at most a fixed number \(K\) of steps, and all selected source powers to have odd base and log size at least \(\lambda H\) for fixed \(\lambda>0\). Assume \(\log r\ge\mu H\) on \(\mathcal R\) for fixed \(\mu>0\). If
\[
                  (d+1)\big(d+1+(s+1)\log\log H\big)
                                                  =o(\log H),     \tag{10}
\]
then the same separating functional exists for sufficiently large \(H\).

To prove it, take the minimal positive relation from §3 if one exists, with at most \(d+1\) blocks and total integer weight at most \(Q=(d+1)B^d\). Here \(B=O_{K,\mu}(1)\). Across those blocks before weighting there are at most \(2K(d+1)/\lambda\) selected rows. Find a common gap \([u,v)\) in \([1/2,3/4)\) by the partition used in §4, so \(v-u\gg_{K,\lambda}1/(d+1)\). Leave all bases with \(\log p\ge H^v\) alone and adjust all bases with \(\log p<H^u\). Let \(\Omega_*\) be the weighted product of the corrected ratios. By (6) and its parity argument,
\[
 0<|\log\Omega_*|\le(4KQH/H^v)e^{-H^v},
 \qquad -\log|\log\Omega_*|\ge H^v/2.
\]
The second inequality holds eventually by (10). After taking the weighted product the unadjusted factors outside \(\mathcal S\) cancel. Group all corrections into one rational of height at most \(J_*=(2K/\lambda)QH^u\). Applying Bugeaud (1.2), with the last factor omitted if it is one, gives an upper bound
\[
        C_x(C_x A)^s(1+J_*)\log(24H(K+1)Q)
\]
for \(-\log|\log\Omega_*|\). The maximum coefficient for the small prime logs is at most \(T_0Q/\log 2\), while a surviving grouped correction has coefficient one. Because \(\log Q=O_{K,\mu}(d+1)\), (10) makes the upper bound \(o(H^v)\): the loss in its logarithm above \(uA\) is \(O_{x,K,\lambda,\mu}(d+1+(s+1)\log A)\), and \((v-u)A\gg A/(d+1)\). This is a contradiction. The closest point argument of §3 now supplies the functional.

Thus for bounded \(s\) even a family of mixed base return blocks of rank \(d=o(\sqrt{\log H})\) cannot compensate exactly on its residual huge labels. The number of blocks in the family may grow independently of \(d\). A block whose spill passes below the mass cutoff is not covered by following those lighter rows. Such rows can later merge. Their returns, and frequent one-sided exchanges with new labels, still require an estimate on the actual orbit.
