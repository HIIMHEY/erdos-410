# CP337 · Rebuilding the same huge powers across wide intermediate states

Solo paper argument with [finite controls](CHECKS.md), pending independent review. The proof works backward from the actual returning columns. Nearly all the stock in a tightly closed selection must pass through a small subset of its intermediate rows, even if the complete intermediate states have unbounded width.

## 1. Reducing a wide polynomial size source set

Use natural logs, \(H\le\log a<2H\), \(A=\log H\), and the actual rows \(p^{e_p}\parallel a\). Fix \(x>0,\ 0<r<1,\ \beta>0\). Let \(\mathcal P\) be any subset of rows on odd primes \(p\le H^x\) with even exponent. Let \(S\) be any set of \(s\le A^r\) odd recipients \(q\le H^x\). Write \(F(p,q)=v_q(\sigma(p^{e_p}))\log q\), and let \(W\) be the log size of the packets of \(\mathcal P\) outside \(S\). There are a fixed integer \(b\ge2\) and a subset \(\mathcal P_*\subseteq\mathcal P\) of size at most \(bs\) such that for large \(H\)
\[
                    \sum_{p\in\mathcal P\setminus\mathcal P_*}e_p\log p
                         \le 4W+O_{x,r,\beta}(H^\beta).              \tag{1}
\]
For \(s=0\) take \(\mathcal P_*\) empty, since the whole row sum is spill. For \(s>0\), choose integers \(k\ge1,\ m=b+1\) with \(x(1/k+1/m)<\beta/2\). Call an exponent long here if it is at least \(E_s=\lceil32(k+1)(s+1)\rceil\). At each receiving prime choose the \(m-1\) deepest intrinsic suppliers among the long rows in \(\mathcal P\) as in [CP336 §1](../cp336/DEEP_SUPPLIERS.md#1-bounded-lists-of-deep-suppliers). Let \(\mathcal P_*\) be the union.

For any subset of long rows outside that union, the proof of [CP336 (1)](../cp336/DEEP_SUPPLIERS.md) bounds the combined incoming transfer into \(S\) by
\[
 \sum_p(2ks\log p+\log(e_p+1))
       + O_{x,k,m}\big(s A(1+\log A)H^{x(1/k+1/m)}\big).             \tag{2}
\]
The first sum is only over that subset. The dyadic error in CP336 bounds the exceptional depth of all rows outside a preferred list, so it also bounds the exceptional depth in any subset. The ordinary intrinsic allowance \(2k\log p\) and the lifting allowance can then both be restricted to that subset. Summing the lifting allowances over \(q\in S\) costs at most \(\log(e_p+1)\) per row. Since \(e_p\ge E_s\), the summand in (2) is at most \(\tfrac12 e_p\log p\). In fact \(2ks/E_s<1/16\), and \(\log(e+1)/(e\log 2)\le1/4\) for \(e\ge32\), by monotonicity. The error is \(O(H^\beta)\).

For shorter rows use the counting proof of [CP332 (1)](../cp332/PRODUCT_THRESHOLD.md#1-a-product-threshold-for-selected-recipients) with \(U=xA,\ D=E_s+1,\ \eta=1/8\). It bounds the *whole transfer* of rows for which \(\sum_{q\in S}F(p,q)>\tfrac54\log p\) by \(O(U D^2(12D/\eta)^s/\eta)=H^{o(1)}\), uniformly for \(s\le A^r\). The other short rows give at most \(\tfrac54\log p\le\tfrac58 e_p\log p\), since \(e_p\ge2\). Thus the entire contribution of rows outside \(\mathcal P_*\) to \(S\) is at most three quarters of the stock of those rows plus \(O(H^\beta)\). The rest of their output costs at most \(W\). Their packets weigh at least their source stock, giving (1). This use of the base-log allowance benefits from having even exponents and from counting the mass that leaves the selected receiver set.

## 2. A return through an arbitrary number of intermediate rows

Fix \(x>0,\ 0<\lambda\le1,\ 0\le\gamma<1\), and put
\[
                         A=\log H,\qquad \Theta=\lambda H/A^\gamma .
\]
Take \(b\) from §1 for \(r=(1+\gamma)/2,\ \beta=1/2\), and choose \(c>0\) with \(c\log(b+1)<(r-\gamma)/2\). For any sufficiently large \(H\), take an actual segment \(a_0,\ldots,a_\ell\), \(1\le\ell\le c\log A\), with \(H\le\log a_j<2H\) on every date, and suppose the strict intermediate states are odd squares. At date \(j\) select an arbitrary set \(V_j\) of occupied prime labels, retaining the full powers. Assume:

* \(V_0=V_\ell=R\ne\varnothing\), every \(p\in R\) has \(\log p\ge\Theta\), and its terminal exponent is at least its initial exponent.
* At each strict intermediate date every selected base satisfies \(p\le H^x\) or \(\log p\ge\Theta\).

Define the selected stock \(M_j=\prod_{p\in V_j}p^{v_p(a_j)}\). On step \(j\) let \(S_j\) be the product of the full selected packets, \(D_j\) its part supported on \(V_{j+1}\), \(C_j=S_j/D_j\), and \(I_{j+1}=M_{j+1}/D_j\). The latter is the actual input from outside \(V_j\) into the selected next columns. Define \(\mathcal I=\sum_{1\le j\le\ell}\log I_j\) and \(\mathcal W=\sum_{0\le j<\ell}\log C_j\). Set
\[
 n_0=\ell\left\lceil8\lambda^{-1}A^\gamma(b+1)^\ell\right\rceil,\qquad
 Q=128(n_0+1),\qquad V_*=\frac{\Theta}{2Q^{n_0+1}} .
\]
Then
\[
                        \boxed{\displaystyle
                            \mathcal I>\frac{V_*}{256\ell 4^\ell}.}  \tag{3}
\]
In particular \(\mathcal I>H^{1-\epsilon}\) for every fixed \(\epsilon>0\) eventually, uniformly in the length range. When \(\ell\) is bounded and \(\gamma=0\), the right side is a fixed positive fraction of \(H\), uniformly over that bounded length range. The hypotheses do not limit the number of selected intermediate rows or how much they merge. They impose a gap between the two permitted sizes of intermediate base.

**Stock and backward selection.** Suppose \(\mathcal I\le V_* /(256\ell4^\ell)\). The exact stock identity is
\[
 \log(M_\ell/M_0)+\mathcal W-\mathcal I
            = \sum_{j<\ell}\sum_{p\in V_j}
                      \log\!\left(\frac{\sigma(p^{v_p(a_j)})}{p^{v_p(a_j)}}\right)
            \le O(\ell A).                                         \tag{4}
\]
It follows from \(M_{j+1}=I_{j+1}S_j/C_j\), and the gain bound follows from \(\sigma(a)/a\le1+\log a\). Since \(M_0\mid M_\ell\), any nontrivial endpoint change in the permitted bundle would cost at least \(\Theta\). Thus the endpoints agree and \(\mathcal W\le \mathcal I+O(\ell A)\).

Set \(Q_\ell=R\), \(Q_0=R\). For \(j=\ell-1,\ldots,1\), select \(Q_j\subseteq V_j\) once \(Q_{j+1}\) is known. Keep every base in \(V_j\) of log size at least \(\Theta\), and every row in \(V_j\) that supplies a copy to any such base in \(Q_{j+1}\). These two choices retain at most \(4H/\Theta\) rows together. For the second choice each such supplier's full packet weighs at least \(\Theta\), and all row packets on step \(j\) weigh less than \(2H\). The remaining sources are polynomial size and feed no huge base in \(Q_{j+1}\). Apply (1) to them with \(S\) the polynomial size part of \(Q_{j+1}\), and keep its chosen subset \(\mathcal P_*\) as well.

The sizes satisfy \(|Q_j|\le b|Q_{j+1}|+4\lambda^{-1} A^\gamma\), with \(|R|\le2\lambda^{-1}A^\gamma\). The geometric bound gives \(|Q_j|\le 4\lambda^{-1}A^\gamma(b+1)^{\ell-j}\) at the strict intermediate dates. In particular the width is at most \(A^r\) for large \(H\), including at the endpoints. This justifies every application of (1). There are at most \(n_0\) selected intermediate rows, and \(n_0=O(\ell A^r)\). Thus \(\log V_*=(1-o(1))A\), uniformly in the length range.

Let \(Z_j\) be the log size of \(V_j\setminus Q_j\), with \(Z_0=Z_\ell=0\). The packet spill of \(V_j\) outside \(Q_{j+1}\) is at most \(\log C_j+Z_{j+1}\). Outputs to dropped receiving rows use at most their actual full stock. The sources considered in (1) feed no other members of \(Q_{j+1}\). Therefore
\[
                     Z_j\le 4(\log C_j+Z_{j+1})+O(H^\beta).
\]
Summing its iterates bounds the total dropped stock by \(\ell4^\ell(\mathcal W+O(\ell H^{1/2}))\). The part from \(\mathcal I\) is at most \(V_*/256\), and the errors are \(o(V_*)\), since \(V_*=H^{1-o(1)}\) and \(\ell=O(\log A)\). For sufficiently large \(H\),
\[
                               \sum_{j=1}^{\ell-1} Z_j
                                     \le V_*/128 .                 \tag{5}
\]

**A gap after compression.** Partition \([V_*,\Theta/2)\) into \(n_0+1\) half-open intervals whose successive endpoints have ratio \(Q\). Some interval \([U/Q,U)\) contains no log stock \(e_p\log p\) of any selected polynomial size row. Remove the polynomial size rows of log stock less than \(U/Q\). All retained rows now have log stock at least \(U\), including every huge base since \(U\le\Theta/2\). By (5), the total dropped stock over all dates is
\[
                          D_{\rm rem}\le V_*/128+n_0 U/Q\le U/64.
\]
The choice of gap uses only the compressed lists and is allowed to depend on the orbit segment.

For the resulting selection use \(C'_j,I'_j\) for the new spill and imports. Their total log sizes are at most \(\mathcal W+D_{\rm rem}\) and \(\mathcal I+D_{\rm rem}+O(\ell A)\), respectively. To see the spill estimate, a newly omitted receiving column can take up to its full dropped stock from kept sources. To see the import estimate, a newly removed supplier can send at most its full row packet to a kept destination. The sum of gains on the removed rows is at most \(O(\ell A)\). Neither estimate assigns a future packet to a partial receiving exponent.

By the exact identity, the product of the retained Euler factors is \(\prod C'_j/\prod I'_{j+1}\), since the endpoints still agree. Correct each retained polynomial size row by its factor \((p-1)/p\), and denote the resulting rational by \(\Omega\). The adjusted factors are \(1-p^{-(e_p+1)}\). All unadjusted bases have \(\log p\ge\Theta\) and all adjusted rows have log mass at least \(U\). Hence \(|\log\Omega|\ll (\ell+1)A^r e^{-U}\). This rational is not one. Before adjustment its denominator is odd, so any adjustment on an odd base gives the adjusted product positive 2-adic valuation. If there is no adjustment, the product is strictly greater than one, since \(R\) is nonempty. This is the parity argument of [CP335 §4](../cp335/NET_RETURNS.md#4-following-spill-through-massive-powers-of-smaller-primes).

The log height of the reduced rational \(\Omega\) is bounded by the sum of the log spill, the log imports, and the correction heights. This is at most \(\mathcal I+\mathcal W+2D_{\rm rem}+O(\ell A+n_0 A)\le U/4\) for large \(H\), by the assumed bound on \(\mathcal I\) and \(V_*=H^{1-o(1)}\). Thus \(|\Omega-1|\ge\exp(-U/4)\) by comparing its numerator and denominator. The real bound on \(\log\Omega\) gives \(|\Omega-1|\ll(\ell+1)A^r e^{-U}\), a contradiction. This proves (3) without a linear form estimate. The role of (1) was to reduce the number of masses before selecting a gap.

## 3. Counting reunions in one actual descendant family

Start from any product \(D_0^{\rm desc}\) of full powers of \(a_0\) on a band \(H\le\log a_t<2H\), \(0\le t\le N\). Inductively let \(D_{t+1}^{\rm desc}\) include the full powers at date \(t+1\) of all primes of \(\sigma(D_t^{\rm desc})\). It is the product of the rows reached by the chosen starting support. With \(I^{\rm desc}_{t+1}=D_{t+1}^{\rm desc}/\sigma(D_t^{\rm desc})\), this is a directly observed input from sources outside the descendant set. The identity and \(\sigma(D_t^{\rm desc})\ge D_t^{\rm desc}\) imply
\[
                   \sum_{t<N}\log I^{\rm desc}_{t+1}
                          \le\log D_N^{\rm desc}-\log D_0^{\rm desc}<2H.          \tag{6}
\]
This is the full descendant construction from [CP238 §2](../cp238/SUPERPOLYNOMIAL.md#2-transfers-and-visits). Here it gives a single budget over all blocks without starting the descendant process again.

Fix \(\delta>0\) and \(0<\epsilon<\min(1,\delta)\). Consider blocks \([u,v]\) of at most \(c\log A\) steps, with \(c\) from §2, and disjoint in their steps. In each block suppose there is a bundle \(R\) of bases of log size at least \(\Theta\) in \(D_u^{\rm desc}\) and \(D_v^{\rm desc}\), with each exponent nondecreasing between the endpoints. Suppose the total stock of the other descendant rows at date \(u\) is at most \(H^{1-\delta}\). At each strict intermediate date assume an odd square and that all descendant bases are either at most \(H^x\) or have log size at least \(\Theta\). Bundles may differ between blocks.

In a block choose the endpoints \(R\) and take the full descendant sets in its interior. Trimming the final destination reduces the old imports. Trimming the initial source can add at most the full packet log size of its omitted rows, at most \(H^{1-\delta}+O(A)\). This comparison works also for a one-step block. Consequently (3) requires the block to use more than \(H^{1-\epsilon}-H^{1-\delta}-O(A)\) of the single descendant budget in (6). For large \(H\) this exceeds \(\tfrac12 H^{1-\epsilon}\), so the number of disjoint blocks is \(<4H^\epsilon\).

For overlapping blocks, choose at most one per start date. Greedily keeping the earliest remaining start discards at most \(\lceil c\log A\rceil\) such starts per kept block, including its own start. Hence \(O(H^\epsilon(1+\log A))\) dates can begin these returns. This is a vanishing fraction on bands of length comparable to \(H\).

## 4. Where unrestricted short returns must draw their stock

Retain the bundle, length and starting residual conditions of §3 but allow any parity and intermediate bases. Set \(G=\log a_N-\log a_0\) and
\[
         M_{\rm mid}=\sum_{t=1}^{N-1}
          \sum_{\substack{p\mid D_t^{\rm desc}\\p>H^x,\ \log p<\Theta}}
                          v_p(a_t)\log p .
\]
The number \(K\) of disjoint blocks with those conditions satisfies
\[
        \boxed{\displaystyle
           K\le 1+\frac{G}{\log(3/2)}+4H^\epsilon+2H^{\epsilon-1}M_{\rm mid}.}    \tag{7}
\]
If a strict interior state of a block is not an odd square, either it or its successor is even. An even date in \((u,v]\) can be assigned to the block, and these date sets are disjoint. At dates less than \(N\), the gain at an even date is at least \(\log(3/2)\); date \(N\) accounts for at most one block. This charges all such blocks.

For every remaining block, discard the intermediate rows counted by \(M_{\rm mid}\) before applying (3). Removing these rows increases the log imports by at most their total packet stock, bounded by their full log stock plus \(O((v-u)A)\) on that block. The endpoint trimming adds at most \(H^{1-\delta}+O(A)\) as before. Since \(v-u\le c\log A\) and \(\epsilon<\delta\), large \(H\) ensures that the block must use more than \(\tfrac12 H^{1-\epsilon}\) in the sum of its actual descendant imports and its strict interior stock in the intermediate size range. Sum (6) and the medium stock on the disjoint interiors to prove (7).

Consequently frequent short rebuilding of a nearly reunited descendant family requires either even dates that contribute real Euler gain, or substantial stock on primes between the two cutoffs. For example on bands with \(N/H^\epsilon\to\infty\) and \(K\gg N\), if \(M_{\rm mid}=o(NH^{1-\epsilon})\) then \(G\gg N\). The proof does not establish the frequency of these near reunions or an upper bound on the intermediate size stock. Persistent residual stock, long delays and replacement of the huge labels are still possible.

For fixed bounded lengths and \(\gamma=0\), (3) gives a uniform positive fraction of \(H\). If the starting residual stocks are \(o(H)\) uniformly over the blocks, the same accounting gives \(K\ll 1+G+M_{\rm mid}/H\), with constants allowed to depend on the length bound, \(x,\lambda\). In particular only a bounded number of such returns can have odd-square interiors and no intermediate stock between the cutoffs on a whole band.
