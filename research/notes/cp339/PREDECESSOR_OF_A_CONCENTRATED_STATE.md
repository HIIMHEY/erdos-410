# CP339 · What can precede a concentrated polynomial size state

Solo paper argument with [finite controls](CHECKS.md), pending independent review. A sparse set of polynomial size receiving primes cannot absorb nearly all the stock from a wide collection of smaller bases. Selecting the deepest suppliers reduces the question to a few individual packets. A real logarithm bound then controls those packets without restricting their exponents.

## 1. A collective spill bound for arbitrary full exponents

Fix \(x>0,\ C_0>0,\ 0\le r<1\). Use \(H\le\log a<2H\), \(A=\log H\), and let \(\mathcal P\) be any set of full rows \(p^{e_p}\parallel a\) on odd bases with even exponent and \(\log p\le U\), for \(\log 2\le U\le2H\). Let \(S\) consist of \(s\le C_0 A^r\) odd recipient primes \(q\le H^x\). Write
\[
 M=\sum_{p\in\mathcal P}e_p\log p,\qquad
 W_p=\log\!\left(\frac{\sigma(p^{e_p})}{\prod_{q\in S}q^{v_q(\sigma(p^{e_p}))}}\right),
 \qquad W=\sum_{p\in\mathcal P}W_p .
\]
For each fixed \(\eta>0,\epsilon>0\), uniformly for large \(H\),
\[
                    \boxed{\displaystyle
 M\ll_{x,C_0,r,\eta,\epsilon}
                   H^\epsilon\big(U^2+UW+UH^\eta\big).}             \tag{1}
\]
For a fixed bound \(s\le s_0\), a more explicit form is
\[
                 M\ll_{x,s_0} A^{s_0+1}(U^2+UW)
                             +U H^{1/6}(1+\log(1+U)).              \tag{2}
\]
These are statements about actual row packet stock, including all repeated prime copies. The receiving primes and all other suppliers are arbitrary.

**Compression.** For \(s=0\), \(M\le W\). Otherwise fix \(k,m\) with \(x(1/k+1/m)<\eta_0\), where \(\eta_0>0\) can be any fixed choice. The argument of [CP337 §1](../cp337/REBUILD_WITH_WIDE_INTERMEDIATES.md#1-reducing-a-wide-polynomial-size-source-set) works with a general log-base cutoff \(U\) if its errors are retained. For completeness, at each \(q\) choose at most \(m-1\) preferred suppliers among \(e_p\ge E_s=\lceil32(k+1)(s+1)\rceil\) by [CP336 (1)](../cp336/DEEP_SUPPLIERS.md#1-bounded-lists-of-deep-suppliers). Let \(\mathcal P_*\) be their union. The ordinary high-exponent inputs from rows outside the union have total intrinsic allowance \(2ks\sum\log p\) on those rows and total lifting allowance at most \(\sum\log(e_p+1)\). The choice of \(E_s\) bounds their sum by half the stock of the same rows. The dyadic root-product error is
\[
                      O_{k,m}\big(sU(1+\log(1+U))H^{\eta_0}\big).
\]
For the shorter rows the proof of [CP332 (1)](../cp332/PRODUCT_THRESHOLD.md#1-a-product-threshold-for-selected-recipients) with \(\eta_{\rm round}=1/8,\ D=E_s+1\) bounds the whole input from the rows above \(5\log p/4\) by \(U\exp(O_{k}(s\log(2+s)+\log(2+s)))\). All other short rows send at most \(5/8\) of their full stock into \(S\), since their exponents are even and positive. Taking the separate spill of these nonpreferred rows into account gives
\[
  \sum_{p\in\mathcal P\setminus\mathcal P_*} e_p\log p
  \ \le\ 4W
     +O_{k,m}\!\left(U\exp(O_k(s\log(2+s)))
                          +sU(1+\log(1+U))H^{\eta_0}\right).         \tag{3}
\]
The log-base allowances and lifts here apply to the nonpreferred rows themselves. The error estimates bound their whole exceptional transfers even when there are preferred rows of the same size.

**Individual preferred packets.** For \(p\in\mathcal P_*\) put \(d=e_p+1\), \(f_q=v_q(\sigma(p^{e_p}))\) and \(B_p=(p-1)\exp(W_p)\), a positive integer. Then
\[
        0<d\log p-\sum_{q\in S} f_q\log q-\log B_p
                        =-\log(1-p^{-d})\le2\exp(-d\log p).
\]
Apply [Bugeaud, Theorem 1.1 (1.2)](https://arxiv.org/pdf/2209.00275#page=2) in degree one. The maximum coefficient, including \(d\) and \(f_q\), is \(O(H)\), and each retained recipient logarithmic height is bounded by \(1+xA\). The other heights are \(O(U)\) and \(O(U+W_p)\), respectively, because \(\log B_p=\log(p-1)+W_p\) and \(U\ge\log2\). Terms of zero coefficient are omitted. The form is nonzero by the displayed equality, and all the arguments are positive rationals. The resulting inequality is
\[
        e_p\log p\ll C^{s+2} (1+xA)^s(1+A)\, U(U+W_p)
\]
for an absolute \(C\). There are at most \((m-1)s\) preferred rows, and the sum of their actual spills is at most \(W\). Add their bounds to (3). If \(s\le C_0 A^r\), the constants and factors outside \(U,W,H^{\eta_0}\) are \(H^{o(1)}\), so taking \(\eta_0<\eta\) gives (1). For fixed \(s_0\), take \(\eta_0=1/6\); the bounded row count and (3) give (2).

For example, given \(\tau>0\) and fixed \(s_0\), if \(M\ge\tau H\) and \(U\le c\sqrt H/A^{(s_0+1)/2}\) for a sufficiently small \(c=c_{x,s_0,\tau}>0\), then \(W\gg_{x,s_0,\tau} H/(U A^{s_0+1})\). Choose \(c\) so that the \(U^2\) term in (2) costs less than \(\tau H/4\); the dyadic error is \(o(H)\) uniformly in this range. Thus a sparse polynomial size receiving set cannot take almost all the output of a collection of such bases merely by gathering many light rows or high valuations.

## 2. The preceding state on the same orbit

Let \(a_t\to a_{t+1}\) be an actual step with \(a_t\) an odd square and \(H=L_t=\log a_t\). Suppose a set \(S\) as above carries all but \(H^{1-\delta}\) of the log stock of \(a_{t+1}\), for a fixed \(0<\delta<1\). For any fixed \(0<\alpha<\min(\delta,1/2)\), apply (1) to all rows at \(t\) with \(\log p\le H^\alpha\). Their spill outside \(S\) is at most the actual log stock outside \(S\), since every contribution enters the full next factorization. Choose \(\eta,\epsilon>0\) so that \(2\alpha+\epsilon<1,\ \alpha+1-\delta+\epsilon<1,\ \alpha+\eta+\epsilon<1\). Then for some fixed \(\xi>0\),
\[
             \boxed{\displaystyle
             \sum_{\substack{p\mid a_t\\ \log p\le H^\alpha}}
                        v_p(a_t)\log p \ \ll\ H^{1-\xi}.}         \tag{4}
\]
Thus almost all the *preceding* stock must be on bases greater than \(\exp(H^\alpha)\). The conclusion is pointwise and uses no restriction on how the selected next powers merge. On a hypothetical subsequence of zero mean log gain the odd-square premise holds on a proportion tending to one of the source dates. Each even date earns at least \(\log(3/2)\), and an odd nonsquare source is followed by an even date. The one end date may be omitted in that count.

When \(\delta>1/2\), there is a further restriction. Fix \(1-\delta<\alpha<1/2\) and \(0<\kappa<1-r\). No row at \(a_t\) with \(\log p\ge H^\alpha\) can have an odd divisor \(d\) of its full length \(e_p+1\) with \(3\le d\le A^\kappa\), for all sufficiently large \(H\). If it had one, its packet would contain \(\Phi_d(p)\). Apply [CP334 (10)](../cp334/CYCLOTOMIC_SPILL.md#4-a-uniform-bound-for-a-growing-cyclotomic-index) to that cyclotomic factor and the same \(S\), since \(r+\kappa<1\). For a fixed \(0<\nu<\alpha-(1-\delta)\) this forces its own spill to exceed \(H^{\alpha-\nu}>H^{1-\delta}\), contrary to the full receiving bound. In particular the full odd length is greater than \(A^\kappa\), giving \(\log p\le2H/(A^\kappa-1)\).

Combining with (4), when the receiving state is this concentrated, all but \(O(H^{1-\xi})\) of the previous stock lies on bases in
\[
                         H^\alpha < \log p\le 2H/(A^\kappa-1),
\]
whose full lengths lack every odd divisor from 3 through \(A^\kappa\). In the size-gap terminology of [CP338](../cp338/CHANGING_SMALLER_ENDPOINTS.md), for \(0\le\gamma<\kappa\) and any fixed positive \(\lambda\), this stock is between \(H^x\) and the huge cutoff \(\log p=\lambda H/A^\gamma\). Thus very frequent polynomial size concentration with this small a residual would require a macroscopic medium-base population one update before it. This identifies where the stock must come from. It does not show that such a population cannot itself recur or estimate the Euler gain it produces.

There is also a choice between larger bases and concentrated supply within this population. Fix \(0<\beta<1\), and apply just (3) to the rows on bases with \(\log p\le H^\beta\), choosing \(\eta_0<(1-\beta)/2\). Their log stock outside the union of preferred lists is \(O(H^{1-\xi'})\) for some \(\xi'>0\), by the actual spill bound \(W\le H^{1-\delta}\). Thus all but \(O(H^{1-\min(\xi,\xi')})\) of the predecessor stock is either on \(\log p>H^\beta\) or on \(O(s)\) rows with \(\log p>H^\alpha\). For fixed \(s\) this leaves a bounded list at the lower bases. The larger-base contribution in this statement can still be macroscopic.
