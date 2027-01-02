# CP340 · Necessary smaller-base spill between two concentrations

Solo paper argument with [exact controls](CHECKS.md), pending independent review. Between two strongly concentrated polynomial size states, keeping only the large-base intermediate powers misses a necessary part of the route. The actual first packets must leave stock below a range of base cutoffs, and the smaller-base intermediate rows must help supply the final concentrated powers.

## 1. Deterministic projection and a residual debit

Let \(a_0,a_1,a_2\) be consecutive iterates with \(H\le L_i=\log a_i<2H\), and put \(A=\log H\). At each endpoint choose a product \(M_i\) of full odd-base powers with bases at most \(H^x\) for a fixed \(x>0\), \(i=0,2\). Let \(S_i\) be their prime lists. Require \(M_0>1\), each selected starting stock to be at least \(\lambda H\) for fixed \(\lambda>0\), and
\[
              R_i=a_i/M_i,\qquad \log R_i\le H^\rho
                          \quad(i=0,2),\qquad 0<\rho<1.
\]
Take \(H^{\alpha_0}\le U\le H^{\alpha_1}\) with fixed \(\rho<\alpha_0\le\alpha_1<1\). Write
\[
 D=(\sigma(M_0))_{\log p>U},\quad C=\sigma(M_0)/D,\quad
 K=\frac{\sigma(D)}{(\sigma(D))_{S_2}},\quad J=\frac{M_2}{(\sigma(D))_{S_2}} .
\]
Here the subscript restricts an integer to its full prime powers on the stated prime set. These are actual packet products. In particular \(D\) consists of the full rows at \(a_1\) above \(U\) in log base, since \(\log\sigma(R_0)\le H^\rho+O(A)<U\). Thus
\[
 \begin{gathered}
      a_1=D\,C\sigma(R_0),\qquad (D,C\sigma(R_0))=1,\\
      R_2=\frac{K}{J}\,\sigma\!\big(C\sigma(R_0)\big),\qquad
      J\mid\sigma\!\big(C\sigma(R_0)\big),\qquad K\mid R_2,\\
      \frac{\sigma(M_0)}{M_0}\frac{\sigma(D)}{D}
                              =\frac{M_2}{M_0}\frac{CK}{J}.         \tag{1}
 \end{gathered}
\]
The factor \(J\) is the contribution of the entire smaller-base part of \(a_1\) to the selected terminal powers. Its exponent accounting uses each actual full exponent at \(a_1\). The formula chooses high rows by a base cutoff, rather than assigning any share of a merged row's future packet to separate suppliers.

Let \(S\) contain \(S_0\cup S_2\) and any additional primes at most \(H^x\). Put \(s=|S|\) and assume \(s\le C_0 A^r\) for fixed \(C_0>0,\ 0\le r<1\). Write \(C_{\rm out}=C/(C)_S\). Then uniformly for large \(H\),
\[
 \boxed{\displaystyle
     \log C_{\rm out}\ \gg_{x,\lambda,C_0,r,\rho,\alpha_0,\alpha_1}
                       \frac{U}{(C_x(1+A))^{s+1}},\qquad
     \log J\ \gg_{x,\lambda,C_0,r,\rho,\alpha_0,\alpha_1}
                       \frac{U}{(C_x(1+A))^{s+1}} .}              \tag{2}
\]
In particular the lower bounds are \(U H^{-o(1)}\), and cost only a fixed power of \(A\) for fixed \(s\). The additional list can include every prime label that a proposed return keeps in its polynomial size reservoir, as long as it satisfies the size condition.

**Proof.** Correct the starting factors in (1) by \(E=\prod_{p\in S_0}(p-1)/p\), leaving the factors from \(D\) unadjusted. With \(\Omega\) the resulting rational, each corrected factor is \(1-p^{-(e_p+1)}\) and its exponentiated error is at most \(e^{-\lambda H}\). Every unadjusted base has log size \(>U\), so its Euler factor has log at most \(2e^{-U}\). The number of unadjusted rows is at most \(2H/U\). Therefore \(|\log\Omega|\ll H e^{-U}\) for large \(H\), since \(U=o(H)\). Before the correction the denominator of the product in (1) is odd. The unadjusted bases in \(D\) are odd for large \(H\), and the starting bases were chosen odd. Since \(S_0\) is nonempty, the correction gives positive 2-adic valuation. In particular \(\Omega\ne1\).

In the right side of (1), expand the valuations of \(M_2/M_0\), \((C)_S\) and \(J\) on the primes in \(S\). Each resulting coefficient is \(O(H)\); for example the packet products at either step have log stock \(O(H)\). The remaining rational factor is \(\eta=C_{\rm out} K E\), of height at most \(\log C_{\rm out}+\log K+\sum_{p\in S_0}\log p\). Thus
\[
                     \log\Omega=\sum_{q\in S} z_q\log q+\log\eta .
\]
By [Bugeaud, Theorem 1.1 (1.2)](https://arxiv.org/pdf/2209.00275#page=2) at degree one, the nonzero form satisfies
\[
   -\log|\log\Omega|\le (C_x(1+A))^{s+1}
                  \max(1,h(\eta)).
\]
Use the \(O(H)\) coefficient bound and the log heights \(\max(1,\log q)\ll_x A\). Zero coefficients or a unit cofactor can be omitted. The left side is at least \(U/2\) for large \(H\). By (1), \(\log K\le H^\rho\), and \(\sum_{p\in S_0}\log p=O_x(A^{1+r})\). Both are \(o(U/(C_x(1+A))^{s+1})\), proving the first lower bound in (2). Finally, \(L_2-L_0=O(A)\), and \(\log M_2-\log M_0=L_2-L_0+\log R_0-\log R_2\). Taking logs of (1) gives
\[
                   |\log J-\log C|=O(H^\rho+A)
\]
because the two packet gain terms are \(O(A)\) and \(\log K\le H^\rho\). This proves the bound on the actual smaller-base input \(J\).

Two consequences follow directly. Even if the dominant endpoints use disjoint prime labels, their smaller-base intermediate packets must route at least \(U H^{-o(1)}\) log stock through bases outside any such list \(S\), and supply at least that much back into the final selected set. Also, if \(S_0\cup S_2\) has \(O(A^r)\) labels and all factors of \(C\) are polynomial size up to \(H^x\), then \(C\) has \(\gg_{\alpha_0,\rho,x} A/\log A\) distinct bases. Indeed otherwise take \(S\) to include all factors of \(C\). The preceding proof with \(s\le cA/\log A\) gives left side \(\gg U\) and right side at most \(H^{\rho+c+o(1)}\) when \(C_{\rm out}=1\). Choose \(c>0\) smaller than \(\alpha_0-\rho\). This version uses the explicit factor \((C_x(1+A))^{s+1}\) directly rather than the fixed \(r<1\) simplification.

## 2. Locating part of the actual intermediate flow

Suppose also that \(a_1\) is an odd square. Take \(\rho<\alpha<1\), \(U=H^\alpha\) within the preceding ranges, and \(0<b<\min(\alpha/2,\alpha-\rho)\). Apply [CP339 (1)](../cp339/PREDECESSOR_OF_A_CONCENTRATED_STATE.md#1-a-collective-spill-bound-for-arbitrary-full-exponents) to the actual \(a_1\) rows with \(\log p\le H^b\) and target set \(S_2\). Their spill is at most \(\log R_2\le H^\rho\). Choosing its \(\eta,\epsilon\) small, their total stock is \(O(H^{\alpha-\tau})\) for some \(\tau>0\). Their combined packets weigh at most that plus \(O(A)\). Here the height parameter in CP339 can be taken as \(H\) since all dates are in the common band.

The stock of \(C_{\rm out}\) on bases with \(\log p\le H^b\) is bounded by this same low-base stock at date 1. The part of \(J\) supplied by those rows is likewise bounded by their combined packet size. Therefore both lower bounds in (2) remain valid up to a constant for stock and supply on the interval
\[
                                  H^b<\log p\le H^\alpha .
\]
The original selected packets furnish at least \(H^{\alpha-o(1)}\) log stock to these intermediate bases outside \(S\). These rows with their actual merged powers furnish at least \(H^{\alpha-o(1)}\) log stock into the selected terminal powers. No equality of old portions and later portions is inferred from the two size inequalities.

If \(b>\rho\), the rows in the interval are supplied entirely by the initial selected packets, since \(\log\sigma(R_0)<H^b\). Their full exponents at the intermediate date are then determined by \(M_0\). This stronger attribution is available, for example, when \(0<\rho<1/4\) and \(2\rho<\alpha<1/2\), by choosing \(b\) strictly between \(\rho\) and \(\alpha/2\). In contrast, [CP339 (4)](../cp339/PREDECESSOR_OF_A_CONCENTRATED_STATE.md#2-the-preceding-state-on-the-same-orbit) puts almost all intermediate stock on bases above \(H^\alpha\) in log size when \(\alpha<\min(1-\rho,1/2)\). These statements are compatible: the compulsory smaller-base route can carry a power-small share of the full stock while remaining essential to the rebuild.

In the range \(b>\rho\), the repeated valuations themselves can be localized. Fix \(0<\kappa<1-r\). Apply the rough length conclusion of [CP339 §2](../cp339/PREDECESSOR_OF_A_CONCENTRATED_STATE.md#2-the-preceding-state-on-the-same-orbit) at the lower base-log scale \(H^b\), with concentration exponent \(1-\rho\). Every row in the interval has length greater than \(A^\kappa\). Among the interval rows feeding \(S_2\), pick a largest supplier of each full exponent from the initial bundle. Each such supplier contributes at least \((A^\kappa-1)/|S_0|\) copies. These are intrinsic valuations: an intermediate prime \(p>\exp(H^b)\) exceeds every initial full length, so it cannot divide that length. For a supplier \(q\in S_0\) the contribution is \(v_p(q^h-1)\) with \(h=\operatorname{ord}_p(q)>1\) dividing the initial full length at \(q\). The combined log weight of the picked contributions is \(H^{\alpha-o(1)}\) or larger. Indeed the interval rows that feed \(S_2\) have total full stock at least the proved interval transfer into \(S_2\) less \(O(A)\) for their row gains, and selecting one supplier retains at least \(1/|S_0|\) of that stock. When \(\kappa>r\), the multiplicities of these selected valuations tend to infinity.

This supplies an actual range and a lower bound for light supply in a two-step reconstruction. The two stocks can be reused in later steps, and the argument does not yet bound their total over repeated returns by Euler gain.
