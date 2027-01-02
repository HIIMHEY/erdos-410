# CP334 · An exact return through very large intermediate primes has a cost

Solo unconditional paper proof, pending independent review. The argument cancels complete powers at the intermediate dates, so they may have several suppliers and several recipients. It does not assume the intermediate exponents are short. This complements the [cyclotomic estimate](CYCLOTOMIC_SPILL.md) for individual short packets.

## 1. Exact cancellation of the intermediate primes

Let \(n_0,\ldots,n_\ell\) be an actual orbit segment, \(\ell\ge2\), with \(H\le\log n_j<2H\) at every date, \(n_{j+1}=\sigma(n_j)\), and \(n_0\) odd. Fix \(x,\theta>0\), with \(\theta\le1\), set \(A=\log H\), and take \(H^\theta\le U\le2H\). Select the following primes using the actual segment.

* \(R\) is a nonempty set of primes of \(n_0\) at most \(H^x\). Each \(r\in R\) supplies at least one prime to the chosen set at date 1.
* \(P_j\) is a nonempty set of primes of \(n_j\) with \(\log p\ge U\), at every \(1\le j\le\ell-1\).
* \(Q\) is a set of primes of \(n_\ell\) at most \(H^x\).

Write \(V_0=R,\ V_j=P_j\) at intermediate dates and \(V_\ell=Q\). For \(0\le j<\ell\), put \(S_j=\prod_{p\in V_j}\sigma(p^{v_p(n_j)})\). Define \(D_j\) to be the part of \(S_j\) supported on \(V_{j+1}\), with all its actual valuations. Define \(C_j=S_j/D_j\) and, for \(1\le j<\ell\), put
\[
     M_j=\prod_{p\in P_j}p^{v_p(n_j)},\qquad I_j=M_j/D_{j-1}.
\]
Then \(I_j\) is a positive integer, and contains exactly the supply from all other sources into these full powers. Thus
\[
 W=\sum_{j=0}^{\ell-1}\log C_j+\sum_{j=1}^{\ell-1}\log I_j             \tag{5}
\]
counts the log size leaving the selected sets and the supply entering their intermediate columns from outside. Supply from outside \(P_{\ell-1}\) into \(Q\) is not needed. Let \(Q_*=\{q\in Q:q\mid D_{\ell-1}\}\) and \(w=|R|+|Q_*|\).

Put \(d_r=1+v_r(n_0)\), \(N_R=\prod_{r\in R}r^{d_r}\), \(B_R=\prod_{r\in R}(r-1)\), and
\[
             \mathcal D=\prod_{r\in R}(1-r^{-d_r}),\qquad
             \mathcal G_j=\prod_{p\in P_j}\frac{\sigma(p^{v_p(n_j)})}{p^{v_p(n_j)}}.
\]
The identity \(S_0=N_R\mathcal D/B_R\) and the recursions \(M_j=I_j S_{j-1}/C_{j-1}\), \(S_j=M_j\mathcal G_j\), give
\[
 \boxed{\displaystyle
 \frac{N_R\prod_{1\le j<\ell} I_j}
      {B_R D_{\ell-1}\prod_{0\le j<\ell} C_j}
                 =\mathcal D^{-1}\prod_{1\le j<\ell}\mathcal G_j^{-1}.}          \tag{6}
\]
The logarithm \(\Lambda\) of (6) is nonzero. Its rational numerator on the left is odd, since all \(r\in R\) and all intermediate primes are odd. The denominator is even because \(R\) is nonempty and \(r-1\) is even for each \(r\in R\). No sign condition on the small errors in the right side is required. Parity still applies when an initial prime appears again in \(Q\), or when there are extra incoming copies at an intermediate prime.

Because each \(r\) supplies something to \(P_1\), its packet is at least \(\exp(U)\) and \(r^{d_r}\ge\exp(U)\). Also \(|R|\le2H/U\) by summing the packet logs through date 1, and \(|P_j|\le2H/U\) at every intermediate date. Using \(-\log(1-v)\le 2v\) for \(v\le1/2\) and \(\log(\sigma(p^e)/p^e)\le2/p\), the right side yields
\[
                     0<|\Lambda|\le (4\ell H/U)\exp(-U).
\]
In particular \(-\log|\Lambda|\ge U/2\) for sufficiently large \(H\) if \(\ell\le\exp(U/4)\). The restriction on \(\ell\) is only needed for this uniform accuracy.

## 2. Quantitative lower bound on spill and outside supply

With the hypotheses of §1 and \(\ell\le\exp(U/4)\), write \(u_T(z)=z(1+\log(T/z))\), \(u_T(0)=0\), and \(T=8H\). Uniformly as \(H\to\infty\),
\[
 \boxed{\displaystyle
         U\ \le\ C_x(C_x A)^w\,
                 u_T\big(1+x|R| A+\min(W,H)\big).}                 \tag{7}
\]
Here \(H\) must be sufficiently large depending on \(x,\theta\). If \(W>H\) the bound is immediate since the argument lies between \(H\) and \(T\) and \(U\le2H\). Indeed \(|R| A\le2H A/U=o(H)\). Otherwise group all cofactors into \(\gamma=B_R\prod C_j/\prod I_j>0\). Its rational height is at most \(x|R|A+W\) by bounding both the original numerator and denominator. Expanding the other terms of the left side of (6) expresses \(\Lambda\) as a nonzero form in at most \(w\) prime logs and one log of \(\gamma\) with coefficient \(-1\). The combined exponents times the corresponding prime log are \(O_x(H)\): individually the initial terms are \(d_r\log r\le \log S_0+xA\le2H+xA\), and the terminal terms total \(\log D_{\ell-1}\le2H\). If a prime occurs at both ends, subtract those exponents before bounding, or keep the two terms.

Use the normalized logarithmic-form estimate (1.4) from [Bugeaud, Theorem 1.1](https://arxiv.org/pdf/2209.00275#page=2) at degree one. All prime height factors are at most \(O_x(A)\). With \(\gamma\) last, the normalized parameter is bounded by \(O_x(\max(3,H/X_\gamma))\), where \(X_\gamma=\max(1,h_{\rm W}(\gamma))\). Thus \(-\log|\Lambda|\le C_x(C_x A)^w u_T(X_\gamma)\). If \(\gamma=1\), omit it and use the maximum coefficient estimate (1.2) instead, which gives the same bound with \(X_\gamma=1\). Monotonicity of \(u_T\), \(X_\gamma\le1+x|R|A+W\le T\), and the preceding upper bound on \(|\Lambda|\) prove (7).

Two regimes follow.

1. If \(U\ge\delta H\) for fixed \(\delta>0\) and \(w\le K\) for fixed \(K\), then
   \[
                  W\gg_{x,\delta,K} \frac{H}{A^K(1+\log A)}.        \tag{8}
   \]
   The increasing subadditive function \(u_T\) assigns \(O_{x,K}(A^2)\) to \(1+x|R|A\). After the factor \(O(A^K)\) this is \(o(H)\). Evaluating \(u_T\) at a sufficiently small constant times \(H/[A^K(1+\log A)]\) then proves (8).
2. If \(w=O(A^r)\) with fixed \(0<r<1\), then for each fixed \(0<\epsilon<\theta\), eventually \(W>H^{\theta-\epsilon}\). Otherwise the argument of \(u_T\) would be at most \(H^{\theta-\epsilon}+O(A^{1+r})\); the resulting bound in (7) is \(H^{\theta-\epsilon+o(1)}\), while \(U\ge H^\theta\).

The earlier [CP324 product comparison](../cp324/RETURN_DEFICIT.md) uses small negative corrections for every row in a closed lap. Here all intermediate factors cancel before applying the logarithmic form. Their Euler factors contribute only their exponentially small changes. This allows different prime labels at the two ends and allows distinct actual inputs to merge in the intermediate columns.

## 3. A two-step consequence at the CP332 mass threshold

Fix \(0<r<1\), \(x>0\), \(0<\theta\le1\), and for an actual triple \(n_0,n_1,n_2\) as above set \(B=H/(\log H)^r\). At dates 0 and 2 take the full prime powers on primes at most \(H^x\) whose log sizes exceed \(B\). At date 1 take the full powers based on primes with \(\log p\ge H^\theta\). Let \(D^{\rm out}_0,D^{\rm out}_1,D^{\rm out}_2\) denote the log size **outside** those sets at their respective dates. For any fixed \(0<\epsilon<\theta\), eventually
\[
                D^{\rm out}_0+D^{\rm out}_1+D^{\rm out}_2
                                  > H^{\theta-\epsilon}.           \tag{9}
\]
To prove this, take \(P_1\) and \(Q\) as just described, and \(R\) the first set restricted to sources sending at least one copy into \(P_1\). If \(P_1\) is empty, \(D^{\rm out}_1\ge H\). If \(R\) is empty and \(P_1\) nonempty, \(\log M_1\le D^{\rm out}_0+g(n_0)\), so the first two outside sizes total at least \(H-g(n_0)\). Here \(g(n_0)\le\log(1+\log n_0)\ll A\) by summing reciprocal divisors. In all other cases (7) applies. The log size \(\log I_1\) is at most \(D^{\rm out}_0+g(n_0)\), because no omitted member of the first set feeds \(P_1\). The two output spills \(\log C_0,\log C_1\) are at most \(D^{\rm out}_1,D^{\rm out}_2\) respectively. Finally \(w\le4(\log H)^r\), since the endpoint sets are selected by the full threshold \(B\). Apply regime 2 with \(\epsilon/2\) and absorb the log gain to get (9).

The same argument for a fixed or growing intermediate run gives a lower bound for the sum of actual spills in (5), with the stated accuracy condition on its length. Formula (9) rules out very tightly closed alternation between the specified heaviest smaller columns and extremely large sources. It permits appreciable arrivals of new mass from elsewhere in the same orbit. An estimate on their frequency or a charge to Euler gains is still missing.
