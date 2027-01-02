# CP332 · How much subexponential sources can put into the heaviest columns

Solo paper proof by Codex, pending independent review. [CP331](../cp331/ASYMMETRIC_INFLOW.md) bounds ordinary inflow when the source cutoff is a power of the log height. Here the recipient set is smaller and the source cutoff much higher. We count all valuations, including any exceptional pairs. The result removes a specific class of imports from the band estimate.

## 1. A product threshold for selected recipients

Let \(a>1\), \(L=\log a\), \(p^{e_p}\parallel a\), \(d_p=e_p+1\), and \(U_d(z)=1+z+\cdots+z^{d-1}\). Take a set \(S\) of \(s\ge1\) odd primes, with no size restriction, and let
\[
                 F_S(p)=\sum_{q\in S}v_q(U_{d_p}(p))\log q .
\]
For \(0<\eta\le1/4,\ U\ge\log 2,\ D\ge2\), put \(\mathcal R=\{p\mid a:\log p\le U,\ d_p\le D\}\). Then with an absolute implied constant
\[
 \boxed{\quad
       \sum_{p\in\mathcal R}(F_S(p)-\log p)_+
          \ll \eta L+\frac{U D^2}{\eta}(12D/\eta)^s .
       \quad}                                                     \tag{1}
\]
Selection using the whole successor is allowed. If \(S\) is empty the left side is zero.

Partition the source log sizes into \([u,(1+\eta)u)\) for \(u=(\log2)(1+\eta)^j\), \(j\ge0\), and retain only sources in \(\mathcal R\). It suffices to count the exceptional rows with \(F_S(p)>(1+2\eta)\log p\), since the other rows cost at most \(2\eta\sum_{p\mid a}\log p\le2\eta L\).

In one interval put \(\Delta=\eta u/(2s)\) and \(K=\lfloor(1+\eta)u/\Delta\rfloor+1\). For an exceptional row write \(f_q=v_q(U_{d_p}(p))\). We have
\[
           \sum_{q\in S}\left\lfloor\frac{f_q\log q}{\Delta}\right\rfloor
                        > (1+2\eta)u/\Delta-s\ge K .
\]
The first inequality uses the strict exceptional inequality. The second holds since \(\eta u/\Delta=2s\) and \(s\ge1\). Take nonnegative integers \(k_q\) summing to \(K\) that are at most the respective floors. Set \(j_q=\lceil k_q\Delta/\log q\rceil\), so \(0\le j_q\le f_q\). The product \(M=\prod_{q\in S} q^{j_q}\) satisfies
\[
             M\mid U_{d_p}(p),\qquad \log M\ge K\Delta>(1+\eta)u .
\]
This choice works even when one receiving prime already exceeds the entire source interval. The truncation uses the floor on the available log size and the ceiling on the chosen exponent.

For a fixed vector \(k_q\) and length \(d\), \(U_d(p)\equiv0\bmod q^{j_q}\) implies \(p^d\equiv1\bmod q^{j_q}\) for every \(j_q>0\), by multiplying by \(p-1\). The unit group at each odd prime power is cyclic, and the number of roots is at most \(d\), including when \(q\mid d\). The Chinese remainder theorem gives at most \(d^s\) classes mod \(M\). Each contains at most one integer in \([1,\exp((1+\eta)u)]\), since \(M\) exceeds that endpoint. There are \(\binom{K+s-1}{s-1}\le(12/\eta)^s\) vectors. Indeed \(K\le 3s/\eta\) for the stated \(\eta\) and \(\binom{K+s}{s}\le(\exp(1)(K+s)/s)^s\).

The total exceptional log transfer in this interval is at most
\[
       (12/\eta)^s\sum_{2\le d\le D}d^s\cdot d(1+\eta)u
                           \ll uD^2(12D/\eta)^s,
\]
using \(F_S(p)\le\log U_d(p)\le d\log p\) for integer \(p\ge2\). Sum the geometric sequence of lower endpoints \(u\le U\), whose total is \(O(U/\eta)\). This proves (1).

The unit group step is also used in [CP243](../cp243/POWERS.md) and [CP252 §4](../cp252/SWITCH_AND_PRODUCTS.md) for products of different sources at one modulus. The count here fixes a selected receiving set, combines a truncated prime power from each column and counts possible source integers. Enumerating all valuation vectors without truncating their total to \(K\) does not give the stated range.

## 2. Suppression of moderate exponents into the heaviest columns

Let \(H\le\log a<2H\), \(\log\sigma(a)\le2H\), \(A=\log H\), and fix \(0<r<1\), \(0<k<K_0\). Let \(S\) be any subset of the odd primes of \(\sigma(a)\) whose column mass exceeds \(B=H/A^r\). For sufficiently large \(H\) set
\[
 C=4(K_0+k+3),\qquad U=H\exp(-C A^r\log A),\qquad D=2A^{K_0}.
\]
Then
\[
 \boxed{\quad \sum_{\substack{p\mid a,\ \log p\le U\\
                                    A^k\le e_p\le A^{K_0}}}
                                  F_S(p)\ll_{r,k,K_0} H/A^k .\quad} \tag{2}
\]
In particular the log cutoff \(U\) exceeds \(H^\theta\) for every fixed \(\theta<1\) eventually. Formula (2) applies to exact packets even if the source primes exceed every fixed power of \(H\).

Indeed \(s\le2A^r\), \(d_p\le D\) on the displayed rows, and \(\sum_{e_p\ge A^k}\log p\le L/A^k\). Take \(\eta=A^{-k-1}\) in (1). The logarithm of \((12D/\eta)^s D^2/\eta\) is at most \(2(K_0+k+2)A^r\log A+O_{k,K_0}(\log A)\) for large \(H\). Thus the exceptional term is \(O(H/A^{k+1})\). This proves (2). The same bound (1) applies without a lower exponent cutoff, giving a total from the short rows of at most their sum of base logarithms plus the small error. For rows in an odd square, each exponent is at least two, so the base-logarithm sum is at most half their input log mass. That estimate by itself permits a substantial import from many short rows.

## 3. Applying the count without a gap of three log powers

Use the CP331 annular band with (2) of [that note](../cp331/ASYMMETRIC_INFLOW.md#2-a-superlinear-range-for-heavy-receiving-powers). In particular \(0<\alpha\le\omega\le x\), the tracked primes \(\mathcal A\) are in \([H^\alpha,H^\omega]\), and the fixed graph is \(G_X\) at \(X=H^x\). Let \(H\le L_t<2H\) on all \(N+1\) dates. Choose \(B=H/A^r\), \(r\in(0,1)\), and let \(V\) be ordinary inflow from \(p\le X\) to the columns in \(\mathcal A\) with mass \(>B\). CP331 gives \(V\ll NH^{1-c}\) since \(B>H^\beta\).

Partition the outside supply into the following two parts. The counted part comes from \(p>X,\ \log p\le U,\ A^k\le e_p\le A^{K_0}\), with \(k>3\) and the log cutoff \(U\) of §2. Everything else is left in \(z_{\rm rem,t}(q)\): this counts graph supply from \(p\le X\) outside \(\mathcal A\), and supply from above \(X\) outside that counted class. Use
\[
     J_{\rm rem}=\sum_{t<N,\ q\in\mathcal A}
                         \min\{z_{\rm rem,t}(q),(m_{t+1}(q)-B)_+\}.
\]
Then
\[
 \boxed{\displaystyle
 \sum_{t<N}\sum_{\substack{p\in\mathcal A\\m_t(p)\ge2B}}m_t(p)
        \ll A^2(1+\log A)^2\big(H+J_{\rm rem}+NH/A^k\big).}         \tag{3}
\]
The constants depend only on the fixed parameters. On a sequence of bands with \(H\to\infty\) and \(N/[A^2(1+\log A)^2]\to\infty\), the indicated mean fraction tends to zero if \(J_{\rm rem}=o(NH/[A^2(1+\log A)^2])\). This threshold includes prime powers with mass just above \(2H/A^r\).

For the row estimate, the normalized logarithmic-form bound from [CP330 §1](../cp330/SPLITTING.md#1-the-loss-at-one-row), extended to \(p,q\le H^x\) as in [CP331 §3](../cp331/ASYMMETRIC_INFLOW.md#3-loss-on-an-annulus-with-the-outside-supply-located), gives \(W(1+\log(P/W))\gg_x P/A^2\), where \(P\) is the row's log size and \(W\) the size outside a given child. Inverting this increasing function gives \(W\gg_x P/[A^2(1+\log A)]\). Indeed at \(W=cP/[A^2(1+\log A)]\) the left side is at most \(4cP/A^2\) for all sufficiently large \(H\) and fixed \(c>0\). Select a sufficiently small positive \(c\) from the row bound. The requirement \(m_t(p)\ge A^5\) there holds since \(2B\ge A^5\) eventually.

With \(\Phi_B(u)=u\log^+(u/B)\) the retained graph loss is at least \(P\log2\) when \(P\ge2B\) and no retained child exceeds \(P/2\). Otherwise the same convex calculation gives \(W\min\{\log(P/W),\log(P/B)\}\ge W\log2\). Thus the lower bound for row loss divided by \(P\) is \(\gg_x 1/[A^2(1+\log A)]\) on all indicated rows. The column charge of CP331 bounds the sum of the losses by \((1+\log(2H/B))(3H+J_{\rm rem}+V+\text{counted supply})\). Here we used \(\min(z_1+z_2,b)\le z_1+\min(z_2,b)\) for nonnegative inputs. The counted supply to these very large columns costs \(O(NH/A^k)\) by (2), as does \(V\) for large \(H\). Since \(1+\log(2H/B)=O(1+\log A)\), this proves (3).

Short exponents, much longer exponents, and sources above the log cutoff \(U\) can all contribute to \(J_{\rm rem}\). It also retains exceptional inflow from below the annulus. In particular, the sources in [CP331's obstruction](../cp331/POINTWISE_OBSTRUCTION.md) are above this cutoff. The new estimate does not bound their repetition along one orbit.
