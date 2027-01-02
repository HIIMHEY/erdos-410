# CP330 · A loss on the exceptional graph, including long paths and cycles

Solo Codex solver, unconditional paper proof pending independent review. This note proves a bound for all paths at once. [The application](ESCAPE.md) forces a share of the logarithmic size above a prime cutoff on **every** sufficiently long window. The argument uses a linear form in three ordinary real logarithms and the unique predecessor property of [CP310](../cp310/STATIC_GRAPH_TWO_THIRDS.md). It uses no abc hypothesis.

## 1. The loss at one row

Use natural logs. Let \(H\) be large, \(A=\log H,\ 3\le Y\le CH\) with \(C\ge1\) fixed. On a row \(p^e\) with \(p\le Y\), put
\[
 m=e\log p\le 2H,\qquad P=\log\sigma(p^e)=m+g,\qquad 0<g\le\log 2.
\]
For any prime \(q\le Y\) dividing the packet put \(f=v_q(\sigma(p^e))\) and \(W=P-f\log q\). For \(m\ge A^5\) we have uniformly
\[
       \boxed{\displaystyle W\log(e_{\rm nat} P/W)\gg m/A^2,\qquad
                       W\ge P/A^3 .}                               \tag{1}
\]
Here \(e_{\rm nat}=\exp(1)\), and \(x\log(e_{\rm nat}P/x)\) is zero at \(x=0\). The second conclusion uses sufficiently large \(H\). Constants may be absolute with a starting threshold depending on \(C\).

**Proof.** Put \(d=e+1,\ Z=d\log p\). Group the entire cofactor, including \(p-1\), into the one integer
\[
               b=(p^d-1)/q^f,\qquad \log b=\log(p-1)+W .
\]
Then
\[
     0<\Lambda=d\log p-f\log q-\log b
             =-\log(1-\exp(-Z))\le2\exp(-Z).
\]
Apply [Matveev II, (1.3), (2.4) and Corollary 2.3, pp. 1218–1219](https://www.mathnet.ru/links/ece4aa0032f96dfaf141673d5dc77324/im314_eng.pdf#page=2) in degree one. Use \(A_1=\log p,\ A_2=\log q,\ A_3=x=\max(1,\log b)\), with the cofactor in the **last** position. If \(b=1\), substitute 2 with coefficient zero in that position. This avoids a zero logarithm and \(x=1\) suffices. All three parameters dominate the rational logarithmic heights, the absolute real logarithms and 0.16. No multiplicative independence is required. The parameter in (1.3) is
\[
            \max(1,\max_i |b_i|A_i/A_3)=Z/x
\]
for coefficients \(d,-f,-1\) or \(d,-f,0\), since \(f\log q<Z,\ x\le Z\). In particular the upper bound for \(-\log\Lambda\) gives
\[
                 Z\ll A^2 x\log(e_{\rm nat} Z/x).                   \tag{2}
\]
Using only the maximum coefficient in this step would introduce an additional logarithm.

Write \(u_Z(x)=x(1+\log(Z/x))\) on \([0,Z]\), with the continuous value at zero. This function is increasing and subadditive on that domain, or use \(u_Z'(x)=\log(Z/x)\), decreasing. Here \(0\le x-W\le 1+\log p\ll A\). Its contribution \(u_Z(x-W)\) is \(O(A^2)\) as \(Z\le 2H+\log Y\) and \(u_Z\) is increasing. Also \(P\le Z\le2P\), so \(u_Z(W)\le(1+\log2)u_P(W)\). Since \(m\ge A^5\), the additive \(O(A^2)\) is absorbed into the lower bound \(\gg Z/A^2\) for \(u_Z(x)\). This proves the first assertion. The value \(u_P(P/A^3)=P(1+3\log A)/A^3=o(m/A^2)\) proves the second.

The single varying coefficient in [CP119's logarithmic-form calculation](../cp119/solver/noether/ITERATED_ABUNDANCE_STRIPPING.md) is related. Here the normalized parameter (1.3) yields exactly the function that measures splitting of log size. See also [Bugeaud, Theorem 1.1, (1.4)](https://arxiv.org/pdf/2209.00275#page=2).

## 2. A convex function for the actual transfers

On any \(N\) consecutive steps \(a_{t+1}=\sigma(a_t)\) with \(H\le L_t=\log a_t<2H\) at all \(N+1\) dates write
\[
 m_t(p)=v_p(a_t)\log p,\qquad
 F_t(p,q)=v_q\big(\sigma(p^{v_p(a_t)})\big)\log q .
\]
The row sum is \(P_t(p)=m_t(p)+g_t(p)\) as in §1, with zero values for absence. The column sum is \(m_{t+1}(q)\). The sum of all gains over the band is \(L_N-L_0<H\).

Use the fixed graph \(G_Y\) of [CP310 (1)](../cp310/STATIC_GRAPH_TWO_THIRDS.md). Its vertices are the primes through \(Y\). A pair \(p\ne q\) with \(q\) odd is an edge when \(h=\operatorname{ord}_q(p)>1\) and \(v_q(p^h-1)\log q>\sqrt{2q}\log Y\). Each vertex has at most one incoming edge. The proof works for any such graph on these vertices.

Take \(1\le B\le H\). Write \(I,V\) for sums to columns \(q\le Y\) with \(m_{t+1}(q)>B\), over \(t<N\), where \(I\) counts inputs \(p>Y\) and \(V\) counts inputs \(p\le Y\) outside the graph. Only actual copies are counted, including their \(\log q\) weight. We claim
\[
 \boxed{\displaystyle
  \sum_{t<N}\ \sum_{\substack{p\le Y\\m_t(p)\ge\max(A^5,BA^3)}}m_t(p)
       \ \ll\ A^2\big(1+\log(2H/B)\big)(H+I+V).}                     \tag{3}
\]
In particular the cost has no factor depending on the length of a cycle, the depth of a tree or the number of choices of outgoing edges.

Put \(\Phi_B(x)=x\log^+(x/B)\) for \(x>0,\ \Phi_B(0)=0\), where \(\log^+u=\max(0,\log u)\). On \([0,2H]\) this is increasing, convex, superadditive and Lipschitz with constant \(K=1+\log(2H/B)\). Superadditivity also follows because \(\Phi_B(x)/x\) is increasing. For each row \(p\le Y\) consider
\[
        D_t(p)=\Phi_B(P_t(p))-\sum_{q:\,p\to q}\Phi_B(F_t(p,q))\ge0 .
\]
On the rows selected on the left of (3), \(D_t(p)\gg m_t(p)/A^2\). To see this write \(P=P_t(p)\). If all retained amounts are at most \(P/2\), their total potential is at most \(P\log(P/(2B))\), since \(P/B\ge A^3\). This gives \(D_t(p)\ge P\log2\). Otherwise let \(P-W>P/2\) be the largest retained amount. Including even the discarded mass in \(W\), superadditivity gives
\[
 D_t(p)\ge\Phi_B(P)-\Phi_B(P-W)-\Phi_B(W)
         \ge W\min(\log(P/W),\log(P/B)).
\]
By (1), \(W\ge P/A^3\ge B\). Thus this costs at least \(W\log(P/W)\), a fixed fraction of \(u_P(W)\) since \(P/W>2\). This proves the claim about \(D_t(p)\).

Finally let \(Z_t=\sum_{p\le Y}\Phi_B(m_t(p))\). The row-side replacement of \(P_t\) by \(m_t\) costs at most \(K\sum_p g_t(p)\). At any target there is at most one incoming graph amount. The difference between the potential of the full column and that of its graph amount is at most \(K\) times the actual other inputs, and is zero on columns of size at most \(B\). Summing gives
\[
        \sum_{t,p\le Y}D_t(p)\le Z_0-Z_N+K(H+I+V)\le K(3H+I+V).
\]
Here the time sum runs over \(0\le t<N\). This proves (3). The in-degree restriction matters when replacing the potential of the retained incoming sum by the sum of the incoming potentials. In contrast with the positive part in [CP327 §1](../cp327/EXCESS_FLOW.md), the strictly convex part also detects a source that sends all its size to two different large graph successors.

## 3. A consequence at any fixed power cutoff

Take \(Y=H^\alpha\), \(0<\alpha<1\). For any \(\beta>\alpha/2\), the mean share on rows
\(p\le Y,\ m_t(p)\ge H^\beta\) satisfies
\[
        \frac1N\sum_{t<N}\frac1{L_t}
              \sum_{\substack{p\le Y\\m_t(p)\ge H^\beta}}m_t(p)
   \ll_{\alpha,\beta} A^3\left(\frac1N+\frac I{NH}\right)+H^{-c}        \tag{4}
\]
for some \(c>0\). For the nontrivial case \(\beta\le1\), take \(B=H^{(\beta+\alpha/2)/2}\) in the definition of \(I\). The selection in (3) eventually covers the stated rows. By [CP329 §§1–2](../cp329/SPARSE_AND_ORDER.md) the ordinary transfers \(V\) are \(O(NH^{1-c'})\), with \(c'>0\). This proves (4) after reducing the power saving. For \(\beta>1\) the left side eventually vanishes and one can take \(B=1\).

At \(Y=CH\), for \(1/2<\beta\le1\), choose \(B=H^{(\beta+1/2)/2}\) and \(M=N/H\). The same argument gives
\[
 \frac1N\sum_{t<N}\frac1{L_t}
          \sum_{\substack{p\le Y\\m_t(p)\ge H^\beta}}m_t(p)
 \ll_{\beta,C} A^3\left(\frac1N+\frac I{NH}+M^{-1/4}\right)+H^{-c}.    \tag{5}
\]
In particular when \(M/A^{12}\to\infty\) and \(I=o(NH/A^3)\), these very large powers have vanishing mean share, even on arbitrarily long graph returns. The argument still allows imports on the scale \(NH/A^3\) and larger. The next note bounds transfers directly with explicit logarithms to get an unconditional consequence on all bands.
