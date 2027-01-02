# CP327 · Following only the excess above a size threshold

Solo Codex solver. Unconditional paper argument apart from the explicitly conditional consequence in §2. This uses the [sparse recipient estimate](SPARSE_RECIPIENTS.md). The goal is to control a large prime power even when many smaller powers elsewhere have unrestricted transfers. Removing all the small powers from the orbit would change the exponents and the packets. The truncation below takes place only after the actual divisor sums have been formed.

## 1. A loss bound without a factor of log H

Take \(H\le L_t=\log a_t<2H\) for \(0\le t\le N\), \(N\ge1\), and \(a_{t+1}=\sigma(a_t)\). Fix \(3\le Y\le CH\) and \(B>0\). On primes \(p\le Y\) put \(m_t(p)=v_p(a_t)\log p\), \(g_t(p)=\log(\sigma(p^{e_p})/p^{e_p})\), with \(e_p=v_p(a_t)\). Use zero for absent primes. Write \(F_t(p,q)\) for the actual log mass sent from \(p\) to \(q\). Keep the single graph \(G_Y\) throughout. Set
\[
 \begin{aligned}
 S_t&=\{q\le Y:m_t(q)>B\},\\
 I &=\sum_{t<N}\sum_{p>Y,\ q\in S_{t+1}}F_t(p,q),\\
 V &=\sum_{t<N} R_t(S_{t+1}),\qquad
 \mathcal B=2H+I+V .
 \end{aligned}
\]
Here \(R_t\) counts inputs from \(p\le Y\) **outside** the graph. The quantity \(I\) records only actual entries from larger bases into the specified columns. It is at most \(H+\sum_{t<N}\sum_{p>Y}m_t(p)\), with \(m_t\) extended to all primes for this comparison.

Define
\[
  A_t(p)=(m_t(p)-B)_+,\qquad
  T_t(p,q)={\bf1}_{p\to q\in G_Y}(F_t(p,q)-B)_+ .
\]
The two nonnegative remainders are
\[
   D_t(p)=A_t(p)+g_t(p)-\sum_qT_t(p,q),\qquad
   J_t(q)=A_{t+1}(q)-\sum_p T_t(p,q).
\]
For the first use \(\sum(x_i-B)_+\le(\sum x_i-B)_+\) on nonnegative inputs and the exact outgoing sum \(m_t+g_t\). For the second use the full receiving sum. Since **at most one** edge of \(G_Y\) enters a given column, the difference \(J_t(q)\) at \(q\in S_{t+1}\) is at most the total outside those designated graph copies, by the 1-Lipschitz positive part. Elsewhere it vanishes. Summing the two equations and using \(A_0\le m_0\) and the total gain \(L_N-L_0\) gives
\[
                \sum_{t,p} D_t(p)\le\mathcal B.                     \tag{1}
\]

For \(m=m_t(p)\ge2B\), let \(k\) count graph edges with \(F_t(p,q)>B\), and let \(W\) be the sum of **all** outgoing contributions other than those \(k\). If \(k\ge1\), then \(D_t(p)=W+(k-1)B\). If \(k=0\), then \(D_t(p)=m+g_t(p)-B\ge W/2\). Thus
\[
 \boxed{\displaystyle
 \sum_{\substack{t<N,\ p\le Y\\m_t(p)\ge2B}} W_t(p)\le 2\mathcal B,
 \qquad
 \sum_{\substack{t<N,\ p\le Y\\m_t(p)\ge2B}}(k_t(p)-1)_+\le\mathcal B/B .}      \tag{2}
\]
This includes payments for output to bases above \(Y\), to ordinary edges, and even to graph edges of size at most \(B\). Only imports to large columns enter the right side. A large amount circulating entirely in small columns does not appear.

## 2. Consequences for divisibility and the number of branches

Write \(\operatorname{rad}(n)=\prod_{\ell\mid n,\ \ell\ {\rm prime}}\ell\). Since each of the \(k\) retained targets costs at most \(\log Y\) in the log radical and \(kB\le m+g_t(p)\), (2) gives
\[
 \boxed{\displaystyle
 \sum_{\substack{t<N,\ p\le Y\\m_t(p)\ge2B}}
   \log\operatorname{rad}(U_{e_p+1}(p))
     \le 2\mathcal B+\frac{2NH\log Y}{B}.}                         \tag{3}
\]
For \(p^{e_p+1}-1=(p-1)U_{e_p+1}(p)\), adjoining \(p(p-1)\) adds at most \(2\log Y\) per row. There are at most \(NH/B\) selected rows.

Suppose \(B=H^\beta\) with \(\beta\in(0,1)\) in either of [the regimes of §3](SPARSE_RECIPIENTS.md), with \(H,N\to\infty\) and \(I=o(NH)\). In the linear cutoff regime \(Y=CH,\ \beta>5/8\) assume \(N/H\to\infty\). Then \(\mathcal B=o(NH)\). Any positive mean share of the selected powers forces a sequence of triples
\[
                       1+(p^{e_p+1}-1)=p^{e_p+1}
\]
with \(\log\operatorname{rad}(p(p^{e_p+1}-1))/((e_p+1)\log p)\to0\). In fact the mass on rows where the quotient exceeds any fixed positive constant is \(o(NH)\) by (3). These are coprime triples of diverging height. **Conditional consequence.** Under a polynomial abc bound \(c\le C_0\operatorname{rad}(abc)^Q\) for these triples with fixed finite \(Q,C_0\), the selected mean share must vanish. There is no such assumption in (1)–(3). A direct application of [CP326](../cp326/ORDER_AND_MULTIPLICITY.md) also gives radical depletion for this exponent range if the **whole** upper mass is negligible. The estimate here works with only \(I\) small and locates the receiving copies in a graph with at most one incoming edge.

For any fixed \(K\ge2\) and \(0<\varepsilon<1/4\), consider just the rows with \(2B\le m\le KB\). Except for a total input mass at most \((2+K+1/\varepsilon)\mathcal B\), each has a graph edge carrying more than \((1-\varepsilon)m\). Indeed if \(k=0\) charge \(m\le2D_t(p)\), if \(k\ge2\) charge \(m\le KB\le KD_t(p)\), and if \(k=1\) with the claimed edge absent charge \(\varepsilon m\le W=D_t(p)\). For those with the claimed edge, at large \(H\)
\[
                    e_p+1=\operatorname{ord}_q(p),\qquad
                    F_t(p,q)=\nu_q(p)\log q .                       \tag{4}
\]
To see this, \(\log(e_p+1)=O(\log H)<m/6\) and \(e_p\ge11\). After subtracting the possible lifting term, \(h\log p>(3/4-1/6)m\). Thus \(h>7e_p/12>(e_p+1)/2\), forcing \(h=e_p+1\) by divisibility. The lifting term is now zero. This is the local argument of [CP321 §1](../cp321/ZERO_SLOWDOWN_LOCKING_AND_410.md). It requires no parity condition. The selected edge in this paragraph may depend on the date.

### A fixed choice across the whole window

Use the static partial injection \(\phi\) of [CP310 §3](../cp310/STATIC_GRAPH_TWO_THIRDS.md), retaining cycle successors and otherwise the child with largest descendant subtree where present. The nesting proof there applies to \(T,A\): for every discarded edge into a subtree, all its cumulative \(T\) is at most the subtree's terminal \(A\) plus its total \(D\), by summing the defining equations in §1. Initial \(A\), gains and incoming \(J\) have favorable signs. Each vertex belongs to at most \(\lfloor\log_2\pi(Y)\rfloor\) such subtrees, since at each successive discarded child the subtree at least doubles when going back to its noncycle parent, with a possible last edge from a cycle. Equivalently \(k\) nested discarded-child trees contain at least \(2^k-1\) vertices in the largest and have a further parent outside it. Thus
\[
 \sum_{t,p}\big(A_t(p)+g_t(p)-T_t(p,\phi(p))\big)
 \le\mathcal B+\lfloor\log_2\pi(Y)\rfloor(2H+\mathcal B).
\]
Take the missing term as zero when \(\phi\) is undefined. For \(m\ge2B\) the off-\(\phi\) outgoing mass is bounded by twice the summand, with equality of the two quantities before doubling when \(F_t(p,\phi(p))>B\). Thus, except for total input mass \(O(\varepsilon^{-1}\mathcal B\log(2Y))\), (4) holds with \(q=\phi(p)\) throughout \(m\ge2B\). A small \(I/(NH)\) alone need not absorb this logarithm. The single-scale assertion and (2)–(3) have no such loss.

## 3. Short cycles with unrestricted small columns

For \(K\ge1\) integral, write \(C_K\) for the union of all directed cycles of \(G_Y\) of length at most \(K\). Let \(I_K,V_K\) be \(I,V\) restricted further to receiving primes in \(C_K\), and \(\mathcal B_K=2H+I_K+V_K\). If
\[
                  B\ge K\log Y+\log K,\qquad B\ge 10\log(4H),
\]
then
\[
 \boxed{\displaystyle
    \sum_{t<N}\sum_{\substack{p\in C_K\\m_t(p)\ge2B}}m_t(p)
      \le 2H K+16(K+1)\mathcal B_K .}                              \tag{5}
\]
In particular at \(Y=CH,\ \beta>5/8\), on slow bands with \(I_K=o(NH)\) and fixed \(K\), the indicated mean share tends to zero. Small receiving columns, other cycles and mass outside the range can all be present. This extends the scope of [CP324 §3](../cp324/RETURN_DEFICIT.md) to large prime powers at a linear prime cutoff. That earlier result handles **all** powers below its smaller cutoff.

**Proof.** Repeat §1 on \(C_K\) retaining only cycle edges. For a cycle target, its cycle predecessor is already the only possible incoming graph edge. Hence \(\sum D^c_t(p)\le\mathcal B_K\) with \(D^c=A+g-T_{\rm cycle}\). Along an actual followed edge we have \(A_t(p)\le A_{t+1}(\phi(p))+D^c_t(p)\).

Omit the last \(K\) dates at cost at most \(2HK\). Start at a remaining vertex of mass \(m_0\ge2B\) on a cycle of length \(k\le K\). Follow the \(k\) steps and include the closing vertex at its later source date. Use indices \(0,\ldots,k\) along this path. Suppose \(\sum_{j=0}^k D^c_j<A_0/8\). Then \(A_j>7A_0/8\) throughout. At each such vertex the designated flow exceeds \(B\), since otherwise \(D^c_j\ge A_j\). Its actual spill is exactly \(D^c_j<m_j/4\). The local order argument (4) applies here as well, since \(\log(e_p+1)\le\log(4H)\) and \(m_j\ge B+7B/8\), with \(Y\le CH\) and \(H\) sufficiently large depending on \(C\). Thus the closing vertex has exactly its starting exponent. Apply [CP324 equation (3)](../cp324/RETURN_DEFICIT.md) to the genuine packets on this lap. The sum of the spills over \(0\le j<k\) is at least
\[
      \min_{j<k}m_j-k\log Y-\log k\ge7A_0/8 ,
\]
a contradiction. Hence \(m_0\le 2A_0\le16\sum_{j=0}^k D^c_j\). At each fixed offset through \(K\), the date and label determine the start by injectivity on the cycles. Summing proves (5), including \(K\ge N\) when all dates have been omitted.

The estimate still allows long cycles, a long sequence of changing labels, or repeated entry from above the cutoff. None of the arguments establishes a positive lower exponential rate for unrestricted seeds.
