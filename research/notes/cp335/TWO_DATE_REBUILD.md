# CP335 · A large base rebuilt through its own immediate recipients

Solo unconditional paper result, pending independent review. This provides a separate check when the selected return uses smaller bases that cannot enter the small gain estimate in [the block proof](NET_RETURNS.md).

Let \(a_0\to a_1\to a_2\) be a genuine orbit segment, \(p^e\parallel a_0\), and \(p^k\parallel a_2\), where \(p\) is odd and \(e,k\ge1\). Put \(P=\sigma(p^e)\), and for \(q\mid P\) let
\[
 u_q=v_q(P),\qquad f_q=v_q(a_1),\qquad
 g_q=v_p(\sigma(q^{f_q})).
\]
Retain \(J=\{q\mid P:g_q>0\}\), and form
\[
 C=\prod_{q\mid P,\ q\notin J}q^{u_q},\qquad
 I=\prod_{q\in J}q^{f_q-u_q},\qquad
 D=\operatorname{lcm}_{q\in J}(f_q+1).
\]
The empty lcm is one. Here \(C\) measures the output of the original row that cannot supply a copy of \(p\) by the second update. \(I\) measures other sources' deliveries into the retained rows at the intermediate date. Multiple deliveries at either date are kept.

For \(q\in J\), \(q^{f_q+1}\equiv1\bmod p\), including the case \(q\equiv1\bmod p\). Since \(P\equiv1\bmod p\), multiplying their congruences gives
\[
                     C^D\equiv1\bmod p.                          \tag{6}
\]
Consequently if \(C>1\), then \(\log C\ge\log(p+1)/D\). If all \(g_q\ge2\) on \(J\) and \(p\nmid D\), then \(C>1\) is necessary. Otherwise the congruences \(q^{f_q+1}\equiv1\bmod p^2\) imply \(P^D\equiv1\bmod p^2\). But \(P\equiv1+p\bmod p^2\) since \(e\ge1\), and \(p\nmid D\).

Suppose \(a_1\) is an odd square and \(P\) is nonsquare. If \(C=1\), some \(q\in J\) has odd \(u_q\) and even \(f_q\ge u_q+1\), so \(I\ge q\). Since this row emits at least one copy of \(p\), \(p\le\sigma(q^{f_q})<2q^{f_q}\). In particular, if every \(f_q\) on \(J\) is at most \(F\ge1\), then
\[
 \boxed{\displaystyle
    \log C+\log I \ \ge\ \frac{\log(p/2)}{(F+1)^k}.}              \tag{7}
\]
Indeed \(\sum_{q\in J}g_q\le k\), so \(D\le(F+1)^{|J|}\le(F+1)^k\). In the \(C=1\) branch the stronger \(\log I>\log(p/2)/F\) holds. In the singly supplied branch, if \(p^k\) with \(k\ge2\) is supplied entirely by one \(q\in J\) and \(p>F+1\), (6) forces \(C>1\) even without the square hypothesis, and \(D=f_q+1\). The loss is then at least \(\log(p+1)/(f_q+1)\) even with other sources feeding \(q\).

For a quadratic source, \(P=p^2+p+1\) is always nonsquare by consecutive squares. Taking \(\log p\ge\lambda H\) with fixed \(\lambda>0\), \(k\) and \(F\) fixed, (7) forces a fixed fraction of \(H\) in nonreturning output or intermediate outside supply. If \(F\le(\log H)^A\) and \(k\le k_0\) for fixed \(A,k_0\), the lower bound is \(\gg_{\lambda,A,k_0} H/(\log H)^{A k_0}\) for large \(H\). No restriction on \(f_q\) for a nonreturning prime is needed. The additional case where \(p^k\) is rebuilt entirely by other sources has \(J\) empty and \(C=P\).

The starting congruence is the finite length version of [CP030's several-supplier identity](../cp030/ancestry.md#several-suppliers-at-once). Using \(D\) itself at modulus \(p\) and retaining \(P\equiv1+p\bmod p^2\) give a bound uniform at large \(p\) with a short terminal power. The parity of the actual odd square supplies the debit in the branch \(C=1\) with several suppliers. The bound covers only the same prime label after two updates. It permits the original output to reach a different huge prime or to contribute to a later return after new transformations. A log-size debit and real Euler gain measure different quantities.
