# CP344 · Necessary large prime divisors on a three-update return

Solo paper result, pending independent review. Use \(H,x,\rho,v,u,\eta\) from [the single predecessor estimate (1)](ONE_PREDECESSOR.md), and put
\[
                    A=\log H,\quad w=\frac{1+2(u+\eta)}3<1.
\]
Consider any actual segment \(a_0\to a_1\to a_2\to a_3\) with all log sizes in \([H,2H]\) and \(a_2,a_3\) odd. Suppose
\[
       a_3=r^E R_3,\quad r\le H^x,\quad \log R_3\le H^\rho,\qquad
       a_0=r_0^{E_0}R_0,\quad r_0\le H^{x_0},\quad
                             \log R_0\le H^{\rho_0}                 \tag{5}
\]
for fixed \(x_0>0,\ 0<\rho_0<1\), with full positive prime powers. We allow \(r_0=2\), and the two endpoint primes can differ. Write \(q^f\parallel a_2\) for its unique largest prime power from (2).

## 4. Statement

Fix \(0<\kappa<(1-w)/2\). There are
\[
       \boxed{\quad \gg A/\log A \text{ distinct primes }d_p,\qquad
                      \gg A\text{ if }r_0=r,\quad}                 \tag{6}
\]
arising from full rows \(p^e\parallel a_1\) with
\[
 \begin{gathered}
    e\log p\ge (\log q)/2,\qquad \log p\le H^{w+o(1)},\\
    d_p=e+1=\operatorname{ord}_q(p),\qquad H^\kappa<d_p\mid(q-1).
                                                                    \tag{7}
 \end{gathered}
\]
In fact all but \(O(H^{1-c})\) of the log size at date 1 is on rows satisfying (7) with **prime** length, for some \(c>0\). Each given prime length uses only \(O_\kappa(1)\) possible source bases over all these segments at fixed \(H,r\). Consequently the product of the distinct prime divisors of \(q-1\) between \(H^\kappa\) and \(4H\) is at least
\[
       \exp(c' A^2/\log A),\qquad
       \exp(c' A^2)\ \text{ if }r_0=r                              \tag{8}
\]
for a positive constant depending on the fixed parameters. The lower count requires an actual three-update link, including its first update. Merely putting a large power at the penultimate date gives no such lower count.

For \(\rho=\rho_0=3/10,\ x=1/2\), one has \(w=83/90\). For example \(\kappa=1/30\) works. Under these assumptions the required primes divide \(q-1\) for one **fixed** \(q\) at a given \(H,r\), irrespective of which initial prime led to the terminal state.

## 5. Bounding every first intermediate base

Put \(Q=\log q\). From (2),
\[
              Q\le H^{u+o(1)},\qquad
              W_{\{q\}}(a_2)\le H^{\eta+o(1)}.
\]
For odd \(p^e\parallel a_1\) the exponent is even since \(a_2\) is odd. We now use [CP342 (1)](../cp342/QUADRATIC_PROJECTION.md) directly, without the small-height condition (4) of that checkpoint. Keep \(1+Q\) as a factor. For a prime divisor \(l\) of \(e+1\), the factor \(\Phi_l(p)\) is part of \(\sigma(p^e)\), giving
\[
                 P=\log p\le H^{u+\eta+o(1)}\sqrt e .
\]
Since \(eP\le2H\), this yields \(P\le H^{w+o(1)}\). The upper bound also holds for the binary base. The rational product argument of [CP342 (6)](../cp342/ODD_VALUES.md#2-the-single-row-inequality), with the same explicit \(1+Q\) factor, gives
\[
                     e\le H^{u+o(1)}(P+H^\eta).                    \tag{9}
\]
Here the actual spill may have an extra \(H^{o(1)}\) factor, absorbed into the coefficient. This argument also applies to 2, whose mass is \(O(H^{u+\eta+o(1)})=o(H)\).

## 6. Many smaller rows and repeated orders

Put \(Z=W_{\{q\}}(a_2)\le H^{\eta+o(1)}\), which is \(o(Q)\) since \(\eta<1/2\). The sum of all actual row spills \(Z_p=W_{\{q\}}(\sigma(p^e))\) on the step \(a_1\to a_2\) is \(Z\). All rows failing to send any \(q\) have combined mass at most \(Z\). Each remaining odd row has \(m=eP\ge Q-\log2\), so sends \(m-o(m)\) or more to \(q\). By [§2](ONE_PREDECESSOR.md#2-two-elementary-order-facts), \(d=e+1=\operatorname{ord}_q(p)\), with order \(d\) up to the full delivered depth.

If \(d\) is composite, (3) gives \(m\ll Z_p^2\). Therefore **all** composite-length rows among these suppliers have combined mass
\[
                       \ll\sum_p Z_p^2\le Z^2\le H^{2\eta+o(1)}.
\]
This sum is needed because an individual supplier may have mass much smaller than \(H\). For example \(Z=o(\sqrt H)\) need not imply \(Z=o(\sqrt m)\).

At fixed \(d\) consider distinct such bases, including bases from all admissible occurrences of the same \(q\). If \(m\le m'\) are two masses, both orders remain \(d\) up to the lesser transferred depth with \(J\ge0.9m\) uniformly for large \(H\). By (4),
\[
              (0.9m)^2\le4d\,\frac{mm'}{(d-1)^2},\qquad
                            \frac{m'}m\ge d/12 .                    \tag{10}
\]
Here \((1-1/d)^2\ge4/9\) for \(d\ge3\). For \(d>H^\kappa\), this gives only \(O_\kappa(1)\) bases per order over the entire band, since the masses lie between \(Q/2\) and \(2H\).

For the short orders we need a bound uniform down to 3. Group by \([M,3M/2)\) in mass. If \(d\ge 24\), (10) permits at most one base per interval. For \(3\le d<24\) take the least depth within that interval. Its modulus has log at least \(0.9M\), whereas each base has log at most \(3M/(2(d-1))\le0.75M\). There are at most \(d\) roots and therefore at most 23 bases. In all cases the number per \(d\) is \(O(A)\), even for changing inputs. Each mass for a given \(d\) is at most \(dH^{w+o(1)}\), so the combined log size at date 1 with \(d\le H^\kappa\) among these suppliers is at most
\[
                          H^{w+2\kappa+o(1)}.
\]
This is power smaller than \(H\) by the chosen \(\kappa\).

Let \(\mathcal P\) denote the remaining odd suppliers of prime length above \(H^\kappa\). They satisfy (7). The mass at date 1 outside \(\mathcal P\) is at most \(H^{b+o(1)}\), where
\[
                  b=\max(2\eta,w+2\kappa,u+\eta)<1.                \tag{11}
\]
This bound includes the binary row. It uses no restriction on the number of smaller rows.

## 7. A lower count by correcting successively smaller sources

Write \(n=|\mathcal P|\). If \(n>A\), (10) already gives the two lower counts up to constants. Suppose \(n\le A\). The candidate rows are the initial \(r_0^{E_0}\), the rows in \(\mathcal P\) and the penultimate \(q^f\). Order their \(N=n+2\) masses \(m_1\ge\cdots\ge m_N\). Fix \(\max(b,\rho_0,\rho)<b'<1\) and let
\[
                         B_i=H^{b'}+\sum_{j>i}m_j
                          \quad(0\le i\le N).
\]
For \(1\le i\le N\), retain the first \(i\) rows and use the complete endpoint identity of [CP342 §6](../cp342/TWO_UPDATES.md#6-the-full-endpoint-ratio) over all three steps,
\[
 \Omega_i=\frac{a_3}{a_0}\prod_{\rm omitted}
       \frac{p^e}{\sigma(p^e)}\prod_{\rm retained}\frac{p-1}{p}
                =\prod_{\rm retained}(1-p^{-e-1}).
\]
In particular \(0<-\log\Omega_i\le 2N e^{-m_i}\). Outside the two endpoint prime powers, the rational factor in the left side has log height \(O(B_i)\). Indeed the omitted mass is at most the tail \(\sum_{j>i}m_j\) plus \(O(H^{\rho_0}+H^\eta H^{o(1)}+H^{b+o(1)})\), and its gain is at most \(O(A)\). The endpoint residual heights cost \(O(H^\rho+H^{\rho_0})\). Correction heights cost at most \(O(A+Q+n H^{w+o(1)})\), absorbed by \(H^{b'}\).

For distinct endpoint primes [Bugeaud, Theorem 1.1 (1.2)](https://arxiv.org/pdf/2209.00275#page=2) on the three rational logs gives \(-\log|\log\Omega_i|\ll A^3 B_i\). The prime log heights are \(O(A)\), their exponents are \(O(H)\), and the grouped term has coefficient one. Omit zero terms. For \(r_0=r\), the log height of the endpoint power ratio itself is at most \(H^\rho+H^{\rho_0}+O(A)\), by subtracting endpoint log sizes and using the three-step gain bound. Then \(1-\Omega_i\ge\exp(-O(B_i))\) by rational separation, and \(1-\Omega_i\le-\log\Omega_i\).

In both cases \(m_i\le K B_i\) for a common \(K=C A^3\), or \(K=C\) at equal endpoint primes, with \(C\) a sufficiently large fixed constant. The additive \(\log(2N)\) is absorbed. Thus \(B_{i-1}\le(1+K)B_i\). Iterating gives
\[
                 H/2\le B_0\le (1+K)^{n+2}H^{b'}
\]
since the initial selected row alone weighs at least \(H-H^{\rho_0}\). Taking logarithms proves the counts for \(n\), and (10) gives (6) for distinct lengths. Each contributes at least \(\kappa A\) to the log of the divisor product. The upper cutoff \(4H\) follows from \(e\le2H/\log2\).

## 8. What this would take on a fixed orbit

Under (1) and (5), if the intermediate \(q-1\) has too few prime divisors in (7), either \(a_2\) or \(a_3\) must be even, with the case of odd \(a_3\) determining \(q\) by (2). Whenever both are odd, at least the number in (6) of large prime lengths must occur together. One source prime cannot realize several of those lengths on a given date. For any such length \(d\), \(q\equiv1\bmod d\), so if \(\sigma(q^f)=r^G K\), then \(r^G K\equiv f+1\bmod d\). This last congruence holds simultaneously on the full product of distinct lengths, but already follows from reduction modulo \(q-1\).

There is no contradiction with the size of \(q\) alone. Its logarithm is at least \(H^{1/2-o(1)}\), much larger than the logarithms forced in (8). The conclusion identifies a necessary set of simultaneous divisibilities and prime-power inputs, without excluding all such sets or pricing their reuse across an orbit. Neither growth target is obtained.
