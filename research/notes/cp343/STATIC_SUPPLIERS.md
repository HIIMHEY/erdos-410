# CP343 · A bounded list of suppliers per receiving prime across a whole height band

Solo paper argument, pending independent review. [Time application](OCCUPIED_HEIGHTS.md) · [Exact checks](CHECKS.md). We use [CP342 (5)–(9)](../cp342/ODD_VALUES.md) to restrict the length of a source whose packet fits a small list of receiving primes. The product count from [CP336 §1](../cp336/DEEP_SUPPLIERS.md#1-bounded-lists-of-deep-suppliers) then applies **before** choosing the source integer. It bounds the possible suppliers across different integers, dates and lists of recipients.

## 1. Lists independent of the orbit

Set \(A=\log H\), fix \(x>0,\ 0<\delta<1\), and let \(s_*(H)=o(A/\log A)\). Consider arbitrary inputs \(a\) with \(\log a\le2H\), odd \(b=\sigma(a)\), and any set \(S\) of \(s\le s_*\) primes at most \(H^x\). Write
\[
 P=\log p,\quad m=eP,\quad d=e+1,\quad
 F(p,q)=v_q(\sigma(p^e))\log q,\quad
 W_p=\log\sigma(p^e)-\sum_{q\in S}F(p,q)
\]
for \(p^e\parallel a\), and \(W=\sum_p W_p\). Say a row meets the cutoffs if
\[
                      m\ge H^\delta,\qquad W_p\le mH^{-\delta}.     \tag{1}
\]

For every odd prime \(q\le H^x\) there is a set of primes \(B_q(H)\), of size bounded only in terms of \(x,\delta\), with the following property. For every sufficiently large \(H\) and every choice above, each row satisfying (1) can be assigned to an odd \(q\in S\) with
\[
 p\in B_q(H),\qquad h=\operatorname{ord}_q(p)>1,\qquad
              d=jh,\quad 1\le j\le4s,\qquad
              F(p,q)\ge m/(2s).                                   \tag{2}
\]
In particular even the full exponents belong to a short list once the assigned recipient is specified. For \(s=1\) the multiplier \(j\) is always one. The total mass of the rows failing (1) is
\[
                       \ll H^\delta(1+W).                          \tag{3}
\]

**Proof.** The binary row cannot meet the cutoffs by CP342 (6), which bounds its mass by \(H^{o(1)}(1+W_2)\). All remaining exponents are even by the parity of \(b\). For such a row (5) of CP342 gives
\[
               P^3\le H^{o(1)}m(1+W_p)^2,\qquad
            P/m\le H^{-2\delta/3+o(1)}\quad\text{under (1)}.        \tag{4}
\]
In particular the log base has a power saving relative to the **individual** mass. Some odd \(q\in S\) receives at least \(m/(2s)\), since the packet is odd and has log size at least \(m\). No qualifying row exists if the list is empty. By lifting at an odd prime, \(p\ne q\) and \(h\mid d\). At \(h=1\) there is only the contribution \(v_q(d)\log q=O(A)\), impossible. For \(h>1\) we have
\[
  \nu\log q:=v_q(p^h-1)\log q
          = F(p,q)-v_q(d)\log q\ge m/(3s),\qquad \nu\log q<hP .
\]
Thus \(j=d/h\le 4s\) for large \(H\). When \(s=1\), the intrinsic contribution is at least \(m(1-o(1))\), whereas \(h\le d/2\) would give \(hP\le (m+P)/2\). This proves the stronger assertion for a singleton.

Partition \([H^\delta,2H]\) into intervals \([H^z,H^{z+\delta/6})\), starting at \(z=\delta\) with step \(\delta/6\) and stopping just past \(2H\). For each such \(z\), include in \(B_q(H)\) **every** prime \(p\ne q\) satisfying
\[
                 \log p\le H^{z-\delta/3},\qquad
          v_q(p^{q-1}-1)\log q\ge H^{z-\delta/12}.                 \tag{5}
\]
This describes a finite set without reference to the input, primes of other dates or the recipient list. It includes every assigned prime by (4) and the intrinsic lower bound, since \(h\mid q-1\) and \(s=H^{o(1)}\).

Choose a fixed integer \(k>8x/\delta\). If \(k\) such primes occur in one interval, take \(v\) the minimum of the depths in (5). Products of the \(k\) primes with exponents from zero through \(\lfloor H^{\delta/8}\rfloor\) have log size at most
\[
                   k H^{z-\delta/3+\delta/8}<v\log q
\]
for large \(H\). By unique factorization they are distinct positive integers below \(q^v\). They solve \(X^{q-1}=1\bmod q^v\), which has just \(q-1\) residue classes by the unit derivative modulo \(q\). Their number exceeds \(H^{k\delta/8}>q-1\). This proves the asserted bound.

For (3) the rows with \(W_p>m H^{-\delta}\) have total mass at most \(WH^\delta\). There are at most \(W/\log2\) positive-spill rows of mass below \(H^\delta\). For all zero-spill rows together CP342 (9) gives \(H^{o(1)}\) by taking precisely those source rows. This proves (3), including the binary row.

## 2. Consequences of a small residual

Suppose now \(H/2\le\log a\le2H,\ W\le H^\rho\), with fixed \(0<\rho<\tau<1\). For \(\delta<\tau-\rho\), every row of mass at least \(H^\tau\) satisfies (1). The complementary rows have combined mass
\[
                           O_{x,\rho,\tau}((1+s)H^\tau),           \tag{6}
\]
by (3) and the \(O_{x,\delta}(s)\) distinct qualifying bases. Here one can take \(\delta=(\tau-\rho)/2\). This improves the residual in a direct application of [CP339 (3)](../cp339/PREDECESSOR_OF_A_CONCENTRATED_STATE.md) at the largest permitted source base. The bound can approach the original residual exponent arbitrarily closely, with a different list bound for each fixed margin.

In particular there is a row of mass \(H^{1-o(1)}\). For any such row, (4) and (2) force
\[
     P\le H^{(1+2\rho)/3+o(1)},\qquad
     q>h\ge H^{2(1-\rho)/3-o(1)}.                                  \tag{7}
\]
Thus the largest selected recipient must reach this power. For fixed \(x>0\) and every such list,
\[
        W\ge H^{\max(1/4,\,1-3x/2)-o(1)}.                         \tag{8}
\]
The first exponent follows from CP342, and if the second is larger, a fixed violation would give a choice of \(\rho<1-3x/2\) in (7). This is a restriction on an odd **value** of the divisor sum. It needs no frequency assumption, no repeated prime label, and no bound on the number of source primes.
