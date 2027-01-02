# Draft · Radical cost and clock changes in a two-update reconstruction

Solo solver work after CP340. These deductions diagnose two possible mechanisms. Neither controls repeated use of the medium-base stock on an unrestricted fixed orbit.

## 1. High quality required by a tightly concentrated pair

On an actual segment \(a_0,a_1,a_2\) at log height \(H\), assume \(a_1\) is an odd square. Suppose \(a_i=M_iR_i\) at \(i=0,2\), with \(M_i\) a product of full powers on at most \(C A^{r_i}\) odd primes of size at most \(H^x\), where \(A=\log H,\ r_0+r_2<1\), and \(\log R_i\le H^\rho\) for fixed \(0<\rho<1/2\). No minimum mass is needed for each row of \(M_0\). Choose \(r_0<\kappa<1-r_2\) and \(\rho<\alpha<1/2\).

Apply [CP339 §2](../cp339/PREDECESSOR_OF_A_CONCENTRATED_STATE.md#2-the-preceding-state-on-the-same-orbit) to \(a_1\to a_2\). The part \(D\) of \(a_1\) on \(\log p>H^\alpha\) contains all but \(O(H^{1-\xi})\) of its log stock, and all its full exponents exceed \(A^\kappa-1\). It is also exactly the part of \(\sigma(M_0)\) on those bases, by the first identity of [CP340 (1)](../cp340/TWO_STEP_SCALE_SPILL.md#1-deterministic-projection-and-a-residual-debit). Indeed \(\log\sigma(R_0)\le H^\rho+O(A)<H^\alpha\). Thus if \(C'=\sigma(M_0)/D\),
\[
       \log C'\ll H^{1-\xi},\qquad
       \log\operatorname{rad}(D)\ll H/A^\kappa .
\]
For the individual initial packets, their low-base radical contributions sum to at most \(\log C'\), and their high-base radical contributions to at most \(|S_0|\log\operatorname{rad}(D)\). Therefore
\[
  \sum_{q\in S_0}\log\operatorname{rad}\!\left(q(q^{e_q+1}-1)\right)
                  \ll H^{1-\xi}+H A^{r_0-\kappa}+ A^{r_0+1}.          \tag{A}
\]
The extra terms \(\log q+\log(q-1)\) from passing from \(\sigma(q^{e_q})\) to this radical cost \(O(A^{r_0+1})\). At least half the stock of \(M_0\) lies on rows with \(e_q\log q\ge H/(4|S_0|)\), since \(\log M_0\ge H-H^\rho\). The sum of \((e_q+1)\log q\) on that subset is \(\gg H\). A weighted average in (A) therefore produces a row on that subset with
\[
           \frac{(e_q+1)\log q}{\log\operatorname{rad}(q(q^{e_q+1}-1))}
                                \gg A^{\kappa-r_0}.                 \tag{B}
\]
This is the quality of the coprime triple \(1+(q^{e_q+1}-1)=q^{e_q+1}\). The large primitive valuations forced by a two-update reconstruction would therefore make some individual packet extremely radical-poor, at the scale of the *whole* band rather than only the smaller spill.

Repeated configurations at heights tending to infinity would contradict classical integer \(abc\), which for instance bounds \(c\) by a constant times \(\operatorname{rad}(abc)^2\). This is a conditional exclusion, separate from the unconditional implications (A)–(B). It is consistent with the audited conditional flux law in [CP298 §2](../cp298/GLN_EXPLORATION_AND_APPLICATIONS.md). Here the intermediate width is arbitrary and the small contribution of the omitted initial rows is proved directly from the logarithmic base cutoff.

No uniform unconditional radical estimate strong enough to exclude (B) was identified. [Pineda Montoya, *Large primitive prime factors of cyclotomic values and Stewart's 1977 conjecture*](https://hexagonmath.org/pdf/2612.02055v1) treats the analogous repeated-factor obstruction to large primitive primes. Its uniform bounds use a height hypothesis, and its unconditional box result is about almost all pairs rather than the prescribed pairs and clock lengths here. A largest-prime bound by itself need not yield the required total radical weight. [Bugeaud, *On the difference between squares and integral \(S\)-units*](https://arxiv.org/pdf/2503.22084#page=2) gives effective results for fixed prime sets; the prime sets of the packets and discarded factors here change.

## 2. Revisiting one dominant prime with a different clock

Suppose at two dates \(u<v\) one fixed prime \(q\) dominates in the sense that
\[
   a_u=q^{e_u}R_u,\quad a_v=q^{e_v}R_v,\qquad
   \log R_u,\log R_v\le H^\rho,\quad L_v-L_u\le H^\rho .
\]
The powers are full and \(d_i=e_i+1\). For any fixed \(\alpha>\rho\), the rows of the successors on log bases exceeding \(H^\alpha\) come entirely from the corresponding packets \(U_{d_i}(q)\), since \(\log\sigma(R_i)<H^\alpha\) for large \(H\). If \(d_u=d_v\) these larger rows and their full exponents agree exactly. If \(d_u\ne d_v\) their supports are disjoint. In the latter case,
\[
  |d_v-d_u|\log q\le2H^\rho,\qquad
  \gcd(U_{d_u}(q),U_{d_v}(q))=U_{\gcd(d_u,d_v)}(q)
                                      \le \exp(2H^\rho).
\]
The identity follows from the Euclidean algorithm on \(q^d-1\) and cancellation of the common denominator \(q-1\). Since \(\gcd(d_u,d_v)\le|d_v-d_u|\), no common prime can have log above \(H^\alpha\). This clock comparison gives exact identity or disjointness even though the later input is contributed to merged powers with actual exponents. In particular it rules out reuse of the larger labels on such a narrow height band when the clock changes at a fixed dominant prime. It does not rule out repeated copies with the exact same clock or switches between different dominant primes.

Finite check in pinned Python 3.12.13: load \(\texttt{run\_path("research/experiments/cp335/check\_net\_returns.py")["orbit"]()}\) from the problem root, then for each pair of fully factored transition dates \(i<j\le i+8\) and each shared odd source base, compare the gcd of the two full packet integers with the packet of the gcd length. All 23,289 comparisons pass, including 13,655 changed lengths that obey the strict bound by \(q^{|d_i-d_j|}\) and 9,634 unchanged lengths with identical full packet factorizations. This verifies the packet comparison on that prefix and does not impose the dominant-stock premise on those dates.
