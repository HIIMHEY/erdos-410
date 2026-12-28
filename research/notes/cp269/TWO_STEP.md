# Two-step dispersion for diffuse components with changing row counts

Solo paper theorem, independent review pending. This addresses the large-prime version of the diffuse test in cp267 (local archive). All exponents are full merged exponents in the inclusive divisor-sum orbit. We use [cp243 MOD5](../cp243/MOD5.md) and its [spread estimate](../cp243/SPREAD.md), now on a different list of slots. The point is to allow the ordinary one-step spread charge to be unbounded. The scale test below works even if the least prime is larger than every fixed power of the width.

## 1. Statement

Let 0,…,N be an actual interval from an integer >1, all prime exponents in {2,4}. Write L_t=log a_t. Suppose for some real P above an absolute constant all its primes lie in
\[
                   [P,P^{8/5}].
\]
Then \(N\ll 1+L_N\), with an absolute constant. Neither P nor the width needs to be fixed across intervals. In particular no family of such segments has \(L_N=o(N)\). This is an exponential residence estimate for that class, not a proof of exponential growth on unrestricted orbits. The proposed wider range [X^{4/5},X^{4/3}] has ratio 5/3 in log scale, and is not contained in the interval here. [FRONTIERS](FRONTIERS.md) rules it out for the stated high-width benchmark by a different argument.

A more general test in §4 identifies the exceptional rows in that wider range.

## 2. Counting grandchildren

Use t,t+1,t+2 with t≥1, t+3≤N. A prime of exponent four at t is 1 modulo 3, and G(p)=Φ_5(p) has all factors of exponent two at t+1. Each such q is 2 modulo 3 and 1 modulo 5. Its F(q)=Φ_3(q) supplies only exponent-four primes at t+2. These statements and their converses for the supplying groups follow by order and the next rough date, as in cp255 §2. Denote their counts by B,A,B' respectively. Empty groups propagate together. Count each copy.

In fact work first under the wider bound P≤p≤P^{5/3} on all dates. Each high row has odd output count ≥3 by reduction modulo 3 and size. Each quadratic row has count n_q=2 or 3 by size. A two-copy quadratic row has one recipient above q and one below, and the larger recipient is unique among rising rows by cp239 Q1. At the **largest** high recipient r, at least one supplying row has three copies. Indeed if all were two-copy then each must send its larger factor to r, impossible by Q1 and the four copies. Consequently
\[
                  \max r \le (X^2+X+1)/P^2,\qquad X=\max q .
\]
For each two-copy q, at least one recipient is bigger than it, hence q < max r.

Make a row for each high source p, with the multiset of all its two-step endpoints. Each copy of q in G(p) contributes the **whole** list of F(q), including multiplicities. Put c_p equal to the number of endpoints. Every high recipient is thus counted exactly eight times, since q has full exponent two and the final exponent is four. With x_p=log p and y_j the endpoint logs in a row,
\[
  \sum_{j\text{ in }p}y_j=8x_p+\eta_p,\qquad
  \eta_p=2\log(G(p)/p^4)+
       \sum_{q}v_q(G(p))\log(F(q)/q^2)>0.
\]
In particular \(\sum_p\eta_p=8(\sum_{r}\log r-\sum_p\log p)\). These are disjoint time chains on each parity of the high dates.

If c_p≤7, the only possibilities are three intermediate copies with n-values (2,2,2) or (2,2,3). With X≤P^{5/3}, the first is impossible since each intermediate is below (X²+X+1)/P² and G(p)>P^4. For clarity about the endpoint X=P^{5/3}, in this case all three q are below max r by at least 2, so q < P^{4/3} for large P because (X+1)/P²=o(1). For (2,2,3), if X≤P^{8/5} the two small q are strictly below P^{6/5} by the same integer slack, and the third is ≤P^{8/5}, again contradicting G(p)>P^4. Thus in the stated theorem c_p≥8 in every row. In the wider range c_p<8 requires exactly (2,2,3) and a triple source q at the middle date.

## 3. Every step costs dispersion or a width increase

Write U for the number of two-copy quadratic rows, and J for the number of copies from these rows with \(|\log(r/q)|\ge 1/200\). The other copies go to distinct high targets. A single row has distinct outputs, and distinct near inputs for one target are impossible by cp243 CAPACITY §2 (distinct roots would sum to −1 mod r, incompatible with parity in that short interval). A two-copy row has target residues 2 and 4 modulo 5 by F(q)≡3 mod 5. Put D=B'−2U+J≥0, counting targets without a near copy from those rows. Copied from the count of cp243 MOD5 §2, the number of targets 3 mod 5 is at most D, and any triple supplying residue 4 must also supply residue 3. Hence
\[
  4(U-J)\le U+8D,\quad
  U=3A-4B',\quad 2A\ge3B .
\]
These give \(19U\le8B'+12J\), and therefore
\[
                \tfrac32 B\le 84(B'-B)+12J.                    \tag{1}
\]
Here \(19(9B/2-4B')\le 8B'+12J\). This uses no size test on the other rows.

Let \(D_p=\sum_{j,k\text{ in }p}|y_j-y_k|\) with ordered pairs of copies. Since F(q) lies between q² and (q+1)², a failing copy in a two-copy row gives a log gap ≥1/200 between its two recipients for P sufficiently large. The two ordered pairs for each appearance of q pay for both copies even if both fail. Thus \(J\le200\sum_p D_p\).

Run along one parity chain, with widths B_i,B_{i+1} at consecutive high dates. Take all admissible steps of this parity, omitting an empty chain. Define
\[
                    V_i=\sum_{p,p'} |x_p-x_{p'}|.
\]
For a step, the unnormalized ordered-pair sum on the endpoint list is exactly \(64 V_{i+1}\). Cross terms from two distinct rows are at least \(|c_{p'}(8x_p+\eta_p)-c_p(8x_{p'}+\eta_{p'})|\) by the triangle inequality. Thus
\[
 \sum_p D_p\le 64(V_{i+1}-V_i)
      +16\Big(\sum_p x_p\Big)\sum_p |c_p-8|
      +16 B_{i+1}\sum_p\eta_p.                                  \tag{2}
\]
Diagonal indices may be included in the error bounds. With c_p≥8 we have \(\sum|c_p-8|=8(B_{i+1}-B_i)\). Let B_max be the maximum on the chain. Summing (2), using \(V_i\le2B_i\sum x_p\), the endpoint control by L_N and the telescoping of η, gives \(\sum_{i,p}D_p\ll B_{\max} L_N\). By (1) this bounds \(\sum_i B_i\ll B_{\max}(1+L_N)\). If the width varies by a bounded factor this proves the result for that chain.

To avoid any such extra hypothesis, choose a parity chain carrying at least half of L_1 at date 1, meaning either the high powers there or the quadratic powers there which feed all high powers at date 2. That chain's log mass at its first high date is at least L_1/2 and is nondecreasing. If L_N≤2L_1 then throughout it \(B_i\ge L_1/(8(8/5)\log P)\), whereas \(B_{\max}\le L_N/(4\log P)\). This proves the bound in this case. In general partition the interval into its nonempty logarithmic dyadic bands. Apply this case to the closed subinterval of dates in each band (a singleton or a short band costs a constant). The last heights of these intervals sum to at most 4L_N and the number of boundary steps is \(O(1+\log(1+L_N))\). This proves the theorem.

## 4. A necessary configuration for a wider slow family

Retain [P,P^{5/3}] throughout a family with L_N=o(N). On any subinterval whose last height is ≤ twice its initial height, use the same large parity chain as above. Write Z_i for the number of high rows with c_p=7 there. Then \(\sum_p |c_p-8|=8(B_{i+1}-B_i)+2Z_i\). In (2) the signed width increments cannot simply be pulled past a varying factor. Instead use the constant upper bound L_end on Σ x_p before this substitution. Summing and using (1) gives
\[
        \text{length}\ \ll 1+L_{\rm end}+
                   (\log P)\sum_i Z_i .
\]
This alone does not force a fixed positive fraction. But because (2) is unnormalized, the actual estimate is
\[
   \sum_i B_i\ll B_{\max}(1+L_{\rm end})+L_{\rm end}\sum_i Z_i.
\]
In particular there must be many deficit rows over the family, after summing over nonempty dyadic bands. Each such row has a source p, two intermediate copies q_1,q_2 with F(q_j) of count two, and a third q_3 with count three. In log units log P we have
\[
 x_p/\log P\le 13/12+o(1),\qquad
    1-o(1)\le\log q_j/\log P\le4/3+o(1)\ (j=1,2),\qquad
    3/2-o(1)\le\log q_3/\log P\le5/3 .
\]
Repeated intermediates are retained. The point is that a deficit is now a specific three-factor configuration, not the full changing-count loss of cp243. Width-free estimates for these deficits, prime packets and exceptional exponents are still missing. No global conclusion follows without such control.
