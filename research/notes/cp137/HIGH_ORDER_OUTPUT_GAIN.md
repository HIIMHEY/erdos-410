# Paying for every new gain on the large-order output of a heavy low block

Solver work, 8 December 2026. The notation, actual factor weights and original target are those of cp136. All bounds use the complete divisor sum and full merged receiver exponents. This is a one-transition gain theorem with a chronological first-return consequence. Erdős #410 remains open.

## 1. Whole receiving gains have a uniform small tail

Fix \(0<\beta<\alpha<1\), and take \(H\ge3\). On one actual transition \(a\mapsto a'=\sigma(a)\), a prime \(p\) with full clock \(h=1+v_p(a)\) is eligible when \(h\ge H\) and \(p\le h^\beta\). Let \(\mathcal Q\) be the union over such rows of all primes \(q\mid R_h(p)=\sigma(p^{h-1})\) with \(\operatorname{ord}_q(p)\ge h^\alpha\). The order is defined since \(p\nmid R_h(p)\). Define the whole gain at \(q^{f_q}\Vert a'\) by \(g_q=\log(\sigma(q^{f_q})/q^{f_q})\). For each \(0<\gamma<\alpha-\beta\), one has the uniform per-date bound
\[
                 \sum_{q\in\mathcal Q}g_q\ll_{\alpha,\beta,\gamma}H^{-\gamma}.       \tag{1}
\]
The full gain can be charged even when a selected supplying row sent only one copy and other suppliers sent almost all of the receiving exponent.

**Proof.** For each contributing order \(d\), we have \(d\mid h\) and \(q=1+kd\) with distinct positive integers \(k\). The number \(N_d\) of such primes dividing one packet is at most \(D/\log 2\), where \(D=\log R_h(p)\le h\log p\). This holds with all repeated factors present. The sum of \(1/(q-1)\) for this one order is at most \(d^{-1}(1+\log N_d)\) for \(N_d>0\), since the \(i\)-th smallest \(k\) is at least \(i\) and the harmonic sum is at most \(1+\log N_d\). Empty orders contribute zero. In the eligible range \(p\le h^\beta\), one has \(1+\log N_d\ll_\beta 1+\log h\). Thus for each eligible row the total reciprocal weight is
\[
 \ll_\beta (1+\log h)\sum_{\substack{d\mid h\\ d\ge h^\alpha}}\frac1d
 \ll_{\alpha,\beta,\epsilon}(1+\log h)h^{-\alpha+\epsilon}.                         \tag{2}
\]
The divisor bound \(\tau(h)\ll_\epsilon h^\epsilon\) used here follows by bounding each factor \(a+1\) by \(\ell^{\epsilon a}\) for large prime factors \(\ell^a\Vert h\). For each of the finitely many smaller \(\ell\), the ratio \((a+1)/\ell^{\epsilon a}\) is uniformly bounded in \(a\).

Choose \(\epsilon>0\) so that \(\gamma+\beta<k_0=\alpha-2\epsilon\), and absorb \(1+\log h\) into \(h^\epsilon\). For \(p\le H^\beta\), overcounting prime sources by integers costs \(O(H^{\beta-k_0})\). For \(p>H^\beta\), each eligible \(h\ge p^{1/\beta}\); the integer sum of \(p^{-k_0/\beta}\) is \(O_{\beta,k_0}(H^{\beta-k_0})\), since \(k_0>\beta\). Add the row bounds. The true gain at any actual receiving prime satisfies \(0<g_q\le1/(q-1)\) irrespective of the full exponent. The sum of these envelope weights over the union is at most the sum over the contributing rows. This proves (1). This last overcount only bounds the analytic majorant. Each actual gain is marked once at its date.

## 2. The same marks intercept nearly all immediate old stock from the heavy rows

For each eligible row separately, the outgoing packet log share sent to \(\mathcal Q\) is at least \(1-\varepsilon(H)\), where \(\varepsilon(H)\to0\) depends on the fixed \(\alpha\) and can be taken of size
\[
 O_\alpha\left((2+\log\log H)^C
            \exp[-c_\alpha\log H/(2+\log\log H)]\right).
\]
Indeed the mass omitted from this one row is bounded by the total clock mass \(\log h\) plus \(\log(p+1)\sum_{d\mid h,\ d<h^\alpha}\varphi(d)\), by the cp135 exact order split. In its gcd moment use \(G>h^{1-\alpha}\). Divide by \(D\ge(h-1)\log p\), and use monotonicity of the indicated upper bound eventually in \(h\ge H\), as in cp135. The prime 2 falls in the small-order sector at large clocks. This proof needs neither a p-adic logarithm bound nor a typical-prime distribution. The strengthened cp136 cutoff serves a different role when a label above the entire birth band is needed.

For a subband of cp136 with \(p<Y_j\) and a full low stock above its cap, the clock is at least \(P_j^{1/2}\) for all sufficiently large \(j\). Also \(Y_j\le(P_j^{1/2})^\beta\) eventually. Thus any such saturated low row is eligible at \(H_j=P_j^{1/2}\), with the same fixed \(\alpha,\beta,\gamma\). At any date the complete new gains of high rows reached from these low blocks at their large-order edges are bounded by the right side of (1). Across all dates up to \(U\) and such bands this costs \(O(U\sum_{j\ge J}P_j^{-\gamma/2})\). A gain marked by several bands is marked just once; using a sum of upper bounds is allowed. On each tagged path the original old mass remains old mass. Capturing it is a distinct operation and still requires its own budget. In particular a small total of genuinely new gain at the marks does not bound their total incoming log stock.

### Full incoming dilution can be arbitrarily severe at all destinations at once

For any \(h\ge3\) and \(m\ge1\), write \(M=2^h-1\). Choose an odd prime \(r>M\) congruent to \(-1\) modulo \(M^m\), by Dirichlet's theorem. Start from the actual integer \(a_0=2^{h-1}r\). Then \(\sigma(a_0)=M(r+1)\), so at every \(q\mid M\) the binary packet supplies at most \(1/(m+1)\) of the full incoming exponent. For arbitrarily large \(h\), the binary row is eligible and nearly all of its output lies at the selected large orders, while every such individual incoming fraction can be arbitrarily small. This refutes a local inference from a large outgoing share to a large incoming share of the same source. The target gain theorem (1) uses the union of occupied receiver labels and needs no such inference. This family changes the seed and pays for its other old stock in the input. [Dirichlet's 1837 paper, English translation](https://arxiv.org/abs/0808.1408)

## 3. A chronological source-band return charge

Fix a dyadic band \(B=[R,2R)\) with \(R\ge2\). On an actual finite orbit through \(U\), launch a full root tag of size \(\ell_i=v_p(a_t)\log p\) at every occupied row \(i=(t,p)\) in the band with \(t<T\le U\). Follow that tag to its **first subsequent band visit**, or to the horizon. This new trial is uncut outside the band, in particular allowing intervening primes below the original S9-C50 cutoff. At a terminal band row \(v\) let \(m_{iv}\) be the arriving tag mass recorded at that first visit, and let \(X_v>0\) be its complete stock. Then
\[
                      \sum_i m_{iv}\le X_v                                 \tag{3}
\]
at every dated band row, even though the original root tags at different dates can overlap as full stock.

One proof advances all live tags concurrently. Before new launches at a date the entire live stock is at most the actual stock per row by induction, since each exact outgoing edge transports its true share and log gain is nonnegative. On a band row, stop the incoming tags first. Insert at most the full original stock in the new tag, doing nothing when the row has no launch. Outside the band keep the arriving tags unchanged. Thus the same pointwise comparison remains true. The mass observed at a terminal consists of every old tag that first returns there and is recorded once. Equivalently, in a single actual reverse ancestry trace from \(v\), the nearest earlier band observation is unique, which gives the same bound with the intervening survival factors. Dropping the first-visit restriction already fails on \(2\to3\to4\), with band \([2,4)\). Carrying both earlier full tags to the third state would charge \(\log 2+\log 3>\log 4\) to one receiver.

Choose any set of paid band rows \(M_B\) and put \(s_i=\sum_{v\in M_B}m_{iv}/X_v\). For a full row at a prime \(p\) in \(B\), \(g_i\le1/(p-1)\le2/R\). At a full receiving row with prime \(q\) in \(B\), \(g_v\ge\log(1+1/q)\ge1/(q+1)>1/(2R+1)\). Hence \(g_i\le5g_v\). Summing (3) yields
\[
 \sum_i g_i s_i \le 5\sum_{v\in M_B}g_v,\qquad
 \sum_{i:s_i\ge\delta}g_i \le (5/\delta)\sum_{v\in M_B}g_v \quad(\delta>0).       \tag{4}
\]
There is no demand that \(s_i\) itself be a probability. It is a sum of fractions of dated receiving stocks. The proof pays a single shared capacity on every date.

Use as the marks the post-dispatch rows from Section 1 for a fixed \(H\). Across all dyadic bands disjointly, their complete gain by \(U\le cT\) is \(O(T H^{-\gamma})\). The charge also applies with \(H_j\) chosen locally for the original large source profile and the same band for all origins and terminals in (3). For all high roots whose score is at least a fixed \(\delta\), the original residual loses at most this priced class of gain, whether the original cut trial succeeded or failed. This use requires no division by root exponent and tolerates arbitrary delays within \(U\). One may further restrict counted terminal paths to those whose prefix projected to a prescribed unsuccessful original history, which only decreases their mass. Thus the cp132 replacement inequality can coexist with these additional charges. The result supplies no lower bound on the score for an arbitrary originally bad root.

### Common marks across different source bands, including upward endpoints

Fix a common dated mark set \(M\) and a factor \(K\ge2\). For each source dyad \([R,2R)\), stop at the first subsequent band visit or the first arrival at any row \(v\in M\) with label \(q\le K R\), whichever occurs first. Count only marked terminals. A tag at an out-of-band mark stops without being replaced there. Within the source band the old tag stops before any new launch. The same live-stock proof of (3) applies to all terminals, including those outside the band, separately for the roots from any one source band. Let \(s_i\) sum the counted arriving fractions for that root as above.

Different source bands need not have disjoint marked terminals. At a fixed \(v\in M\), the contribution to \(\sum_i g_i s_i\) from band \(R\) is at most \(2/R\) by (3). Only dyads \(R\ge q/K\) are eligible. Their geometric sum is at most \(4K/q\), which is at most \(6K g_v\) since \(q\ge2\) and \(g_v\ge1/(q+1)\). This combines every band using the **same** terminal stock. It gives
\[
 \sum_i g_i s_i\le6K\sum_{v\in M}g_v,\qquad
 \sum_{i:s_i\ge\delta}g_i\le(6K/\delta)\sum_{v\in M}g_v.                    \tag{5}
\]
For the marks from (1) one may take \(K=\max(2,H^{\gamma/2})\), leaving the original-scale gain charge \(O_\delta(T H^{-\gamma/2})\) for \(U\le cT\). This includes a polynomial upward rank allowance, all lower labels, and arbitrary time delays up to the shared horizon. The origin need not be in the same band as the paid terminal. If the sparse profile uses \(H_j=P_j^{1/2}\) and its own \(K_j=\max(2,H_j^{\gamma/2})\), use the same geometric sum within each original sparse band, then add the bounds \(O_\delta(T H_j^{-\gamma/2})\). All live and terminal tests are fixed for the corresponding group of roots.

This stopping law is applied after fixing the marks at actual dated rows. A selected upward hit may occur after an oversize low stop, but its distance and receiving mass still matter. In particular a very large recipient can fall beyond the rank allowance, and even an admitted recipient can have so much stock that the original root contributes a negligible fraction. Neither the nearly-complete outgoing escape nor the aggregate gain bound controls these two quantities in the required combinations.

### A source-size-dependent power allowance

An alternative form of the support bound permits \(0<\theta<(\alpha-\beta)/(1+\alpha)\). At one order \(d\), summing \(q^\theta/(q-1)\) over the supported primes gives at most \(C_\theta d^{\theta-1}N_d^\theta\). Indeed \(q\le2kd\) and \(\sum_{i=1}^{N_d}i^{\theta-1}\le C_\theta N_d^\theta\). By \(N_d\le h\log p/\log2\), (2) and the same source enumeration, this yields
\[
 \sum_{q\in\mathcal Q}q^\theta g_q
 \ll_{\alpha,\beta,\theta,\gamma} H^{-\gamma}
 \qquad\text{if }0<\gamma<\alpha-\beta-(1+\alpha)\theta.                      \tag{6}
\]
For the second step here apply the divisor bound directly to
\(\sum_{d\mid h,\ d\ge h^\alpha} d^{\theta-1}\), then absorb the fixed log power before summing over \(p\). This is a bound on actual whole gains with an extra rank factor.

Use marked terminals with \(q\le K R^{1/(1-\theta)}\) in the same stopping law, \(K\ge2\). At a common terminal \(q\), the origins now have \(R\ge(q/K)^{1-\theta}\). The geometric sum of \(2/R\) is at most \(4K^{1-\theta}/q^{1-\theta}\le6K^{1-\theta}q^\theta g_v\). Equations (5)–(6) therefore bound the qualifying origin gain by \(O_\delta(T K^{1-\theta}H^{-\gamma})\). At fixed \(K\) this permits recipients up to a power of the original band scale, with a power approaching two when the fixed parameters approach \(\alpha=1,\beta=0,\theta=1/2\) strictly within their admissible ranges. Arbitrarily large rank jumps and the normalized-density requirement are still outside this argument. The finite replay tests the linear rank allowance of (5).

## 4. What would change the strategy

The known stock and fresh-gain distinction now has a precise new instance. High-clock low rows have outgoing edges carrying almost all their logarithmic mass, and every new gain at the receiving labels of those edges is affordable, with no incoming dominance requirement. A chain of later high moves can leave these marked rows and still return old mass through a small prime. The chronological result pays the origins only when sufficient normalized first return to their own dyadic band actually lands on a paid row.

A positive estimate on the score for every relevant originally bad root would bound their total mean and point toward disproof. No such estimate is proved. The cheapest actual-path test is to compare first-band return distributions with their paid-terminal subset, then enlarge to the stated rank allowance, especially after an oversize low hit. A sector in which all appreciable delayed first returns go instead to unmarked columns needs a different arithmetic explanation. An estimate of all late first-return densities or a new lower-growth mechanism is still required for the original target.

Previous closest input is cp102 ORDER_AND_GAIN.md, which prices an attributed part of deep target gains from large-order sources in terms of the whole current log height, using Stewart. Here the eligibility is set by a heavy **source** clock, including small bases. The harmonic count pays the complete new gain over its receiver support even at full exponent one. The cp119 transfer bounds instead concern proportional charging at deep receivers. The cp135 degree split and the original cut criterion and stopping framework remain dependencies. No outside novelty is asserted.

## 5. Individual incoming blocks can share the same proof without sharing a budget

The proof of (6) actually bounds the incidence sum \(\sum_{(z,v)}q^\theta g_v\), over all marked large-order edges \(z\to v\), with a destination having as many charges as actual selected suppliers. The proof first sums separately over those suppliers and only then passes to the union of their labels. This stronger form allows a finer choice of terminal stock.

For one origin band, stop a tag if it uses a selected large-order edge whose recipient label obeys \(q\le K R^{1/(1-\theta)}\), or if it first re-enters its band. At a selected edge \(z\to v\) use capacity \(X_{zv}=v_q(R_{h_z}(p_z))\log q\), the incoming log mass on that actual edge. At an outside-band recipient, a tag arriving along an unselected edge continues. It follows the full-exponent dispatch on the next update. Marked parts are removed only after computing their share from the full packet. No exponent is trimmed.

In any source band, the sum of the old tags present at the sender \(z\) is at most \(\ell_z\), by the simultaneous live-stock argument with a smaller continuing kernel. The terminal mass summed over these source-band roots on \(z\to v\) is thus at most \(\ell_z X_{zv}/D_z\le X_{zv}\). Define the score as the sum of arriving masses divided by their actual incident capacities. Summing the same geometric majorant over source bands bounds \(\sum_i g_i s_i\) by \(6K^{1-\theta}\sum_{(z,v)}q^\theta g_v\). Each incident capacity counts only its own incoming copies, and the analytic gain bound pays the full possible multiplicity of charges to the same receiving prime. This avoids losing the score merely because unselected suppliers make the full receiver large.

For a sparse band \(j\), choose \(H_j=P_j^{1/2}\) and \(0<\kappa<\gamma/2\), and use a fixed \(K\ge2\). At an oversize low source row \(z\) still reached by the original tag, let \(N_B(z)\) be the number of selected outgoing edges admitted by the rank requirement for its origin dyad \(B\). A surviving tag of mass \(m\) contributes \(m/D_z\) to the score on each such edge, because the edge valuation appears both in its probability and in its normalization. In particular, at a row satisfying
\[
                        N_B(z)\ \ge\ P_j^{-\kappa}D_z/u_j,                   \tag{7}
\]
the total score from that dispatch is at least \(m P_j^{-\kappa}/u_j\). Test the first such surviving oversize low row following the originally unsuccessful stop, allowing the stop itself. Define \(z_i^{\rm wide}\) as the mass of original tag histories reaching this test by the extended horizon, with another available dispatch. The event selects disjoint histories at the first test. Any such history has had no earlier terminal event in the band trial. The score bound gives \(s_i\ge P_j^{-\kappa}z_i^{\rm wide}/u_j\). The old trial stays unchanged and the new score uses the extension of the same original tag.

Whenever \(z_i^{\rm wide}\ge L_j/64\), the score is at least \(P_j^{-\kappa}/(64v_j^{1+\rho})\). The sum of gains of all such original roots is at most \(O(T v_j^{1+\rho}P_j^{\kappa-\gamma/2})\) in band \(j\), with the extended horizon at most a fixed multiple of \(T\). This sums with a vanishing tail. Accordingly these original losses can be removed using the cp132 residual subtraction. The proof allows every originating exponent and all full intermediate exponents. There is no proof that (7) holds typically. A low packet concentrated in a few enormous prime factors can miss both the rank and the width requirement. The result uses a separate incidence budget and gives no general price on that concentrated sector.
