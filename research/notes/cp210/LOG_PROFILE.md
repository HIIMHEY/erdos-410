# A stationary limit that keeps the size of moving prime powers

The ordinary valuation profiles in [cp201](../cp201/SLOW.md) become identically zero on a subsequence with zero log slope. Here the sampling keeps a prime power with probability proportional to its contribution to the log size. It follows one actual supplier edge at a time with the full merged exponent at its recipient. This produces a nonempty limit even when no fixed prime is visible.

Fix one \(n>1\), \(a_t=\sigma^t(n)\), \(L_t=\log a_t\). Suppose \(T_j\to\infty\) with \(L_{T_j}/T_j\to0\). A prime power at time \(t\) has full exponent \(e=v_p(a_t)>0\), length \(d=e+1\), and mass \(x=e\log p\). Retain the scales
\[
 u=\frac{\log p}{\log L_t},\qquad v=\frac{\log d}{\log L_t},\qquad w=\frac{\log\log p}{\log L_t}
\]
for large \(t\), and use compact ranges \([0,\infty]\) for \(u\) and \([0,1]\) for \(v,w\) by clipping errors that tend uniformly to zero. Primes, lengths and finite-prime length valuations use their one-point compactifications. For each edge also retain the divisibility bits of its order \(h=\operatorname{ord}_{q}(p)\) at all fixed odd primes. A prime of the current state never divides its own packet, but can be supplied by other rows. The bits can be assigned arbitrarily on artificial edges described below.

## 1. The limit and its one-step inequalities

After extraction there is a shift-invariant law of these data at all integer offsets. Write \((u,v,w)\) and \((u',v',w')\) for consecutive observations in that law. The following are **unconditional**:
\[
 \begin{gathered}
 u+v\ge1,\qquad v+w\le1,\qquad
 w'\le v+w,\qquad u'\ge v,                                             \tag{1}\\
 v'\le v+(u-u')_+\quad\text{if }u<\infty,\;0<u'<\infty.                \tag{2}
 \end{gathered}
\]
Under **classical abc**, \(u'\ge 2v\) and \(v+v'\le1\) in the same law. In particular these bounds concern previously accumulated log size, not just fresh gain. They use no small-width assumption.

For example, if a limit is supported on \(0<u<\infty,\ v=F(u)\) for a strictly increasing function \(F\), then \(u'=u\) almost surely. Indeed \(u'>u\) in (2) would imply \(F(u')\le F(u)\). Stationarity then rules out a strict decrease as well, by applying a bounded strictly increasing test function to \(u',u\). The support must be in \(u\ge F(u)\) unconditionally, or \(u\ge2F(u)\) under abc. This allows arbitrary small prime factors of the lengths and only postulates a scale relation, rather than the fixed-factor bounds in cp209 (local archive). It localizes the surviving mechanism to changes smaller than a fixed power in the prime scales when such a graph relation holds. It does not rule out the relation at a smaller slope or prove that the actual orbit has it.

Unconditionally the time mean of the log-size **fraction** carried by \(p\ge L_t^{1/2-\epsilon}\) along the chosen prefixes has lower limit at least \(1/2\) for each \(\epsilon>0\). Under abc replace \(1/2-\epsilon\) by \(2/3-\epsilon\). If \(u<1/2\), (1) forces \(v>1/2\) and then \(u'>1/2\). The stronger inequality under abc gives the same implication with \(2/3\). Stationarity gives the stated half bounds, with room for the \(\epsilon\) margin when passing back through weak convergence. At the other end of the scale, \(v=0\) almost surely implies \(w'=w\) by (1) and stationarity.

## 2. Sampling with the exact log-size marginals

At a row \(p\) let \(g_p=\log(U_d(p)/p^e)\), and let \(P_t(p,q)=v_q(U_d(p))\log q/\log U_d(p)\). The sum of all row gains is \(g_t=L_{t+1}-L_t\). Multiplicativity gives the exact column identity
\[
           x_{t+1,q}=\sum_p(x_{t,p}+g_p)P_t(p,q).                      \tag{3}
\]
With probability \(1-g_t/L_{t+1}\) use the actual edge law \(P_t\); with the remaining probability independently draw the receiving prime from the law \(\sum_p g_p P_t(p,\cdot)/g_t\). Starting from \(\pi_0(p)=x_{0,p}/L_0\), this stochastic process has marginal \(\pi_t(p)=x_{t,p}/L_t\) at every time by (3). The second choice is only a bookkeeping device for added log size. Its probability tends to zero because \(g_t\le\log(1+L_t)\) and \(L_t\to\infty\). Both choices retain the recipient's actual exponent. No splitting of its later continuation is inferred from the identity.

At a uniform date before \(T_j\) view the path at all integer offsets, padding dates before zero. The local state space specified above is a countable product of compact metric spaces, so the laws have a weak subsequential limit. Shift changes a uniform time window in only its two boundary atoms. In every fixed window artificial edges have probability tending to zero. A fixed prime occurs in the integer on a proportion tending to zero, because each such term earns at least \(\log(1+1/p)\). In particular the sampled prime tends to infinity in probability and the ordinary valuation law can be zero even though the present law has unit mass. The parity observation in [cp201 §1](../cp201/SLOW.md) gives odd squares throughout every fixed window with probability tending to one. Also \(L_{t+1}/L_t\to1\) uniformly for large \(t\), so both ends of an edge can use \(L=L_t\) when comparing scales with a fixed margin.

## 3. Bounds on scales in the limit

For any constants \(A,B\ge0\) with \(A+B<1\), primes \(p\le L^A\) with \(d\le L^B\) together carry \(O(L^{A+B}\log L)=o(L)\). This proves the first inequality in (1) by a countable union of rectangles. The next two follow from \(e\log p\le L\) and \(\log q\le\log U_d(p)\le d\log p\) on actual edges. For the fourth, as \(d\to\infty\) the log mass at orders \(h<d^{1-\delta}\) is \(o(d\log p)\), uniformly in \(p\), for each fixed \(\delta>0\). Use \(\sum_{h\mid d,\ h<d^{1-\delta}}\varphi(h)\le\tau(d)d^{1-\delta}\) in the order decomposition below. Then \(q\ge h\). At limiting \(v=0\) the bound is automatic. Under abc use cp208 §3 (local archive) for \(q\ge d^{2-\delta}\) with probability tending to one as \(d\to\infty\), and then let \(\delta\) decrease.

For the conditional sum restriction \(v+v'\le1\), restrict the source to \(d\ge L^b\), with a fixed \(b>0\). There are \(O(L^{1-b})\) such rows. Classical abc on \(1+(p^d-1)=p^d\) makes the log share of all repeated-prime receipts from these rows \(o(1)\), uniformly and after weighting by row heights, as in cp208. The rest contribute at most one copy per source to each recipient. At a recipient with exponent at least \(L^{1-b+\delta}\), their total is therefore at most an \(O(L^{-\delta})\) fraction of its full exponent. This gives negligible path mass through the two tested ranges. Let \(b,\delta\) range over rational margins. At limiting \(v=0\) the sum bound is automatic. This argument uses the actual combined number of copies at the next date and does not require their factorization to be squarefree.

To prove (2), the key is the following **unconditional local bound**. Consider all source primes \(p\le X\) with full length \(d_p\le D\), for \(\log X,\log D\le B\log q\) with \(B\ge1\), and fix an odd receiver \(q\). Then
\[
  \sum_{p\le X,\ d_p\le D} v_q(U_{d_p}(p))
       \ll_B D\tau(q-1)(1+X/q).                                     \tag{4}
\]
The input set can be arbitrary. At order one, the only contributions come from \(p\equiv1\pmod q\) and are at most \(B\) each. For order \(h>1\) dividing \(q-1\) with \(h\le D\), the lifting term \(v_q(d_p)\) likewise pays \(O_B(h(1+X/q))\). For the intrinsic term \(v_q(p^h-1)\), there are \(h\) roots modulo each \(q^r\), so the first \(\lceil2B\rceil+1\) layers have this same combined bound. At every higher layer the products of two distinct or repeated prime inputs are below \(q^r\) and still roots, giving \(O(\sqrt h)\) inputs at that layer by unique factorization. Above \(O_B(\sqrt h)\) layers there is at most one input. This follows by taking products \(p_1^i p_2^j\) at two distinct bases with \(i+j\le\lfloor r/(B+1)\rfloor\), as in cp209 §2 (local archive). The intermediate layers cost \(O_B(h)\). The last input has intrinsic valuation at most \(h\log X/\log q\le Bh\) by its integer size. Thus the sum for that order is \(O_B(h(1+X/q))\). There are at most \(\tau(q-1)\) orders, and \(p=q\) contributes zero. This proves (4) with all copies, no conjectural estimate on high valuations and no condition on the prime factors of the source length.

Take \(X=L^A,D=L^B\) with fixed exponents, and restrict \(q\) to \(L^b\le q\le L^M\) for fixed \(0<b<M<\infty\). Then \(\tau(q-1)=L^{o(1)}\) uniformly, and (4) bounds the incoming copies from that rectangle by \(L^{B+(A-\log q/\log L)_++o(1)}\). Where the full recipient exponent is larger by a fixed power of \(L\), the portion from the rectangle is uniformly negligible. Summing over those columns in (3), or over only genuine moves in §2, gives negligible total path probability. Every strict violation of (2) with the indicated finite endpoints is covered by rational rectangles and a fixed positive margin, so it has zero probability in the limit.

## 4. The conditional law of small prime factors of the order

The word conditional here refers only to conditioning in probability. This section is **unconditional number theory**. For any fixed finite set \(S\) of odd primes write \(A_S(d)=\{\ell\in S:\ell\mid d\}\) and \(J_S(h)=\{\ell\in S:\ell\mid h\}\). In the path law, conditional on the present length and its valuations at \(S\), the outgoing order bits have the following distribution. Draw independent bits at \(\ell\in S\) with probabilities \(1-\ell^{-v_\ell(d)}\); call the law of their set \(\nu_d\). Then the law of \(J_S(h)\) is
\[
                  \frac{d\nu_d-\delta_\varnothing}{d-1}                \tag{5}
\]
if \(d\) is finite, and \(\nu_d\) if it is infinite. Here \(\delta_\varnothing\) is unit mass on the empty set, and \(\ell^{-\infty}=0\). Moreover,
\[
                      J_S(h)\cap A_S(d')=\varnothing\quad\text{a.s.}    \tag{6}
\]
All the bits refer to complete prime powers, including those with several suppliers.

For an actual odd-square source the order distribution is within \(O(1/\log p)\) in total variation of \(\varphi(h)/(d-1)\) on \(h>1\) dividing \(d\). Here is a uniform error check. The cyclotomic factor has log size \(\varphi(h)\log p+O(1)\) by the Möbius formula and the convergence of \(\sum_{k\ge1}|\log(1-2^{-k})|\). Any prime factor whose true order differs from the cyclotomic index divides the index and contributes at most one copy at that index, by odd lifting and Möbius inversion. This costs at most \(\log h\) per index. Reassign those copies to their true orders before summing. Since \(\tau(d)(1+\log d)=O(d)\) and \(\log U_d(p)=(d-1)\log p+O(1)\), the claimed error follows. This includes any true order-one primes, all of whose valuations arise from the length. The distribution \(\varphi(h)/d\) is the order of a uniform element of the cyclic group of order \(d\). The primary factors in that group are independent. Removing the identity element gives exactly (5). The sampled base tends to infinity, so the uniform total variation error disappears. Formula (5) extends continuously to the compactified lengths and their valuations used here. This also proves the conditional law when a fixed amount of the path's past is included in the conditioning.

For (6), if \(\ell\mid h\) then \(q\equiv1\pmod\ell\). If also \(\ell\mid d'\), the actual packet at \(q\) is divisible by \(\ell\), forcing it into \(a_{t+2}\). This has vanishing frequency on the slow endpoints. Use the probability bound for the uniform origin and the clopen bit tests in the limit.

## 5. A positive exponential rate for concentrated length families

Let \(\mathcal F\) be a nonempty family of nonempty subsets of \(S\) that intersect pairwise. Write \(B_t\) for the fraction of the entire log size of \(a_t\) carried by powers with \(A_S(d)\in\mathcal F\), and put
\[
                 c_{\mathcal F}=\min_{A\in\mathcal F}\prod_{\ell\in A}(1-1/\ell)>0.
\]
Along **any** zero-slope subsequence one has
\[
                              \limsup\frac1{T_j}\sum_{t<T_j}B_t
                                          \le \frac1{1+c_{\mathcal F}}.          \tag{7}
\]
Thus if the ordinary lower time mean of \(B_t\) is larger than this threshold, that fixed seed has \(\liminf a_t^{1/t}>1\), unconditionally. For example, a seed would have exponential lower growth if lengths divisible by a fixed odd \(\ell\) carried strictly more than \(\ell/(2\ell-1)\) of the log size on average in this lower-mean sense. Exponents and widths in the complementary fraction are unrestricted. Neither finite width nor membership in a finite alphabet is assumed in (7).

Indeed in every limiting law \(\Pr(A_S(d)\in\mathcal F)=\mathbb E B_t\), with the expectation along the subsequence used to obtain the law. Given such a source, the chance its order contains its whole set \(A_S(d)\) is at least \(c_{\mathcal F}\) by (5). This event precludes any receiving pattern in \(\mathcal F\) by (6). Stationarity gives \(c_{\mathcal F}\beta+\beta\le1\) for its occupation \(\beta\). Extract along a subsequence approaching the upper mean to get (7). For an arbitrary family \(\mathcal B\) the same argument gives the stronger coupling inequality
\[
      \Pr(A_S(d)\in\mathcal B)
       +\Pr(J_S(h)\text{ intersects every member of }\mathcal B)\le1.            \tag{8}
\]
The proof of (7) only requires the dichotomy forced by failure of exponential growth, rather than a universality claim about fast orbits.

## 6. An averaged gain bound that also applies at positive log slope

For each fixed finite set \(S\) of odd primes and one fixed seed, let \(\beta_{\ell,T}\) be the time mean of the log-size fraction with \(\ell\mid d\). Then unconditionally
\[
 \frac{L_T-L_0}{T}\ \ge\
   \sum_{\ell\in S}\log(1+1/\ell)\left[(2-\ell^{-1})\beta_{\ell,T}-1\right]_+ -o(1).     \tag{9}
\]
Consequently, if on a proposed bounded-log-slope subsequence \(\beta_{\ell,T}\) stays above \(1/2+\epsilon\) for each member of a fixed prime set with divergent reciprocal sum, that subsequence is impossible. The time mean lower bounds here are on the same subsequence, one fixed \(\ell\) at a time.

To see why the argument works away from zero slope, use the more precise error \(O(\tau(d)(1+\log d)/((d-1)\log p))\) in §4 for the **odd-prime bits** of the order. At an even length with odd base the binary prime contributes at cyclotomic index \(2\) and at some powers of two, by binary lifting. All these indices have the same empty odd-prime bit set as its actual order modulo 2. Thus the error from reassigning the binary contribution is zero for the quantities used here. The argument at odd receiving primes and at a binary source is unchanged. The error tends uniformly to zero outside any sufficiently large finite box of \((p,d)\). The mass in a fixed finite box at date \(t\) is \(O(1/L_t)\). Consequently the order law gives \(\Pr(\ell\in J_S(h))\ge(1-1/\ell)\beta_{\ell,T}-o(1)\), with a uniform time origin and the exact sampling of §2. Artificial edges have vanishing probability, and the receiving length has \(\ell\)-occupation \(\beta_{\ell,T}+O(1/T)\). Their intersection has probability at least the positive part in (9) up to error. It forces \(\ell\mid a_{t+2}\) on an actual edge. Finally each occupied \(\ell\) earns at least \(\log(1+1/\ell)\), the gain is additive over primes, and the occupancy shift costs \(O_S(1/T)\). Sum over fixed \(S\) to obtain (9). To contradict a bounded slope, take the asymptotic upper bound first for each fixed \(S\), then enlarge \(S\) inside the proposed divergent prime set.

## 7. Boundaries and checks against earlier work

The order law uses the same numerical totient weights as cp184 §5 (local archive), but it follows all log size on a zero-slope sequence and records the *joint* clock condition at the next row. The cp093 finite pattern (local archive) has alternating clocks 3 and 5 along every edge, so it passes the small-prime order test. Its leading size assignments also satisfy (1)–(2), with \(u=\infty,v=0,w=1\). It already shows why a proof cannot treat pairwise-intersecting and coprime clock classes in the same way. The present result strengthens the intersecting case from finite alphabets to a log-size fraction and gives a seedwise exponential implication. It does not add exact polynomial identities to the coprime symbolic pattern.

As a separate check, a size law with \(u=1,v=w=0\) and clocks alternating between 3 and 5 also satisfies the displayed constraints, taking the outgoing order equal to the source clock. A limit with a common small-prime factor in most of the length mass is excluded by (7). A limit with unbounded rough lengths has all the finite sets \(A_S\) empty. These abstract laws are compatible with the written necessary conditions. Their realization by a single growing integer orbit is unresolved. [Leka's example](../cp157/POSITIVE_DIRECTION.md#4-an-odd-square-can-keep-the-same-support-count) has two successive clocks 3 on every row, but the third term does contain 3, exactly as (6) predicts before the small primes are removed. The changing-seed constructions in [cp157](../cp157/POSITIVE_DIRECTION.md) and cp209 (local archive) have no time-stationary interpretation with the required fixed seed.
