# Cp243. Separation of prime counts and logarithmic mass

Solo paper theorem, pending independent review. This is a restriction on one proposed way of staying in a band. It allows unbounded width, counts different rows separately, and requires no abc. The key comparison samples prime labels by count and looks at **both** possible time directions. It yields a conclusion about concentration of the logarithmic mass.

## 1. Precise assumptions

Consider actual intervals of $N$ steps from integers greater than one with $N\to\infty$ and $L_N=o(N)$. The initial value can change between intervals. At a date let $A_t$ count labels of exponent two, $B_t$ labels of exponent four, and put
\[
 W_t=A_t+\tfrac32 B_t+\tfrac12\sum_{e_i\notin\{2,4\}}e_i .
\]
Thus $3\Omega(a_t)/8\le W_t\le\Omega(a_t)/2$. Call an update good if $t-1,t,t+1,t+2$ are in the interval and all four dates are coprime to 30 with all exponents two or four. Assume

1. All but $o(N)$ updates are good and $\sum_{\rm bad}(\log(W_t/W_{t+1}))_+=o(N)$.
2. On good updates the time mean of the number of rows with prime output divided by $W_t$ tends to zero. A prime output means $U_e(p)$ itself is prime.
3. The time mean on good updates of the fraction of output copies with $|\log q-(e_i/n_i)\log p_i|\ge 1/200$ tends to zero, in the notation of [SPREAD](SPREAD.md).

In (1) the logarithmic drop condition follows for bounded source exponents on all dates, as every source supplies at least one copy. More generally it suffices that the sum of $\log(2+\max_i e_i)$ over bad steps be $o(N)$. The roughness clause by itself costs $o(N)$ by the fixed Euler factors. Assumption (3) follows in particular from $\sum C_t=o(N)$ in SPREAD. These hypotheses are not consequences of zero slope asserted here.

**Conclusion.** For every fixed $\eta>0$,
\[
 \frac1N\sum_{t<N}
  \frac{\#\{p\mid a_t:\log p\ge\eta L_t/W_t\}}{W_t}\longrightarrow0.       \tag{1}
\]
Thus at typical dates a vanishing fraction of the prime labels carries a fraction tending to one of all the log size. In detail there are $\eta=\eta_N\downarrow0$ along the sequence of intervals such that the fraction of labels above the indicated threshold tends to zero in probability, while the complementary log mass fraction is at most $(8/3)\eta_N$ on good dates. This follows by a slow diagonal choice, Markov's inequality, and $2A_t+4B_t\le(8/3)W_t$. On good dates the fraction of labels and the count divided by $W_t$ are comparable. In particular $W_t\to\infty$ in probability.

## 2. The only possible typical counts

At a good update use $A,B$ for the source counts and $A',B'$ for the target counts. Every quadratic row sends only to quartic labels and every quartic sends only to quadratic labels. Indeed the output primes are one modulo the source index three or five and that same index at the recipient would force a forbidden small prime at the next date. Every quartic input is one modulo three by its own incoming row, and each quadratic recipient is two modulo three. Thus a quartic has odd $n_i$, since $U_4(p)\equiv2\bmod3$. These restrictions use both outside dates, as in [cp063](../cp063/clean-bands.md).

Let $V_2,V_4$ count prime packets by source type. Let $U$ count quadratic rows with $n_i=2$, and $E_j=\sum_{i:e_i=j}(n_i-3)_+$ for $j=2,4$. Let $F$ count copies failing the size test in assumption (3). Each quartic target takes at most one nonfailing copy from those $U$ rows by the nearby quadratic count of [CAPACITY §2](CAPACITY.md). Hence $2U\le B'+F$. Exact counting gives
\[
  4B'=3A-U-2V_2+E_2,\qquad 2A'=3B-2V_4+E_4 ,
\]
and therefore
\[
 W'-W=(B'-2U)/6+ E_2/3+E_4/2-2V_2/3-V_4 .                          \tag{2}
\]
The ratio $W'/W$ is bounded below by an absolute positive constant from the nonempty rows. Thus on good dates the negative logarithmic jump is bounded by a constant times $(V_2+V_4)/W+F/W'$ by (2) and $\log u\le u-1$. Its mean tends to zero. Incorporate the bad-date hypothesis. The sum of signed log jumps is $O(\log(2+L_N))$ by the endpoint bounds. Consequently the mean **absolute** log jump tends to zero, and $W'/W\to1$ in probability.

From now on take a uniform time in the interval, omitting boundary terms of vanishing probability. All errors denoted $o_P(W)$ mean the ratio to $W$ tends to zero in probability. By (2), with $B'-2U\ge-F$,
\[
              E_2+E_4=o_P(W),\qquad 2U=B'+o_P(W).
\]
In particular the copies of rows with $n_i>3$ have total count $o_P(W)$ because $n\le4(n-3)$ for $n\ge4$. The same applies to prime packets and to failed size tests. A quartic target has exactly one nonfailing copy from a quadratic of count two and three nonfailing copies from quadratics of count three, except at $o_P(W)$ targets. Indeed the former copies occupy distinct targets, all but $o_P(W)$ of the $B'$ available positions. Every unspecified or failing copy can spoil at most one more target. Almost all quartic sources send three copies. These conclusions control bounded functions averaged with the appropriate weights, since $W'/W\to1$ in probability. They do not yet say how much log mass the exceptional rows carry.

## 3. A stationary comparison on the real line

At a date write
\[
       v_t(p)=\log\!\left(\frac{W_t\log p}{L_t}\right).
\]
Average over the $N$ source dates the measures placing mass $1/W_t$ at each quadratic $v_t(p)$, respectively $3/(2W_t)$ at each quartic $v_t(p)$. Each measure has mass at most one. Work on the compactified real line with both ends added. Pass to any joint weak limit and denote its restrictions to the open real line by $\mu_A,\mu_B$. Using the next dates instead changes the averages of bounded tests by $O(1/N)$. For a nonfailing copy with $n_i=2,3$ on the retained rows, the ratio between its output and input **logarithms** is $e_i/n_i+o_P(1)$, uniformly for these copies. Indeed every fixed prime cutoff is avoided with probability tending to one by the Euler cost. Also $L_{t+1}/L_t\to1$ in probability by strict growth and $g_t\le\log(1+L_t)$. With the analogous assertion for $W$ this gives translations by $\log(e_i/n_i)$ in the variable $v$.

Write $T_c$ for translation of a measure by $c$. The quartic sources send three copies each carrying half the count weight of a quadratic receiver. This gives the first equality below. For the reverse reading assign one half of a quadratic source's weight per copy if it sent two, and one third if it sent three. At a typical quartic target the two types contribute $1/2$ and $1$ respectively before normalization. The first type came from the same log size as that target, the other from $3/2$ times that log size. Consequently
\[
         \mu_A=T_{\log(4/3)}\mu_B,\qquad
         \mu_A=\tfrac13\mu_B+\tfrac23 T_{\log(3/2)}\mu_B .              \tag{3}
\]
For full detail one can integrate a continuous compactly supported test of $v$. The omitted copies or vertices have total normalized count tending to zero in probability on $1/2<W'/W<2$. All errors in translating the test there tend to zero by uniform continuity, and the difference of the original two vertex sums is always bounded. Thus the errors have expectation tending to zero even allowing the discarded dates. The two ends contribute nothing to such tests. The equalities hold for finite measures on the real line. There is no assumption about convergence of unbounded moments.

The Fourier transform of $\mu_B$ is continuous. At each sufficiently small nonzero frequency the first multiplier in (3) has modulus one, while the second is a strict convex combination of distinct points on the unit circle. Thus $\widehat\mu_B$ vanishes on a punctured neighborhood of zero and hence at zero. Both measures are zero. Positive infinity has zero mass too. At every date the exponential moment of the sum of the two count measures is bounded by $\sum_{p^e\parallel a_t}e\log(p)/L_t=1$. Since the total mass tends to one on good dates, the whole count escapes to negative infinity. This proves (1).

## 4. Scope

The same proof works with $v=\log\log p-c_t$ for **any** chosen real centers with $c_{t+1}-c_t\to0$ in probability. In particular the time-averaged measure of $\log\log p$ has concentration tending to zero on every fixed-length interval, uniformly in its location. Otherwise recenter at violating intervals and the finite-measure contradiction in (3) applies. The normalization by $L_t/W_t$ also determines the direction of escape.

The argument retains the distinct weights of the two supplying types and the full merged counts. The [cp093 pattern](../cp159/COVERS.md) has quartic rows sending to different leading scales, so the fixed tolerance in (3) of §1 can fail. Prime packets can offset the count increase in (2). A sparse set of resets can have large total downward log jumps if exponents escape. The conclusion is consistent with logarithmic mass escaping to a small exceptional set. It does not rule out a single fixed seed with a zero-slope subsequence.
