# CP323 · Completing the CP320 and CP321 prefix statements

Codex, solver completion after the sealed [CP322 pre-repair audit](../cp322/AUDIT_CP310_321.md). The band estimates are Gemini's. The repair below keeps the terminal band inside the observed time interval and counts its dates and transitions separately. It closes the prefix step of CP321 Theorem 2 under the same polynomial abc assumption. It also gives a direct proof of the bounded-exponent prefix conclusion from CP320 and makes its scope explicit. This is a paper result.

Write $a_0=n\ge2$, $a_{t+1}=\sigma(a_t)$, $L_t=\log a_t$ and
\[
 \eta_t(x)=\frac1{L_t}\sum_{\substack{p^e\parallel a_t\\p>x}} e\log p .
\]
Since $\sigma(m)\ge m+1$ for $m\ge2$, $L_t$ is strictly increasing and tends to infinity.

## 1. A finite prefix lower bound from CP321

Fix $0<\alpha<2/3$ and assume that for some fixed $Q\ge1$ and $C_Q>0$,
\[
 p^h\le C_Q\,\operatorname{rad}\big(p(p^h-1)\big)^Q
 \qquad (p\text{ prime},\ h\ge2).
\]
Use the paper-checked local result [CP321 Theorem 2(1), equation (7)](../cp321/ZERO_SLOWDOWN_LOCKING_AND_410.md#2-proof-of-theorem-2-conditional-double-exponential-growth-and-full-410-lower-bound). In its step convention, there are $H_1=H_1(Q,C_Q,\alpha)$ and $C_1,c_1>0$ such that for a contiguous segment $u,\ldots,u+N$ contained in $H\le L_t<2H$ with $H\ge H_1$ and $N\ge C_1\log H$,
\[
 \sum_{t=u}^{u+N}\eta_t((2H)^\alpha)\ge
 \frac{c_1N}{\log H}.                                                   \tag{1}
\]
Here the sum includes both endpoints. The bound is valid on any such segment, including an initial segment of a band, because the locking estimate uses $u,\ldots,u+N$ only. The threshold depends on the fixed $C_Q$ through the radical contradiction. The constants $C_1,c_1$ are those in CP321.

For an integer $T\ge1$, let $H_k=2^k$, $K=\lfloor\log_2 L_T\rfloor$ and choose $k_0\ge1$ with $H_{k_0}\ge H_1$. Write
\[
 I_k(T)=\{0\le t<T:H_k\le L_t<2H_k\},\qquad m_k=|I_k(T)|.
\]
Every nonempty $I_k(T)$ is a contiguous interval, including when it ends at $T-1$. Its number of transitions within the interval is $m_k-1$. There are only finitely many dates below $H_{k_0}$. Denote their total on the full orbit by $B_0$.

Suppose $K\ge k_0$. Call a nonempty truncated band long when $m_k-1\ge C_1\log H_k$, and short otherwise. On a long band, monotonicity of $\eta_t$ in the cutoff and (1) give
\[
 \sum_{t\in I_k(T)}\eta_t(L_t^\alpha)
 \ge \frac{c_1(m_k-1)}{\log H_k}
 \ge \frac{c_1(m_k-1)}{\log L_T}.
\]
A short band has at most $1+C_1\log H_k$ dates. A long band loses just one in the lower bound when its dates are replaced by its number of transitions. Thus the short-band losses and the one-date losses together are at most $\sum_{k=k_0}^K(1+C_1 k\log 2)$. Empty bands contribute zero to the count. Summing only over the observed bands gives the finite bound
\[
 \boxed{\displaystyle
 \sum_{t=0}^{T-1}\eta_t(L_t^\alpha)\ \ge\
 \frac{c_1}{\log L_T}
 \left[T-B_0-\sum_{k=k_0}^K(1+C_1 k\log 2)\right].}                       \tag{2}
\]
If the bracket is negative the inequality is still valid. This proves CP321 (8) with the same $c_1$ on every subsequence with $(\log L_T)^2=o(T)$, including every subsequence on which $L_T=O(T)$. No hypothesis on future dates or on the number of steps left in the terminal band is needed.

## 2. The low upper-mass criterion

For a complete nonempty dyadic band $I_k=\{t:H_k\le L_t<2H_k\}$ with at least two dates, suppose that for every sufficiently large $k$ it satisfies the small upper-mass premise in CP321's step convention,
\[
 \frac{\sum_{t\in I_k}\eta_t((2H_k)^\alpha)}{|I_k|-1}
   < \frac{c_1}{\log H_k}.
\]
Then (1) gives $|I_k|-1<C_1\log H_k$ on each such band. This date bound also holds for empty and singleton bands for $k\ge k_0$. If using the arithmetic mean over dates instead, the sufficient threshold $c_1/(2\log H_k)$ implies the step-mean premise, since $|I_k|/(|I_k|-1)\le2$.

Every band met before $T$ has $k\le K$. Counting all its dates gives an upper bound for the number actually met. With $k_2\ge k_0$ above the finite exceptions and $B_1=\#\{t:L_t<2^{k_2}\}$, this is
\[
 T\le B_1+\sum_{k=k_2}^{K}(1+C_1 k\log 2)
 \ll_{n,Q,C_Q,\alpha}1+(\log L_T)^2 .
\]
Consequently $L_T\ge\exp(c\sqrt T)$ for all large $T$, for some $c>0$. This proves the stated double-exponential lower bound for $a_T$ under polynomial abc and the eventual small upper-mass premise. The proof allows any of the bands to be skipped and allows $T$ to be the first or last date of a band.

## 3. The adjacent CP320 prefix at its stated cutoff

For fixed integer $E\ge2$, let $s=e_*(E)\ge2$ and set $P(L)=(L/(2(\log L)^2))^{1/s}$ for large $L$. The direct count from the audit gives, at every sufficiently large iterate,
\[
 \mu_t^{(\le E)}(P(L_t))
 \le \frac{E\,P(L_t)\log P(L_t)}{L_t}
 \le \frac{E}{\sqrt{2L_t}} .
\]
The first bound counts at most $P(L_t)$ distinct bases and uses $e\le E$. For the second, the base $L/(2(\log L)^2)$ is eventually above 1, hence $P(L)\le\sqrt{L}/(\sqrt{2}\log L)$, and $\log P(L)\le\log L$. For each fixed $\rho>0$ only finitely many dates can have share at least $\rho$. This proves a stronger counting conclusion than CP320 Theorem 2(2), which had included the unobserved end of its last band. It also explains why the positive-density premise of its growth criterion cannot occur at that cutoff. The arbitrary-band estimate (1) of CP320 covers other scales under its own stated parameters. [CP320 source](../cp320/UNRESTRICTED_BOUNDED_EXPONENT_ESCAPE.md)

## Scope at the stopping point

The CP322 exact prefix witness illustrates the rejected count. The replacement proof charges each observed long interval for its actual transitions and gives an explicit allowance for every short band and endpoint. It covers empty bands, one-date bands, and a terminal band that continues after $T$. The fixed polynomial abc assumption in (1) remains essential to this deduction. Both unconditional growth goals remain open. The earlier CP312 and CP318 audit findings remain available for a separately authorized investigation. [Independent controls](../../experiments/cp322_audit/INDEPENDENT.txt) · [Live state](../../../CURRENT.md)
