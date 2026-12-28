# Sharper Unbounded-Width Bounds (Q5), Quartic Injection, Halving-Transversal Reduction, and ATG / Exponential-Growth Diagnostics

New solo paper proofs and structural diagnostics extending [QUADRATIC.md](QUADRATIC.md) (Q1–Q3), [QUADRATIC_AUDIT.md](QUADRATIC_AUDIT.md) (Q4), [RESIDENCE.md](RESIDENCE.md) (R1–R2), and [COMPONENTS.md](COMPONENTS.md) (G4a). Numerical verifications are recorded in [verify_q5_and_quartic.py](../../experiments/cp239_gemini/verify_q5_and_quartic.py) ([Q5_RESULT.json](../../experiments/cp239_gemini/Q5_RESULT.json)).

---

## 1. Theorem Q5: Strict Unconditional Sharpening of the Q4 Time-Scale Width Bound

Fix any consecutive interval of $N \ge H$ dates of an actual inclusive divisor-sum orbit $a_t = \sigma^{[t]}(n)$ lying in the logarithmic-height band $H \le L_t < 2 H$ ($H$ sufficiently large). Put $M = N / H \ge 1$, $J = \log N$, and $\sigma_* = \frac{\log M}{J} \in [0, 1]$.

In [QUADRATIC_AUDIT.md](QUADRATIC_AUDIT.md) (Q4), the time-scale mean width was bounded by
\[
 \left\langle \frac{J \, \omega(a_t)}{L_t} \right\rangle \le \frac{3 - \sigma_*}{2(4 - \sigma_*)} + O\!\left(\frac{\log(2J)}{J} + \frac{1}{M}\right),
\]
which stays strictly above $1/3$ for all $\sigma_* < 1$ (e.g. $5/14 \approx 0.3571$ at $M = H$, $\sigma_* = 1/2$). By replacing the clipped charge $\min(\log q, (K - \log q)_+)$ with the full unclipped shortfall $(K - \log q)_+$ on the source side and applying an exact $\sigma_*$-weighted factored inequality on the receiver side (using the minimum-prime floor $P^-(a_{t+1}) > M / J^2$ from R2), we strictly sharpen Q4 at **every** $\sigma_* \in (0, 1)$ and reach the sharp limit $1/3$ already at $M = H$ ($\sigma_* = 1/2$):

**Theorem 1 (Q5 — Sharp Time-Scale Width Bound).** *For every consecutive band interval of $N = M H$ dates in $[H, 2H)$ with $M \ge 2$ and $H$ sufficiently large (uniformly in the seed $n > 1$):*
\[
 \left\langle \frac{J \, \omega(a_t)}{L_t} \right\rangle \;\le\;
 \begin{cases}
   \dfrac{3 - 4\sigma_*}{2(4 - 5\sigma_*)} + O\!\left(\dfrac{1}{\log M} + \dfrac{\log(2 J)}{J}\right), & 0 < \sigma_* \le \dfrac{1}{2}, \\[12pt]
   \dfrac{1}{3} + O\!\left(\dfrac{\log(2 J)}{J} + \dfrac{1}{M}\right), & \dfrac{1}{2} \le \sigma_* \le 1.
 \end{cases}
\]

### Proof
Set $K := J - \log J$ (so $e^K = N / J$) and $D_t := \sum_{p \mid a_t} (K - \log p)_+$. By R2 ([RESIDENCE.md](RESIDENCE.md)), $\sum_{t < \mathrm{last}} D_t \le 2 H e^K = 2 H N / J$, so $\langle D_t / L_t \rangle \le 2 / J$.

Set $r_* := \log M - 2 \log J$ (when $\log M > 2 \log J$; otherwise the $O(1/\log M)$ error term makes the claim trivial from Q4), and write $\sigma' := r_* / K = \sigma_* - O(\frac{\log J}{J}) \in (0, 1]$ and $\gamma' := \frac{1 - \sigma'}{\sigma'} \ge 0$. By R2, the number of dates $t$ in the band with $P^-(a_{t+1}) \le e^{r_*} = M / J^2$ is at most $2 H e^{r_*} = 2 N / J^2$. Since $K W_t \le L_t + D_t$, omitting all dates failing $3 \nmid a_t a_{t+1} a_{t+2}$, odd-square parity, endpoint clearance, or $P^-(a_{t+1}) > e^{r_*}$ perturbs the normalized averages by $O(1/M + 1/J)$.

On every retained good date $t$:
1. **Unclipped source bound (full weight $K$).** By Q1, at least $(C_t - B_{t+1})_+$ quadratic rows $p^2 \parallel a_t$ are non-rising (no prime factor $q > p$ divides $F(p) = p^2 + p + 1$). Each non-rising row has $\Omega(F(p)) = \sum_{q \mid F(p)} v_q(F(p)) \ge 3$ (since $p \nmid F(p)$ and any two primes $< p$ have product $< p^2 < F(p)$). Using $(K - \log q)_+ \ge K - \log q$ unconditionally for every $q$:
   \[
    \sum_{q \mid F(p)} v_q(F(p)) (K - \log q)_+ \ge 3 K - \log F(p) = K - (2 \log p - 2 K) - \log(F(p)/p^2),
   \]
   so $K \le (2 \log p - 2 K)_+ + \log(F(p)/p^2) + \sum_{q \mid F(p)} v_q(F(p)) (K - \log q)_+$. Summing over all non-rising quadratic rows (using the exact identity $\sum_{p^2 \parallel a_t}(2\log p - 2K)_+ = X_t - 2 K C_t + 2\sum_{p^2 \parallel a_t}(K - \log p)_+ \le X_t - 2 K C_t + 2 D_t$) and noting every prime $q \mid F(p)$ lies in $B_{t+1}$ ($f_q \ge 4$) yields
   \[
    K (C_t - B_{t+1})_+ \le (X_t - 2 K C_t) + 2 D_t + g_t + \sum_{q \in B_{t+1}} f_q (K - \log q)_+.
   \]
2. **Exact factored receiver inequality.** For every integer $f \ge 4$ and every real $\lambda \ge \sigma' K$:
   \[
    f (K - \lambda)_+ \le \gamma' (f \lambda - 4 K) + 4(1 + \gamma') (K - \lambda)_+.
   \]
   Indeed, for $\lambda \ge K$ the LHS is $0$ and the RHS is $\gamma'(f\lambda - 4K) \ge 0$; for $\sigma' K \le \lambda < K$, using $1 + \gamma' = 1 / \sigma'$, the difference RHS $-$ LHS factors identically as
   \[
    \gamma'(f\lambda - 4K) + 4(1 + \gamma')(K - \lambda) - f(K - \lambda)
    = (f - 4)\!\left(\frac{\lambda}{\sigma'} - K\right) \ge 0.
   \]
   Since every $q \in B_{t+1}$ satisfies $\log q \ge r_* = \sigma' K$, summing over $q \in B_{t+1}$ gives
   \[
    \sum_{q \in B_{t+1}} f_q (K - \log q)_+ \le \gamma'(Y_{t+1} - 4 K B_{t+1}) + 4(1 + \gamma') D_{t+1}.
   \]
3. **Averaging and exact linear duality.** Dividing by $L_t$ and averaging over the band (shifting $L_t$ to $L_{t+1}$ as in Q4, and noting $(1 + \gamma')\langle D_{t+1}/L_t \rangle = O(1/(\sigma' J)) = O(1/\log M)$) yields, for $c = \langle K C_t / L_t \rangle$, $b_0 = \langle K B_t / L_t \rangle$, $x = \langle X_t / L_t \rangle$, and $E' = O(1/\log M + (\log(2J))/J)$ (sharpening to $O((\log(2J))/J + 1/M)$ when $\sigma_* \ge 1/2$):
   \[
    2 c \le x + E', \qquad x \le \tfrac{1}{2} + E', \qquad 4 b_0 \le 1 - x + E',
   \]
   \[
    3 c + (4 \gamma - 1) b_0 \le \gamma + (1 - \gamma) x + E', \qquad \gamma = \frac{1 - \sigma_*}{\sigma_*}.
   \]
   - **Case $\frac{1}{2} \le \sigma_* \le 1$ ($0 \le \gamma \le 1$):** Taking $\frac{1}{3}$ of the fourth inequality plus $\frac{1 - \gamma}{3} \ge 0$ of $4 b_0 \le 1 - x + E'$ cancels both $\gamma$ and $x$ identically, giving $c + b_0 \le \frac{1}{3} + O(E')$.
   - **Case $0 < \sigma_* \le \frac{1}{2}$ ($\gamma \ge 1$):** Adding $(\gamma - 1) \ge 0$ times $(2 c \le x + E')$ eliminates $x$, giving $(2\gamma + 1) c + (4\gamma - 1) b_0 \le \gamma + O(\gamma E')$; adding $(\gamma - 1)$ times $(2 c \le \frac{1}{2} + E')$ gives $(4\gamma - 1)(c + b_0) \le \frac{3\gamma - 1}{2} + O(\gamma E')$. Dividing by $4\gamma - 1 = \frac{4 - 5\sigma_*}{\sigma_*}$ yields $c + b_0 \le \frac{3 - 4\sigma_*}{2(4 - 5\sigma_*)} + O(E')$ (note $\frac{\gamma}{4\gamma - 1} \le \frac{1}{3}$).

Converting $K$ to $J$ via $J / K = 1 + O((\log J)/J)$ completes the proof. $\blacksquare$

*Sharpness of $1/3$ at $\sigma_* \ge 1/2$:* The symbolic extreme point $x_2 = x_4 = 1/2, x_6 = 0$, $c_2 = 5/24$ ($1/8$ rising primes of log $K$ and $1/12$ non-rising primes of log $1.5 K$), $c_4 = 1/8$ (quartic primes of log $K$) satisfies all size, mod-$3$, mod-$5$, and Q1 injection constraints with zero shortfall $D_t = 0$ and attains $c_2 + c_4 = 1/3$.

---

## 2. Quartic Larger-Receiver Injection and Ljunggren Width-1 Exclusion

**Proposition 2 (Quartic Larger-Receiver Injection).** *Let $q$ be a prime and let $1 < p_1 < p_2 < \sqrt{q}$ be distinct primes. Then $q$ cannot divide both $\Phi_5(p_1) = p_1^4 + p_1^3 + p_1^2 + p_1 + 1$ and $\Phi_5(p_2)$.*

*Proof.* Since $1 < p_1 < p_2 < \sqrt{q} < q$ (so $q > 5$), $p_1$ and $p_2$ are distinct primitive $5$-th roots of unity modulo $q$, so $p_2 \equiv p_1^k \pmod{q}$ for some $k \in \{2, 3, 4\}$.
- If $k = 2$: $q \mid (p_1^2 - p_2)$; since $p_1, p_2$ are primes, $p_1^2 \ne p_2$, and $|p_1^2 - p_2| < \max(p_1^2, p_2) < q$, impossible.
- If $k = 3$: $p_2^2 \equiv p_1^6 \equiv p_1 \pmod{q}$, so $q \mid (p_2^2 - p_1)$; yet $0 < p_2^2 - p_1 < q$, impossible.
- If $k = 4$: $p_1 p_2 \equiv p_1^5 \equiv 1 \pmod{q}$, so $q \mid (p_1 p_2 - 1)$; yet $0 < p_1 p_2 - 1 < q$, impossible. $\blacksquare$

Consequently, on any $5$-free odd-square triple $a_t, a_{t+1}, a_{t+2}$, every quartic row $p^4 \parallel a_t$ having a prime factor $q > p^2$ dividing $\Phi_5(p)$ injects into $A_{t+1}^{(2)} \cup A_{t+1}^{(\ge 6)}$ (excluding $A_{t+1}^{(4)}$ since $q \equiv 1 \pmod{5}$).

**Proposition 2b (Universal Multiplicative Subset-Collision Bound for Arbitrary Exponents).** *Let $q$ be a prime, let $e \ge 1$ be any integer (not necessarily prime minus one), and let $S$ be any finite set of primes such that $q \mid \sigma(p^e)$ for every $p \in S$. If $2^{|S|} > e + 1$, then*
\[
 \prod_{p \in S} p \;\ge\; q.
\]
*In particular, for every exponent $e \ge 1$, a receiver prime $q$ can be supplied by at most $\lfloor \log_2(e + 1) \rfloor$ distinct primes $p < q^{1/(\lfloor \log_2(e+1)\rfloor + 1)}$ at exponent $e$, compressing the trivial root-count bound $e$ exponentially to $\lfloor \log_2(e + 1) \rfloor$.*

*Proof.* For each $p \in S$, $(p - 1)\sigma(p^e) = p^{e+1} - 1$, so $p^{e+1} \equiv 1 \pmod{q}$. Thus every subset product $\prod_{p \in T} p \pmod{q}$ ($T \subseteq S$) is a root of $X^{e+1} - 1$ in the field $\mathbb{F}_q$, which has at most $e + 1$ roots. Since $2^{|S|} > e + 1$, two distinct subsets $T_1 \ne T_2 \subseteq S$ have congruent products modulo $q$. If $\prod_{p \in S} p < q$, then both products lie in $[1, q - 1]$ and must be equal in $\mathbb{N}$, contradicting unique prime factorization on $T_1 \triangle T_2 \ne \emptyset$. $\blacksquare$

**Proposition 3 (Ljunggren Width-1 Exclusion).** *For any $X \ge 7$ and any $b \ge 2$, no rough inclusive divisor-sum segment of length $N \ge 2$ (all primes $> X$) can contain a connected transfer component of width $1$ at both dates $t$ and $t + 1$ for any $t \le N - 2$.*

*Proof.* At dates $t, t+1 \le N - 1$, all exponents are positive even by odd-square parity. A width-$1$ component at dates $t, t+1$ has $p^{2k} \mapsto q^{2\ell}$ ($p, q > 7$, $k, \ell \ge 1$), giving $\frac{p^{2k+1} - 1}{p - 1} = (q^\ell)^2$. By Ljunggren (1943), the only integer solutions to $\frac{x^m - 1}{x - 1} = y^2$ with $x > 1, m \ge 3$ are $(3, 5, 11)$ and $(7, 4, 20)$, both excluded by $p > 7$. $\blacksquare$

---

## 3. Conditional Halving-Transversal Reduction Beyond $\log T \frac{\log\log T}{\log\log\log T}$

Combining our Comparator-accepted [Audit239.localComponentTransversalBound](VERIFICATION_LOCAL_COMPONENT.md) (at $K = 1$) with balanced width-halving ([SCALES_AND_HALVING.md](SCALES_AND_HALVING.md) §3) isolates a single exact bottleneck separating unconditional G3a from super-iterated-log growth:

**Theorem 4 (Conditional Reduction to Polynomial Exact-Curve Stopping).** *Suppose there exists an absolute constant $C_0 > 0$ such that every frequent exact-curve word (with parameters of G4a §2) of total pole sum $\le S$ has length at most $S^{C_0}$ (improving W6's $h^{O(S)}$ and Z2-Total's $S^{O(S)}$). Then for an absolute constant $c > 0$, all sufficiently large $T$, and every $n > 1$,*
\[
 \log a_T(n) \;\ge\; c \log T \cdot \exp\!\bigl(c \sqrt{\log\log T}\bigr)
\]
*unconditionally, completely bypassing the `F1/F2/W5` word-counting recursion.*

### Proof Sketch
Set $X = \lfloor T^{1/4} \rfloor$, $h = \log X$, $b = \lfloor \exp(c_1 \sqrt{\log h}) \rfloor$ ($c_1 > 0$ small), and $\xi = 1/(100 b)$. Build transversals $P_0 \subseteq P_1 \subseteq \dots \subseteq P_r$ ($r = \lceil \log_2 b \rceil$) inductively for widths $w_j = 2^j$ and lengths $L_j$:
1. Base $w_0 = 1$: by Proposition 3, $L_0 = 2$ and $P_0 = \emptyset$.
2. Step $j \to j + 1$ ($w_{j+1} = 2 w_j$): Any rough segment of width $\le 2 w_j$ avoiding $P_j$ cannot contain a disconnected $L_j$-step subsegment (its smallest component has width $\le w_j$ and would hit $P_j$). Thus every such segment satisfies `LocalComponents (R = L_j) (K = 1)`.
3. Setting $L_{j+1} := m L_j + (S + 1)(1 + S^{C_0})$: every frequent word of length $L_{j+1}$ avoiding $P_j$ has $m$ disjoint connected $L_j$-step suffixes, so its remaining prefix projects to a curve of degree $\le D_*$ and length $> (S + 1)(1 + S^{C_0})$, contradicting the assumed exact-curve length bound $S^{C_0}$.
4. Unrolling over $r = O(\sqrt{\log h})$ levels gives $L_r \le (2m)^r (S + 1) S^{C_0} \le h^{1/5}$ (since $r \log(2m) \asymp c_1^2 \log h < \frac{1}{10} \log h$ for small $c_1$, and $S^{C_0 + 1} = \exp(O(c_1 \sqrt{\log h})) = h^{o(1)}$).
5. At every level $j \le r$, trivial brute-force word counting at length $\ell \le L_j$ gives $\log(\#\text{words}) \le L_j b^2 \log b \le h^{1/4} \ll \xi h$, so prefix-tree packing yields a prime set $Q_j$ of size $\le b(L_j + 1) X^{3\xi}$ hitting all $P_{j-1}$-avoiding length-$L_j$ segments of width $\le 2^j$. Setting $P_j := P_{j-1} \cup Q_j$ preserves $|P_j| \le (j+1) b(L_j + 1) X^{3\xi} \le X^{4\xi}$.
6. At level $r$ ($2^r \ge b$), `Audit239.transversalBound` gives $\log(1 + N) \le 4 b \xi h + O(b \log h) < h/4$, ruling out rough segments of length $X^{1/4}$ and forcing $\log a_T(n) \ge b h \gg \log T \cdot \exp(c_1 \sqrt{\log\log T})$. $\blacksquare$

---

## 4. Archimedean Cylinder-Waist Averaging and Honest Assessment of ATG / Exponential Growth

1. **Archimedean Curve-Z1 via Cylinder-Waist Averaging:** On any conformal collar $A \cong (\mathbb{R}/\mathbb{Z}) \times [0, L]$ embedded in a compact Riemann surface $C$ of genus $g$, the circle average $\Phi_f(y) := \int_0^1 \frac{1}{d}\log|f(x + i y)|\, dx$ is **exact** piecewise-linear convex with slope $\Phi_f'(y) = -\frac{2\pi}{d} n_{\gamma_y}(f)$. Combining this with Proposition 6 of [Z2_TOTAL_AND_CURVES.md](Z2_TOTAL_AND_CURVES.md) forces $\Phi_{f_1}' \equiv \Phi_{f_2}'$ on every neck lying in $V_k^\circ$, eliminating the degenerating-torus obstruction of Counterexample 5 and equalizing tropical profiles up to $O(1)$ on $E_L$. Completing a fully height-free archimedean Curve-Z1 on arbitrary genus-$g$ surfaces remains open because harmonic dipoles on $V_k^\circ$ with zero periods require a moduli-independent Harnack/collar control across the thick-thin decomposition.
2. **ATG and the Exponential-Growth Wall:** Studying the December 2026 arithmetic tensor geometry (ATG) literature confirms two critical points:
   - Unrefereed external claims (e.g., `abc` or Beal in `openai/math` Family 385) cannot be black-boxed; moreover, even full classical `abc` does **not** exclude bounded-width cycles like `(4, 4, 4)` or `(2, 2, 1608) \leftrightarrow (4, 4, 12)` ([cp231](../cp231/BARRIER_AND_SLOPE.md), [cp227](../cp227/ZEROSLOPE.md)).
   - More fundamentally, for an orbit failing exponential growth slowly ($L_T = T / M$ with $M \to \infty$ slowly, e.g. $M = \log T$), the maximum roughness cutoff is $X \lesssim \sqrt{M \log M}$, while the width $b \sim 2 H / \log M \gg \exp(\log X)$ is exponentially larger than $X$. Consequently, **every** bounded-width / curve-parameterization method requiring $b \ll h = \log X$ hits a hard ceiling at $\log a_T(n) \le (\log T)^{2}$. Proving $\liminf_{T\to\infty} L_T / T > 0$ requires genuinely unbounded-width tools (such as Q1–Q5, multi-prime reciprocal-sum dynamics, or an untagged global height/tensor inequality that never fixes a finite word).
