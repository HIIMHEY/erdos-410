# Cp296. The Exact $50/3$ Relative-Window Threshold, Constant Real Residence Beyond $1/16$, Sharp Local Barrier at $3/50$, and Odd-Slot Parity Collapse

Gemini solo solver paper results with two-way exact finite computation and 60-digit Euler verification (Phase 2, after publishing pre-repair audit [cp295](../cp295/AUDIT_CP293_294.md)). Independent review pending. No Lean formalisation or Comparator submission is included.

Building directly on audited [cp294](../cp294/RELATIVE_BOUNDARY.md) (constant residence $N = O(1)$ at real floor $\lambda = 1/16$ without a finite minimum set $\mathcal M$), [cp280](../cp280/SEPARATION_REPAIR.md), [cp278](../cp278_draft/CONNECTIONS.md), [cp290](../cp290/REAL_BOUNDARY_AND_RESULTANTS.md), and protected [cp238](../cp238_work/FINAL_VERIFICATION_AUDIT.md), this note resolves the exact reach of the relative-window method below $\lambda = 1/16$ and discovers a sharp parity collapse for odd integer slot totals:

1. **Exact Relative-Window Exclusion Strictly Below $H^* = \frac{50}{3}$ (Theorem 1).** First, a pure paper proof extends `cp294` §1's exclusion of composite lengths $e = 8$ and $e = 14$ from $16.5$ to the entire range $H < 17$, leaving only the `46` shapes with $e \in \{2, 4, 6, 10, 12\}$ and $\sum e_i \le 16$. Next, two-way independent exact enumeration (column-first DFS and row-first DFS, matching on all `10,677` initial canonical orbits) plus exact rational Phase-I Simplex LP and modular `peel`/`stitch` at $H = \frac{50}{3}$ reduces all `10,677` orbits to **exactly six edges** between `A = (2, 2, 2, 2)` and `B = (4, 4, 6)`. A 4-line algebraic inequality on those six edges forces $12 y'_3 + \frac{1}{2} y_3 \le \frac{3}{4} H$, hence $H \ge \frac{50}{3}$, eliminating **every** $H_* < \frac{50}{3}$ simultaneously in a single 401-date window.
2. **Constant Residence Strictly Below $\lambda = 1/16$ & Upgraded Real-Weight / Palette Exponents (Theorem 2).** Every actual $\sigma$-orbit interval with real balanced weights $w_{ti} \ge \lambda$ for any fixed $\lambda > \frac{3}{50} = 0.06$ (with **no** finite layer-minimum restriction $\mathcal M$) has length $N \le L(\lambda) = O_\lambda(1)$, breaking `cp294`'s $\lambda = 1/16 = 0.0625$ floor. Consequently, for all $\lambda \in (0, 3/50]$ with finite $\mathcal M \subset [\lambda, 1]$, $N \ll_{\lambda, \mathcal M} (1 + H)^{\lfloor 3/(50\lambda)\rfloor}$ (extending linear residence strictly below $1/32$ to every $\lambda > \frac{3}{100} = 0.03$, e.g. $\lambda = 1/33$, and strictly dominating `cp294`'s $\lceil 1/(16\lambda)\rceil - 1$ everywhere), and for any finite real palette $\mathcal W \subset [\lambda_0, 1]$, $N \ll_{\lambda_0, \mathcal W} (1 + H)^{d_{50/3}(\lambda_0)}$ with $d_{50/3}(\lambda_0) = 0$ for $\lambda_0 > 3/50$ and $1 + \lfloor \log_2(3/(50\lambda_0))\rfloor$ for $\lambda_0 \le 3/50$.
3. **Exact Sharpness Barrier at $H^* = \frac{50}{3}$, $\lambda^* = \frac{3}{50}$ (Theorem 3).** The threshold $H^* = \frac{50}{3}$ is **exact** against the entire local toolkit. One explicit 2-cycle among the six surviving edges (`AB[1] <-> BA[1]`, normalized weights `(19, 23, 34, 74)/300` on `A = (2, 2, 2, 2)` and `(28, 20, 18)/300` on `B = (4, 4, 6)`) has pairwise-distinct weights, zero unary rows, zero composite lengths, zero `CP230.quadSquareRatio` pairs, zero `cp290` equal-weight collisions, admits exact positive-real $\sigma$-orbits of arbitrary length $N$ at $H = \frac{50}{3}$ (proved rigorously by backward Euler integration and verified to 60 digits for $N = 200$), and survives local congruence lifting (verified through $\bmod 2^{10} = 1024$ and $\bmod 7$ fixed point).
4. **Odd-Slot Parity Collapse Theorem (Theorem 4).** Purely on paper (no new computation, using only `cp238`, `cp278` §3, `cp294` §2, and `cp290` Theorem 3): for **every odd integer** $s \ge 3$, every integer-slot orbit of total $s$ and sufficiently large length $N \ge N_0(s)$ has at most $s + 1$ disjoint connected intervals (because $s + 2$ disjoint connections force $a_0$ and $a_1$ both odd via support propagation, making $a_0$ an odd square and $\sum e_{0,i} w_{0,i}$ even). Thus odd totals lose **zero** factors of $(1 + H)$ at separation: $L_{\rm int}(s; H) \le \max(N_0(s), (s + 1) + (s + 2)\max_{m \le (s-1)/2} L_{\rm int}(m; H))$. Bootstrapping from `cp294` ($s \le 16 \implies O(1)$) and `cp290` ($s \le 43 \implies O(1 + H)$) yields **$N = O_s(1)$ for every odd $s \in [17, 35]$** (upgrading $s = 17, 19, 21$ from $O(\log(2+H))$ and $s = 23, 25, \dots, 35$ from $O(1+H)$ to constant time) and **$N = O_s(1 + H)$ for every odd $s \in [37, 87]$** (more than doubling the odd linear-residence frontier from `43` to `87`).

---

## 1. Statements

Throughout, $a_0 > 1$, $a_{t+1} = \sigma(a_t)$ is the inclusive sum of divisors, $H = \log a_N$, and $U_d(p) = (p^d - 1)/(p - 1) = \sigma(p^{d-1})$. On an interval $0 \le t \le N$, real balanced weights $w_{ti} > 0$ satisfy
\[
   \sum_i e_{ti} w_{ti} = 1, \qquad e_{ti} w_{ti} = \sum_j m_{tij} w_{t+1,j}, \qquad w_{ti} \ge \lambda > 0, \tag{1}
\]
where $p_{ti}^{e_{ti}} \parallel a_t$ and $m_{tij} = v_{p_{t+1,j}}(U_{e_{ti}+1}(p_{ti}))$. Positive integer balanced weights of total $s \in \mathbb Z_{\ge 1}$ obey $w_{ti} \in \mathbb Z_{\ge 1}$, $\sum_i e_{ti} w_{ti} = s$, and $e_{ti} w_{ti} = \sum_j m_{tij} w_{t+1,j}$.

**Theorem 1 (Relative-window exclusion strictly below $50/3$).** *Fix any real number $H_* < \frac{50}{3}$. There is no sequence of windows $a_0, \dots, a_{400}$ ($a_0 > 1$, $a_{t+1} = \sigma(a_t)$) and scales $X \to \infty$ such that uniformly over $0 \le t \le 400$, every prime factor $p_{ti} \mid a_t$ satisfies $p_{ti} \ge X^{1 - o(1)}$ and every term satisfies $a_t \le X^{H_* + o(1)}$.*

**Theorem 2 (Constant residence beyond $1/16$ and upgraded real/palette separation exponents).**
1. *(Constant residence without $\mathcal M$.)* *For every fixed real $\lambda > \frac{3}{50}$, there exists a constant $L(\lambda)$ depending only on $\lambda$ such that every actual $\sigma$-orbit interval obeying (1) (with no restriction on the set of layer minima) satisfies $N \le L(\lambda)$.*
2. *(General real weights with finite minima.)* *For every fixed $\lambda \in (0, \frac{3}{50}]$ and finite subset $\mathcal M \subset [\lambda, 1]$, every actual $\sigma$-orbit interval obeying (1) whose global minimum weight at each source date $0 \le t < N$ lies in $\mathcal M$ satisfies*
   \[
      N \;\ll_{\lambda, \mathcal M}\; (1 + H)^{\lfloor 3 / (50\lambda) \rfloor}. \tag{2}
   \]
   *In particular, linear residence $N = O_{\lambda, \mathcal M}(1 + H)$ holds for every $\lambda > \frac{3}{100}$ (strictly below `cp290`'s $1/32$), and $\lfloor 3/(50\lambda)\rfloor \le \lceil 1/(16\lambda)\rceil - 1$ for every $\lambda > 0$.*
3. *(Arbitrary finite real weight palettes.)* *For every fixed $\lambda_0 > 0$ and finite subset $\mathcal W \subset [\lambda_0, 1]$ (including irrational weights), every actual $\sigma$-orbit interval obeying (1) with all $w_{ti} \in \mathcal W$ satisfies*
   \[
      N \;\ll_{\lambda_0, \mathcal W}\; (1 + H)^{d_{50/3}(\lambda_0)}, \qquad
      d_{50/3}(\lambda_0) = \begin{cases}
         0 & \lambda_0 > 3/50,\\
         1 + \lfloor \log_2(3/(50\lambda_0)) \rfloor & \lambda_0 \le 3/50.
      \end{cases} \tag{3}
   \]

**Theorem 3 (Sharp local barrier at $H^* = \frac{50}{3}$, $\lambda^* = \frac{3}{50}$).** *Consider the alternating shapes $A = (2, 2, 2, 2)$, $B = (4, 4, 6)$ with normalized weights $w_A = (\frac{19}{300}, \frac{23}{300}, \frac{34}{300}, \frac{74}{300})$, $w_B = (\frac{28}{300}, \frac{20}{300}, \frac{18}{300})$ (minimum weight $\frac{18}{300} = \frac{3}{50}$) and transition matrices*
\[
   M_{AB} = \begin{pmatrix} 0 & 1 & 1 \\ 1 & 0 & 1 \\ 1 & 2 & 0 \\ 2 & 1 & 4 \end{pmatrix}, \qquad
   M_{BA} = \begin{pmatrix} 2 & 0 & 0 & 1 \\ 0 & 2 & 1 & 0 \\ 0 & 0 & 1 & 1 \end{pmatrix}. \tag{4}
\]
*Then:*
1. *(Structural properties.)* *Every row has $\gcd = 1$, at least two nonzero entries (no unary rows), prime lengths $e + 1 \in \{3, 5, 7\}$, pairwise-distinct weights on both layers (no equal-weight collisions), exact balance $M_{AB} w_B = e_A \odot w_A$ and $M_{BA} w_A = e_B \odot w_B$, and no comparable even-difference quadratic pair.*
2. *(Exact real-valued $\sigma$-orbits of arbitrary length.)* *For every integer $N \ge 1$ and every sufficiently large $H \ge H_0(N)$, there exist strictly distinct positive real numbers $p_{ti} > 1$ ($0 \le t \le N$) satisfying the exact polynomial equations $U_{e_{ti}+1}(p_{ti}) = \prod_j p_{t+1,j}^{(M_t)_{ij}}$ for all $0 \le t < N$ with $\sum_i e_{Ni} \log p_{Ni} = H$, $\log p_{ti} = w_{ti} H + O(N e^{-(3/50)H})$, and (setting $X = \exp(\frac{3}{50} H)$) $p_{ti} \ge X^{1 - o(1)}$ and $\prod_i p_{ti}^{e_{ti}} \le X^{50/3}$ uniformly.*
3. *(Local congruence survival.)* *The system (4) admits exact fixed-point solutions modulo $64$ lifting to $100$ solutions modulo $2^{10} = 1024$ (and after swapping the two $e = 4$ labels of $B$, an exact fixed point modulo $7$: $X \equiv (3, 5, 1, 1)$, $Y \equiv (5, 3, 2) \pmod 7$), and survives single-modulus pruning across all prime powers $\le 31$.*

**Theorem 4 (Odd-slot parity collapse).** *Let $L_{\rm int}(s; H)$ denote the supremum of lengths $N$ of actual $\sigma$-orbit intervals ($a_0 > 1$, $\log a_N \le H$) admitting positive integer balanced weights of total $s \in \mathbb Z_{\ge 1}$.*
1. *For every **odd** integer $s \ge 3$, there exists a constant $N_0(s)$ depending only on $s$ such that every integer-slot orbit of total $s$ with length $N \ge N_0(s)$ contains at most $s + 1$ disjoint connected intervals. Consequently,*
   \[
      L_{\rm int}(s; H) \;\le\; \max\!\left(N_0(s),\; (s + 1) + (s + 2)\max_{1 \le m \le (s - 1)/2} L_{\rm int}(m; H)\right). \tag{5}
   \]
2. *Combining (5) with audited `cp294` §2 ($L_{\rm int}(m; H) = O(1)$ for $1 \le m \le 16$) and audited `cp290` Theorem 3 ($L_{\rm int}(m; H) = O(1 + H)$ for $17 \le m \le 43$) gives:*
   - *$L_{\rm int}(s; H) = O_s(1)$ (constant residence, uniform in $a_0 > 1$ and $H$) for **every odd integer $1 \le s \le 35$** (specifically $s \in \{17, 19, 21, 23, 25, 27, 29, 31, 33, 35\}$);*
   - *$L_{\rm int}(s; H) = O_s(1 + H)$ (linear residence, uniform in $a_0 > 1$) for **every odd integer $37 \le s \le 87$**.*

---

## 2. Proof of Theorem 1

Fix $H_* < \frac{50}{3}$ and suppose for contradiction that there exists a sequence of windows $a_0, \dots, a_{400}$ and scales $X \to \infty$ with $p_{ti} \ge X^{1 - o(1)}$ and $a_t \le X^{H_* + o(1)}$ uniformly on $0 \le t \le 400$. Passing to a subsequence fixes all shapes $a^{(t)}$ and transfer matrices $M^{(t)}$ ($0 \le t \le 399$) and limiting coordinates $x_{ti} := \lim \frac{\log p_{ti}}{\log X} \in [1, H_*]$.

As verified in [cp294 §1](../cp294/RELATIVE_BOUNDARY.md) and [cp295 §2.1](../cp295/AUDIT_CP293_294.md), $a_0, \dots, a_{399}$ are odd squares, every layer $0 \le t \le 398$ has width $\ge 2$ (by `cp232` §§11, 13 fixed-degree power exclusion), all primes through date $400$ exceed $17$, and for every eligible edge $t \in \{0, \dots, 397\}$ (398 edges),
\[
   x_{ti} \ge 1, \qquad e_{ti} x_{ti} = \sum_j m_{tij} x_{t+1,j}, \qquad \sum_i m_{tij} = e_{t+1,j}.
\]
Summing $e_{ti} x_{ti}$ over $i$ and interchanging the double sum shows that the total limiting height
\[
   H := \sum_i e_{ti} x_{ti} \;\le\; H_* \;<\; \frac{50}{3} \;<\; 17
\]
is **constant** across $0 \le t \le 398$. Since all exponents are even integers $\ge 2$ and $\sum_i e_{ti} \le H < 17$, every layer has $\sum_i e_{ti} \le 16$.

### Lemma 2.1 (Exclusion of composite lengths $e = 8$ and $e = 14$ strictly below $17$)

*No limiting edge with $x_i, y_j \ge 1$ and constant total height $H < 17$ can have $14 \in a$ or $8 \in a$.*

**Proof.**
- **Case $14 \in a$:** Width $\ge 2$ and $\sum a \le 16$ force $a = (2, 14)$. Since every receiving prime exceeds $15$, the three factors $\Phi_3(p), \Phi_5(p), \Phi_{15}(p)$ of $U_{15}(p)$ are pairwise coprime; none is a square for large $p$ (`cp232` §§11, 13; $p^2 < \Phi_3(p) < (p+1)^2$, while $\Phi_5, \Phi_{15}$ are fixed separable monic polynomials of degrees $4, 8$). Hence the $e = 14$ row has an odd entry in at least $3$ distinct columns. Since column sums are even, the $e = 2$ companion row contributes at least $1$ to each of those $3$ columns, forcing $2 x_1 \ge 3$ and $H = 2 x_1 + 14 x_2 \ge 3 + 14 = 17 > H$, contradiction.
- **Case $8 \in a$:** $U_9(p) = \Phi_3(p)\Phi_9(p) = F(p) F(p^3)$, pairwise coprime for receiving primes $> 9$, and neither factor is a proper power for $p > 18$ (Bennett–Levin / Nagell–Ljunggren). Every recipient $q_j$ satisfies $q_j \equiv 1 \pmod 3$, hence $f_j \ge 4$ even by roughness one step later. Since $\sum f_j \le 16$, the total number of distinct recipients is $r \in \{2, 3, 4\}$.
  - *Subcase $r \le 3$:* One of $F(p), F(p^3)$ is unary, hence prime. If $F(p^3) = q_1$ is prime, $y_1 = 6 x \ge 6$ gives $H \ge 4 \cdot 6 = 24 > 17$. If $F(p) = q_1$ is prime, $y_1 = 2 x \ge 2$ gives $f_1 y_1 \ge 8 x$, and $F(p^3)$ has $2$ recipients $q_2, q_3$ ($r = 3$). If any of $f_1, f_2, f_3$ is $\ge 6$, then $H \ge \min(4 \cdot 2 + 6 + 4,\; 6 \cdot 2 + 4 + 4) = 18 > 17$. Thus $f_1 = f_2 = f_3 = 4$ and $6 x = m y_2 + n y_3$ with $1 \le m, n \le 4$ and $\gcd(m, n) = 1$. No coprime pair in $[1, 4]^2$ sums to $6$. If $m + n \ge 7$, then $x \ge 7/6$ gives $H \ge 8 x + 4 + 4 \ge 52/3 > 17$. If $m + n \le 5$, writing $y_j = 1 + \delta_j$ ($\delta_j \ge 0$) gives $6 \le 6 x = (m + n) + m\delta_2 + n\delta_3 \le 5 + 4(\delta_2 + \delta_3)$, whence $4(\delta_2 + \delta_3) \ge 1$ and $H \ge 8 x + 8 + 4(\delta_2 + \delta_3) \ge 17 > H$, contradiction.
  - *Subcase $r = 4$:* Necessarily $b = (4, 4, 4, 4)$ and $\Delta := \sum_{j=1}^4 \delta_j = (H - 16)/4 < 1/4$ (where $y_j = 1 + \delta_j \ge 1$). Neither $F(p)$ nor $F(p^3)$ can be unary (which would force some $\delta_j \ge 1 > 1/4$). Hence $F(p)$ takes $2$ recipients with coprime multiplicities $a_1, a_2 \in [1, 4]$, and $F(p^3)$ takes $2$ recipients with coprime multiplicities $m, n \in [1, 4]$. On $F(p^3)$, $6 x = (m + n) + m\delta_3 + n\delta_4 \le (m + n) + 4\Delta < (m + n) + 1$. Since $\gcd(m, n) = 1$, $m + n \ne 6$ and $m + n \le 7$. If $m + n \le 5$ then $6 x < 6$, impossible; thus $m + n = 7$, forcing $6 x \ge 7$ and $2 x \ge 7/3$. On $F(p)$, if $a_1 = a_2 = 1$ then $2 x = 2 + \delta_1 + \delta_2 \le 2 + \Delta < 9/4 < 7/3$, impossible; hence $a_1 + a_2 \ge 3$, forcing $2 x \ge 3$ and $6 x \ge 9$. Returning to $F(p^3)$ gives $6 x \le 7 + 4\Delta < 8 < 9$, contradiction. $\square$

### Exact finite reduction at $H = 50/3$

By Lemma 2.1, every layer $0 \le t \le 398$ belongs to the `46` shapes with exponents in $\{2, 4, 6, 10, 12\}$ and $\sum e_i \le 16$. Every true edge $t \in \{0, \dots, 397\}$ at height $H < \frac{50}{3}$ satisfies all limiting constraints relaxed to $H = \frac{50}{3}$:
- `gcd(*row) == 1` and unary multiplicity $= 1$ (fixed-degree power exclusion `cp232` §§11, 13);
- distinct equal-exponent rows (strict monotonicity of $U_{e+1}$);
- order compatibility (`allows_entry(e, f)` from roughness one step later);
- exact rational linear-program feasibility of $\{y \ge \mathrm{lo},\; \sum f_j y_j \le \frac{50}{3},\; \sum_j m_{ij} y_j \ge e_i,\; (m_i - 3 m_{i'})\cdot y \ge 0\}$ (where $\mathrm{lo}_j$ incorporates unary target lower bounds and $(m_i - 3 m_{i'})\cdot y \ge 0$ is `CP230.quadSquareRatio` for comparable even-difference quadratic rows, which requires only $M \ge X^{1 - o(1)} \ge 8$);
- exact 2-step rational LP feasibility across a middle permutation $\pi \in S_b$ at $H = \frac{50}{3}$;
- modular residue propagation (`peel` and `stitch`) across prime powers $3, 4, 5, 7, 8, 9, 11, 13$ with prime-power length order rule ($y_j \equiv 1 \pmod \ell$ when $e_i + 1 = \ell^k$ contributes to $j$).

The standalone script [verify_relative_50_3.py](../../experiments/cp296/verify_relative_50_3.py) ([CP296_RECEIPT.json](../../experiments/cp296/CP296_RECEIPT.json)) executes **two independent enumerators** (column-first DFS and row-first DFS, pure `Fraction` arithmetic, exact Bland-rule Phase-I Simplex) at $H = \frac{50}{3}$:
- Both enumerators produce the **exact same `10,677` canonical initial orbits** (SHA-256 `ffa3ff785982e583b4a514251fce627ac6b1dbbe28714a2525707a94b2c11422`).
- Pruning stages: `10,677 -> 9,608` (shape, `1` active round) `-> 3,107` (`peel` on `3, 5, 7, 3, 5, 7`, `16` active rounds) `-> 1,808` (`stitch[3, 5, 7]`, `6` active rounds) `-> 261` (`peel` on `4, 8, 9, 11, 13, 3, 5, 7, 11, 13`, `27` active rounds) `-> 6` (`stitch[3, 5, 7, 11, 13]`, `11` active rounds).
- Total active rounds: `44` single rounds (1 step each way) and `17` joint `stitch` rounds (2 steps each way, per [cp295 §2.1](../cp295/AUDIT_CP293_294.md)), giving trimming radius $44 + 2 \cdot 17 = \mathbf{78}$. Thus every edge in the central interval $[78, 319]$ (`242` consecutive edges) must belong to the **exact six surviving edges** between $A = (2, 2, 2, 2)$ and $B = (4, 4, 6)$:
  - $A \to B$:
    \[
       M_0 = \begin{pmatrix}0&1&1\\0&3&2\\1&0&1\\3&0&2\end{pmatrix},\quad
       M_1 = \begin{pmatrix}0&1&1\\1&0&1\\1&2&0\\2&1&4\end{pmatrix},\quad
       M_2 = \begin{pmatrix}0&1&1\\1&0&1\\1&2&2\\2&1&2\end{pmatrix};
    \]
  - $B \to A$:
    \[
       N_0 = \begin{pmatrix}0&0&0&1\\1&2&2&0\\1&0&0&1\end{pmatrix},\quad
       N_1 = \begin{pmatrix}0&0&1&2\\1&2&0&0\\1&0&1&0\end{pmatrix},\quad
       N_2 = \begin{pmatrix}0&1&1&1\\1&0&1&1\\1&1&0&0\end{pmatrix}.
    \]

### Lemma 2.2 (Algebraic height floor $H \ge 50/3$ on the six surviving edges)

*Every 2-step transition $B(t-1) \to A(t) \to B(t+1)$ drawn from $\{N_0, N_1, N_2\} \times \{M_0, M_1, M_2\}$ with coordinates $\ge 1$ and constant total height $H < 17$ obeys $H \ge \frac{50}{3}$.*

**Proof.** Let $y = (y_1, y_2, y_3) \ge 1$ be the coordinates at $B(t+1)$ and $y' = (y'_1, y'_2, y'_3) \ge 1$ at $B(t-1)$, so $4(y_1 + y_2) + 6 y_3 = H < 17$. Since $y_1, y_2, y_3 \ge 1$, we have $y_3 < (17 - 8)/6 = 3/2$ and $y_1, y_2 < (17 - 10)/4 = 7/4$. Compute the four values of $2 x_i$ at $A(t)$ in each matrix $M_r$:
- In $M_0$: $\{y_2 + y_3,\; 3 y_2 + 2 y_3,\; y_1 + y_3,\; 3 y_1 + 2 y_3\}$. Since $3 y_k + 2 y_3 \ge 5 > 7/4 + 3/2 = 13/4 > \max(y_1, y_2) + y_3$, the two largest are $3 y_1 + 2 y_3$ and $3 y_2 + 2 y_3$, whose sum is $3(y_1 + y_2) + 4 y_3$.
- In $M_1$: $\{y_2 + y_3,\; y_1 + y_3,\; y_1 + 2 y_2,\; 2 y_1 + y_2 + 4 y_3\}$. Since $y_1 - y_2 + 4 y_3 > 1 - 7/4 + 4 = 13/4 > 0$, $2 y_1 + y_2 + 4 y_3$ is strictly largest; among the other three, $(y_1 + 2 y_2) - (y_1 + y_3) = 2 y_2 - y_3 > 2 - 3/2 = 1/2 > 0$ and $(y_1 + 2 y_2) - (y_2 + y_3) = y_1 + y_2 - y_3 > 1/2 > 0$, so $y_1 + 2 y_2$ is strictly second largest; their sum is again $3(y_1 + y_2) + 4 y_3$.
- In $M_2$: $\{y_2 + y_3,\; y_1 + y_3,\; y_1 + 2 y_2 + 2 y_3,\; 2 y_1 + y_2 + 2 y_3\}$. The last two are strictly largest, summing to $3(y_1 + y_2) + 4 y_3$.

In every $N_s \in \{N_0, N_1, N_2\}$, the third row ($e = 6$) has exactly two $1$'s and two $0$'s, so $6 y'_3 = x_{i_1} + x_{i_2}$ for two distinct indices $i_1 \ne i_2$. Therefore
\[
   12 y'_3 \;=\; 2 x_{i_1} + 2 x_{i_2} \;\le\; 3(y_1 + y_2) + 4 y_3 \;=\; \frac{3}{4}(H - 6 y_3) + 4 y_3 \;=\; \frac{3}{4} H - \frac{1}{2} y_3.
\]
Using $y'_3 \ge 1$ and $y_3 \ge 1$ gives $\frac{3}{4} H \ge 12 y'_3 + \frac{1}{2} y_3 \ge \frac{25}{2}$, hence $H \ge \frac{50}{3}$. $\square$

Since $[78, 319]$ contains a `B -> A -> B` transition (using total radius $78 + 1 = 79$, needing only $159 \le 398$ eligible edges), Lemma 2.2 contradicts $H \le H_* < \frac{50}{3}$ and proves Theorem 1. $\square$

---

## 3. Proof of Theorem 2

**Part 1 ($\lambda > \frac{3}{50}$, no $\mathcal M$).** Suppose for contradiction there exists a sequence of orbits obeying (1) with floor $\lambda > \frac{3}{50}$ and lengths $N \to \infty$. On any disconnected subinterval $[u, v]$, some closed parallel component has mass $s \le 1/2$ and evolves by $\sigma$ on its own; normalizing its weights by $s$ gives floor $\lambda/s \ge 2\lambda > \frac{3}{25} > \frac{1}{16}$, so audited [cp294 §2](../cp294/RELATIVE_BOUNDARY.md) (or [cp280 Theorem 1 Part 1](../cp280/SEPARATION_REPAIR.md)) bounds $v - u \le L(1/16) = O(1)$. Hence greedy shortest connected prefixes produce $r \to \infty$ disjoint connected intervals. By [cp238](../cp238_work/FINAL_VERIFICATION_AUDIT.md), $\log N = o(H)$ uniformly ($H = \log a_N \to \infty$). Let $W$ be the start of the last $r_\lambda := \lceil 1/\lambda \rceil + 1 \le 18$ disjoint connected intervals. By [cp278 §3](../cp278_draft/CONNECTIONS.md) (which uses only $\lambda$, no $\mathcal M$), $x_{ti} = (\log p_{ti})/w_{ti} \ge \frac{1}{2} c_\lambda H$ for all $t \le W$, giving $p_{ti} \ge \exp(\frac{1}{2}\lambda c_\lambda H)$ and total Euler drift $\Delta = O_\lambda(N e^{-\frac{1}{2}\lambda c_\lambda H}) = o(1)$ on $[0, W)$. Put $H' := \log a_W = \bar x_W \asymp_\lambda H \to \infty$. Between date $400$ and $W$ lie at least $r - 400 - r_\lambda \to \infty$ disjoint connected intervals, so backward contraction (`cp278` §2, factor $\rho_\lambda < 1$) gives $\|x_t\|_* = o(H')$ and $H' - o(1) \le \bar x_t \le H'$, hence $x_{ti} = (1 + o(1)) H'$ uniformly on $0 \le t \le 400$. Setting $H_* := 1/\lambda < \frac{50}{3}$ and $X := \exp(H'/H_*) = \exp(\lambda H') \to \infty$ yields $p_{ti} = \exp(w_{ti} x_{ti}) \ge X^{1 - o(1)}$ and $a_t \le a_W = X^{H_*}$ on $0 \le t \le 400$, contradicting Theorem 1.

**Part 2 (General real weights with finite $\mathcal M$).** Put $k := \lfloor 3/(50\lambda) \rfloor \ge 1$, so $\lambda_* := (k + 1)\lambda > \frac{3}{50}$ depends only on $\lambda$. Apply the downward group-count induction of [cp280 §2 Part 2](../cp280/SEPARATION_REPAIR.md), halting at $g \ge k + 1$ parallel groups: some group has mass $s_* \le 1/(k+1)$, so normalizing raises its floor to $\lambda/s_* \ge \lambda_* > \frac{3}{50}$ and Part 1 bounds $N \le L(\lambda_*)$ uniformly without needing $\mathcal M$. Downward induction over $g = k, \dots, 1$ using `cp278` Theorem 1 yields $N \ll_{\lambda, \mathcal M} (1 + H)^k$. To verify $\lfloor 3/(50\lambda)\rfloor \le \lceil 1/(16\lambda)\rceil - 1$: if $1/(16\lambda) = m \in \mathbb Z$, then $3/(50\lambda) = \frac{48}{50} m < m$ so $\lfloor 3/(50\lambda)\rfloor \le m - 1$; if $1/(16\lambda) \notin \mathbb Z$, then $3/(50\lambda) < 1/(16\lambda) < \lceil 1/(16\lambda)\rceil$, so $\lfloor 3/(50\lambda)\rfloor \le \lceil 1/(16\lambda)\rceil - 1$.

**Part 3 (Finite real weight palettes).** Check the halving identity $d_{50/3}(\lambda_0) = 1 + d_{50/3}(2\lambda_0)$ for $\lambda_0 \le 3/50$: when $3/100 < \lambda_0 \le 3/50$, $2\lambda_0 > 3/50$ gives $d_{50/3}(2\lambda_0) = 0$ and $\log_2(3/(50\lambda_0)) \in [0, 1)$ gives $d_{50/3}(\lambda_0) = 1$; when $\lambda_0 \le 3/100$, $2\lambda_0 \le 3/50$ gives $d_{50/3}(2\lambda_0) = 1 + \lfloor \log_2(3/(100\lambda_0))\rfloor = d_{50/3}(\lambda_0) - 1$. The induction on $d_{50/3}(\lambda_0)$ using the finite sub-half mass set $\mathcal S_{\le 1/2}(\mathcal W)$ from [cp280 §3](../cp280/SEPARATION_REPAIR.md) (audited in `cp284`) with base case Part 1 proves (3). $\square$

---

## 4. Proof of Theorem 3 (Sharpness Barrier at $50/3$)

Part 1 is a direct finite check (verified in `verify_relative_50_3.py`). Notice that $M_{AB} = M_1$ and $M_{BA}$ is a row/column permutation of $N_1$: on $A$, $2 w_A = \frac{1}{300}(38, 46, 68, 148)$ equals $M_{AB} w_B$, and on $B$, $e_B \odot w_B = \frac{1}{300}(112, 80, 108)$ equals $M_{BA} w_A$.

**Part 2 (Exact backward nonlinear Euler integration).** For each pair $(e, w)$ occurring on $A$ or $B$, define on $[(\log 2)/w, \infty)$:
\[
   d_{e, w}(x) := \frac{1}{e w}\log\!\left(\sum_{k=0}^e e^{-k w x}\right), \qquad f_{e, w}(x) := x + d_{e, w}(x).
\]
For $u = e^{-w x} \le \frac{1}{2}$ (which holds for $x \ge (\log 2)/w$), $\sum_{k=1}^e u^k < 2 u$ and $\sum_{k=1}^e k u^k \le 4 u$, so
\[
   0 < d_{e, w}(x) < \frac{2}{e w} e^{-w x} \le \frac{50}{3} e^{-(3/50)x}, \qquad
   f'_{e, w}(x) = 1 - \frac{\sum_{k=1}^e k u^k}{e \sum_{k=0}^e u^k} \ge 1 - \frac{4 u}{2} \ge \frac{1}{2} > 0
\]
for $u \le 1/4$ ($x \ge \frac{50}{3}\log 4$). Hence $f_{e, w}$ is strictly increasing on $[\frac{50}{3}\log 4, \infty)$. Given any $N \ge 1$, choose $H_0(N)$ large enough that $H - 1 \ge \frac{50}{3}\log 4$ and $N \cdot \frac{50}{3} e^{-(3/50)(H - 1)} \le \frac{1}{2}$ for all $H \ge H_0(N)$. Let $P_t$ be the row-stochastic transition matrix $(P_t)_{ij} = (M_t)_{ij} w_{t+1,j}/(e_{ti} w_{ti})$ (alternating between $M_{AB}$ and $M_{BA}$). Initialize $x_{N, i} = H$ for all $i$. By backward induction on $t = N - 1, \dots, 0$, assuming $|x_{t+1, j} - H| \le (N - t - 1)\frac{50}{3} e^{-(3/50)(H-1)} \le \frac{1}{2}$, row stochasticity gives $(P_t x_{t+1})_i \ge H - \frac{1}{2} > f_{e_{ti}, w_{ti}}(H - 1)$, so there is a unique $x_{ti} > H - 1$ satisfying $f_{e_{ti}, w_{ti}}(x_{ti}) = (P_t x_{t+1})_i$, with $|x_{ti} - H| \le (N - t)\frac{50}{3} e^{-(3/50)(H - 1)}$. Setting $p_{ti} := \exp(w_{ti} x_{ti}) > 1$ yields the exact polynomial identities $U_{e_{ti}+1}(p_{ti}) = \prod_j p_{t+1,j}^{(M_t)_{ij}}$. Since the weights on $A$ and on $B$ are pairwise distinct with minimum gap $\frac{1}{150}$, for large $H$ the numbers $p_{ti}$ at each layer are strictly distinct, satisfy $\log p_{ti} = w_{ti} H + O(N e^{-(3/50)H}) \ge \frac{3}{50} H - o(1)$, and satisfy $\sum_i e_{ti}\log p_{ti} \le H = \frac{50}{3}\log X$ at $X = \exp(\frac{3}{50} H)$.

**Part 3 (Local congruence verification).** `verify_relative_50_3.py` verifies directly the exact fixed point $X \equiv (59, 59, 17, 17)$, $Y \equiv (11, 11, 31) \pmod{64}$ for $(M_{AB}, M_{BA})$ (lifting to 100 solutions mod $1024$ in scratch), the exact fixed point $X \equiv (3, 5, 1, 1)$, $Y \equiv (5, 3, 2) \pmod 7$ (with the two $e = 4$ rows of $M_{BA}$ swapped), and the 60-digit Euler integration ($N = 200$, $H = 1500$, max log residual $7.97 \times 10^{-59}$).

**Scope of Theorem 3.** This constructs a real-valued and local $p$-adic barrier (not actual prime integers). It proves that no refinement of relative height polytopes, `CP230.quadSquareRatio`, `cp232` fixed-degree power exclusions, `cp290` equal-weight collisions / unary chains, or fixed-modulus congruence pruning can push Theorem 1's relative-window exclusion past $H^* = \frac{50}{3}$ (or Theorem 2's constant residence floor to $\lambda \le \frac{3}{50}$).

*(Control note on integer relative closeness at $s = 18$.)* Exploratory relative-closeness pruning on integer weights of total $s = 18$ (dropping `cp290`'s equal-weight collisions) also retains an explicit 5-edge local barrier between `((2,1),(4,1)^4)` and `((2,1),(2,2),(6,1)^2)` surviving moduli `3..19` and composite modulus `105`. Thus `cp290`'s equal-weight collisions were genuinely needed for $s = 18$, whereas odd integer totals bypass this completely by Theorem 4 below.

---

## 5. Proof of Theorem 4 (Odd-Slot Parity Collapse)

Fix an **odd** integer $s \ge 3$.

**Step 1 (Bounded number of disjoint connected intervals).** Suppose for contradiction that there exists a sequence of actual $\sigma$-orbit intervals $a_0, \dots, a_N$ ($a_0 > 1$, $N \to \infty$) admitting positive integer balanced weights $w_{ti} \in \mathbb Z_{\ge 1}$ of total $\sum_i e_{ti} w_{ti} = s$ such that each orbit contains at least $r \ge s + 2$ disjoint connected intervals $[t_0, t_1], \dots, [t_{r-1}, t_r]$ (each of length $\ge 1$ step). Let $W := t_{r - (s + 1)}$ be the start date of the last $s + 1$ of these connected intervals. Since $r - (s + 1) \ge 1$ and each interval has at least $1$ step, we have $W \ge 1$, so both $t = 0$ and $t = 1$ satisfy $t \le W$.

Put $H := \log a_N$. Because $a_0 > 1$ and $N \to \infty$, Comparator-accepted uniform superpolynomial growth [cp238](../cp238_work/FINAL_VERIFICATION_AUDIT.md) gives $\log N = o(H)$ uniformly over all seeds $a_0 > 1$, and $H \to \infty$. Normalize the weights to $\tilde w_{ti} := w_{ti}/s \ge \frac{1}{s} =: \lambda$. Note $\lceil 1/\lambda \rceil + 1 = s + 1$, matching the $s + 1$ disjoint connected intervals in $[W, N]$. Applying the backward support propagation and induction of [cp278 §3](../cp278_draft/CONNECTIONS.md) (which assumes no parity restriction and uses $0 < d_{ti} \le \min(\log 2, 2/p_{ti})/\lambda$, valid for all primes $p \ge 2$ and exponents $e \ge 1$), for all sufficiently large $N$ every prime factor $p_{ti}$ at every date $t \le W$ satisfies
\[
   \log p_{ti} \;=\; \tilde w_{ti} x_{ti} \;\ge\; \frac{1}{2 s} c_{1/s} H \;\longrightarrow\; \infty \qquad \left(c_{1/s} = s^{-(s+1)}\right).
\]
In particular, for sufficiently large $N$, every prime factor of $a_0$ and every prime factor of $a_1 = \sigma(a_0)$ exceeds $2$. Thus $a_0$ and $\sigma(a_0)$ are both odd, which forces every exponent $e_{0, i}$ in $a_0$ to be even (as $\sigma(p^e) \equiv e + 1 \pmod 2$ for odd primes $p$). Therefore $s = \sum_i e_{0, i} w_{0, i}$ is even, contradicting that $s$ is odd.

Hence there exists an absolute constant $N_0(s)$ depending only on $s$ such that every integer-slot orbit of odd total $s$ with length $N \ge N_0(s)$ contains at most $s + 1$ disjoint connected intervals.

**Step 2 (Zero-loss separation recursion).** Let $a_0, \dots, a_N$ be any integer-slot orbit of odd total $s$ with $N \ge N_0(s)$ and $\log a_N \le H$. Greedily extract successive shortest connected prefixes $[u_0, u_1], \dots, [u_{r-1}, u_r]$ starting at $u_0 = 0$; by Step 1, $r \le s + 1$. Each truncated prefix $[u_{m-1}, u_m - 1]$ (when $u_m > u_{m-1} + 1$) and the final remainder $[u_r, N]$ (when $u_r < N$) is disconnected. On any nonempty disconnected interval $[u, v]$, every connected component $G$ is nonempty at every date (every vertex has positive out-degree at $t < v$ and positive in-degree at $t > u$), evolves independently by $a_{t+1}^{(G)} = \sigma(a_t^{(G)})$ with $a_u^{(G)} > 1$ and $\log a_v^{(G)} \le \log a_N \le H$, and carries a constant positive **integer** total $s_G = \sum_{i \in G_t} e_{ti} w_{ti} \in \mathbb Z_{\ge 1}$. Because there are at least two components with $\sum_G s_G = s$, some component has integer total $m = s_G \le \lfloor s/2 \rfloor = (s - 1)/2$, giving $v - u \le L_{\rm int}(m; H)$. Counting the $r$ bridge steps and at most $r + 1$ disconnected pieces gives
\[
   N \;\le\; r + (r + 1)\max_{1 \le m \le (s - 1)/2} L_{\rm int}(m; H) \;\le\; (s + 1) + (s + 2)\max_{1 \le m \le (s - 1)/2} L_{\rm int}(m; H),
\]
proving (5).

**Step 3 (Bootstrap consequences).**
1. By audited [cp294 §2](../cp294/RELATIVE_BOUNDARY.md), $L_{\rm int}(m; H) = O(1)$ for every $1 \le m \le 16$.
2. Applying (5) to odd $s \in \{17, 19, 21, 23, 25, 27, 29, 31, 33\}$ (where $(s - 1)/2 \le 16$) immediately yields $L_{\rm int}(s; H) = O_s(1)$.
3. Applying (5) to $s = 35$ (where $(35 - 1)/2 = 17$, and every $1 \le m \le 17$ now satisfies $L_{\rm int}(m; H) = O(1)$) yields $L_{\rm int}(35; H) = O(1)$.
4. By audited [cp290 Theorem 3](../cp290/REAL_BOUNDARY_AND_RESULTANTS.md) (`cp292` pass), $L_{\rm int}(m; H) = O(1 + H)$ for every $1 \le m \le 43$. Applying (5) to every odd $s \in \{37, 39, \dots, 87\}$ (where $(s - 1)/2 \le 43$) immediately yields $L_{\rm int}(s; H) = O_s(1 + H)$. $\square$

---

## 6. Reproduction and Open Obstacles

Run from `<checkout-root>` with pinned Windows CPython `3.12.13`, `mpmath 1.3.0`, assertions enabled:

```powershell
.\computation\.venv\Scripts\python.exe -I -B -u research/experiments/cp296/verify_relative_50_3.py
```

Exited `0` in `248.5s` and wrote [CP296_RECEIPT.json](../../experiments/cp296/CP296_RECEIPT.json): exact two-way orbit agreement on `10,677` orbits (`ffa3ff785982e583b4a514251fce627ac6b1dbbe28714a2525707a94b2c11422`), `6` surviving edges at $H = 50/3$ (`44` active single rounds, `17` active joint rounds, radius `79`, needing `159 <= 398` eligible edges), all `9` `B -> A -> B` pairs infeasible below $50/3$ (`7` feasible at exact $50/3$), 60-digit Euler barrier residual `7.97e-59`, verified mod 64 and mod 7 fixed points, and odd-slot collapse table checked through $s \le 200$.

**What remains open.** Neither unconditional exponential growth ($\liminf L_T / T > 0$) for every fixed seed nor full Erdős #410 ($L_T / T \to \infty$) follows from Theorems 1–4. Theorem 3 pinpoints the exact local wall of the real-weight constant-residence method at $\lambda^* = 3/50$ ($H^* = 50/3$). Unrestricted orbits can still evade all uniform weight floors via growing-exponent diffuse clouds (`cp291`/`cp293`) or arbitrarily small real weights.
