# Independent Audit of cp285–cp288 and Cross-Check of cp284

Gemini solo independent pre-repair audit (paper proofs and exact computational verification) of Codex's eight provisional solver claims across `cp285`–`cp288` (`cp285.json`–`cp288.json`) and cross-check of Codex's pre-repair audit `cp284` (`cp284.json`). All submitted originals remain unaltered.

## Target and Verdict Summary

For every fixed natural seed $n > 1$, let $a_0(n) = n$, $a_{t+1}(n) = \sigma(a_t(n))$ (inclusive sum of positive divisors), and $L_t = \log a_t(n)$. Full Erdős Problem #410 asks whether $a_k(n)^{1/k} \to \infty$ (equivalently $L_k / k \to \infty$) for every fixed $n > 1$; the full negation requires a fixed seed $n > 1$ and finite ceiling $C$ met at arbitrarily large $k$. The immediate milestone is unconditional exponential growth $\liminf_{k \to \infty} L_k / k > 0$ for every fixed $n > 1$. Both remain open. Only `cp238`'s uniform superpolynomial growth theorem (`Audit238.uniformSuperpolynomial`) carries protected Comparator acceptance. [1990 problem, p. 169 (iii)](https://math.dartmouth.edu/~carlp/iterate.pdf#page=6) · [Frozen statement](../../../reference/410.lean) · [Target types](../../Research410/Targets.lean) · [cp238 audit](../cp238_work/FINAL_VERIFICATION_AUDIT.md)

| Claim ID | Verdict | Summary |
|---|---|---|
| `E410-cp285-positive-moment` | **Paper pass** | Uniform absolute $c > 0$ for all $\alpha \ge 1$ with unit coefficient on signed endpoint, gain, and surplus inside the bracket of `cp281 (3b)`. |
| `E410-cp285-cutoff-integral` | **Paper pass** | Prime-count integrand $1/\log(1 + 1/\Phi(x)) \le \Phi(x) + 1/2$ yields strict asymptotic improvement over `cp283` Theorem 4 line 104, recovering the old coefficient eventually with zero loss. |
| `E410-cp285-cascade` | **Paper pass** | Exact level-$j$ count $\binom{m}{k-j+1}$, maximal-run cap $m$, coordinate-$\ell$ pair seminorm on every nontrivial component, and mod-3 exclusion of two consecutive all-eight prime steps avoiding 3 all hold. |
| `E410-cp286-competing` | **Paper pass** | Joint quadratic-supplier bound, substochastic maximum principle, and cover-preserving collision bound $O(1 + \log p_{\max})$ on all lifts of both `cp281` graphs hold (blocks chosen starting on a high layer). |
| `E410-cp286-rewiring` | **Paper pass** | Unnormalized ordered dispersion gives $J \ll_{a,b} S L_N$; three qualifying contacts per seven on both tables yield $N \ll 1 + L_N$ for arbitrary rewirings, populations, and span. |
| `E410-cp287-critical-span` | **Paper pass** | Boundary tagging, count budget through $407/250 < 44/27$, mod-30 double-endpoint gap $u > 16r$ ($k \ge 17$), exact critical identity $X^{59/12} = 256 P^8$, $4\times$ amplification on eights, and single-charge run accounting give $N \le C(1 + \log a_N)$ with an absolute constant through $X = 16^{24/59} P^{96/59}$. |
| `E410-cp288-close16` | **Paper & independent computation pass** | All analytic, order, power-test, column-test, and modular-pruning steps hold. An independent column-based, exact $S_A \times S_B$-orbit, forward discrete-log implementation independently confirms `final = 0` at $S = 4, 6, 8, 10, 12, 14, 16$ and reconciles `weight_graph.py`'s conservative pairwise-lex symmetry filter (2471 submitted reps = 2245 unique orbits + 226 isomorphic duplicates; `experimental_core.json`: 88 submitted = 63 unique orbits + 25 duplicates). |
| `E410-cp288-integer35` | **Paper pass** | Weak contraction prefix with $O(\log(2+H))$ reserved connected intervals, backward support propagation across remainder $[t_K, N]$ using uniform `cp238`, absolute-closeness inheritance on prefix sub-half components, and `cp278` Theorem 1 piece count prove $N = O(\log(2+H))$ for $s \in \{16, 17\}$ and $N = O(1 + H)$ for $18 \le s \le 35$. |
| `cp284` cross-check | **Confirmed** | All 13 verdicts on `cp280`–`cp283`, all three qualifications, the duplicate-row witnesses on unlifted `cp281` graphs, and the `cp279` cross-check stand cleanly. |

No consequential mathematical or computational defect was found in `cp285`–`cp288`. Two minor expository precisions are recorded below (phase start of 4-step blocks in `cp286` §2, and exact integer slack $16u \le s - 1 < H - 1$ for non-integer $H$ in `cp287` §2), plus the full symmetry-convention reconciliation for `cp288`. None affects any theorem statement or proof validity.

---

## 1. Cross-Check of cp284

We re-verified [cp284/AUDIT_CP280_283.md](../cp284/AUDIT_CP280_283.md) against `cp280`–`cp283` and raw receipts (`research/experiments/cp284_audit/CP281_WITNESSES.json`, tested independently in `audit_cp285_288.py`):

1. **Three qualifications on `cp280`–`cp283`:** All three are genuinely valid.
   - `cp280` line 43: whole-horizon level-$j$ count is $\binom{m}{k-j+1}$ (for $k = 1, m = 4$: 6 occurrences of level 0 vs 4 global bridges), not $m$; and at $k = \ell = 2$, a bridge component $\{000, 010, 100, 110\}$ lacks a bit-0 pair (though it still has a bit-2 pair).
   - `cp281` line 162: factoring a common implied constant outside the bracket of `(3b)` without controlling the sign of $\log(h_{\max}(m)/h_{\max}(0))$ was an unjustified algebraic step.
   - `cp283` Theorem 4 line 104: deriving the exact leading coefficient with bounded additive loss $O(1)$ from $\liminf A_T \ge \delta$ alone was unsupported (witnessed by $A_T = \frac{1}{2} - \frac{1}{4} T^{-1/4}$).
2. **Duplicate outgoing rows in unlifted `cp281` graphs:** Confirmed directly from `CP281_WITNESSES.json` without importing `cp281` code: `adjH96[16] == adjH96[24] == [0, 28, 36]` and `adjL23[16] == adjL23[20] == [0, 8, 16]`. Strict monotonicity of $G(p)$ and $F(q)$ excludes both unlifted base graphs over distinct primes.
3. **Remaining verdicts and `cp279` cross-check:** All 10 unqualified passes, the scope note on `cp282` Theorem 2 for $B > 1$, and the `cp279` cross-check stand cleanly.

---

## 2. Audit of cp285 (`REPAIRS.md`)

### 2.1 `E410-cp285-positive-moment` (§1) — Paper pass
In the notation of [cp281 §§1–2](../cp281/DUAL_SURPLUS_AND_THRESHOLD.md), every high prime in a clean chain satisfies $h \ge 7$ (since $h > 5$ and $h \equiv 1 \pmod 3$), and the $c_h$ endpoints $r_1, \dots, r_{c_h}$ of row $h$ satisfy $\prod_{j=1}^{c_h} r_j > h^8$. By AM–GM on $\widetilde J_h^{(\alpha)} = \frac{1}{8}\sum_{j=1}^{c_h} (r_j/h)^\alpha$:
$$\widetilde J_h^{(\alpha)} \ge \frac{c_h}{8}\left(\prod_{j=1}^{c_h} \frac{r_j}{h}\right)^{\alpha/c_h} > \frac{c_h}{8} h^{\alpha(8/c_h - 1)}.$$
- For $1 \le c_h \le 7$ and $\alpha \ge 1$: $\widetilde J_h^{(\alpha)} > (c_h/8) 7^{8/c_h - 1} \ge \frac{7}{8} 7^{1/7} \approx 1.155411 > 1$ (all seven values checked in `AUDIT_CHECKS.json`), so $\log \widetilde J_h^{(\alpha)} > 0$.
- For $c_h = 8$: $\log \widetilde J_h^{(\alpha)} > 0$.
- For $c_h \ge 9$: $\log \widetilde J_h^{(\alpha)} > \log(c_h/8) - \alpha(1 - 8/c_h)\log h \ge \log(9/8) - \alpha(1 - 8/c_h)\log h$.

Since full columns give $W'/W = \sum_h (h^\alpha / W)\widetilde J_h^{(\alpha)}$, Jensen's inequality on $\log$ yields $\log(W'/W) + \alpha C^+ \ge U \log(9/8)$. Adding $\alpha\eta/8 = \alpha(M' - M) > 0$: if $U > \epsilon$ or $\alpha\eta > \epsilon$, then $\log(W'/W) + \alpha(M' - M) + \alpha C^+ \ge \min(\epsilon \log(9/8), \epsilon/8)$; otherwise `cp281 (1b)` (verified at `cp284` with absolute $\epsilon, \gamma$ independent of $\alpha \ge 1$) gives $\log(W'/W) \ge \log(1 + \gamma)$, so the same sum is $\ge \log(1 + \gamma)$ because $M' - M \ge 0$ and $C^+ \ge 0$. Taking $c = \min(\epsilon \log(9/8), \epsilon/8, \log(1+\gamma))$ (absolute, uniform in $\alpha \ge 1$), summing over $0 \le i < m$, and applying $W_m \le B_m h_{\max}(m)^\alpha$ and $W_0 \ge h_{\max}(0)^\alpha$ gives
$$c m \le \log B_m + \alpha\left(\log\frac{h_{\max}(m)}{h_{\max}(0)} + M_m - M_0 + \sum_{i < m} C_i^+(\alpha)\right)$$
with unit coefficient on all three bracketed terms regardless of the sign of $\log(h_{\max}(m)/h_{\max}(0))$.

### 2.2 `E410-cp285-cutoff-integral` (§2) — Paper pass
At date $t$, let $k_t(Y)$ be the number of occupied primes $p \le Y$. Every such prime contributes $\log(\sigma(p^{e_p})/p^{e_p}) \ge \log(1 + 1/p) \ge \log(1 + 1/Y)$ to $g_t = L_{t+1} - L_t$, hence $k_t(Y) \le g_t / \log(1 + 1/Y)$. Since $\mu_t(Y) \le k_t(Y) X_t(Y)/L_t \le k_t(Y)$ (including when $k_t(Y) = 0$), and $x \mapsto 1/\log(1 + 1/\Phi(x))$ is positive and nondecreasing on $[L_t, L_{t+1}]$, left-endpoint comparison gives
$$\sum_{t < T} \mu_t(\Phi(L_t)) \le \int_{L_0}^{L_T} \frac{dx}{\log(1 + 1/\Phi(x))}.$$
For $v > 0$, $\frac{d}{dv}(\log(1+v) - \frac{2v}{2+v}) = \frac{v^2}{(1+v)(2+v)^2} > 0$ (also verified at 50-digit precision in `mpmath`), yielding $1/\log(1 + 1/u) \le u + 1/2$ for all $u > 0$. Setting $\Phi(x) = x^B$ ($B > 0$) gives $T A_T \le L_T^{B+1}/(B+1) + L_T/2$. Since $L_T \to \infty$ ($a_{t+1} > a_t$), $L_T / L_T^{B+1} \to 0$, so $\liminf A_T \ge \delta > 0$ implies $\liminf L_T / T^{1/(B+1)} \ge ((B+1)\delta)^{1/(B+1)}$. Because $c_{\rm gain} = (2\log(3/2))^{-1} \approx 1.233 > 1$, this strictly exceeds the `cp283` Theorem 4 line 104 coefficient and therefore implies the printed old-coefficient lower bound holds eventually with zero additive loss; no bounded additive loss at the new coefficient is claimed.

### 2.3 `E410-cp285-cascade` (§3) — Paper pass
In the `cp280` recursive schedule $\mathcal S(k, m)$, the total count of level-$j$ steps satisfies $N(k, m, j) = \sum_{r=1}^{m-1} N(k-1, r, j) = \binom{m}{k - j + 1}$ (checked exactly for $0 \le k \le 4, 1 \le m \le 8, 0 \le j \le k$ in `AUDIT_CHECKS.json`). Any two distinct depth-$j$ recursive calls are separated by a step of level $> j$, so every contiguous run of levels $\le j$ lies inside one depth-$j$ call (of parameter $r \le m$) and contains at most $m$ level-$j$ steps. On any interval of $\ge 1$ step, positive diagonals preserve components throughout the interval; picking any step of level $\ell$ gives a coordinate-$\ell$ single-bit pair inside every block, whose linear gap is $\ge 2\theta$ (`cp280` Lemma 1) and whose nonlinear gap is $\ge \theta$, yielding the `(6)` seminorm lower bound $\sqrt{4w}\,w e^{\varepsilon w H}$ with $\ge 16$ slots on every nontrivial component. Finally, if $p > 3$ is prime and $q > 3$ divides $U_8(p) = (p^9 - 1)/(p - 1)$, then $\operatorname{ord}_q(p) \in \{3, 9\}$ (order 1 would force $q \mid 9$), hence $q \equiv 1 \pmod 3$, forcing $3 \mid U_8(q)$; thus two consecutive all-eight prime steps avoiding 3 are impossible at any width.

---

## 3. Audit of cp286 (`COMPETING_SUPPLIERS.md`)

### 3.1 `E410-cp286-competing` (§§1–2) — Paper pass
1. **Joint supplier dichotomy (§1):** Let $r > 5$ be prime with $r \equiv 1 \pmod 3$, and $q_1 < q_2$ distinct odd primes $\equiv 2 \pmod 3$ with $r \mid F(q_i) = q_i^2 + q_i + 1$. Modulo $r$, either $q_1 \equiv q_2$ (then $q_2 - q_1 \equiv 0 \pmod{6r} \implies q_2 - q_1 \ge 6r$) or $q_1 + q_2 + 1 \equiv 0 \pmod r$. In the latter case $q_1 + q_2 + 1$ is odd and $\equiv 2 \pmod 3$, while $r \equiv 1 \pmod 6$, so $(q_1 + q_2 + 1)/r \equiv 5 \pmod 6$, forcing $q_1 + q_2 + 1 \ge 5r$. Hence $q_2 \le 2r$ is impossible (both $q_2 - q_1 < 2r < 6r$ and $q_1 + q_2 + 1 < 4r + 1 < 5r$), and $q_1 < r$ forces $q_2 \ge \min(q_1 + 6r, 5r - 1 - q_1) > 4r - 1$, hence $q_2 > 4r$ by parity. Verified across all 45 primes $7 \le r < 500$ with $r \equiv 1 \pmod 3$. Distinct outputs of $F(q) = rs$ hold because $q^2 < F(q) < (q+1)^2$.
2. **Maximum principle and cover exclusion (§2):** Under $x_i \le \sum_j P_{ij} x'_j$ with $P_{ij} = m_{ij} w'_j / (e_i w_i)$, $\sum_j P_{ij} \le 1$, and nonzero entries $\ge \kappa = a/(Eb)$, $X_t = \max_i x_{ti}$ is nondecreasing on nonempty layers. On $[t, t+k]$, backward induction along any path of length $d \le k$ from a maximizer at $t$ yields $X_{t+k} - x_v \le \kappa^{-d}(X_{t+k} - X_t)$ (using $(1 - \sum_j P_{ij}) X_{t+k} \ge 0$). If $v = r$ receives two distinct clean quadratic suppliers $q_1 < q_2$ on layers of $[t, t+k]$ with $w_{q_i} \le w_r$, then $q_2 > 2r$ gives $X_{t+k} - x_r \ge x_{q_2} - x_r \ge (\log 2)/b$, hence $X_{t+k} - X_t \ge \kappa^k (\log 2)/b$.
   - *Expository precision:* On the alternating high/low graphs of `cp281 §4` and their finite covers, taking each disjoint 4-step block (2 high returns) to start at a **high** date ensures the block-start maximizer is a high vertex, which reaches a lightest high (weight 59 or 14) in 1 return and a target of weight 72 (or 17) at step $t+4$, while the competing supplier of weight 68 (or 16) sits at layer $t+3 \in [t, t+4]$ (hence $x_{q_2} \le X_{t+3} \le X_{t+4}$). Independent verification directly against `research/experiments/cp284_audit/CP281_WITNESSES.json` confirms every reachability and collision index (`96/59`: target `48+i` hit by `20+i` and `12+i` for $0 \le i < 8$; `23/14`: target `16+i` hit by `8+i` and `4+i` for $0 \le i < 4$). Every finite graph cover preserves these incoming incidences, giving $N = O(1 + \log p_{\max})$ uniformly in cover size and independent of prime span.

### 3.2 `E410-cp286-rewiring` (§§3–5) — Paper pass
With exact row balance $\sum_j u_{ij} = \mu_i = e_i w_i$, full columns $\sum_i u_{ij} = \mu'_j$, constant total $S = \sum_i \mu_i \ge a$, and $z_i = x_i + g_i/\mu_i$, splitting $D_{t+1} = \sum_{i,i',j,l} u_{ij} u_{i'l} |x'_j - x'_l|$ into $i = i'$ and $i \ne i'$ and applying triangle inequality on $i \ne i'$ yields
$$\sum_{i,j,l} u_{ij} u_{il} |x'_j - x'_l| \le D_{t+1} - D_t + 2 S \sum_i g_i.$$
The left-hand side bounds $\sum_{i,j} \mu_i u_{ij} |x'_j - z_i|$; replacing $z_i$ by $x_i$ adds $\sum_i g_i$, and dividing by $\mu_i \ge a$ yields $\sum_{i,j} u_{ij} |x'_j - x_i| \le a^{-1}(D_{t+1} - D_t + 2 S \sum_i g_i) + \sum_i g_i$. Summing over $0 \le t < N$ with $D_N \le 2 S L_N$ and $\sum g_i = L_N - L_0$ yields $J \ll_{a,b} S L_N$, since each excess qualifying supplier at $r$ satisfies $x_q - x_r \ge (\log 2)/b$ with edge mass $u_{qr} \ge a$.

Both outgoing tables were reconstructed independently from scratch (and `check_roles.py` replayed with exit 0, matching qualifying contacts `3, 3, 2` for `96/59`, `23/14`, `5/3`). On both `96/59` and `23/14`, every high row reaches the lightest high (giving $8 z_{i+1} \ge B_i$), full columns give $8(B_{i+1} - B_i) = h_i - z_i$, and each count-seven row sends to two doubles delivering 3 copies of count-nine targets with low weight $\le$ target weight. Because each low double has column capacity 2 and distinct outputs ($F(q) = rs$ with $r < s$), the count-nine targets at $i+1$ receive at least $3 z_i / 2$ distinct qualifying low-to-high edges. Summing and substituting $\sum_{i<m} h_{i+1} = \sum_{i<m} (z_i + 8(B_{i+1} - B_i)) + h_m - h_0$ gives the exact telescope
$$J \ge \sum_{i < m} \left(\frac{3}{2} z_i - h_{i+1}\right) = \frac{1}{2}\sum_{i < m} z_i + 8(B_0 - B_m) + h_0 - h_m.$$
With $4 a B_i \le S \le 4 b B_i$ and $\sum_{i<m} z_i \ge \frac{1}{8}\sum_{i=0}^{m-2} B_i$, this gives $J \ge c m S - C S$, hence $N \ll 1 + L_N$ with an absolute constant for arbitrary rewirings, varying populations, and arbitrary prime span. The generalized $k$-step reachability remark at the end of §4 also checks by bounding paths ending at a seven by $8^j$.

---

## 4. Audit of cp287 (`ENDPOINT.md`)

### `E410-cp287-critical-span` (§§1–4) — Paper pass
Every step of the endpoint proof was checked line by line and tested arithmetically (`AUDIT_CHECKS.json`):

1. **Boundary tagging and full columns (§1):** Every prime on $[0, N]$ exceeds $P_0 > 5$ with exponent in $\{2, 4\}$. If date $1$ has a high prime ($e=4$), set $t_0 = 1$; otherwise date $1$ has a low prime ($e=2$) feeding a nonempty high set at date $2$, so set $t_0 = 2$. At $t_0 = 1$, no exponent-4 prime at date $0$ can feed a high prime at date $1$ (its factor would be $\equiv 1 \pmod 5$ and yield $5 \mid a_2$, impossible for $2 \le N$), and every factor of an exponent-2 prime at date $0$ is $\equiv 1 \pmod 3$, hence forced to exponent $4$ at date $1$. Thus every tagged high date $t = t_0 + 2i \le N - 3$ ($0 \le i \le m$) has both a full incoming quadratic step and full outgoing two-step counts tested at $t + 3 \le N$, with $N \le 2m + 6$.
2. **Count budget up to $\beta \le 407/250 < 44/27$ (§1):** Exact `Fraction` checks confirm $96/59 < 407/250 < 44/27$, $8\beta - 8 < 11/2$ (at most 5 factors in a quartic, all doubles if 5), $3(2\beta - 2) < 4$ (a 3-factor quartic cannot have 3 doubles), $2 - \beta/2 > \beta - 1/2$ (larger double $Q$ of a seven is selected), and $11 - 6\beta > 3\beta/4$ (if smaller double $q$ of a seven is unselected, then $Q > P^{9/2 - 2\beta - o(1)}$ has both endpoints $> X^{3/4}$, hence both tens; note also $q = Q$ is impossible in the unselected case). Since each selected double receives at most 2 copies and larger endpoints inject (`cp286` §1), $2 z_i - v + c \le 2(h_{i+1} + f_{i+1})$ and $v \le 2(f_{i+1} - \mathbf{1}_{f_{i+1} > 0})$ (missing the smallest ten when $f_{i+1} > 0$, and $v = 0$ when $f_{i+1} = 0$), giving $E_i = 2 f_{i+1} + h_{i+1} - z_i \ge \mathbf{1}_{f_{i+1} > 0} + c/2$ and $\sum_{i < m} E_i \le 10 B_{\max}$.
3. **Zero-budget double bound $u \le (H - 1)/16$ (§2):** When $E_i = E_{i+1} = 0$ and $z_i > 0$, dates $i+1, i+2$ have $f_{i+1} = f_{i+2} = 0$, so every prime at $i+1, i+2$ has 3 outgoing factors $\le X$ and hence satisfies $r^4 < G(r) \le X^3 \implies r < X^{3/4} = H$ strictly. Every double of a seven at $i$ rises to a nine at $i+1$, every nine at $i+1$ receives a rising marked double, and no eight at $i$ sends a double to a nine at $i+1$. For any marked double $u$ with $F(u) = rs$, $r < u < s < H$:
   - If $r$ is a nine at $i+1$, let $v < r$ be its rising marked double. Both $u, v \equiv 11 \pmod{30}$. Either $30r \mid (u - v) \implies u > 30r > 16r$, or $u + v + 1 = kr$ with $k$ odd, $k \equiv 2 \pmod 3$, and $kr \equiv 3 \pmod 5$. As an endpoint of a double $F(v) \equiv 3 \pmod 5$ avoiding $0, 1 \pmod 5$, $r$ must be $2$ or $4 \pmod 5$ (confirmed exhaustively), excluding $k = 5 \equiv 0 \pmod 5$ and $k = 11 \equiv 1 \pmod 5$. Hence $k \ge 17$, giving $u = kr - v - 1 \ge 17r - (r - 2) - 1 > 16r$ strictly, so $s = F(u)/r > u^2/r > 16u$.
   - *Expository precision:* Even when $H = X^{3/4}$ is non-integer, both $16u$ and $s$ are integers with $16u < s < H$, so $16u \le s - 1 < H - 1$ holds identically, giving $u \le (H - 1)/16$.
   - If $r$ is a seven or eight at $i+1$, it has a double $< H$ (whose larger endpoint at $i+2$ is $< H$) and two other factors $\le X$, so $r^4 < H X^2 \implies u^2 < r H < X^{23/16} \implies u < H X^{-1/32} \le (H - 1)/16$ for large $P$.
4. **Exact critical identity and $4\times$ amplification (§2):** The smallest nine at $i+1$ receives a rising marked double $q$ whose smaller endpoint $r_0$ is outside the nines. Applying $u \le (H-1)/16$ to the other double copy (including $u = q$ if repeated) of a seven feeding $q$ yields $q > 16 P^4 / (X(H-1))$ and
   $$r_0 > \frac{q^2}{H} > \frac{256 P^8}{X^2 H^3}(1 - 1/H)^{-2} = D(1 - 1/H)^{-2},$$
   using the exact critical identity $X^{59/12} = (16^{24/59} P^{96/59})^{59/12} = 256 P^8$ with $D = X^{2/3}$. Thus $\log(r_0/D) > 2/H$. At any step $j \ge i+1$ with $E_{j-1} = E_j = 0$, a non-nine $p > D$ cannot be a ten ($f_j = 0$) or a seven ($p^4 < H^2 X \implies p < X^{5/8} < D$), so $p$ is an eight; its double $u > p^4/X^2$ has larger endpoint $r' < H$ outside the nines ($c_j = 0$) with $\log(r'/D) > 4\log(p/D)$. Iterating $K = \lceil \log_4(H^2) \rceil$ steps across $E_i = \dots = E_{i+K} = 0$ produces a prime $r' < H$ at date $i + K + 1 \le m$ with $\log(r'/D) > 4^K (2/H) \ge 2H$, contradicting $\log(r'/D) < \log H < 2H$. Thus every seven in a maximal zero run lies in its final $K = O(\ell)$ steps.
5. **Single-charge run accounting (§3):** At most $10 B_{\max}$ positive $E_i$'s leave at most $1 + 10 B_{\max}$ maximal zero runs; discarding positive $E_i$'s and the final $K$ steps of each run costs $O((1 + B_{\max})\ell)$ steps and leaves $\le 1 + 10 B_{\max}$ deficit-free pieces $[u, v]$. On each piece, the deficit-free reciprocal estimate (`cp281 (2)` at $\alpha = 1$ / `cp276 (2)–(3)`) gives $v - u \ll \log(Z_v/Z_u) + (M_v - M_u) \ll \ell + (M_v - M_u)$ (using $X^{-1} \le Z_i \le X$). Summing over pieces and using $4 B_{\max} \ell \le \log a_N$ and $4 M_m \le \log a_N$ proves $N \le C(1 + \log a_N)$ with an absolute constant.

---

## 5. Audit of cp288 (`INTEGER_SLOTS.md`)

### 5.1 `E410-cp288-close16` (§§2, 4) — Paper & independent computation pass

**Analytic and combinatorial checks:**
- **Odd squares and width $\ge 2$:** Under (1) for large $A$, all primes are large and odd; oddness of $a_t$ and $a_{t+1}$ forces even exponents on every source layer, and $s = 17$ is impossible on two consecutive large-prime layers since $\sum e_i w_i$ is even. Width 1 is ruled out by the Power Test because $U_e(p) = q^e$ is a $k$-th power for $k = e > 1$.
- **Power Test ($\gcd(e, m_{i1}, \dots, m_{in}) = 1$):** Expanding $p^d((1 - p^{-(e+1)})/(1 - p^{-1}))^{1/k} = p^d(1 - p^{-1})^{-1/k} + O(p^{d - e - 1})$ through $p^{-1}$ ($d = e/k$, $k > 1, k \mid e$) gives the exact binomial coefficient $c_{d+1} = \binom{-1/k}{d+1}(-1)^{d+1} = \frac{1}{k}(1/k + 1)\cdots(1/k + d)/(d+1)! > 0$. Independently verified symbolically in SymPy for all 24 pairs $(e, k)$ with even $2 \le e \le 16$, $k \mid e, k > 1$: every $c_{d+1} > 0$, so for $p$ exceeding a finite threshold depending only on $e \le 16$, $U_e(p)^{1/k}$ is strictly non-integer.
- **Composite-length order incompatibility:** For $p > e+1$, any prime factor $r \mid U_e(p)$ has $1 < \operatorname{ord}_r(p) \mid (e+1)$, so some prime $\ell \mid (e+1)$ divides $r - 1$. If every prime $\ell \mid (e+1)$ also divides $b + 1$, then $r \equiv 1 \pmod \ell$ gives $\ell \mid U_b(r)$ on the next step, contradicting large primes. Valid for all even $e, b$, including composite $e+1$ (e.g. $e = 8, e+1 = 9$ and $e = 14, e+1 = 15$).
- **Three column tests under $|x_{ti} - A| \le 10^{-5}$:** All three tests are monotone under adding suppliers, so partial-column pruning is sound.
  1. Quadratic ($e = 2$, $w \le v$): $\log p - \log r \le w(A + 10^{-5}) - v(A - 10^{-5}) \le (w+v)10^{-5} \le 16 \cdot 10^{-5} < \log 2$, so $p < 2r$; with $p \equiv 2 \pmod 3$ and $r \equiv 1 \pmod 3$, `cp286` §1 permits at most one such supplier.
  2. Equal weight ($w = v$, fixed $e$): $|p/r - 1| \le \exp(16 \cdot 10^{-5}) - 1 < 1/100$; distinct primes are distinct roots of $U_e \pmod r$, and $e$ of them would sum to $-1 \pmod r$ while $\sum (p - r)$ is even of magnitude $< 16r/100$, impossible (`cp243` capacity).
  3. Monomial/power count (fixed $e$, threshold $k = m_{ij}$, suppliers with $m \ge k$ and $w_i \le kv$): for $\sum u_i w_i \le kv \le 16$, $\log(\prod p_i^{u_i}) - k\log r \le (\sum u_i w_i + kv) 10^{-5} \le 32 \cdot 10^{-5} < \log 2$, so every odd product is $< 2 r^k$, distinct mod $r^k$ by unique factorization and parity, and satisfies $(\prod p_i^{u_i})^{e+1} \equiv 1 \pmod{r^k}$, giving at most $e+1$ vectors (`cp243` `POWERS`).
- **Modular propagation & trimming radius:** Forgetting residues between moduli is a sound relaxation of actual paths: each shape-pruning or modular-pruning round removes at most 1 edge from each end of a true path, and starting a new modulus costs 0 edges. Across all passes at $S = 16$, the total number of pruning rounds is $\le 18$ (including stable checks, $\le 22$), trimming at most 18 steps from each end — well inside the claimed 100-step bound.

**Independent reimplementation & symmetry-convention reconciliation:**
We first replayed `weight_graph.py` verbatim (`CP288_DEFAULT_REPLAY.txt`, `CP288_STRICT_REPLAY.txt`, `CP288_BARE_REPLAY.txt`, `CP288_18_REPLAY.txt`), matching all reported counts identically. We then wrote a completely independent script `research/experiments/cp289_audit/independent_cp288.py` (zero imports from `weight_graph.py`) with three deliberate architectural inversions:
1. **Column-by-column DFS** assigning target capacities $b_j$ instead of row-by-row enumeration;
2. **Direct recursive vector counting** for Column Test 3 instead of coin-change DP;
3. **Exact $S_A \times S_B$ row-major orbit canonicalization** (via exact row-by-row partition refinement, brute-force verified on 100 random 4×4 matrices);
4. **Forward discrete-log modular propagation** (`X -> Y` solving $M \vec{\eta} \equiv \vec{\xi}(X) \pmod{\mathrm{mod}-1}$) instead of backward target-to-source enumeration.

**Key finding on symmetry conventions:** `weight_graph.py`'s simultaneous pairwise adjacent row/column lexicographic check is a *necessary* (not sufficient) condition for global $S_A \times S_B$ row-major minimality: it never omits a valid orbit, and conservatively retains extra isomorphic duplicates when a non-adjacent equal-type permutation produces a lexicographically smaller matrix. Exact two-way orbit comparisons (running `weight_graph.py` in an isolated subprocess) prove:
- **Initial orbit equality across all tested regimes:**
  - `default` $S = 8, 10, 12, 14, 16$: submitted initial counts `3, 17, 97, 374, 2471` map onto the **exact** sets of `3, 17, 93, 355, 2245` unique $S_A \times S_B$ orbits, with every canonical representative present in `weight_graph.py`.
  - `strict` $S = 16$: `3437` submitted initial matrices = `2747` exact unique orbits (+ `690` conservative duplicates).
  - `bare` $S = 16$: `3548` submitted initial matrices = `2828` exact unique orbits (+ `720` conservative duplicates).
- **Independent pruning confirmation at $S = 4, 6, 8, 10, 12, 14, 16$:** Every default run empties to **`final = 0`**. At $S = 16$, our independent canonical-orbit + forward-dlog run produces shape stages `[2245, 1272, 972, 939]`, mod 3 `(939, 1465) -> (397, 671) -> (295, 526)`, mod 5 `(295, 9162) -> ... -> (63, 310)`, mod 3 `(63, 132) -> (52, 73)`, and mod 7 **`(52, 9924) -> (8, 22) -> (1, 1) -> (0, 0)`** — identical terminal collapse to zero!
- **Exact orbit equality on exploratory variants:** Both `--strict` and `--bare` at $S = 16$ terminate at **`63` unique orbits**, matching the canonicalized orbit set of `experimental_core.json` (`88` submitted = `63` unique orbits + `25` conservative isomorphic duplicates) identically. At $S = 18$ default, our independent run produces `[10468, 6299, 5670]` unique orbits and terminates at the exact same **`232`** unique orbits (with identical mod-7/5/3 tails `(261, 5579) -> ... -> (232, 384)`).

### 5.2 `E410-cp288-integer35` (§§1, 3) — Paper pass
We audited the weak-contraction prefix argument and every boundary case ($s \in \{16, 17, 32, 34, 35\}$, short/empty pieces, and the disconnected remainder $[t_K, N]$):
1. **Greedy partition and separation into true orbits:** Decompose $[0, N]$ into greedy shortest connected intervals $I_1, \dots, I_K$ (each $\ge 1$ step, sharing boundary layers) plus a disconnected or empty remainder $I_{\rm rem} = [t_K, N]$. Deleting the last step of any $I_j$ leaves a disconnected or empty interval. Because every receiving column uses the full merged exponent, every connected component of a disconnected interval is itself a genuine inclusive divisor-sum orbit spanning all dates of that piece, with inherited positive integer weights and constant smaller integer total; some component has total $\le \lfloor s/2 \rfloor$.
2. **Support propagation and remainder handling:** Normalize weights by $s \le 35$ (floor $\lambda \ge 1/35$, normalized coordinates $s x_{ti}$). Propagate support backwards from a vertex at layer $N$ with $s x_{N, j} \ge H$. Crucially, backward support propagation starts at layer $N$ and runs continuously across $I_{\rm rem}$ and the last $35$ greedy connected intervals: the least positive coefficient drops (by a factor $\ge 1/35$) *only* at steps where the positive support strictly enlarges, which can happen at most $34$ times across the entire interval $[0, N]$ (regardless of the length of $I_{\rm rem}$), and each connected interval before full support is forced to enlarge support. Thus before the last $35$ greedy pieces, support is full with uniform lower bound $c_{35} = (1/35)^{35}$. Combined with uniform `cp238` ($\log N = o(H)$ on any unbounded-length family), the crude-then-exponential Euler subtraction induction gives $s x_{ti} \ge \frac{1}{2} c_{35} H$ and total earlier Euler drift $O(N e^{-c H}) = o(1)$.
3. **Weak contraction to absolute closeness (1):** At the start of those 35 pieces, $\|s x\|_* = O(H)$. Reserving $R = C \lceil \log(2+H) \rceil$ additional greedy connected pieces contracts $\|s x\|_*$ by $\rho_{35}^R H = o(1)$, while all Euler shifts contribute $o(1)$. Taking $A$ to be the mean divided by $s$ at the prefix end gives $A \gg H$ and $|x_{ti} - A| \le 10^{-5}$ everywhere on the prefix $[0, T]$ for large $H$ (bounded-length or bounded-$H$ families already satisfy the stated $O(\cdot)$ bounds).
4. **Totals $s = 16, 17$ vs $18 \le s \le 35$:**
   - For $s \in \{16, 17\}$: the prefix $[0, T]$ satisfies (1) with total $s \le 17$, hence has $< 100$ steps by §2. Every disconnected piece in the suffix (including $I_{\rm rem}$) has a component of total $\le \lfloor 17/2 \rfloor = 8 < 16$, hence $O(1)$ length by `cp280` Theorem 1 part 1 (audited at `cp284`). With $R = O(\log(2+H))$ reserved pieces, $N = O(\log(2+H))$.
   - For $18 \le s \le 35$ (covering $s = 32, 34, 35$): every disconnected piece in the suffix (including $I_{\rm rem}$) has a component of total $\le \lfloor 35/2 \rfloor = 17$ and terminal height $\le H$, hence costs $O(\log(2+H))$ by the preceding case; total suffix length is $O(\log^2(2+H))$. On the prefix $[0, T]$, each disconnected piece's sub-half component (total $\le 17$) **inherits (1) in the original integer units**, hence has $O(1)$ length by §2 (for $16, 17$) or `cp280` (for $< 16$). Adding back each deleted connecting step, every greedy connected piece on $[0, T]$ has $O(1)$ length. Finally, `cp278` Theorem 1 (audited at `cp279` and `cp284`, valid since normalized integer weights lie in the fixed finite palette $\{j/s : 1 \le j \le s\}$) bounds the number of disjoint connected intervals on $[0, T]$ by $O(1 + H)$. Therefore $N = O(1 + H) + O(\log^2(2+H)) = O(1 + H)$.

---

## 6. Reproduction Record

- **Working directory:** `<checkout-root>`
- **Environment:** Windows PowerShell 5.1; pinned `.\computation\.venv\Scripts\python.exe` — CPython `3.12.13`, `sympy 1.14.0`, `python-flint 0.7.1`, `gmpy2 2.2.1`, `mpmath 1.3.0`.
- **Ledger status verified before drafting:** live head `cp288` (`0ac2815ae6c3060d0c044864284ff7869317e00744c9178186fd967476f538f4`), `check` exited `0` (`171` checkpoints, `719` claims, `1074` relations, `497` distinct hashes).

### Exact Commands Executed (all exited `0`)

```powershell
# Replays of submitted cp286 and cp288 scripts
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp286/check_roles.py > research/experiments/cp289_audit/CP286_REPLAY.json
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp288/weight_graph.py 4 6 8 10 12 14 16 > research/experiments/cp289_audit/CP288_DEFAULT_REPLAY.txt
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp288/weight_graph.py 16 --strict > research/experiments/cp289_audit/CP288_STRICT_REPLAY.txt
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp288/weight_graph.py 16 --bare > research/experiments/cp289_audit/CP288_BARE_REPLAY.txt
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp288/weight_graph.py 18 > research/experiments/cp289_audit/CP288_18_REPLAY.txt

# Independent arithmetic, graph, exponent, and SymPy Laurent power-test audit
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp289_audit/audit_cp285_288.py

# Independent column-based, exact S_A x S_B canonical-orbit, forward-dlog cp288 enumeration & two-way orbit check
.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp289_audit/independent_cp288.py
```

### SHA-256 File Inventory (lowercase)

**Audited source files (read-only originals):**
- `6852c669bdfd3a7577859ad9a622c651de14cbfbc92de368e5843f303ffae068` — `research/notes/cp284/AUDIT_CP280_283.md`
- `715747c24445e9366e0cd5753f22739a46b8c766b8ba539deccc95b452dcc400` — `research/notes/cp284/REPRODUCTION.md`
- `3b797dd2c50a3a443cdb549ea646988243680232e36c5de00cca5ca33142b3c6` — `research/notes/cp285/REPAIRS.md`
- `40d9a5d43cea5d7398e66b64403b164e1edec097be6f2e634e6390c74b12efe8` — `research/notes/cp286/COMPETING_SUPPLIERS.md`
- `ea964d989acaf21b9831827d48193f47da2120a2a8036908913d1fd46f24566c` — `research/experiments/cp286/check_roles.py`
- `b007ea0f1aabf8f053cf19d0d828f557419d8e00f39ae60f9a43e48b8a94cf9f` — `research/notes/cp287/ENDPOINT.md`
- `2823d727195fb205e2f618cc01a73b477a331d21ee22fc2d3006a1b3a01cd4c7` — `research/notes/cp288/INTEGER_SLOTS.md`
- `88468eb22abee815b71ee0ca0234ecef884d26da1e2f9b3e7d989578f69041b3` — `research/experiments/cp288/weight_graph.py`
- `031b6de35984add1a7953c9af3403facc6a655cee3b1e771c8aef3f6d694c64a` — `research/experiments/cp288/experimental_core.json`

**New audit scripts and receipts (`research/experiments/cp289_audit/`):**
- `6dfd0ada4b8cd7bd9cc9eb87d9a38f3d6091ee5a40236a5d97fde3b1940ff5d2` — `audit_cp285_288.py`
- `c573e598497c34615977ede9481e2d076dbe12bf695152cd79c7463d75062e1c` — `AUDIT_CHECKS.json`
- `a67c216d1116622e38bf5e26a9f30f6f1229e0795a6cdab5315ca69b6f6c7406` — `independent_cp288.py`
- `b39c5c67e7962b3ee25dc9e23509883da1920bfea328bf552ba6866af1317e79` — `INDEPENDENT_CP288.json`
- `c4820e37a848f2bbaa95275972e021b66ed7e595c3fe2c416be6810122a3db2e` — `CP286_REPLAY.json`
- `de6954be30820a1aa2aae464c8cfbb144d6371602af5e2788959be12d4d32cc5` — `CP288_DEFAULT_REPLAY.txt`
- `f9be2c47a0ea07a88dd9a2904d93379a08e8df8ada8795a9187496b9145ef5fb` — `CP288_STRICT_REPLAY.txt`
- `1f5696eaadee031cf8fc4514d3e3f55a9d1f3583649b5530e72d77681e6533d7` — `CP288_BARE_REPLAY.txt`
- `536f861bcba3c3cb76d71a891471e53e37ade4b8ce1a12c665a8246171502b6e` — `CP288_18_REPLAY.txt`
