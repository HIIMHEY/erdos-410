# Cp247. Exact Stationary Atomic Flux Laws and Infinite-Exponent Bounds for `cp244/FRONTIER`

Solo paper proofs completing the stationary flux analysis proposed in [cp244/FRONTIER.md](../cp244/FRONTIER.md) (Priority 3 of cp244/NEON_HANDOFF.md (local archive)). Unconditional results, classical rational `abc` results, $n = 3$ `SharpHigherABC` results (via [cp179/FOUR_TERMS.md](../cp179/FOUR_TERMS.md)), and full rational `SharpHigherABC` results are kept strictly separated.

---

## 1. Stationary Mass-Fraction Limit

Let $I_j$ be actual orbit intervals of lengths $N_j \to \infty$ with vanishing mean log gain $L_{\mathrm{end}}(I_j) / N_j \to 0$ (for instance slow bands or zero-slope prefixes of a fixed seed failing exponential growth). Root the orbit at a uniform random date $T \in I_j$. At each offset $t \in \mathbb{Z}$, order the full prime powers $p_{ti}^{e_{ti}} \parallel a_{T+t}$ by decreasing mass fraction
$$z_{t, 1} \ge z_{t, 2} \ge \cdots \ge 0, \qquad z_{ti} = \frac{e_{ti} \log p_{ti}}{L_{T+t}}, \qquad \sum_{i \ge 1} z_{ti} = 1,$$
breaking ties by prime size and padding with zeros. Record jointly in a compact metrizable product space:
- mass fractions $z_{ti} \in [0, 1]$, full exponents $e_{ti} \in \mathbb{N} \cup \{\infty\}$, transfer multiplicities $m_{tij} \in \mathbb{N}_0 \cup \{\infty\}$, and edge mass fractions $w_{tij} = m_{tij}\log(p_{t+1, j}) / L_{T+t+1} \in [0, 1]$;
- truth bits of all rational polynomial equations in finite tuples of $X_{ti} = p_{ti}^{e_{ti}+1}$ and of $p_{ti}$.

Pass to a weak subsequential stationary limit $\mathbb{P}$. By [cp239/RESIDENCE.md](../cp239_draft/RESIDENCE.md) R2 and the diagonal realization argument of [cp240/CURVE_RETURN.md](../cp240/CURVE_RETURN.md) §2, $\mathbb{P}$-almost every path has all dates odd squares coprime to every fixed prime, and every finite cylinder of its recorded data is realized by a sequence of actual orbit segments with $L_{T+t}^{(r)} \to \infty$, $L_{T+t+1}^{(r)} / L_{T+t}^{(r)} \to 1$, and all primes tending to infinity.

At each date $t \in \mathbb{Z}$, decompose the total unit mass into three measurable compartments:
$$M_{\mathrm{fin}}(t) := \sum_{\substack{i \ge 1 \\ z_{ti} > 0,\, e_{ti} < \infty}} z_{ti}, \qquad M_\infty(t) := \sum_{\substack{i \ge 1 \\ z_{ti} > 0,\, e_{ti} = \infty}} z_{ti}, \qquad M_{\mathrm{dust}}(t) := 1 - M_{\mathrm{fin}}(t) - M_\infty(t).$$
Define the inter-compartment fluxes from date $t$ to date $t+1$:
$$F_{\infty \to \mathrm{fin}}(t) := \sum_{\substack{i : z_{ti} > 0, e_{ti} = \infty \\ j : z_{t+1, j} > 0, e_{t+1, j} < \infty}} w_{tij}, \qquad F_{\mathrm{fin} \to \infty}(t) := \sum_{\substack{i : z_{ti} > 0, e_{ti} < \infty \\ j : z_{t+1, j} > 0, e_{t+1, j} = \infty}} w_{tij},$$
$$F_{\mathrm{fin} \to \mathrm{dust}}(t) := \sum_{i : z_{ti} > 0, e_{ti} < \infty} \left( z_{ti} - \sum_{j : z_{t+1, j} > 0} w_{tij} \right).$$

---

## 2. Theorem 1 — Unconditional Flux Closure of Finite-Exponent Atoms

**Theorem 1 (Unconditional).** *$\mathbb{P}$-almost surely:*
1. *Every receiving finite-exponent atom $j$ ($z_{t+1, j} > 0, e_{t+1, j} < \infty$) receives $100\%$ of its mass from atoms at date $t$ (zero flux from diffuse dust to $M_{\mathrm{fin}}$):*
   $$z_{t+1, j} = \sum_{i : z_{ti} > 0} w_{tij}.$$
2. *Every atom $i$ at date $t$ satisfies $\sum_{j : z_{t+1, j} > 0} w_{tij} \le z_{ti}$, so $F_{\mathrm{fin} \to \mathrm{dust}}(t) \ge 0$, and*
   $$M_{\mathrm{fin}}(t+1) - M_{\mathrm{fin}}(t) = F_{\infty \to \mathrm{fin}}(t) - F_{\mathrm{fin} \to \infty}(t) - F_{\mathrm{fin} \to \mathrm{dust}}(t). \tag{1}$$
3. *By stationarity, $\mathbb{E}[F_{\infty \to \mathrm{fin}}] = \mathbb{E}[F_{\mathrm{fin} \to \infty}] + \mathbb{E}[F_{\mathrm{fin} \to \mathrm{dust}}]$. In particular, if $M_\infty = 0$ a.s., then $M_{\mathrm{fin}}(t+1) = M_{\mathrm{fin}}(t)$ a.s. and $F_{\mathrm{fin} \to \mathrm{dust}}(t) = 0$ a.s. (zero leakage from finite-exponent atoms to dust).*

*Proof.*
1. Fix a finite-exponent receiving atom $j$ with $z_{t+1, j} > 0$ and $f := e_{t+1, j} < \infty$. Along actual samples realizing the cylinder around this path, $p_{t+1, j}$ has exact exponent $f$, hence at most $f$ distinct suppliers at date $t$. Every supplier $i$ sends $m_{tij} \ge 1$ copies, so $e_{ti}\log p_{ti} + g_{ti} = \log U_{e_{ti}}(p_{ti}) \ge \log p_{t+1, j} = \frac{z_{t+1, j} + o(1)}{f} L_{T+t+1}$. Since $L_{T+t+1} / L_{T+t} \to 1$ and $g_{ti} = o(L_{T+t})$, every supplier $i$ has mass fraction $z_{ti}^{(r)} > \frac{z_{t+1, j}}{2 f}$ eventually. Because indices are ordered by decreasing mass fraction, every supplier of $j$ lies at rank $i \le I_0 := \lfloor 2 f / z_{t+1, j} \rfloor$. Passing the finite sum $\sum_{i=1}^{I_0} w_{tij}^{(r)} = z_{t+1, j}^{(r)}$ to the limit gives $z_{t+1, j} = \sum_{i=1}^{I_0} w_{tij} = \sum_{i : z_{ti} > 0} w_{tij}$ with zero Fatou loss.
2. For any atom $i$ at date $t$ and any finite truncation $J_0$, $\sum_{j=1}^{J_0} w_{tij}^{(r)} \le \frac{\log U_{e_{ti}}(p_{ti})}{L_{T+t+1}^{(r)}} \to z_{ti}$. Letting $J_0 \to \infty$ gives $\sum_j w_{tij} \le z_{ti}$. Summing (1) from part 1 over all finite-exponent atoms $j$ at date $t+1$ yields
   $$M_{\mathrm{fin}}(t+1) = F_{\infty \to \mathrm{fin}}(t) + \sum_{\substack{i \in M_{\mathrm{fin}}(t) \\ j \in M_{\mathrm{fin}}(t+1)}} w_{tij} = F_{\infty \to \mathrm{fin}}(t) + M_{\mathrm{fin}}(t) - F_{\mathrm{fin} \to \infty}(t) - F_{\mathrm{fin} \to \mathrm{dust}}(t),$$
   proving (1).
3. Taking expectations in (1) uses $\mathbb{E}[M_{\mathrm{fin}}(t+1)] = \mathbb{E}[M_{\mathrm{fin}}(t)]$. If $M_\infty = 0$ a.s., then $0 \le F_{\infty \to \mathrm{fin}} \le M_\infty(t) = 0$ and $0 \le F_{\mathrm{fin} \to \infty} \le M_\infty(t+1) = 0$ a.s., forcing $\mathbb{E}[F_{\mathrm{fin} \to \mathrm{dust}}] = 0$, hence $F_{\mathrm{fin} \to \mathrm{dust}} = 0$ a.s. and $M_{\mathrm{fin}}(t+1) = M_{\mathrm{fin}}(t)$ a.s. $\blacksquare$

---

## 3. Theorems 2 & 3 — Infinite-Exponent Flux Elimination and the Global $1/3$ Cap (Conditional)

**Theorem 2 (Conditional on classical rational `abc`).** *Assume classical rational `abc` (the $n = 2, P = 1$ case of `SharpHigherABC`). Then $\mathbb{P}$-almost surely:*
1. *For every atom $i$ at date $t$, its total mass flux into $M_\infty(t+1)$ is at most $z_{ti} / e_{ti}$ (interpreting $z_{ti} / \infty = 0$). In particular, **zero mass flows from $M_\infty(t)$ into $M_\infty(t+1)$** ($F_{\infty \to \infty}(t) = 0$ a.s.).*
2. *Every infinite-exponent atom $i \in M_\infty(t)$ sends multiplicity $m_{tij} \le 1$ to every finite-exponent receiving atom $j \in M_{\mathrm{fin}}(t+1)$.*

*Proof.* At any sample date $a$ with full prime power $p_i^{e_i} \parallel a$ ($e_i \ge 2$ even, $h_i = e_i \log p_i$) and any finite set $S$ of primes dividing $\sigma(a)$, set $B(i, S) = \sum_{q \in S} m_{iq} \log q$ and $R(S) = \sum_{q \in S} \log q$. Counting primes outside $S$ by their total mass gives $\log \operatorname{rad}(U_{e_i}(p_i)) \le h_i + g_i - B(i, S) + R(S)$. Applying classical rational `abc` to $1 + (p_i - 1) U_{e_i}(p_i) = p_i^{e_i + 1}$ with tolerance $\varepsilon > 0$ gives
$$\log \operatorname{rad}(U_{e_i}(p_i)) \ge \left(1 - \frac{1}{e_i} - \frac{3\varepsilon}{2}\right) h_i - C_\varepsilon.$$
Comparing the two bounds yields
$$B(i, S) \le \left(\frac{1}{e_i} + \frac{3\varepsilon}{2}\right) h_i + R(S) + g_i + C_\varepsilon. \tag{2}$$
1. Take $S$ to be any finite set of infinite-exponent atoms at date $t+1$. Along diagonal samples realizing the cylinder, every $q \in S$ has $f_q \to \infty$, so $\log q = \frac{f_q \log q}{f_q} \le \frac{L_{t+1}^{(r)}}{f_q} = o(L_t^{(r)})$. Since $S$ is finite, $R(S) / L_t^{(r)} \to 0$. Dividing (2) by $L_{t+1}^{(r)} \sim L_t^{(r)}$, passing to the limit, letting $\varepsilon \to 0$, and taking the supremum over finite $S \subset M_\infty(t+1)$ gives $\sum_{j \in M_\infty(t+1)} w_{tij} \le z_{ti} / e_{ti}$. When $e_{ti} = \infty$, this vanishes identically.
2. Take $i \in M_\infty(t)$ ($e_i \to \infty$) and $j \in M_{\mathrm{fin}}(t+1)$ ($f_j < \infty, z_{t+1, j} > 0$), so $\log q_j = \frac{z_{t+1, j} + o(1)}{f_j} L_t^{(r)}$. If $m_{tij} \ge 2$ on samples, taking $S = \{q_j\}$ in (2) gives $m_{tij} \log q_j \le (\frac{1}{e_i} + \frac{3\varepsilon}{2}) h_i + \log q_j + o(L_t^{(r)})$, forcing $(m_{tij} - 1)\frac{z_{t+1, j}}{f_j} \le \frac{3\varepsilon}{2} z_{ti}$. Letting $\varepsilon \to 0$ contradicts $z_{t+1, j} > 0$. $\blacksquare$

**Theorem 3 (Conditional on classical rational `abc` + $n = 3$ rational `SharpHigherABC`).** *Assume the two inputs of [cp179/FOUR_TERMS.md](../cp179/FOUR_TERMS.md) (yielding equation (4) there with **no** exceptional polynomial). Then $\mathbb{P}$-almost surely, allowing arbitrary diffuse dust $M_{\mathrm{dust}} \ge 0$:*
1. *Every finite-exponent receiving atom $j \in M_{\mathrm{fin}}(t+1)$ receives at most one copy (mass fraction at most $z_{t+1, j} / e_{t+1, j}$) from all of $M_\infty(t)$ combined.*
2. *Pathwise expansion holds with zero exceptional locus:*
   $$\boxed{\;2 M_\infty(t) \;\le\; 1 - M_\infty(t+1) \quad \text{a.s.,} \qquad \text{hence} \qquad \mathbb{E}[M_\infty] \;\le\; \frac{1}{3}.\;} \tag{3}$$
3. *On the invariant purely atomic event $\{M_{\mathrm{dust}}(t) = 0 \ \forall t\}$, $3$-freeness tightens this to $\mathbb{E}[M_\infty \mid M_{\mathrm{dust}} = 0] \le 3/10$.*

*Proof.* Fix $\delta > 0$. Choose finite sets $I_\infty \subset M_\infty(t)$ and $J_\infty \subset M_\infty(t+1)$ with $\sum_{i \in I_\infty} z_{ti} \ge M_\infty(t) - \delta$ and $\sum_{j \in J_\infty} z_{t+1, j} \ge M_\infty(t+1) - \delta$. Along the diagonal sample sequence $(a_t^{(r)}, a_{t+1}^{(r)})$:
- For each $i \in I_\infty$, $e_i \to \infty$ and classical `abc` gives $R(\{i\}) \ge (1 - \frac{3\varepsilon}{2} - o(1)) z_{ti} L_t^{(r)}$.
- For each distinct pair $i \ne i' \in I_\infty$, set $x = p_i^{e_i + 1}$ and $y = p_{i'}^{e_{i'} + 1}$. Then $(x, y) = 1$, $\log(xy) \asymp L_t^{(r)} \to \infty$, and $\log\operatorname{rad}(xy) = \log p_i + \log p_{i'} = h_i/e_i + h_{i'}/e_{i'} = o(L_t^{(r)})$. By [cp179/FOUR_TERMS.md](../cp179/FOUR_TERMS.md) (4),
  $$\sum_{q \in Q(\{i\}) \cap Q(\{i'\})} \log q \;\le\; \log \gcd(x - 1, y - 1) \;=\; o(L_t^{(r)}). \tag{4}$$
- Part 1 follows immediately from (4) and Theorem 2(2): two distinct $i, i' \in M_\infty(t)$ cannot share any prime $q$ with $\log q \asymp L_t^{(r)}$.
- For Part 2, inclusion–exclusion over the finite set $I_\infty$ combined with (4) gives
  $$R(I_\infty) \ge \sum_{i \in I_\infty} R(\{i\}) - \sum_{i < i'} \sum_{q \in Q(\{i\}) \cap Q(\{i'\})} \log q \ge \left(1 - \frac{3\varepsilon}{2} - o(1)\right)(M_\infty(t) - \delta) L_t^{(r)}.$$
  Since $J_\infty$ is finite and every $q \in J_\infty$ has $f_q \to \infty$, $\sum_{q \in J_\infty} \log q = o(L_t^{(r)})$. Every prime $q \in Q(I_\infty) \setminus J_\infty$ divides the odd square $a_{t+1}^{(r)}$, hence has $f_q \ge 2$. Therefore
  $$L_{t+1}^{(r)} - \sum_{q \in J_\infty} f_q \log q \ge \sum_{q \in Q(I_\infty) \setminus J_\infty} f_q \log q \ge 2\left(1 - \frac{3\varepsilon}{2} - o(1)\right)(M_\infty(t) - \delta) L_t^{(r)}.$$
  Dividing by $L_{t+1}^{(r)} \sim L_t^{(r)}$, taking $r \to \infty$, and then letting $\varepsilon, \delta \to 0$ yields $1 - M_\infty(t+1) \ge 2 M_\infty(t)$ a.s., and stationarity gives $3\mathbb{E}[M_\infty] \le 1$.
- For Part 3, when $M_{\mathrm{dust}} = 0$ a.s., we first verify zero Fatou loss on every atom (including $M_\infty$). For any $\eta > 0$, choose $I_0$ with $\sum_{i=1}^{I_0} z_{ti} > 1 - \eta$; then on samples $\sum_{i > I_0} w_{tij}^{(r)} \le \sum_{i > I_0} \frac{\log U_{e_i}(p_i)}{L_{t+1}^{(r)}} < 2\eta$ eventually, giving $\sum_{i \ge 1} w_{tij} = z_{t+1, j}$ for every atom $j$ at date $t+1$. Summing over all $j$ and comparing with $\sum_i z_{ti} = 1 - M_{\mathrm{dust}}(t) = 1$ forces $\sum_{j \ge 1} w_{tij} = z_{ti}$ for every atom $i$ at date $t$. Now let $Q_2(t)$ and $Q_{\ge 4}(t)$ be the masses of finite-exponent atoms of exponent $2$ and $\ge 4$, so $Q_2 + Q_{\ge 4} + M_\infty = 1$. Since $3$-freeness at date $t+2$ prevents $Q_2(t)$ from sending any mass to $Q_2(t+1)$ (any prime $q \mid U_2(p_i)$ with $q \ne 3$ satisfies $q \equiv 1 \pmod 3$, hence cannot have $f_q = 2$), all mass from $Q_2(t)$ lands in $Q_{\ge 4}(t+1) \cup M_\infty(t+1)$, giving $Q_2(t) \le 1 - Q_2(t+1)$ and $\mathbb{E}[Q_2] \le 1/2$. By Theorem 2(1) and $\sum_i w_{tij} = z_{t+1, j}$ for $j \in M_\infty(t+1)$, $M_\infty(t+1) \le \frac{1}{2} Q_2(t) + \frac{1}{4} Q_{\ge 4}(t) = \frac{1}{4} + \frac{1}{4} Q_2(t) - \frac{1}{4} M_\infty(t)$. Taking expectations yields $\frac{5}{4}\mathbb{E}[M_\infty] \le \frac{1}{4} + \frac{1}{8} = \frac{3}{8}$, i.e., $\mathbb{E}[M_\infty] \le 3/10$. $\blacksquare$

*Sharpness control for Part 3:* The $3$-compartment symbolic steady state $(Q_2 = 1/2, Q_4 = 1/4, M_\infty = 1/4)$ where $Q_2$ splits half to $Q_4$ and half to $M_\infty$, $Q_4$ sends all $1/4$ to $Q_2$, and $M_\infty$ sends all $1/4$ (with multiplicity $1$ per receiver) to $Q_2$ satisfies all conditions of Theorems 1–3 with $M_\infty = 1/4$ (close to $3/10$).

---

## 4. Theorem 4 — Tail-Free Expansion on Closed Finite-Exponent Components (Conditional on Full Rational `SharpHigherABC`)

**Theorem 4 (Conditional on rational `SharpHigherABC`).** *Assume rational `SharpHigherABC` as in [cp244/EXPANSION.md](../cp244/EXPANSION.md). On the invariant event $\{M_\infty(t) = 0 \ \forall t\}$, $\mathbb{P}$-almost surely every finite set $I$ of finite-exponent atoms at date $t$ whose limiting mass fractions $(z_{ti})_{i \in I}$ are linearly independent over $\mathbb{Q}$ satisfies*
$$\sum_{i \in I} c_{e_{ti}} z_{ti} \;\le\; \sum_{j \in \Gamma(I)} z_{t+1, j}, \tag{5}$$
*where $\Gamma(I) = \{j \in M_{\mathrm{fin}}(t+1) : \exists i \in I,\, w_{tij} > 0\}$ and $c_2 = 2$, $c_e = 2 - 2/e$ ($e \ge 4$). In particular, any $\mathbb{Q}$-linearly independent subset of $M_{\mathrm{fin}}(t)$ carries total mass at most $\frac{2}{3} M_{\mathrm{fin}}(t)$.*

*Proof.* Fix $I$ of size $k$ with $\mathbb{Q}$-linearly independent $(z_{ti})_{i \in I}$, and fix $\eta, \delta > 0$.
1. **Avoiding the exceptional polynomial:** Let $P_{k, \eta}(Z_1, \dots, Z_k) \ne 0$ be the polynomial of `EXPANSION.md` §1. If $P_{k, \eta}(X_1, \dots, X_k) = 0$ on infinitely many diagonal samples, `EXPANSION.md` §3 Bullet 2 yields a nonzero $b \in \mathbb{Z}^k \setminus \{0\}$ from a fixed finite set with $|\sum_{i \in I} b_i (e_{ti} + 1)\log p_{ti}| \le C'_{k, \eta}$. Dividing by $L_t^{(r)}$ gives $\sum_{i \in I} b_i \frac{e_{ti} + 1}{e_{ti}} z_{ti} = 0$, contradicting $\mathbb{Q}$-linear independence of $(z_{ti})_{i \in I}$ (since $e_{ti} < \infty$ are fixed positive integers). Thus $P_{k, \eta}(X) \ne 0$ eventually, so the radical bound $R(J) \ge \sum_{i \in J} (e_i - 1) x_i - \eta \sum_{i \in J} h_i - C$ holds simultaneously for $J = I$ and $J = I_2 := \{i \in I : e_{ti} = 2\}$.
2. **Bypassing outside high exponents on tail primes:** By Theorem 1(3), $F_{\mathrm{fin} \to \mathrm{dust}} = 0$ a.s., so for every $i \in I$, $\sum_{j \in \Gamma(I)} w_{tij} = z_{ti}$. Choose a **finite** subset $\Gamma_0 \subset \Gamma(I)$ such that $\sum_{j \in \Gamma_0} w_{tij} \ge z_{ti} - \delta$ for every $i \in I$. Along diagonal samples, for any $J \subseteq I$ every $q \in Q(J) \setminus \Gamma_0$ has $m_{iq} \ge 1$ for some $i \in J$, so
   $$R(J) - R_{\Gamma_0}(J) = \sum_{q \in Q(J) \setminus \Gamma_0} \log q \le \sum_{i \in J} \sum_{q \notin \Gamma_0} m_{iq}\log q \le (k \delta + o(1)) L_t^{(r)}.$$
   Now apply $f_q \ge 2 + 2 \cdot \mathbf{1}_{q \in Q(I_2)}$ **restricted to $q \in \Gamma_0$**:
   $$\sum_{j \in \Gamma_0} f_{q_j} \log q_j \ge 2 R_{\Gamma_0}(I) + 2 R_{\Gamma_0}(I_2) \ge 2 R(I) + 2 R(I_2) - (4 k \delta + o(1)) L_t^{(r)}.$$
   Notice that outside suppliers inflating $f_q$ on tiny non-atomic primes $q \notin \Gamma_0$ never enter the left-hand side! Plugging in the `EXPANSION.md` lower bounds for $R(I)$ and $R(I_2)$, dividing by $L_{t+1}^{(r)} \sim L_t^{(r)}$, passing to $r \to \infty$, noting $\sum_{j \in \Gamma_0} z_{t+1, j} \le \sum_{j \in \Gamma(I)} z_{t+1, j}$, and letting $\eta, \delta \to 0$ yields (5). $\blacksquare$

---

## 5. Remaining Open Obligations of the Concentration Route

Theorems 1–4 resolve the stationary flux closure and tail-control questions posed in [cp244/FRONTIER.md](../cp244/FRONTIER.md). Three structural obstacles still separate this conditional stationary framework from exponential growth:
1. **Diffuse dust ($M_{\mathrm{dust}} = 1$):** Completely untouched by fixed-$k$ `SharpHigherABC` (as witnessed by large-girth covers of Model $\mathcal{M}_5$ in [cp246/MODEL_M5_BARRIER.md](../cp246/MODEL_M5_BARRIER.md)).
2. **Low $\mathbb{Q}$-rank atomic regimes:** Even when $M_{\mathrm{fin}} = 1$, all atomic mass fractions can be rational multiples of a few generators (e.g. $\mathbb{Q}$-rank $1$, as in finite fixed-weight patterns).
3. **Remaining $M_\infty \in (0, 1/3]$:** Positive infinite-exponent mass fed by $M_{\mathrm{fin}}$ or dust (like the $(1/2, 1/4, 1/4)$ symbolic control) is capped at $1/3$ (or $3/10$ without dust) rather than eliminated to $0$.
