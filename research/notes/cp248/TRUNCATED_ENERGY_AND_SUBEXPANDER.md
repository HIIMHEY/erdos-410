# Cp248. Universal Truncated Concave Energy, Roughness-Free Expander Exponential Growth, and Sub-Expander / Fiber-Orthogonal Collapse

Unconditional solo paper proofs advancing the prime-repulsion and adaptive-martingale framework of [cp246/PRIME_REPULSION.md](../cp246/PRIME_REPULSION.md) and [cp246/ADAPTIVE_SPREAD.md](../cp246/ADAPTIVE_SPREAD.md). No `abc`, `SharpHigherABC`, GRH, or algebraic geometry is used anywhere in this file. Finite numerical verifications are recorded in [verify_cp248.py](../../experiments/cp248/verify_cp248.py) ([RESULT.json](../../experiments/cp248/RESULT.json)).

---

## 1. Universal Truncated Concave Energy and Spanning-Tree Poincaré Inequality

Let $a_0, a_1, \dots, a_N$ be **any** actual inclusive divisor-sum orbit segment ($a_{t+1} = \sigma(a_t)$, arbitrary width, arbitrary exponents, no roughness assumption), equipped with any positive real weights $w_{ti} > 0$ satisfying backward slot conservation
$$e_{ti} w_{ti} = \sum_j m_{tij} w_{t+1, j} \qquad (0 \le t < N),$$
with conserved total weight $s := \sum_i e_{ti} w_{ti}$. (In particular, for an unrestricted orbit segment with zero assumptions, one may always take the purely combinatorial weights of [cp246/ADAPTIVE_SPREAD.md](../cp246/ADAPTIVE_SPREAD.md) with $w_{N, j} = 1$ and $s = \Omega(a_N)$.) Write
$$\pi_t(i) = \frac{e_{ti} w_{ti}}{s}, \qquad B_t(i, j) = \frac{m_{tij} w_{t+1, j}}{e_{ti} w_{ti}}, \qquad \tilde{x}_{ti} = \frac{\log p_{ti}}{w_{ti}}, \qquad d_{ti} = \frac{g_{ti}}{e_{ti} w_{ti}}, \qquad \bar{x}_t = \mathbb{E}_{\pi_t}[\tilde{x}_t] = \frac{L_t}{s},$$
so that $\pi_t B_t = \pi_{t+1}$, $\tilde{x}_t + d_t = B_t \tilde{x}_{t+1}$, and $\bar{d}_t = \mathbb{E}_{\pi_t}[d_t] = \frac{L_{t+1} - L_t}{s} = \bar{x}_{t+1} - \bar{x}_t$. For any vector $f \in \mathbb{R}^{V_{t+1}}$, define the bipartite Dirichlet energy
$$\mathcal{E}_t(f) \;:=\; \sum_{i \in V_t} \pi_t(i)\,\operatorname{Var}_{B_t(i, \cdot)}(f) \;=\; \|f\|_{L^2(\pi_{t+1})}^2 - \|B_t f\|_{L^2(\pi_t)}^2 \;=\; \operatorname{Var}_{\pi_{t+1}}(f) - \operatorname{Var}_{\pi_t}(B_t f) \;\ge\; 0.$$

**Theorem 1 (Universal Truncated Concave Energy — Unconditional, Weight-Free).** *For every actual orbit segment $a_0, \dots, a_N$, every conserved positive weight system $(w_{ti})$, and every threshold $A > 0$, writing $y_t^{(A)}(i) := \min(\tilde{x}_{ti}, A)$:*
1. *(Exact uncentered energy identity)*
   $$\sum_{t=0}^{N-1} \mathcal{E}_t(\tilde{x}_{t+1}) + 2 \sum_{t=0}^{N-1} \langle \tilde{x}_t, d_t \rangle_{\pi_t} + \sum_{t=0}^{N-1} \|d_t\|_{L^2(\pi_t)}^2 \;=\; \|\tilde{x}_N\|_{L^2(\pi_N)}^2 - \|\tilde{x}_0\|_{L^2(\pi_0)}^2. \tag{1}$$
2. *(Truncated concave energy bound — outlier-free)*
   $$\boxed{\;\sum_{t=0}^{N-1} \mathcal{E}_t\!\left(y_{t+1}^{(A)}\right) \;\le\; A^2 + 2 A\,(\bar{x}_N - \bar{x}_0).\;} \tag{2}$$
   *In particular, on a dyadic logarithmic band $L_N < 2 L_0$ with $A = \bar{x}_0$,*
   $$\sum_{t=0}^{N-1} \mathcal{E}_t\!\left(\min(\tilde{x}_{t+1}, \bar{x}_0)\right) \;\le\; 3\,\bar{x}_0^2. \tag{3}$$

*Proof.*
1. Since $\tilde{x}_{ti} > 0$ and $d_{ti} > 0$, squaring $B_t \tilde{x}_{t+1} = \tilde{x}_t + d_t$ and taking $\pi_t$-expectations gives $\|B_t \tilde{x}_{t+1}\|_{\pi_t}^2 = \|\tilde{x}_t\|_{\pi_t}^2 + 2\langle \tilde{x}_t, d_t\rangle_{\pi_t} + \|d_t\|_{\pi_t}^2$. Adding $\mathcal{E}_t(\tilde{x}_{t+1}) = \|\tilde{x}_{t+1}\|_{\pi_{t+1}}^2 - \|B_t \tilde{x}_{t+1}\|_{\pi_t}^2$ and telescoping over $t = 0, \dots, N - 1$ yields (1).
2. Define $\phi_A(x) := -(A - x)_+^2$ for $x \ge 0$. On $[0, A]$, $\phi_A'(x) = 2(A - x) \ge 0$ and $\phi_A''(x) = -2$; on $[A, \infty)$, $\phi_A \equiv 0$. Thus $\phi_A$ is $C^1$, concave, and nondecreasing on $[0, \infty)$ with $-A^2 \le \phi_A(x) \le 0$ and $0 \le \phi_A'(x) \le 2 A$.
   Fix $t, i$ and let $X$ denote $\tilde{x}_{t+1}$ under $B_t(i, \cdot)$, with $Y := \min(X, A) \le X$. Since $\phi_A(X) = \phi_A(Y) = -(A - Y)^2$ identically and $\phi_A$ is nondecreasing with $0 \le \mathbb{E}[Y] \le A$,
   $$\phi_A\big((B_t \tilde{x}_{t+1})(i)\big) - \big(B_t \phi_A(\tilde{x}_{t+1})\big)(i) = \phi_A(\mathbb{E}[X]) - \mathbb{E}[\phi_A(Y)] \ge \phi_A(\mathbb{E}[Y]) - \mathbb{E}[\phi_A(Y)] = \operatorname{Var}_{B_t(i, \cdot)}(Y).$$
   Taking $\pi_t$-expectations and using $\pi_t B_t = \pi_{t+1}$ gives
   $$\mathcal{E}_t(y_{t+1}^{(A)}) \;\le\; \mathbb{E}_{\pi_t}[\phi_A(B_t \tilde{x}_{t+1})] - \mathbb{E}_{\pi_{t+1}}[\phi_A(\tilde{x}_{t+1})].$$
   By concavity of $\phi_A$ and $d_{ti} > 0$, $\phi_A(B_t \tilde{x}_{t+1}) = \phi_A(\tilde{x}_t + d_t) \le \phi_A(\tilde{x}_t) + \phi_A'(\tilde{x}_t) d_t \le \phi_A(\tilde{x}_t) + 2 A d_t$. Taking $\pi_t$-expectations and telescoping over $t = 0, \dots, N - 1$ yields
   $$\sum_{t=0}^{N-1} \mathcal{E}_t(y_{t+1}^{(A)}) \;\le\; \mathbb{E}_{\pi_0}[\phi_A(\tilde{x}_0)] - \mathbb{E}_{\pi_N}[\phi_A(\tilde{x}_N)] + 2 A \sum_{t=0}^{N-1} \bar{d}_t \;\le\; A^2 + 2 A(\bar{x}_N - \bar{x}_0),$$
   proving (2) and (3). $\blacksquare$

**Lemma 2 (Bipartite Electrical Network & Spanning-Tree Poincaré Bound).** *For any step $t$, regard the bipartite transition graph $G_t = (V_t \sqcup V_{t+1}, E_t)$ as an undirected electrical network with edge conductances $c_t(i, j) := e_{ti} w_{ti} B_t(i, j) = m_{tij} w_{t+1, j}$.*
1. *(Exact variational identity)* *For every $f \in \mathbb{R}^{V_{t+1}}$,*
   $$s\,\mathcal{E}_t(f) \;=\; \inf_{z \in \mathbb{R}^{V_t}} \sum_{(i, j) \in E_t} c_t(i, j)\,\big(f(j) - z(i)\big)^2.$$
   *Consequently, by Thomson's Principle, for any $u, v \in V_{t+1}$ with effective resistance $R_{\mathrm{eff}}^{(G_t)}(u, v)$ in $(G_t, c_t)$, $(f(u) - f(v))^2 \le R_{\mathrm{eff}}^{(G_t)}(u, v)\, s\, \mathcal{E}_t(f)$.*
2. *(Spanning-tree Poincaré inequality)* *If $G_t$ is connected and $w_{ti} \ge w_{\min} > 0$ on $V_t \cup V_{t+1}$, then every positive edge has $c_t(i, j) \ge w_{\min}$, every pair $u, v \in V_{t+1}$ has $R_{\mathrm{eff}}^{(G_t)}(u, v) \le \frac{2 s}{w_{\min}^2}$, and the variance spectral gap $\gamma_t := \inf_{\operatorname{Var}_{\pi_{t+1}}(f) > 0} \frac{\mathcal{E}_t(f)}{\operatorname{Var}_{\pi_{t+1}}(f)}$ satisfies*
   $$\gamma_t \;\ge\; \frac{w_{\min}^2}{s^2}. \tag{4}$$

*Proof.*
1. Expanding $\sum_j c_t(i, j)(f(j) - z(i))^2$ for fixed $i$ shows its unique minimum over $z(i) \in \mathbb{R}$ is attained at $z(i) = \frac{\sum_j c_t(i, j) f(j)}{\sum_j c_t(i, j)} = (B_t f)(i)$, with value $e_{ti} w_{ti} \operatorname{Var}_{B_t(i, \cdot)}(f)$. Summing over $i \in V_t$ gives $s\,\mathcal{E}_t(f)$.
2. Pick any spanning tree $T$ of $G_t$. Since $|V_t| + |V_{t+1}| \le 2 s / w_{\min}$ and every edge $(i, j) \in E_t$ has $c_t(i, j) = m_{tij} w_{t+1, j} \ge w_{\min}$, the unique path $\gamma_{uv}$ in $T$ between $u, v \in V_{t+1}$ has at most $2 s / w_{\min}$ edges, each of resistance $1 / c_t(i, j) \le 1 / w_{\min}$, so $R_{\mathrm{eff}}^{(G_t)}(u, v) \le 2 s / w_{\min}^2$. Hence $(f(u) - f(v))^2 \le (2 s^2 / w_{\min}^2) \mathcal{E}_t(f)$ for all $u, v \in V_{t+1}$, and
   $$\operatorname{Var}_{\pi_{t+1}}(f) = \frac{1}{2} \sum_{u, v \in V_{t+1}} \pi_{t+1}(u)\pi_{t+1}(v)\,(f(u) - f(v))^2 \le \frac{s^2}{w_{\min}^2}\,\mathcal{E}_t(f),$$
   giving (4). $\blacksquare$

**Corollary 3 (Automatic Small-Prime & Variance-Spike Exclusion).** *On any dyadic band $H \le L_t < 2 H$ ($0 \le t \le N$) with weights $w_{ti} \ge w_{\min} > 0$, define the small-prime bad set $\mathcal{B}_1 := \{t \in [1, N] : \min_i \tilde{x}_{ti} \le \frac{1}{4}\bar{x}_0\}$ and the large-variance set $\mathcal{B}_2 := \{t \in [1, N] : \sigma_t > e^{\bar{x}_0}\}$ (where $\sigma_t = \sqrt{\operatorname{Var}_{\pi_t}(\tilde{x}_t)}$). If every transition $0 \le t < N$ has variance gap $\gamma_t \ge \gamma_0 > 0$ (and/or maximum bipartite effective resistance $\le R_{\max}$), then:*
$$|\mathcal{B}_1| \;\le\; \min\!\left(\frac{48\, s}{\gamma_0 w_{\min}},\; \frac{16}{3}\, s\, R_{\max}\right), \qquad |\mathcal{B}_2| \;\le\; \frac{4 H \bar{x}_0}{\gamma_0 w_{\min}\, e^{2 \bar{x}_0}}. \tag{5}$$

*Proof.* Fix $t \in \mathcal{B}_1$ and set $y_t = \min(\tilde{x}_t, \bar{x}_0)$. Since $\mathbb{E}_{\pi_t}[\tilde{x}_t] = \bar{x}_t \ge \bar{x}_0$, there is $i_1 \in V_t$ with $y_t(i_1) = \bar{x}_0$, while by definition of $\mathcal{B}_1$ there is $i_0 \in V_t$ with $y_t(i_0) \le \frac{1}{4}\bar{x}_0$.
- Regardless of whether $\bar{y}_t = \mathbb{E}_{\pi_t}[y_t]$ is $\ge \frac{1}{2}\bar{x}_0$ or $< \frac{1}{2}\bar{x}_0$, at least one $i_* \in \{i_0, i_1\}$ satisfies $|y_t(i_*) - \bar{y}_t| \ge \frac{1}{4}\bar{x}_0$. Since $\pi_t(i_*) \ge w_{\min} / s$, $\operatorname{Var}_{\pi_t}(y_t) \ge \frac{w_{\min}}{16 s} \bar{x}_0^2$, so $\mathcal{E}_{t-1}(y_t) \ge \gamma_0 \operatorname{Var}_{\pi_t}(y_t) \ge \frac{\gamma_0 w_{\min}}{16 s} \bar{x}_0^2$. Summing over $t \in \mathcal{B}_1$ and applying (3) yields $|\mathcal{B}_1| \le 48 s / (\gamma_0 w_{\min})$.
- Alternatively, $y_t(i_1) - y_t(i_0) \ge \frac{3}{4}\bar{x}_0$, so Lemma 2(1) gives $\mathcal{E}_{t-1}(y_t) \ge \frac{9 \bar{x}_0^2}{16 s R_{\max}}$; summing over $\mathcal{B}_1$ and applying (3) yields $|\mathcal{B}_1| \le \frac{16}{3} s R_{\max}$.
- For $\mathcal{B}_2$, (1) gives $\sum_{t=1}^{N} \gamma_0 \sigma_t^2 \le \sum_{u=0}^{N-1} \mathcal{E}_u(\tilde{x}_{u+1}) \le \|\tilde{x}_N\|_{L^2(\pi_N)}^2 \le (\max_j \tilde{x}_{Nj}) \bar{x}_N \le \frac{L_N}{w_{\min}} \cdot 2 \bar{x}_0 \le \frac{4 H \bar{x}_0}{w_{\min}}$, and Markov's inequality bounds $|\mathcal{B}_2|$. $\blacksquare$

---

## 2. Theorem 2 — Roughness-Free Expander Exponential Growth (Arbitrary Width)

This completely eliminates both the roughness assumption $Y > 20 / (w_{\min}\gamma_0)$ and the $\log(2 L_k)$ horizon term from [cp246/PRIME_REPULSION.md](../cp246/PRIME_REPULSION.md) Theorem 2.

**Theorem 2 (Unconditional, Zero Roughness Hypothesis).** *Fix $0 < w_{\min} \le W_{\max}$, $\gamma_0 \in (0, 1]$, $\alpha_* > 0$, and $E_{\max} \ge 1$. There exist explicit constants $C_1, C_2, C_3 > 0$ depending only on $(w_{\min}, W_{\max}, \gamma_0)$ (with $C_3$ also depending on $\alpha_*, E_{\max}$) such that for **any** actual orbit segment $a_0, \dots, a_N$ on a dyadic band $H \le L_t < 2 H$ ($H \ge 1$) admitting positive real weights $w_{ti} \in [w_{\min}, W_{\max}]$ with conserved total $s$ and uniform variance spectral gap $\gamma_t \ge \gamma_0$:*
1. *If $N > C_1 H$, then either $\bar{x}_0 \le C_0 := \frac{4}{w_{\min}} \log\!\left(\frac{40}{w_{\min}\gamma_0}\right) + 1$ (which already forces $N \le e^{2 W_{\max} C_0} H$), or there exists a date $t_0 \in [1, N]$ at which*
   $$\sigma_{t_0} \;\le\; C_2\, e^{-w_{\min} \bar{x}_0}. \tag{6}$$
2. *Consequently, if every date carries at least $\alpha_*$ of its $\pi_t$-mass on minimum-weight primes ($w_{ti} = w_{\min}$) of exponent $\le E_{\max}$, then $N > C_1 H$ forces the total weight $s \le C_3 = O(1)$. If moreover the weights lie in a fixed finite set $\mathcal{W} \subset [w_{\min}, W_{\max}]$, then **every** such orbit segment (at arbitrary width, with **zero** roughness hypothesis) satisfies*
   $$\boxed{\;N \;\ll_{\mathcal{W}, \gamma_0, \alpha_*, E_{\max}}\; 1 + \log a_N.\;} \tag{7}$$

*Proof.*
- **Case 1 ($\bar{x}_0 \le C_0$).** For every $0 \le t < N$, $\min_i \tilde{x}_{ti} \le \bar{x}_t < 2 \bar{x}_0 \le 2 C_0$, so $P^-(a_t) \le e^{2 W_{\max} C_0}$. Hence $g_t = L_{t+1} - L_t \ge \log(1 + e^{-2 W_{\max} C_0}) \ge \frac{1}{2} e^{-2 W_{\max} C_0}$ at every step, giving $N \le 2 e^{2 W_{\max} C_0} H$.
- **Case 2 ($\bar{x}_0 > C_0$).** Since $\bar{x}_0 > C_0 \ge 1$, Corollary 3 bounds
  $$|\mathcal{B}_1 \cup \mathcal{B}_2| \;\le\; \frac{48 s}{\gamma_0 w_{\min}} + \frac{4 H \bar{x}_0}{\gamma_0 w_{\min} e^{2 \bar{x}_0}} \;\le\; \frac{100 H}{\gamma_0 w_{\min} \bar{x}_0},$$
  using $s = L_0 / \bar{x}_0 \le 2 H / \bar{x}_0$ and $\bar{x}_0 e^{-2\bar{x}_0} \le \bar{x}_0^{-1}$. Put
  $$k \;:=\; \left\lceil \frac{4(W_{\max} + 2)}{\gamma_0}\,\bar{x}_0 \right\rceil.$$
  Notice $(|\mathcal{B}_1 \cup \mathcal{B}_2| + 1)(k + 1) \le C_1 H$ with $C_1 = O\!\left(\frac{W_{\max}}{\gamma_0^2 w_{\min}}\right)$, **independent of $s$ and $\bar{x}_0$** (the factor $\bar{x}_0$ cancels!). Thus if $N > C_1 H$, pigeonhole produces a contiguous block $[t_0, t_0 + k] \subset [1, N]$ disjoint from $\mathcal{B}_1 \cup \mathcal{B}_2$.
  On $[t_0, t_0 + k]$, every date $t$ satisfies $\min_i \tilde{x}_{ti} > \frac{1}{4}\bar{x}_0$, so every prime satisfies $p_{ti} > e^{\frac{1}{4} w_{\min} \bar{x}_0} > \frac{40}{w_{\min}\gamma_0}$. Splitting $d_t = d_t^{(\mathrm{norm})} + d_t^{(\mathrm{small})}$ at $\tilde{x}_{ti} \ge \bar{x}_t - 1$ vs $\tilde{x}_{ti} < \bar{x}_t - 1$ as in [cp246/PRIME_REPULSION.md](../cp246/PRIME_REPULSION.md) §3 (using $\|B_t \Pi_{t+1} f\|_{\pi_t} \le \sqrt{1 - \gamma_0}\|\Pi_{t+1} f\|_{\pi_{t+1}} \le (1 - \frac{\gamma_0}{2})\|\Pi_{t+1} f\|_{\pi_{t+1}}$ and $d_{ti} \le \frac{2}{w_{\min} p_{ti}} < \frac{\gamma_0}{20}|\tilde{x}_{ti} - \bar{x}_t|$ on small slots):
  $$\left(1 - \frac{\gamma_0}{20}\right)\sigma_t \;\le\; \left(1 - \frac{\gamma_0}{2}\right)\sigma_{t+1} + \frac{2 e^{W_{\max}}}{w_{\min}} e^{-w_{\min}\bar{x}_0} \implies \sigma_t \;\le\; \left(1 - \frac{9\gamma_0}{20}\right)\sigma_{t+1} + \frac{3 e^{W_{\max}}}{w_{\min}} e^{-w_{\min}\bar{x}_0}.$$
  Unrolling $k$ steps from $t_0$ to $t_0 + k$ and using $t_0 + k \notin \mathcal{B}_2$ (so $\sigma_{t_0 + k} \le e^{\bar{x}_0}$) together with $(1 - \frac{9\gamma_0}{20})^k e^{\bar{x}_0} \le e^{-(W_{\max}+1)\bar{x}_0} \le e^{-w_{\min}\bar{x}_0}$ yields (6) with $C_2 = 1 + \frac{20 e^{W_{\max}}}{3 w_{\min}\gamma_0}$.
- For Part 2, Markov's inequality at date $t_0$ forces at least $\frac{\alpha_* s}{2 w_{\min} E_{\max}}$ distinct primes of weight $w_{\min}$ into an interval of length $O(W_{\max} C_2 / \sqrt{\alpha_*})$, bounding $s \le C_3$. Once $s \le C_3$ and weights lie in a fixed finite set $\mathcal{W}$, the $S$-level weight-peeling argument of [cp246/PRIME_REPULSION.md](../cp246/PRIME_REPULSION.md) Theorem 1 (which extends verbatim from $\{1, \dots, S\}$ to any finite set $\mathcal{W} \subset \mathbb{R}_{>0}$, peeling $\mathcal{W}$ in increasing order) yields $N \ll_{\mathcal{W}, C_3, \gamma_0} 1 + L_N$ across all dyadic bands. $\blacksquare$

---

## 3. Theorems 3 & 4 — Sub-Expander Collapse ($\gamma \ge c/M$) and Pure Homogeneous Fiber-Orthogonal Collapse

Here we break the uniform-expander wall $\gamma_0 = \Theta(1)$ in two distinct ways: first for **arbitrary** (non-equitable) bounded-weight graphs down to $\gamma \ge c/M$ (killing 2D grids, $d$-D grids $d \ge 2$, and weakly-bridged expanders in $O(H)$ steps via Brun–Titchmarsh), and second for **equitable covering graphs** (all $M$-sheeted covers of finite templates like $\mathcal{M}_5^{\mathrm{alt}}$, $M \ge 2$), where fiber-orthogonal projection eliminates the 0th-order drift **identically** and works without Brun–Titchmarsh.

**Theorem 3 (Sub-Expander Brun–Titchmarsh Collapse for $\gamma \ge c / M$ — Unconditional).** *Fix $0 < w_{\min} \le W_{\max}$, $\alpha_* > 0$, $E_{\max} \ge 1$. Consider an actual orbit segment $a_0, \dots, a_N$ on $H \le L_t < 2 H$ with positive real weights $w_{ti} \in [w_{\min}, W_{\max}]$, conserved total $s$, uniform variance gap $\gamma_t \ge \gamma > 0$, and at least $M_0 \ge \frac{\alpha_* s}{w_{\min} E_{\max}}$ distinct primes of weight $w_{\min}$ at date $0$. Assume $P^-(a_t) \ge Y$ for all $0 \le t < k$, where $Y \ge 2$ satisfies the sharp secant condition*
$$Y\left(\bar{x}_0 - \frac{\log Y}{w_{\min}}\right) \;>\; \frac{40}{w_{\min} \gamma} \qquad \text{(note: } Y = 2 \text{ suffices whenever } \gamma \bar{x}_0 > \frac{50}{w_{\min}}\text{)}, \tag{8}$$
*and assume $k \ge \frac{20}{9 \gamma}\bigl(\log(2 L_k / w_{\min}) + w_{\min}\bar{x}_0\bigr)$ and $\delta := \frac{C_0'}{\gamma} e^{-w_{\min}\bar{x}_0} \le 1$ (where $C_0' := w_{\min}\sqrt{\frac{2}{\alpha_*}}(1 + \frac{20 e^{W_{\max}/w_{\min}}}{3 w_{\min}})$). Then Montgomery–Vaughan Brun–Titchmarsh forces*
$$\boxed{\;M_0\,\gamma\,\log\!\left(\frac{3 C_0'}{\gamma}\right) \;\le\; 12\, C_0'.\;} \tag{9}$$
*In particular, for any graph family with $\gamma \ge c / s$ (such as 2D tori, $d$-D grids $d \ge 2$, and expanders joined by a single bridge edge):*
- *As soon as $s > s_*(c, w_{\min}, W_{\max}, \alpha_*, E_{\max})$, (9) is **contradicted** in $k = O\!\left(s \log H + H\right) = \mathbf{O(H)}$ steps (using $s \le E_{\max} W_{\max}\omega(a_0) \ll H/\log H$ whenever all exponents are bounded).*
- *For $s \le c_1 \sqrt{H}$, $\gamma \bar{x}_0 \ge \frac{c H}{s^2} > \frac{50}{w_{\min}}$, so **$Y = 2$ (ZERO roughness hypothesis!)** suffices.*

*Proof.* Split at $\tilde{x}_{ti} \ge \bar{x}_t - \frac{1}{w_{\min}}$ (normal slots) vs $\tilde{x}_{ti} < \bar{x}_t - \frac{1}{w_{\min}}$ (small slots). On normal slots, $\log p_{ti} = w_{ti}\tilde{x}_{ti} \ge w_{\min}\bar{x}_0 - W_{\max}/w_{\min}$, so $d_{ti} \le \frac{2 e^{W_{\max}/w_{\min}}}{w_{\min}} e^{-w_{\min}\bar{x}_0}$. On any small slot, write $u = \bar{x}_t - \tilde{x}_{ti} \in (\frac{1}{w_{\min}}, \bar{x}_t - \frac{\log Y}{w_{\min}}]$. Since $\frac{d}{du}\bigl(u^{-1} e^{-w_{\min}(\bar{x}_t - u)}\bigr) = u^{-2}(w_{\min} u - 1) e^{-w_{\min}(\bar{x}_t - u)} > 0$ on $(\frac{1}{w_{\min}}, \infty)$, the ratio $d_{ti} / u \le \frac{2}{w_{\min}} u^{-1} e^{-w_{\min}(\bar{x}_t - u)}$ achieves its maximum at the right endpoint $p_{ti} = Y$, where by (8) it is $< \frac{\gamma}{20}$. Hence $\|d_t^{(\mathrm{small})}\|_{\pi_t} \le \frac{\gamma}{20}\sigma_t$. Proceeding exactly as in Theorem 2 (with $\sigma_k \le L_k / w_{\min}$) yields
$$\sigma_0 \;\le\; \left(1 + \frac{20 e^{W_{\max}/w_{\min}}}{3 w_{\min}\gamma}\right) e^{-w_{\min}\bar{x}_0}.$$
By Markov's inequality at date $0$, at least $M_0 / 2$ distinct primes of weight $w_{\min}$ satisfy $|\log p_{0i} - w_{\min}\bar{x}_0| \le \delta \le 1$, so they all lie in $[Y_0 e^{-\delta}, Y_0 e^\delta]$ ($Y_0 = e^{w_{\min}\bar{x}_0}$), an interval of length $Z = Y_0(e^\delta - e^{-\delta}) \le 3 Y_0 \delta = 3 C_0' / \gamma$ (independent of $Y_0$!). Montgomery–Vaughan's Brun–Titchmarsh theorem ($\pi(X + Z) - \pi(X) \le 2 Z / \log Z$ for $Z \ge 2$) gives $\frac{1}{2} M_0 \le \frac{2 Z}{\log Z} \le \frac{6 C_0' / \gamma}{\log(3 C_0' / \gamma)}$, proving (9). Since $M_0 \ge \frac{\alpha_* s}{w_{\min} E_{\max}}$, when $\gamma \ge c/s$ the left-hand side of (9) grows as $\Omega(\log s)$, giving a contradiction for all $s > s_*$. $\blacksquare$

**Theorem 4 (Pure Homogeneous Fiber-Orthogonal Collapse on Equitable Covers — Unconditional).** *Let $a_0, \dots, a_k$ be an actual odd-square orbit segment ($e_{ti} \ge 2$ even) whose transition graphs $(G_t, w_t)$ form an **equitable partition / regular cover** at every date $0 \le t \le k$: each $V_t$ partitions into role fibers $F_{t, r}$ such that all $u \in F_{t, r}$ share the same $(e_{t, r}, w_{t, r})$ ($w_{t, r} \in [w_{\min}, W_{\max}]$) and $\sum_{v \in F_{t+1, r'}} B_t(u, v) = \overline{B}_t(r, r')$ depends only on $(t, r, r')$. Let $\gamma > 0$ be a lower bound on the variance gap of $B_t$ restricted to the fiber-orthogonal complement $\mathcal{H}_{t+1}^\perp := \{f \in L^2(\pi_{t+1}) : \sum_{v \in F_{t+1, r'}} f(v) = 0\ \forall r'\}$. Suppose $P^-(a_t) \ge Y \ge \frac{8}{\gamma}$ for all $0 \le t < k$. Then for every fiber $F_{0, r}$ at date $0$ of size $M_r := |F_{0, r}| \ge 2$,*
$$\boxed{\;k \;\le\; \frac{4}{\gamma}\left(\frac{L_0}{M_r} + \log\!\left(\frac{W_{\max}\sqrt{s}\, L_k}{w_{\min}^{3/2}}\right)\right).\;} \tag{10}$$

*Proof.* Let $P_t^\parallel$ be orthogonal projection onto fiber-constant functions $\mathcal{H}_t^\parallel$ in $L^2(\pi_t)$ (replacing each coordinate by its fiber average $\mu_{t, r} = |F_{t, r}|^{-1}\sum_{u \in F_{t, r}} f(u)$), and $P_t^\perp = I - P_t^\parallel$. By equitability, $B_t(\mathcal{H}_{t+1}^\parallel) \subseteq \mathcal{H}_t^\parallel$, so $P_t^\perp B_t P_{t+1}^\parallel = 0$. Applying $P_t^\perp$ to $\tilde{x}_t = B_t \tilde{x}_{t+1} - d_t$ gives the exact recursion
$$\tilde{x}_t^\perp \;=\; P_t^\perp B_t \tilde{x}_{t+1}^\perp - d_t^\perp.$$
Write $\sigma_t^\perp := \|\tilde{x}_t^\perp\|_{L^2(\pi_t)}$. Since $\|P_t^\perp\| \le 1$ and $\tilde{x}_{t+1}^\perp \in \mathcal{H}_{t+1}^\perp$ has zero mean, $\|P_t^\perp B_t \tilde{x}_{t+1}^\perp\|_{\pi_t} \le \sqrt{1 - \gamma}\,\sigma_{t+1}^\perp \le (1 - \frac{\gamma}{2})\sigma_{t+1}^\perp$.

For the nonlinear drift, write $d_t(u) = \frac{1}{e_{t, r} w_{t, r}}\psi_{e_{t, r}}(w_{t, r}\tilde{x}_t(u))$ where $\psi_e(y) = \log(1 + e^{-y} + \dots + e^{-ey})$. For $y \ge \log 2$ (set $v = e^{-y} \le 1/2$),
$$|\psi_e'(y)| = \frac{\sum_{m=1}^e m v^m}{1 + \sum_{m=1}^e v^m} \le \frac{v}{(1 - v)^2} \le 4 v = 4 e^{-y}.$$
Defining the fiber-constant approximation $\tilde{d}_t(u) := \frac{1}{e_{t, r} w_{t, r}}\psi_{e_{t, r}}(w_{t, r}\mu_{t, r}) \in \mathcal{H}_t^\parallel$, since every $u \in F_{t, r}$ has $w_{t, r}\tilde{x}_t(u) = \log p_{t, u} \ge \log Y$ (hence also $w_{t, r}\mu_{t, r} \ge \log Y$) and $e_{t, r} \ge 2$, the Mean Value Theorem gives
$$|d_t(u) - \tilde{d}_t(u)| \;\le\; \frac{4}{e_{t, r}}\, e^{-\log Y}\,|\tilde{x}_t(u) - \mu_{t, r}| \;\le\; \frac{2}{Y}\,|\tilde{x}_t^\perp(u)|.$$
Since $P_t^\perp \tilde{d}_t = 0$, $\|d_t^\perp\|_{\pi_t} = \|P_t^\perp(d_t - \tilde{d}_t)\|_{\pi_t} \le \frac{2}{Y}\sigma_t^\perp$. Substituting into the triangle inequality and using $Y \ge 8/\gamma$ (so $2/Y \le \gamma/4$) gives the **pure homogeneous contraction**
$$\left(1 - \frac{\gamma}{4}\right)\sigma_t^\perp \;\le\; \left(1 - \frac{\gamma}{2}\right)\sigma_{t+1}^\perp \implies \sigma_t^\perp \;\le\; \left(1 - \frac{\gamma}{4}\right)\sigma_{t+1}^\perp,$$
hence $\sigma_0^\perp \le e^{-\gamma k / 4}\sigma_k^\perp \le e^{-\gamma k / 4} L_k / w_{\min}$.

For the lower bound at date $0$, list the $M_r \ge 2$ distinct primes in $F_{0, r}$ in increasing order $p_1 < p_2 < \dots < p_{M_r}$. Since $M_r - 1 \ge M_r / 2$ primes are $\ge p_2$ and $e_{0, r} \ge 2$, $\frac{1}{2} M_r \cdot 2 \log p_2 \le L_0$, so $p_2 \le e^{L_0 / M_r}$. Hence
$$|\tilde{x}_0^\perp(p_2) - \tilde{x}_0^\perp(p_1)| = \frac{\log(p_2 / p_1)}{w_{0, r}} \ge \frac{1}{W_{\max} p_2} \ge \frac{1}{W_{\max}} e^{-L_0 / M_r}.$$
Since $\pi_0(p_1) = \pi_0(p_2) \ge 2 w_{\min} / s$, $(\sigma_0^\perp)^2 \ge \frac{\pi_0(p_1)}{2}(\tilde{x}_0^\perp(p_2) - \tilde{x}_0^\perp(p_1))^2 \ge \frac{w_{\min}}{s W_{\max}^2} e^{-2 L_0 / M_r}$. Comparing the upper and lower bounds for $\sigma_0^\perp$ and taking logarithms gives (10). $\blacksquare$

**Corollary 5 (Universal Bounds on All Covers of $\mathcal{M}_5^{\mathrm{alt}}$).** *On every $M$-sheeted ($M \ge 2$) cover of $\mathcal{M}_5^{\mathrm{alt}}$ ($s = 160 M$, $w_{\min} = 3, W_{\max} = 8$, all exponents $\in \{2, 4\}$; verified for 1D rings and 2D tori in [verify_cp248.py](../../experiments/cp248/verify_cp248.py)):*
1. ***2D tori, $d$-D grids ($d \ge 2$), and bridged expanders ($\gamma \ge c / M$):** $k \ll_c H + M \log H \ll_c H$ (unconditional exponential growth under $Y \ge 8 M / c$, and for $M \le c_1 \sqrt{H}$ with zero roughness hypothesis by Theorem 3).*
2. ***Arbitrary connected covers (including 1D chains and time-varying connected covers):** Lemma 2(2) guarantees $\gamma \ge 9 / (160 M)^2$, so (10) gives $k \ll M H + M^2 \log H \ll M H \le H^2 / \log H$ (under $Y \ge C M^2$), a stretched-exponential scaling ($\log a_T \gg \sqrt{T \log T}$) completely independent of graph symmetry.*
