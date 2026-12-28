# Cp249. Space-Time Spanning-Tree Poincaré Inequality and Polynomial-Delay Block Contraction

Unconditional solo paper proof upgrading the block-contraction engine of [cp246/PRIME_REPULSION.md](../cp246/PRIME_REPULSION.md) Theorem 1 and [cp248/TRUNCATED_ENERGY_AND_SUBEXPANDER.md](../cp248/TRUNCATED_ENERGY_AND_SUBEXPANDER.md) Theorem 4 from single-step connected graphs (or exponential-in-$L_{\max}$ min-entry Doeblin bounds) to **arbitrary $L$-step space-time connected layered transition graphs** with **polynomial** dependence on both block length $L$ and total weight $s$. Verified numerically on disconnected-per-step / connected-per-block graphs in [verify_eisenstein_rigidity.py](../../experiments/cp249/verify_eisenstein_rigidity.py) ([RESULT.json](../../experiments/cp249/RESULT.json)).

---

## 1. Theorem 1 — Exact Space-Time Spanning-Tree Poincaré Inequality

Let $(V_t, \pi_t, B_t)_{t=0}^{L}$ be any $L$-step conserved weighted-slot transition sequence ($e_{ti} w_{ti} = \sum_j m_{tij} w_{t+1, j}$, total conserved weight $s = \sum_i e_{ti} w_{ti}$, weights $w_{ti} \ge w_{\min} > 0$, $\pi_t(i) = e_{ti} w_{ti} / s$, $B_t(i, j) = m_{tij} w_{t+1, j} / (e_{ti} w_{ti})$). Form the undirected layered **space-time graph** $G_{[0, L]}$ with vertex set $\bigsqcup_{u=0}^{L} V_u$ and edges $E_u = \{(i, j) \in V_u \times V_{u+1} : m_{uij} > 0\}$ ($0 \le u < L$) carrying conductances $c_u(i, j) := m_{uij} w_{u+1, j} \ge w_{\min}$. Write $B_{0, L} := B_0 B_1 \cdots B_{L-1}$.

**Theorem 1 (Space-Time Spanning-Tree Poincaré Inequality — Unconditional, Exact).** *Suppose the space-time graph $G_{[0, L]}$ is connected (individual single-step bipartite graphs $G_u$ need **not** be connected). Then for every $f \in \mathbb{R}^{V_L}$,*
$$\boxed{\;\operatorname{Var}_{\pi_L}(f) - \operatorname{Var}_{\pi_0}(B_{0, L} f) \;\ge\; \gamma_L\,\operatorname{Var}_{\pi_L}(f), \qquad \gamma_L \;:=\; \frac{2\, w_{\min}^2}{(L + 1)\, s^2}.\;} \tag{1}$$
*Consequently, $\|B_{0, L} \Pi_L f\|_{L^2(\pi_0)} \le \sqrt{1 - \gamma_L}\,\|\Pi_L f\|_{L^2(\pi_L)} \le \bigl(1 - \frac{\gamma_L}{2}\bigr)\|\Pi_L f\|_{L^2(\pi_L)}$.*

*Proof.* Define the drift-free backward trajectory $f_L := f$ and $f_u := B_u f_{u+1}$ for $u = L - 1, \dots, 0$, so $f_0 = B_{0, L} f$ and all $f_u$ share the same mean $\mathbb{E}_{\pi_u}[f_u] = \mathbb{E}_{\pi_L}[f]$. At each step $u$, expanding the weighted sum of squared edge differences gives the exact identity
$$\sum_{(i, j) \in E_u} c_u(i, j)\,\big(f_{u+1}(j) - f_u(i)\big)^2 = \sum_{i \in V_u} e_{ui} w_{ui}\,\operatorname{Var}_{B_u(i, \cdot)}(f_{u+1}) = s\,\mathcal{E}_u(f_{u+1}) = s\bigl(\operatorname{Var}_{\pi_{u+1}}(f_{u+1}) - \operatorname{Var}_{\pi_u}(f_u)\bigr).$$
Summing over $u = 0, \dots, L - 1$ gives the exact space-time Dirichlet energy identity:
$$s\bigl(\operatorname{Var}_{\pi_L}(f_L) - \operatorname{Var}_{\pi_0}(f_0)\bigr) \;=\; \sum_{u=0}^{L-1} \sum_{(i, j) \in E_u} c_u(i, j)\,\big(f_{u+1}(j) - f_u(i)\big)^2. \tag{2}$$
Now pick any spanning tree $T$ of the connected graph $G_{[0, L]}$. Since $|V_u| \le s / w_{\min}$ for each $0 \le u \le L$, $T$ has at most $(L + 1) s / w_{\min}$ vertices, so for any two terminal vertices $v_1, v_2 \in V_L$, the unique path $\gamma_{v_1, v_2}$ in $T$ has length $|\gamma_{v_1, v_2}| \le (L + 1) s / w_{\min}$. Since every edge $e \in E(G_{[0, L]})$ has $c_e \ge w_{\min}$, Cauchy–Schwarz along $\gamma_{v_1, v_2}$ gives
$$\big(f_L(v_1) - f_L(v_2)\big)^2 \;\le\; \frac{(L + 1) s}{w_{\min}^2} \sum_{e \in \gamma_{v_1, v_2}} c_e\,(\Delta_e f)^2 \;\le\; \frac{(L + 1) s^2}{w_{\min}^2}\bigl(\operatorname{Var}_{\pi_L}(f_L) - \operatorname{Var}_{\pi_0}(f_0)\bigr).$$
Averaging over $(v_1, v_2) \sim \pi_L \times \pi_L$ and dividing by $2$ yields $\operatorname{Var}_{\pi_L}(f_L) \le \frac{(L + 1) s^2}{2 w_{\min}^2}\bigl(\operatorname{Var}_{\pi_L}(f_L) - \operatorname{Var}_{\pi_0}(f_0)\bigr)$, proving (1). $\blacksquare$

---

## 2. Theorem 2 — Polynomial-Delay Block Contraction via 1-Step Discrete Gronwall

**Theorem 2 (Unconditional Polynomial-Delay Contraction).** *Let $a_0, \dots, a_N$ be an actual orbit segment on $H \le L_t < 2 H$ with weights $w_{ti} \in [w_{\min}, W_{\max}]$ and conserved total $s$, such that every length-$L$ space-time block $G_{[t, t+L]}$ is connected. Put $\gamma_L := \frac{2 w_{\min}^2}{(L + 1) s^2}$.*
1. *(General non-equitable case — polynomial upgrade of `cp246` Theorem 1)* *If $P^-(a_u) \ge Y \ge \frac{16 L}{w_{\min} \gamma_L}$ for all $u \in [t, t + L)$, then*
   $$\sigma_t \;\le\; \left(1 - \frac{\gamma_L}{4}\right)\sigma_{t+L} + 2 L C_w\, e^{-w_{\min}\bar{x}_0}, \qquad C_w := \frac{2 e^{W_{\max}/w_{\min}}}{w_{\min}}. \tag{3}$$
   *In particular, in [cp246/PRIME_REPULSION.md](../cp246/PRIME_REPULSION.md) Theorem 1 (fixed integer weights of total $\le S$ with $L_{\max}$-step connectivity), the block contraction time improves from exponential $S^{O(L_{\max})}$ to **polynomial** $O(L_{\max}^2 S^2 (\log H + H))$.*
2. *(Bi-equitable delayed-merging covers — generalization of `cp248` Theorem 4)* *Suppose the odd-square orbit segment ($e_{ti} \ge 2$ even) is a **bi-equitable** $M$-sheeted cover ($M \ge 2$) at every date $u$ (meaning both forward and backward transition totals between role fibers depend only on role types, so $B_u(\mathcal{H}_{u+1}^\perp) \subseteq \mathcal{H}_u^\perp$). If $P^-(a_u) \ge Y \ge \frac{16 L}{\gamma_L}$ for all $0 \le u < k L$, then every fiber $F_{0, r}$ of size $M_r \ge 2$ forces*
   $$\sigma_t^\perp \;\le\; \left(1 - \frac{\gamma_L}{4}\right)\sigma_{t+L}^\perp \qquad \text{and hence} \qquad k L \;\le\; \frac{4 L}{\gamma_L}\left(\frac{L_0}{M_r} + \log\!\left(\frac{W_{\max}\sqrt{s}\, L_{kL}}{w_{\min}^{3/2}}\right)\right). \tag{4}$$

*Proof.*
1. For every $u \in [t, t + L)$, splitting $d_u = d_u^{(\mathrm{norm})} + d_u^{(\mathrm{small})}$ at $\tilde{x}_{ui} \ge \bar{x}_u - \frac{1}{w_{\min}}$ gives $\|d_u\|_{\pi_u} \le b + \eta \sigma_u$ with $b := C_w e^{-w_{\min}\bar{x}_0}$ and $\eta := \frac{2}{w_{\min} Y} \le \frac{\gamma_L}{8 L} \le \frac{1}{8 L}$. Since $\|B_u\|_{L^2(\pi_{u+1}) \to L^2(\pi_u)} \le 1$, each single step gives $\sigma_u \le \sigma_{u+1} + b + \eta \sigma_u$, i.e., $(1 - \eta)\sigma_u \le \sigma_{u+1} + b$. Unrolling backwards from $t + L$ to $t + r$ ($0 \le r < L$) and noting $(1 - \eta)^{-L} \le (1 - \frac{1}{8 L})^{-L} \le e^{1/4} < 2$ for every $L \ge 1$ gives
   $$\sigma_{t+r} \;\le\; 2\,\sigma_{t+L} + 2 L b \qquad (0 \le r < L).$$
   Meanwhile, expanding $\tilde{x}_t = B_{t, t+L}\tilde{x}_{t+L} - \sum_{r=0}^{L-1} B_{t, t+r} d_{t+r}$, subtracting means, applying Theorem 1 to $B_{t, t+L}(\tilde{x}_{t+L} - \bar{x}_{t+L})$, and using $\|B_{t, t+r}\| \le 1$ yields
   $$\sigma_t \;\le\; \left(1 - \frac{\gamma_L}{2}\right)\sigma_{t+L} + \sum_{r=0}^{L-1} (b + \eta \sigma_{t+r}) \;\le\; \left(1 - \frac{\gamma_L}{2} + 2 L \eta\right)\sigma_{t+L} + L(1 + 2 L \eta) b.$$
   Since $2 L \eta \le \frac{\gamma_L}{4} \le \frac{1}{4}$, this yields (3).
2. By bi-equitability, $B_u$ maps $\mathcal{H}_{u+1}^\perp$ into $\mathcal{H}_u^\perp$, so $f_u^\perp := B_u f_{u+1}^\perp$ stays in $\mathcal{H}_u^\perp$ without re-projecting and obeys Theorem 1 identically: $\|B_{t, t+L}\tilde{x}_{t+L}^\perp\|_{\pi_t} \le (1 - \frac{\gamma_L}{2})\sigma_{t+L}^\perp$. On each single step, the Lipschitz bound of [cp248/TRUNCATED_ENERGY_AND_SUBEXPANDER.md](../cp248/TRUNCATED_ENERGY_AND_SUBEXPANDER.md) Theorem 4 gives $\|d_u^\perp\|_{\pi_u} \le \frac{2}{Y}\sigma_u^\perp$ ($b = 0$, $\eta = \frac{2}{Y} \le \frac{\gamma_L}{8 L}$). The same discrete Gronwall bound gives $\sigma_{t+r}^\perp \le 2\sigma_{t+L}^\perp$ ($0 \le r < L$), hence $\sigma_t^\perp \le (1 - \frac{\gamma_L}{2} + 2 L \eta)\sigma_{t+L}^\perp \le (1 - \frac{\gamma_L}{4})\sigma_{t+L}^\perp$. Comparing with the distinct-prime lower bound $\sigma_0^\perp \ge \frac{\sqrt{w_{\min}}}{W_{\max}\sqrt{s}} e^{-L_0 / M_r}$ gives (4). $\blacksquare$
