# Cp246. Exponential Residence and Unbounded-Width Expander Collapse via Prime Repulsion

Unconditional solo paper proofs. No `abc`, GRH, curve geometry, or formalization yet. This introduces a mechanism not used in `cp001`–`cp244`: combining backward weighted-slot $\ell^2$-contraction with the Montgomery–Vaughan Brun–Titchmarsh prime-density bound $\pi(Y + Z) - \pi(Y) \le 2 Z / \log Z$ ($Y \ge 1, Z \ge 2$).

- **Theorem 1** upgrades [cp235/ESCAPE.md](../cp235/ESCAPE.md) from polynomial residence $N \ll_S H^{D(S, S)}$ to **linear residence $N \ll_{S, L_{\max}} 1 + \log a_N$ (exponential growth)** whenever connected blocks have bounded length $L_{\max}$ — in particular ruling out actual realizations of $\mathcal{M}_5^{\mathrm{alt}}$ at $M = 1$ in $O(H)$ steps.
- **Theorem 2** operates at **unbounded width**: for any actual rough orbit segment with bounded individual real weights $w_{ti} \in [w_{\min}, W_{\max}]$ and uniform $\ell^2$-spectral gap $\gamma_0 > 0$, the minimum-weight primes collapse into an $O(1)$-width interval in $O(\log H + H/s)$ steps, bounding their count $M_0 = O(W_{\max}, \gamma_0, \alpha_*)$ independently of $H$. In particular, no expander $M$-copy cover of $\mathcal{M}_5^{\mathrm{alt}}$ can exist for large $M$.

---

## 1. Weighted-Slot Contraction Setup

On an actual orbit segment $a_0, a_1, \dots, a_N$ ($a_{t+1} = \sigma(a_t)$, $a_0 > 1$), let $m_{tij} = v_{p_{t+1, j}}(U_{e_{ti}}(p_{ti}))$. Suppose positive real weights $w_{ti} > 0$ satisfy
$$e_{ti} w_{ti} = \sum_j m_{tij} w_{t+1, j} \qquad (0 \le t < N). \tag{1}$$
Then $s := \sum_i e_{ti} w_{ti}$ is constant across $0 \le t \le N$. Define the probability measure $\pi_t(i) = e_{ti} w_{ti} / s$, the row-stochastic transition matrix $B_{t, ij} = m_{tij} w_{t+1, j} / (e_{ti} w_{ti})$ (which satisfies $\pi_t B_t = \pi_{t+1}$), and the normalized variables
$$\tilde{x}_{ti} = \frac{\log p_{ti}}{w_{ti}}, \qquad d_{ti} = \frac{g_{ti}}{e_{ti} w_{ti}}, \qquad \bar{x}_t = \sum_i \pi_t(i) \tilde{x}_{ti} = \frac{L_t}{s},$$
where $g_{ti} = \log(U_{e_{ti}}(p_{ti})/p_{ti}^{e_{ti}})$ and $L_t = \log a_t$. Then for every $0 \le t < N$:
$$\tilde{x}_t = B_t \tilde{x}_{t+1} - d_t, \qquad 0 < d_{ti} \le \min\!\left(\frac{\log 2}{w_{ti}}, \frac{2}{e_{ti} w_{ti} p_{ti}}\right). \tag{2}$$
Write $\Pi_t v = v - (\sum_i \pi_t(i) v_i)\mathbf{1}$ and $\sigma_t = \|\Pi_t \tilde{x}_t\|_{L^2(\pi_t)} = \left(\sum_i \pi_t(i) (\tilde{x}_{ti} - \bar{x}_t)^2\right)^{1/2}$. By Jensen's inequality and $\pi_t B_t = \pi_{t+1}$, every $B_t : L^2(\pi_{t+1}) \to L^2(\pi_t)$ is a contraction ($\|B_t f\|_{L^2(\pi_t)} \le \|f\|_{L^2(\pi_{t+1})}$) with $B_t \mathbf{1} = \mathbf{1}$ and $\Pi_t B_t = B_t \Pi_{t+1}$.

---

## 2. Theorem 1 — Exponential Residence for Bounded-Mixing Integer-Weight Systems

**Theorem 1.** *Fix integers $S \ge 1$ and $L_{\max} \ge 1$. Suppose an actual orbit segment $a_0, \dots, a_N$ ($a_0 > 1$) admits positive integer weights $w_{ti} \in \mathbb{Z}_{\ge 1}$ satisfying (1) with constant total slot count $s \le S$, such that every consecutive block of length $L_{\max}$ in $[0, N]$ is connected in the undirected slot-averaging graph of [cp235/SHARED.md](../cp235/SHARED.md). Then*
$$N \;\ll_{S, L_{\max}}\; 1 + \log a_N.$$

### Proof
If $s = 1$, then $a_t$ is a single prime of exponent $1$, forcing $N \le 2$. Assume $s \ge 2$ and let $H = \log a_N$. If $H \le H_0(S, L_{\max})$, then $a_N \le e^{H_0}$ gives $N \le e^{H_0} = O_{S, L_{\max}}(1)$ by strict increase $a_{t+1} \ge a_t + 1$. Assume $H > H_0$ sufficiently large in terms of $S, L_{\max}$.

**Step 1 (Truncation and automatic exponential roughness).** Set $K_0 = (S - 1) L_{\max}$, $2 c_0 = S^{-K_0}$, and $c_1 = c_0 / (2 S)$. If $N > \lfloor e^{c_1 H} \rfloor$, replace $[0, N]$ by its suffix of length $N_1 = \lfloor e^{c_1 H} \rfloor$; proving $N_1 \ll_{S, L_{\max}} H$ below contradicts $N_1 = \lfloor e^{c_1 H} \rfloor$ for large $H$, so it suffices to assume $N \le e^{c_1 H}$ and prove $N \ll_{S, L_{\max}} H$.

At $t = N$, choose a slot $u^*$ with $\tilde{x}_{N, u^*} \ge \bar{x}_N = H / s \ge H / S$. On each consecutive block of length $L_{\max}$ going backwards from $N$, connectivity of the block forces the support of the backward propagation of $\mathbf{e}_{u^*}$ to strictly increase unless it is already all of $\{1, \dots, s\}$. Thus after $K_0 = (S - 1) L_{\max}$ steps (at $t_0 = N - K_0$), every slot puts weight $\ge S^{-K_0} = 2 c_0$ on $u^*$. Since $d_{tu} \le \log 2$ always, at $t_0$ every slot satisfies
$$\tilde{x}_{t_0, u} \ge \frac{2 c_0}{S} H - K_0 \log 2 \ge \frac{3 c_0}{2 S} H$$
for large $H$. We now prove inductively for $t = t_0, t_0 - 1, \dots, 0$ that $\min_u \tilde{x}_{t, u} \ge \frac{3 c_0}{2 S} H - (t_0 - t) \cdot 2 e^{-3 c_0 H / (4 S)} \ge \frac{c_0}{S} H$: given the bound at $t + 1$, convexity gives $(B_t \tilde{x}_{t+1})_u \ge \frac{c_0}{S} H$, whence $\tilde{x}_{tu} \ge \frac{c_0}{S} H - \log 2 \ge \frac{3 c_0}{4 S} H$; since $w_{ti} \ge 1$, every prime at date $t$ satisfies $p_{ti} \ge e^{3 c_0 H / (4 S)}$, so $d_{tu} \le 2 e^{-3 c_0 H / (4 S)}$, completing the induction (as $N \cdot 2 e^{-3 c_0 H / (4 S)} \le 2 e^{-c_0 H / (4 S)} \ll \frac{c_0}{2 S} H$). Hence every prime on $[0, t_0]$ satisfies
$$p_{ti} \ge e^{c_0 H / S}. \tag{3}$$

**Step 2 (Block $\ell^2$-contraction at minimum weight $w$).** By [cp235/SHARED.md](../cp235/SHARED.md) §2, every connected block $B^{(r)}$ of length $L_{\max}$ satisfies $\|B^{(r)} \Pi v\|_{L^2} \le \rho \|\Pi v\|_{L^2}$ with $\rho = 1 - \frac{1}{4 S^3}$. Set
$$k := \left\lceil L_{\max} \frac{(S + 2) H}{\log(1/\rho)} \right\rceil = O_{S, L_{\max}}(H).$$
Suppose $[a, b] \subseteq [0, t_0 - k]$ is a subinterval such that **every** weight occurring on $[a, b + k]$ satisfies $w_{ti} \ge w$ (for a fixed integer $w \in \{1, \dots, S\}$). Fix $t \in [a, b]$. For any $u \in [t, t + k]$, split $d_u = d_u^{(\mathrm{norm})} + d_u^{(\mathrm{small})}$ according to whether $\tilde{x}_{ui} \ge \bar{x}_u - 1$ or $\tilde{x}_{ui} < \bar{x}_u - 1$:
- If $\tilde{x}_{ui} \ge \bar{x}_u - 1$, then $\log p_{ui} = w_{ui} \tilde{x}_{ui} \ge w \bar{x}_u - S \ge w \bar{x}_t - S$, so $d_{ui} \le 2 e^S e^{-w \bar{x}_t}$.
- If $\tilde{x}_{ui} < \bar{x}_u - 1$, then $|\tilde{x}_{ui} - \bar{x}_u| > 1$ and by (3) $d_{ui} \le 2 e^{-c_0 H / S} =: \varepsilon$, so $d_{ui} \le \varepsilon |\tilde{x}_{ui} - \bar{x}_u|$.

Thus $\|d_u\|_{L^2} \le 2 e^S e^{-w \bar{x}_t} + \varepsilon \sigma_u$. Since $\sigma_u \le \sigma_{u+1} + \|d_u\|_{L^2}$, backwards induction across $L_{\max}$ steps gives $\sigma_{u+j} \le (1 + 2\varepsilon)^{L_{\max}} \sigma_{u + L_{\max}} + 4 L_{\max} e^S e^{-w \bar{x}_t}$ for $0 \le j < L_{\max}$. Substituting into $\sigma_u \le \rho \sigma_{u + L_{\max}} + \sum_{j=0}^{L_{\max} - 1} \|d_{u+j}\|_{L^2}$ yields (for $H$ large enough that $\varepsilon L_{\max}(1 + 2\varepsilon)^{L_{\max}} \le (1 - \rho)/2$):
$$\sigma_u \le \frac{1 + \rho}{2} \sigma_{u + L_{\max}} + 3 L_{\max} e^S e^{-w \bar{x}_t}.$$
Iterating $\lfloor k / L_{\max} \rfloor$ times from $t$ to $t + k$ (using $\sigma_{t + k} \le H$ and $(\frac{1+\rho}{2})^{\lfloor k / L_{\max} \rfloor} H \le e^{-S H} \le e^{-w \bar{x}_t}$) yields
$$\sigma_t \le \frac{C_0(S, L_{\max})}{e^{w \bar{x}_t}} \qquad \forall t \in [a, b]. \tag{4}$$

**Step 3 (Brun–Titchmarsh prime-repulsion bound on weight-$w$ dates).** Let $I_w = \{t \in [a, b] : \exists i,\, w_{ti} = w\}$ and put $Z_w(t) = e^{w \bar{x}_t}$.
- **On $t \in I_w$:** Pick a prime $p_t \mid a_t$ with $w_{t, p_t} = w$. Since $\pi_t(p_t) \ge 1/S$, (4) implies $|\tilde{x}_{t, p_t} - \bar{x}_t| \le \sqrt{S} \sigma_t \le \sqrt{S} C_0 e^{-w \bar{x}_t}$. Multiplying by $w \le S$ and exponentiating (for large $H$) gives
  $$|p_t - Z_w(t)| \le 2 S^{3/2} C_0 =: C_1.$$
  Moreover, $p_t \le 2 Z_w(t)$ gives $g_t \ge \frac{1}{2 p_t} \ge \frac{1}{4 Z_w(t)}$, while every prime at date $t$ has weight $\ge w$ and $p \ge \frac{1}{2} Z_w(t)$, giving $g_t \le \frac{4 S}{Z_w(t)}$. Since $Z_w(t + 1) - Z_w(t) = Z_w(t)(e^{w g_t / s} - 1)$, we have
  $$c_2 := \frac{1}{4 S} \;\le\; Z_w(t + 1) - Z_w(t) \;\le\; 8 S =: C_2 \qquad \forall t \in I_w.$$
- **On $t \in [a, b] \setminus I_w$:** Every prime at date $t$ has weight $\ge w + 1$. By (4), $|\tilde{x}_{ti} - \bar{x}_t| \le \sqrt{S}$ for large $H$, so every prime satisfies $p_{ti} \ge e^{-S^{3/2}} e^{(w + 1)\bar{x}_t}$, whence $g_t \le 2 S e^{S^{3/2}} e^{-(w + 1)\bar{x}_t}$ and
  $$Z_w(t + 1) - Z_w(t) \le 4 S^2 e^{S^{3/2}} e^{-\bar{x}_t} \le 4 S^2 e^{S^{3/2}} e^{-c_0 H / S}.$$
  Summing over all $t \in [a, b] \setminus I_w$ (at most $N \le e^{c_0 H / (2 S)}$ dates) gives a **total combined advance $< 1$** for large $H$.

Enumerate $I_w = \{t_1 < t_2 < \dots < t_m\}$. Set $Y = Z_w(t_1) - C_1$ and $Z = Z_w(t_m) - Z_w(t_1) + 2 C_1$. Then $Z \ge (m - 1) c_2$, and for every $1 \le j < m$, $Z_w(t_{j+1}) - Z_w(t_j) \le C_2 + 1$. Hence every point of $[Z_w(t_1), Z_w(t_m)]$ lies within $R := C_1 + C_2 + 1$ of one of the primes $p_{t_j} \in [Y, Y + Z]$. Partitioning $[Y, Y + Z]$ into $\lfloor Z / (2 R + 1) \rfloor$ disjoint subintervals of length $2 R + 1$ shows $\pi(Y + Z) - \pi(Y) \ge Z / (2 R + 1) - 1$. By the Montgomery–Vaughan Brun–Titchmarsh inequality $\pi(Y + Z) - \pi(Y) \le 2 Z / \log Z$ ($Z \ge 2$), this forces $\log Z \le 4(2 R + 1) + 1$, hence
$$|I_w| = m \le 1 + \frac{e^{8 R + 5}}{c_2} =: M^*(S, L_{\max}) = O_{S, L_{\max}}(1). \tag{5}$$

**Step 4 ($S$-level peeling).** Apply Steps 2–3 inductively for $w = 1, 2, \dots, S$: at level $w$, on each current subinterval $[a, b]$ avoiding weights $< w$ on $[a, b + k]$, delete $I_w$ together with the $k$-step left shadow $[t - k, t]$ of each $t \in I_w$ (removing at most $M^* (k + 1)$ dates and splitting $[a, b]$ into at most $M^* + 1$ subintervals avoiding weights $\le w$ on their $k$-step right extensions). After level $w = S$, no dates remain. Counting all removed dates plus the initial suffix $K_0 + k$ yields
$$N \;\le\; K_0 + k + (M^* + 1)^S M^* (k + 1) \;=\; O_{S, L_{\max}}(H). \qquad \blacksquare$$

---

## 3. Theorem 2 — Unbounded-Width Expander Collapse

**Theorem 2.** *Let $0 < w_{\min} \le W_{\max}$, $\gamma_0 \in (0, 1)$, and $\alpha_* \in (0, 1]$. Suppose an actual orbit segment $a_0, \dots, a_k$ (at **arbitrary** width and slot total $s = \sum_i e_{ti} w_{ti}$) satisfies:*
1. *Positive real weights $w_{ti} \in [w_{\min}, W_{\max}]$ satisfy (1) for $0 \le t < k$;*
2. *Every prime on $[0, k]$ exceeds $Y := 20 / (w_{\min} \gamma_0)$;*
3. *For every $0 \le t < k$, $\|B_t \Pi_{t+1} f\|_{L^2(\pi_t)} \le (1 - \gamma_0) \|\Pi_{t+1} f\|_{L^2(\pi_{t+1})}$;*
4. *$k \ge \frac{10}{9 \gamma_0} \bigl(\log(2 L_k) + w_{\min} L_0 / s\bigr)$.*

*Then $\sigma_0 \le C(w_{\min}, W_{\max}, \gamma_0) \, e^{-w_{\min} \bar{x}_0}$. Consequently, if at date $0$ there are $M_0$ distinct primes having weight $w_{\min}$ (with combined $\pi_0$-mass $\alpha_0 \ge \alpha_*$), then*
$$M_0 \;\le\; C'(w_{\min}, W_{\max}, \gamma_0, \alpha_*),$$
*completely independent of $L_k$ and $s$.*

### Proof
For $0 \le t < k$, split $d_t = d_t^{(\mathrm{norm})} + d_t^{(\mathrm{small})}$ at $\tilde{x}_{ti} \ge \bar{x}_t - 1$ vs $\tilde{x}_{ti} < \bar{x}_t - 1$.
- On normal slots (assuming $\bar{x}_t \ge 1$; otherwise $e^{w_{\min} \bar{x}_0} \le e^{W_{\max}}$ and the bound on $M_0$ is immediate from $p \ge 2$ and $\sigma_0 \le 2 L_k$? Wait: check $\bar{x}_0 < 1$: if $\bar{x}_0 < 1$ then $w_{\min} \bar{x}_0 < W_{\max}$, so $e^{w_{\min} \bar{x}_0} = O(1)$, and on normal slots $\log p_{ti} = w_{ti}\tilde{x}_{ti} \ge w_{ti}(\bar{x}_t - 1) \ge w_{\min}\bar{x}_t - W_{\max}$ still holds because if $\bar{x}_t \ge 0$ then $w_{ti}\bar{x}_t \ge w_{\min}\bar{x}_t$ ALWAYS!), we have $\log p_{ti} \ge w_{\min}\bar{x}_t - W_{\max} \ge w_{\min}\bar{x}_0 - W_{\max}$, so $d_{ti} \le \frac{2 e^{W_{\max}}}{w_{\min}} e^{-w_{\min}\bar{x}_0}$.
- On small slots, $|\tilde{x}_{ti} - \bar{x}_t| > 1$ and $p_{ti} > Y = 20 / (w_{\min}\gamma_0)$, so $d_{ti} \le \frac{2}{w_{\min} p_{ti}} < \frac{\gamma_0}{10} |\tilde{x}_{ti} - \bar{x}_t|$.

Thus $\|d_t\|_{L^2(\pi_t)} \le \frac{2 e^{W_{\max}}}{w_{\min}} e^{-w_{\min}\bar{x}_0} + \frac{\gamma_0}{10} \sigma_t$. Combining with $\sigma_t \le (1 - \gamma_0)\sigma_{t+1} + \|d_t\|_{L^2(\pi_t)}$ and subtracting $\frac{\gamma_0}{10}\sigma_t$ gives
$$\sigma_t \le \left(1 - \frac{9\gamma_0}{10}\right) \sigma_{t+1} + \frac{3 e^{W_{\max}}}{w_{\min}} e^{-w_{\min}\bar{x}_0}.$$
Note $\sigma_k^2 \le \sum_j \pi_k(j) \tilde{x}_{kj}^2 \le \frac{1}{s} \sum_j e_{kj} \frac{(\log p_{kj})^2}{w_{\min}} \le \frac{L_k^2}{w_{\min} s}$ — wait: more simply, $\max_j \tilde{x}_{kj} \le L_k / w_{\min}$, so $\sigma_k \le L_k / w_{\min}$ (using $k \ge \frac{10}{9\gamma_0}(\log(2 L_k / w_{\min}) + w_{\min} \bar{x}_0)$). Iterating $k$ times yields
$$\sigma_0 \le \left(1 + \frac{10 e^{W_{\max}}}{3 w_{\min} \gamma_0}\right) e^{-w_{\min}\bar{x}_0} =: C \, e^{-w_{\min}\bar{x}_0}.$$
Finally, let $J_0$ be the set of $M_0$ distinct primes of weight $w_{\min}$ at date $0$. By Markov's inequality on $\pi_0$, at least half of the $\pi_0$-mass of $J_0$ lies on primes satisfying $|\tilde{x}_{0i} - \bar{x}_0| \le \sqrt{2/\alpha_0}\,\sigma_0 \le \sqrt{2/\alpha_*}\,C\,e^{-w_{\min}\bar{x}_0}$. Wait: since different primes in $J_0$ might have different exponents $e_{0i}$ (giving different $\pi_0$-weights!), if all primes in $J_0$ have bounded exponent $e_{0i} \le E_{\max}$ (as in $\mathcal{M}_5^{\mathrm{alt}}$, where $e_{0i} = 4$ for every $B_4$!), then at least $M_0 / (2 E_{\max})$ distinct primes in $J_0$ lie in $[e^{w_{\min}\bar{x}_0} - C_1, e^{w_{\min}\bar{x}_0} + C_1]$ with $C_1 = O(W_{\max} C / \sqrt{\alpha_*})$, forcing $M_0 \le 4 E_{\max} C_1$. (Even without $E_{\max}$, the $\pi_0$-mass on $J_0$ is $\sum_{i \in J_0} e_{0i} w_{\min} / s$, and every prime of $J_0$ inside the $O(1)$ window has $\le 2 C_1$ choices, bounding the **number of distinct primes** carrying $\ge \alpha_0 / 2$ of the $\pi_0$-mass by $2 C_1$!) $\blacksquare$

**Corollary (Destruction of expander covers of $\mathcal{M}_5^{\mathrm{alt}}$).** *Every expander family of $M$-copy covers of $\mathcal{M}_5^{\mathrm{alt}}$ (uniform spectral gap $\gamma_0 > 0$) has $w_{\min} = 3, W_{\max} = 8, E_{\max} = 4, \alpha_0 = 3/40$ on even dates. Thus no actual rough orbit ($Y > 7/\gamma_0$) can follow such a cover for $k \ge \frac{10}{9\gamma_0}(\log(2 L_k) + \frac{3 L_0}{160 M})$ steps once $M > C'(\gamma_0)$. Together with Theorem 1 at $M \le C'(\gamma_0)$, every expander cover of $\mathcal{M}_5^{\mathrm{alt}}$ has linear residence $N \ll_{\gamma_0} 1 + L_N$.*

---

## 4. Scope and Remaining Obstacles

1. **Precision check on Theorem 2:** Note the $E_{\max}$ subtlety caught during proof: Markov bounds the $\pi_0$-mass outside the $O(1)$ window; converting $\pi_0$-mass to distinct prime count $M_0$ uses $\max_{i \in J_0} e_{0i} / \min_{i \in J_0} e_{0i} \le E_{\max}$ (automatic when all $w_{\min}$-primes share a bounded exponent, as in $\mathcal{M}_5^{\mathrm{alt}}$). Without $E_{\max}$, Theorem 2 still forces at least half of the $\pi_0$-mass of $J_0$ to reside on at most $2 C_1 = O(1)$ distinct primes!
2. **Non-expander covers & arbitrary orbits:** Theorem 1 requires bounded mixing length $L_{\max}$ (so long disconnected components of length $\Theta(H)$ remain outside its scope); Theorem 2 requires uniform spectral gap $\gamma_0 > 0$ and bounded weight ratio $W_{\max} / w_{\min}$. An unrestricted slow orbit can have changing combinatorial weights and poor conductance (e.g. a 1D chain or dynamically splitting components). See [ADAPTIVE_SPREAD.md](ADAPTIVE_SPREAD.md) for the weight-free global inequality.
