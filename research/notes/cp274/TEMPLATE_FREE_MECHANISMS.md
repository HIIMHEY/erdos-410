# Cp274. Template-Free Mechanisms: Weight-Free Scale-Invariant TILT, Canonical Backward DP Ceiling, and Norm-Free Split Eisenstein Ratio Laws

> **Independent audit.** The later independent audit gives the accepted paper scope and limitations. [Cp275 report](../cp275/AUDIT_CP273_274.md)

Unconditional solo paper theorems, independent review pending. No Lean formalisation yet. All computations and exhaustive residue-class/prime-packet verifications are recorded in [verify_cp274.py](../../experiments/cp274/verify_cp274.py) ([RESULT.json](../../experiments/cp274/RESULT.json)).

Following `cp273` (which broke the all-positive orientation $S = B$ and lifted sign-constancy and translation-wiring restrictions on fixed equitable templates), this note establishes three **completely template-free, width-free** structural theorems operating on **arbitrary** actual divisor-sum orbit segments $a_0, \dots, a_N$ ($a_{t+1} = \sigma(a_t)$):

1. **Theorem 1 (Weight-Bound-Free Scale-Invariant `TILT`).** Removes the uniform weight lower bound $w_{ti} \ge m > 0$ from [cp271/TILT.md](../cp271/TILT.md) §1 for arbitrary width, arbitrary exponents, and arbitrary positive conserved backward weights (including canonical combinatorial weights $w_{N,j} = 1$, which can vary over exponentially wide dynamic ranges).
2. **Theorem 2 (Canonical Backward DP Ceiling & Superharmonic Stopping).** Reformulates and strictly generalizes [cp270/EXTREME_WEIGHTS.md](../cp270/EXTREME_WEIGHTS.md) as a completely weight-free, template-free deterministic backward dynamic program $v_{t, p} \ge 1$ on any bounded-span orbit in $[P, P^\beta]$, and extends the stopping bound $N \ll_{e_*, \beta, k, \epsilon} 1 + \log P$ from exact conserved role tables to arbitrary time-varying **superharmonic** weights $K_t w_{t+1} \le w_t$.
3. **Theorem 3 (Norm-Free Split & Unsplit Eisenstein Conjugate-Ratio Laws).** Dividing the signed $\mathbb{Z}[\omega]$ relation by its complex conjugate eliminates the output rational primes $h'_j$ identically to infinite precision for **every** $c \in \ker_{\mathbb{Z}}(S^T)$ and every split relation $(a, b) \in \ker_{\mathbb{Z}}([V_t, W_t]^T)$ of [cp255/SPLIT_RANK.md](../cp255/SPLIT_RANK.md) — **without** requiring $c \in \ker_{\mathbb{Z}}(B^T)$. This yields:
   - exact **digit-free mod-5 unit laws** (parity $2 \mid (\sum a_i + \sum b_i)$, immediately forbidding all odd-sum signed relations including 3-term relations, plus a genuinely non-norm phase-3 law $\sum_{p_i \equiv 3 \pmod 5} b_i \equiv \sum_{p_i \equiv 2 \pmod 5} b_i \pmod 3$);
   - exact **mod-27 linear-quadratic laws** for both unsplit and split rows (including a universal constant-digit law for split quotients $\gamma(p_i) = (G(p_i)-\omega)/(p_i-1-\omega)$, forcing $3 \mid \sum c_i$ and $\sum c_i \equiv 3 \sum_{p_i \equiv 4 \pmod 9} c_i \pmod 9$ on every pure quotient relation $c \in \ker_{\mathbb{Z}}(S_\gamma^T)$ independently of mod-27 digits);
   - exact **mod-125 unsplit** ($\sum c_i(t_i + 10 t_i^2) \equiv 0 \pmod{25}$) and **mod-25 split** laws at $l = 5$, bypassing Teichmüller lifts completely.

---

## 1. Theorem 1 — Weight-Bound-Free Scale-Invariant Relative Entropy (`TILT`)

Let $a_0, \dots, a_N$ ($a_0 > 1$) be **any** actual inclusive divisor-sum orbit segment (arbitrary width, arbitrary exponents $e_{t,i} \ge e_{\min} \ge 1$, arbitrary time-varying incidence $m_{t,ij} = v_{p_{t+1,j}}(\sigma(p_{t,i}^{e_{t,i}}))$), with all primes on $[0, N]$ satisfying $p_{t,i} \ge P_0 \ge 2$. Let $w_{t,i} > 0$ be **any** positive conserved backward weights satisfying
$$e_{t,i} w_{t,i} = \sum_j m_{t,ij} w_{t+1,j}, \qquad S_0 := \sum_i e_{t,i} w_{t,i} \quad (\text{constant in } t),$$
for example the canonical combinatorial backward weights $w_{N,j} = 1$ ($S_0 = \Omega(a_N)$) of [cp246/ADAPTIVE_SPREAD.md](../cp246/ADAPTIVE_SPREAD.md). Put $L_t = \log a_t$, $\bar{x}_t = L_t / S_0$ (so $0 < \bar{x}_0 \le \bar{x}_t \le \bar{x}_N$), $x_{t,i} = (\log p_{t,i}) / w_{t,i}$, and $g_{t,i} = \log(\sigma(p_{t,i}^{e_{t,i}}) / p_{t,i}^{e_{t,i}})$.

**Theorem 1.** *For every dimensionless inverse temperature $\alpha > 0$, set $\sigma := \alpha / \bar{x}_N$, $Y_{t,i} := e^{-\sigma x_{t,i}}$, $Z_t := \sum_i e_{t,i} w_{t,i} Y_{t,i}$, and define the edge probability distributions $\nu_{t,ij} = m_{t,ij} w_{t+1,j} Y_{t,i} / Z_t$ and $\rho_{t,ij} = m_{t,ij} w_{t+1,j} Y_{t+1,j} / Z_{t+1}$. Then*
$$\sum_{t=0}^{N-1} \|\nu_t - \rho_t\|_1^2 \;\le\; 4 \sum_{t=0}^{N-1} \mathcal{D}_t \;\le\; 4\alpha \left(1 + \frac{2(L_N - L_0)}{e_{\min} \log P_0}\right), \tag{1}$$
*and*
$$\sum_{t=0}^{N-1} \left|\log \frac{Z_{t+1}}{Z_t}\right| \;\le\; \alpha \left(1 + 2 e^{-\alpha} + \frac{4(L_N - L_0)}{e_{\min} \log P_0}\right), \tag{2}$$
*completely independent of $\min_{t,i} w_{t,i}$, $S_0$, the width $\omega(a_t)$, and the exponents.*

### Proof
By [cp271/TILT.md](../cp271/TILT.md) §1 equation (1) (which uses only exact weight conservation and holds for arbitrary positive weights and exponents),
$$\mathcal{D}_t := \sum_{i,j} \nu_{t,ij} \log \frac{\nu_{t,ij}}{\rho_{t,ij}} = \log \frac{Z_{t+1}}{Z_t} + \tau_t \ge 0, \qquad \tau_t := \sigma \frac{\sum_i Y_{t,i} g_{t,i}}{Z_t} \ge 0.$$
Summing over $t = 0, \dots, N - 1$ gives $\sum_{t=0}^{N-1} \mathcal{D}_t = \log(Z_N / Z_0) + \sum_{t=0}^{N-1} \tau_t$.
1. Since $x_{N,j} > 0$, $Z_N \le S_0$. By Jensen's inequality on the convex map $u \mapsto e^{-\sigma u}$ with respect to $\pi_t(i) = e_{t,i} w_{t,i} / S_0$,
   $$Z_t = S_0 \sum_i \pi_t(i) e^{-\sigma x_{t,i}} \ge S_0 e^{-\sigma \bar{x}_t} \qquad (0 \le t \le N). \tag{3}$$
   At $t = 0$ this gives $\log(Z_N / Z_0) \le \sigma \bar{x}_0 = \alpha L_0 / L_N$.
2. For each $(t, i)$, we bound $\sigma Y_{t,i} / Z_t$ by splitting on whether $x_{t,i} \le 2 \bar{x}_N$:
   - **If $x_{t,i} \le 2 \bar{x}_N$:** Since $Z_t \ge e_{t,i} w_{t,i} Y_{t,i}$ and $w_{t,i} = (\log p_{t,i}) / x_{t,i}$,
     $$\sigma \frac{Y_{t,i}}{Z_t} \le \frac{\sigma}{e_{t,i} w_{t,i}} = \frac{\alpha}{\bar{x}_N} \cdot \frac{x_{t,i}}{e_{t,i} \log p_{t,i}} \le \frac{2\alpha}{e_{\min} \log P_0}.$$
   - **If $x_{t,i} > 2 \bar{x}_N$:** By (3) and $\bar{x}_t \le \bar{x}_N$, $Z_t \ge S_0 e^{-\sigma \bar{x}_N}$, hence
     $$\sigma \frac{Y_{t,i}}{Z_t} \le \frac{\sigma e^{-\sigma(x_{t,i} - \bar{x}_N)}}{S_0} \le \frac{\alpha e^{-\alpha}}{\bar{x}_N S_0} = \frac{\alpha e^{-\alpha}}{L_N}.$$
   Combining both cases and summing over all $(t, i)$ (using $\sum_{t,i} g_{t,i} = L_N - L_0$) gives
   $$\sum_{t=0}^{N-1} \tau_t \le \alpha e^{-\alpha} \frac{L_N - L_0}{L_N} + \frac{2\alpha}{e_{\min} \log P_0} (L_N - L_0). \tag{4}$$
3. Adding $\log(Z_N / Z_0) \le \alpha L_0 / L_N$ to (4) and using $e^{-\alpha} \le 1$ yields $\sum \mathcal{D}_t \le \alpha (1 + \frac{2(L_N - L_0)}{e_{\min} \log P_0})$. The elementary bound $\|\nu_t - \rho_t\|_1^2 \le 4 \mathcal{D}_t$ (from $-\log u \ge 2(1 - \sqrt{u})$ and Cauchy–Schwarz) gives (1).
4. Finally, write $\Delta_t = \log(Z_{t+1}/Z_t)$. Since $\Delta_t + \tau_t = \mathcal{D}_t \ge 0$, we have $\Delta_t^- := \max(0, -\Delta_t) \le \tau_t$. Because $\sum \Delta_t^+ - \sum \Delta_t^- = \log(Z_N / Z_0)$,
   $$\sum_{t=0}^{N-1} |\Delta_t| = \log \frac{Z_N}{Z_0} + 2 \sum_{t=0}^{N-1} \Delta_t^- \le \alpha \frac{L_0}{L_N} + 2 \sum_{t=0}^{N-1} \tau_t \le \alpha \left(1 + 2 e^{-\alpha} + \frac{4(L_N - L_0)}{e_{\min} \log P_0}\right),$$
   proving (2). $\blacksquare$

**Remark (Zero-temperature concentration on slow orbits).** On any slow orbit with $L_N = o(N)$, Theorem 1 permits $\alpha = \alpha_N \to \infty$ at any rate $\alpha_N = o(N \log P_0 / L_N)$, still yielding $\frac{1}{N} \sum_{t=0}^{N-1} \|\nu_t - \rho_t\|_1^2 \to 0$ with canonical weights $w_{N,j} = 1$. Thus the tilted edge-consistency condition holds even as $\nu_t$ localizes sharply on the smallest-scale normalized coordinates $x_{t,i} = (\log p_{t,i}) / w_{t,i}$, with no hypothesis on $\min w_{t,i}$.

---

## 2. Theorem 2 — Canonical Backward DP Ceiling and Superharmonic Stopping

Consider **any** actual orbit segment $a_0, \dots, a_N$ with all primes in $[P, P^\beta]$ ($P > 1, \beta > 1$) and exponents $1 \le e_{t,i} \le e_*$. Define the nonnegative linear backward averaging operator $(K_t u)_p := \frac{1}{e_{t,p}} \sum_q m_{t,pq} u_q$, and set
$$\delta_0 := \frac{1}{2 e_* P^\beta \log P}.$$
Define the **canonical backward ceiling** $v_{t,p}$ purely from the incidence matrices and exponents (requiring **no** role table, template, or weight hypothesis):
$$v_{N,q} := \beta \quad (\forall q \mid a_N), \qquad v_{t,p} := \min\!\left(\beta,\; (K_t v_{t+1})_p - \delta_0\right) \quad (t = N - 1, \dots, 0). \tag{5}$$

**Theorem 2.**
*(a) (Universal Deterministic Ceiling).* For every $0 \le t \le N$ and every $p \mid a_t$,
$$1 \;\le\; \frac{\log p}{\log P} \;\le\; v_{t,p} \;\le\; \beta. \tag{6}$$
*(b) (Superharmonic Stopping Bound).* Suppose $a_0, \dots, a_N$ admits positive weights $w_{t,p} \in [m, \beta m]$ ($m > 0$) satisfying only the **one-sided superharmonic inequality**
$$(K_t w_{t+1})_p \le w_{t,p} \qquad (\forall\, 0 \le t < N,\ \forall p \mid a_t), \tag{7}$$
with $w_{0, p_0} = m$ for some $p_0 \mid a_0$. Let $P_t(p \to q) := m_{t,pq} w_{t+1,q} / \sum_{q'} m_{t,pq'} w_{t+1,q'}$ be the normalized branching kernel. Suppose that from every $(t, p)$ with $w_{t,p} < \beta m$ and $t + k \le N$, the time-inhomogeneous Markov chain driven by $P_s$ reaches the ceiling set $\{w = \beta m\}$ within $k$ steps with probability at least $\epsilon \in (0, 1)$. Then
$$N \;\ll_{e_*, \beta, k, \epsilon}\; 1 + \log P. \tag{8}$$

### Proof
**(a)** Set $y_{t,p} := (\log p) / (\log P) \in [1, \beta]$ and $\delta_{t,p} := g_{t,p} / (e_{t,p} \log P)$. Since $p \ge 2$ and $\log(1 + u) \ge u/2$ on $(0, 1/2]$, we have $g_{t,p} = \log(\sigma(p^{e_{t,p}})/p^{e_{t,p}}) \ge \log(1 + 1/p) \ge 1/(2p) \ge 1/(2 P^\beta)$, hence $\delta_{t,p} \ge \delta_0$. From $e_{t,p} \log p + g_{t,p} = \sum_q m_{t,pq} \log q$ we obtain $y_{t,p} = (K_t y_{t+1})_p - \delta_{t,p} \le (K_t y_{t+1})_p - \delta_0$. Backward induction from $y_{N,q} \le \beta = v_{N,q}$ using $K_t \ge 0$ and $y_{t,p} \le \beta$ gives $y_{t,p} \le v_{t,p} \le \beta$ everywhere, hence $v_{t,p} \ge 1$.

**(b)** Rescale $w_{t,p}$ by $1/m$ so $w_{t,p} \in [1, \beta]$ and $w_{0, p_0} = 1$. Set $z_{t,p} := w_{t,p} - v_{t,p}$, $\eta_{t,p} := z_{t,p} / w_{t,p}$, $\eta_{t,p}^- := \max(0, -\eta_{t,p})$, and $\theta_{t,p} := (K_t w_{t+1})_p / w_{t,p} \in (0, 1]$ by (7).
- At $t = N$: $z_{N,q} = w_{N,q} - \beta \in [1 - \beta, 0]$ and $w_{N,q} \ge 1$, so $\eta_{N,q}^- \le \beta - 1$.
- Whenever $w_{t,p} = \beta$: $v_{t,p} \le \beta \implies z_{t,p} \ge 0 \implies \eta_{t,p}^- = 0$.
- Whenever $w_{t,p} < \beta$: since $v_{t,p} \le (K_t v_{t+1})_p - \delta_0$ and $(K_t w_{t+1})_p \le w_{t,p}$,
  $$z_{t,p} = w_{t,p} - v_{t,p} \ge (w_{t,p} - (K_t w_{t+1})_p) + (K_t z_{t+1})_p + \delta_0 \ge (K_t z_{t+1})_p + \delta_0.$$
  Dividing by $w_{t,p}$ gives
  $$\eta_{t,p} \ge \theta_{t,p} (P_t \eta_{t+1})_p + \frac{\delta_0}{w_{t,p}} \ge -\theta_{t,p} (P_t \eta_{t+1}^-)_p + \frac{\delta_0}{w_{t,p}}. \tag{9}$$
  Because $\theta_{t,p} \le 1$ and $\delta_0 / w_{t,p} > 0$, (9) implies $\eta_{t,p}^- \le (P_t \eta_{t+1}^-)_p$ whenever $w_{t,p} < \beta$.

Let $M_t := \max_p \eta_{t,p}^-$. Clearly $M_t \le M_{t+1}$ for all $t < N$. For any $(t, p)$ with $w_{t,p} < \beta$ and $t + k \le N$, run the chain $(X_s)_{s=t}^{t+k}$ with $X_t = p$ and stop at $\tau = \min(\{s \in [t, t+k] : w_{s, X_s} = \beta\} \cup \{t+k\})$. Because $\eta_{s, X_s}^-$ is a submartingale up to $\tau$ and vanishes whenever $w_{\tau, X_\tau} = \beta$,
$$\eta_{t,p}^- \le \mathbb{E}[\eta_{\tau, X_\tau}^-] = \mathbb{E}[\eta_{t+k, X_{t+k}}^- \mathbf{1}_{\{w_{s, X_s} < \beta\ \forall s \in [t, t+k]\}}] \le (1 - \epsilon) M_{t+k}.$$
Hence $M_t \le (1 - \epsilon) M_{t+k}$ for all $t \le N - k$, yielding $M_1 \le (1 - \epsilon)^{\lfloor (N - 1)/k \rfloor} (\beta - 1)$. Evaluating (9) at $(0, p_0)$ (where $w_{0, p_0} = 1 < \beta$) and using $v_{0, p_0} \ge 1 \implies \eta_{0, p_0} \le 0$ gives
$$0 \ge \eta_{0, p_0} \ge -M_1 + \delta_0 \ge -(1 - \epsilon)^{\lfloor (N - 1)/k \rfloor} (\beta - 1) + \frac{1}{2 e_* P^\beta \log P}.$$
Rearranging and taking logarithms yields (8). $\blacksquare$

**Scope.** Theorem 2(b) strictly subsumes [cp270/EXTREME_WEIGHTS.md](../cp270/EXTREME_WEIGHTS.md) (allowing strict superharmonic drops $\theta_{t,p} < 1$, which occur whenever rows deviate downward from a critical role table, and requiring no column-sum condition), while Theorem 2(a) provides a direct, parameter-free algorithmic certificate $v_{t,p} < 1$ on arbitrary time-varying graphs. In [verify_cp274.py](../../experiments/cp274/verify_cp274.py), the exact DP (5) drives $\min v_{t,p} < 1$ in $2.25$ returns per decade of $1/\delta_0$ on `cp270/CONTROL` ($\beta = 5/3$), $3.25$ returns per decade on `cp256` ($\beta = 8/3$), and $3$ returns (independent of $\delta_0$) on strictly superharmonic time-varying perturbations.

---

## 3. Theorem 3 — Norm-Free Eisenstein Conjugate-Ratio Laws (Unsplit and Split)

Consider **any** clean $\{2, 4\}$ window $a_{t-1} \to a_t \to a_{t+1}$ (all primes $> 5$, exponents in $\{2, 4\}$; arbitrary width, wiring, and signs). Every quadratic prime $q_i \mid a_t$ ($1 \le i \le A_t$) satisfies $q_i \equiv 2 \pmod 3$ and $q_i \equiv 1 \pmod 5$; write $q_i = -1 + 3 y_i = 1 + 5 t_i$ ($y_i, t_i \in \mathbb{Z}$). As in [cp255/SPLIT_RANK.md](../cp255/SPLIT_RANK.md), mark each $q_i = G(p_i)$ arising as a quartic prime output from $p_i \mid a_{t-1}$; every such $p_i$ satisfies $p_i \equiv 1 \pmod 3$ and $r_i := (p_i \bmod 5) \in \{2, 3, 4\}$; write $p_i = 1 + 3 z_i = r_i + 5 u_i$ ($z_i, u_i \in \mathbb{Z}$) and factor $q_i - \omega = (p_i - 1 - \omega)\gamma(p_i)$ in $\mathbb{Z}[\omega]$. Let $V_t$ be the unsplit signed Eisenstein matrix of the $A_t$ rows $q_i - \omega$ and $W_t$ the signed matrix of the $V_{t-1}$ first-factor rows $p_i - 1 - \omega$ (with common prime orientations above each $h'_j \mid a_{t+1}$).

**Lemma 3.1 (Exact Norm-Free Conjugate-Ratio Identity).** *For **every** integral split kernel vector $(a, b) \in \ker_{\mathbb{Z}}([V_t, W_t]^T)$ (in particular, every unsplit $c \in \ker_{\mathbb{Z}}(S^T)$ via $(a, b) = (c, 0)$, with **no** hypothesis $c \in \ker_{\mathbb{Z}}(B^T)$),*
$$\prod_{i=1}^{A_t} \left(\frac{q_i - \omega}{q_i - \omega^2}\right)^{a_i} \prod_{i \text{ marked}} \left(\frac{p_i - 1 - \omega}{p_i - 1 - \omega^2}\right)^{b_i} \;=\; \omega^{\sum_i a_i + 2 \sum_{i \text{ marked}} b_i}. \tag{10}$$

*Proof.* Fix one prime $\pi_j \mid h'_j$ in $\mathbb{Z}[\omega]$ for each $h'_j \mid a_{t+1}$ (so $h'_j = \pi_j \bar{\pi}_j$). Because $(a, b) \in \ker_{\mathbb{Z}}([V_t, W_t]^T)$, the valuations of $\Pi := \prod_i (q_i - \omega)^{a_i} \prod_{i \text{ marked}} (p_i - 1 - \omega)^{b_i}$ at $\pi_j$ and $\bar{\pi}_j$ coincide, equaling some integer $m_j \in \mathbb{Z}$. Hence $\Pi = u \prod_j (h'_j)^{m_j}$ for some unit $u \in \mu_6 = \{\pm 1, \pm \omega, \pm \omega^2\}$. Modulo $3$, $q_i - \omega \equiv -1 - \omega = \omega^2$, $p_i - 1 - \omega \equiv -\omega$, and $h'_j \equiv 1$, so $u \equiv \omega^{2\sum a_i} (-\omega)^{\sum b_i} \pmod 3$. Because all six elements of $\mu_6$ are pairwise incongruent modulo $3$, this forces $u = \omega^{2\sum a_i}(-\omega)^{\sum b_i}$ identically. Dividing $\Pi = u \prod_j (h'_j)^{m_j}$ by its complex conjugate cancels $\prod_j (h'_j)^{m_j}$ identically and leaves $u / \bar{u} = \omega^{\sum a_i + 2\sum b_i}$. $\blacksquare$

**Theorem 3 (Unconditional Mod-5, Mod-27, Mod-25, and Mod-125 Laws).** *On every clean $\{2, 4\}$ window and for every $(a, b) \in \ker_{\mathbb{Z}}([V_t, W_t]^T)$ (setting $b_i = 0$ on unmarked rows):*

1. **(Mod-5 Unit & Parity Laws — independent of prime digits):**
   $$\sum_{i=1}^{A_t} a_i + \sum_{i \text{ marked}} b_i \equiv 0 \pmod 2, \qquad \sum_{\substack{i \text{ marked} \\ p_i \equiv 3 \pmod 5}} b_i - \sum_{\substack{i \text{ marked} \\ p_i \equiv 2 \pmod 5}} b_i \equiv 0 \pmod 3. \tag{11}$$
   In particular, for every unsplit $c \in \ker_{\mathbb{Z}}(S^T)$, $2 \mid \sum_i c_i$: **no odd-sum signed relation** (such as a 3-term signed relation $S_{i_1} \pm S_{i_2} = S_{i_3}$) can occur on any clean $\{2, 4\}$ return.
2. **(Mod-27 Linear-Quadratic Law at $l = 3$):**
   $$\sum_{i=1}^{A_t} a_i (y_i - 3 y_i^2) + \sum_{i \text{ marked}} b_i (z_i + 3 z_i^2) \equiv 0 \pmod 9. \tag{12}$$
   In the quotient/first-factor basis $\Pi = \prod_{i \text{ unmarked}} (q_i - \omega)^{a_i} \prod_{i \text{ marked}} \gamma(p_i)^{c_i} (p_i - 1 - \omega)^{d_i}$ (so $a_i = c_i$ and $b_i = d_i - c_i$ on marked rows), (12) becomes
   $$\sum_{i \text{ unmarked}} a_i (y_i - 3 y_i^2) + \sum_{i \text{ marked}} d_i (z_i + 3 z_i^2) - \sum_{i \text{ marked}} c_i \big(1 + 3(z_i + z_i^2)\big) \equiv 0 \pmod 9. \tag{13}$$
   In particular, for **every pure quotient relation** $c \in \ker_{\mathbb{Z}}(S_\gamma^T)$ ($a_{\text{unmarked}} = d = 0$):
   $$\sum_{i \text{ marked}} c_i \equiv 0 \pmod 3 \qquad \text{and} \qquad \sum_{i \text{ marked}} c_i \equiv 3 \sum_{\substack{i \text{ marked} \\ p_i \equiv 4 \pmod 9}} c_i \pmod 9, \tag{14}$$
   completely independent of the mod-27 digits of $p_i$. For every unsplit $c \in \ker_{\mathbb{Z}}(S^T)$ ($b = 0$), $\sum_i c_i y_i - 3\sum_i c_i y_i^2 \equiv 0 \pmod 9$.
3. **(Mod-25 Split Law & Mod-125 Unsplit Law at $l = 5$):**
   $$\sum_{i=1}^{A_t} a_i t_i + \sum_{i \text{ marked}} b_i E_d(r_i, u_i) \equiv 0 \pmod 5, \qquad E_d(r, u) := \begin{cases} u & (r = 2), \\ 2 + 4 u & (r = 3), \\ 1 + u & (r = 4). \end{cases} \tag{15}$$
   Moreover, for every unsplit $c \in \ker_{\mathbb{Z}}(S^T)$ ($b = 0$, **without** $c \in \ker_{\mathbb{Z}}(B^T)$):
   $$\sum_{i=1}^{A_t} c_i (t_i + 10 t_i^2) \equiv 0 \pmod{25}. \tag{16}$$

### Proof
**(1)** Modulo $5$: since $q_i \equiv 1 \pmod 5$, $(q_i - \omega)/(q_i - \omega^2) \equiv (1 - \omega)/(1 - \omega^2) = -\omega \pmod 5$ (as $(1-\omega)(-\omega^2) = 1 - \omega^2$). For $r_i \in \{2, 3, 4\}$, direct verification in $\mathbb{Z}[\omega]/(5)$ gives $(r_i - 1 - \omega)/(r_i - 1 - \omega^2) \equiv -\omega^{\tau(r_i)} \pmod 5$ with $\tau(2) = 1, \tau(3) = 0, \tau(4) = 2$ (for $r_i = 3$, $(2-\omega)+(2-\omega^2) = 5 \equiv 0$; for $r_i = 4$, $(3-\omega^2)(-\omega^2) = 3 + 4\omega \equiv 3 - \omega$). Substituting into (10) modulo $5$ yields $(-1)^{\sum a_i + \sum b_i} \omega^{\sum a_i + \sum \tau(r_i) b_i} \equiv \omega^{\sum a_i + 2\sum b_i} \pmod 5$. Since $5 \nmid 6$, $\mu_6$ embeds injectively into $(\mathbb{Z}[\omega]/(5))^\times$, giving both congruences in (11) (as $\tau(r) - 2 \equiv -1, +1, 0 \pmod 3$ for $r = 2, 3, 4$).

**(2)** Let $\theta := 1 + 2\omega = \sqrt{-3}$. Because $(3\theta)^2 = -27 \equiv 0 \pmod{27}$, the map $E \mapsto 1 + 3 E \theta \pmod{27}$ is an exact group isomorphism $\mathbb{Z}/9\mathbb{Z} \xrightarrow{\sim} \{1 + 3 E \theta \pmod{27}\}$. Writing $q_i = -1 + 3 y_i$ and $p_i = 1 + 3 z_i$, expanding modulo $27$:
$$\omega^{-1} \frac{q_i - \omega}{q_i - \omega^2} = \frac{1 + 3\omega y_i}{1 + 3\omega^2 y_i} \equiv (1 + 3\omega y_i)(1 - 3\omega^2 y_i + 9\omega y_i^2) = 1 + 3(y_i - 3 y_i^2)\theta \pmod{27},$$
$$\omega \frac{p_i - 1 - \omega}{p_i - 1 - \omega^2} = \frac{1 - 3\omega^2 z_i}{1 - 3\omega z_i} \equiv (1 - 3\omega^2 z_i)(1 + 3\omega z_i + 9\omega^2 z_i^2) = 1 + 3(z_i + 3 z_i^2)\theta \pmod{27}$$
(using $\omega - \omega^2 = \theta$, $\omega - 1 \equiv -\theta \pmod 3$, $\omega^2 - 1 \equiv \theta \pmod 3$ — verified for all $9$ residue classes in [verify_cp274.py](../../experiments/cp274/verify_cp274.py)). Multiplying across (10) yields (12). On marked rows, $G(1 + 3 z_i) = 5 + 30 z_i + 90 z_i^2 + \dots \equiv -1 + 3(2 + z_i + 3 z_i^2) \pmod{27}$, so $y_i \equiv 2 + z_i + 3 z_i^2 \pmod 9$; substituting into $(y_i - 3 y_i^2) - (z_i + 3 z_i^2) \equiv 2 - 3(2 + z_i)^2 \equiv -1 - 3(z_i + z_i^2) \pmod 9$ yields (13). Since $1 + 3(z + z^2) \equiv 1 - 3\mathbf{1}_{z \equiv 1 \pmod 3} \pmod 9$, (14) follows immediately.

**(3)** Let $g_5 := (1 + 5\theta)/(1 - 5\theta) \in (\mathbb{Z}[\omega]/(125))^\times$, which generates the cyclic norm-$1$ subgroup of $(1 + 5\mathbb{Z}[\omega])/(125)$ of order $25$ with $\log_5(g_5) \equiv 10\theta \pmod{125}$. For $q_i = 1 + 5 t_i$:
$$\log_5\!\left((-\omega)^{-1} \frac{1 + 5 t_i - \omega}{1 + 5 t_i - \omega^2}\right) = \log_5\!\left(1 + \frac{5 t_i}{1-\omega}\right) - \log_5\!\left(1 + \frac{5 t_i}{1-\omega^2}\right) \equiv \frac{\theta}{3}\left(5 t_i - \frac{25}{2} t_i^2\right) \pmod{125},$$
using $\frac{1}{1-\omega} - \frac{1}{1-\omega^2} = \frac{\theta}{3}$ and $\frac{1}{(1-\omega)^2} - \frac{1}{(1-\omega^2)^2} = \frac{(1-\omega^2)^2 - (1-\omega)^2}{9} = \frac{(\omega - \omega^2)(2 - \omega - \omega^2)}{9} = \frac{\theta}{3}$. Dividing by $10\theta$ gives exact discrete logarithm $E_5(t_i) \equiv 6^{-1}(t_i + 10 t_i^2) \pmod{25}$ (since $-5/2 \equiv 10 \pmod{25}$). By (11), $2 \mid \sum c_i$ when $b = 0$, so multiplying across (10) cancels $(-\omega)^{\sum c_i} = \omega^{\sum c_i}$ identically and yields (16). For split rows modulo $25$, $(-\omega^{\tau(r_i)})^{-1} \frac{r_i - 1 + 5 u_i - \omega}{r_i - 1 + 5 u_i - \omega^2} \equiv g_5^{E_d(r_i, u_i)} \pmod{25}$ with the exact linear functions $E_d(r, u)$ verified across all $(r, u) \in \{2,3,4\} \times \mathbb{Z}/5\mathbb{Z}$ in [verify_cp274.py](../../experiments/cp274/verify_cp274.py), while $E_5(t_i) \equiv t_i \pmod 5$ (since $6 \equiv 1 \pmod 5$). Combining with (11) (which guarantees that the product of mod-$5$ units equals $\omega^{\sum a_i + 2\sum b_i}$ identically in $\mu_6$) yields (15). $\blacksquare$

**Remark (Universal Quadratic Reciprocity Law on Odd-Square Orbits).** On **any** even-exponent step $a_t \to a_{t+1}$ (arbitrary even exponents $e_p \ge 2$, odd $d = e_p + 1$) and any odd prime $q \mid \sigma(p^{e_p})$ with $q \ne p$, $p^d \equiv 1 \pmod q$ implies $p \equiv (p^{(d+1)/2})^2 \pmod q$, so the Legendre symbol obeys $\left(\frac{p}{q}\right) = +1$ unconditionally on every directed edge $p \to q$ (checked across $782$ edges in [verify_cp274.py](../../experiments/cp274/verify_cp274.py)).

---

## 4. Honest Limitations and Strategic Position

1. **No unconditional exponential growth yet:** None of Theorems 1–3 by itself proves $\liminf_{N \to \infty} L_N / N > 0$ on unrestricted $\{2, 4\}$ or arbitrary-exponent orbits.
2. **Graph-Entropy Immunity:** Theorem 3 supplies $\ge W_t / 25$ independent norm-free mod-27 and mod-25 equations on $\ge N/9 - O(1 + L_N)$ dates of any unrestricted $\{2, 4\}$ orbit (by [cp255/SPLIT_RANK.md](../cp255/SPLIT_RANK.md)), completely eliminating the output primes $h'_j$. However, converting overdetermined single-date/multi-date congruences into a global contradiction at arbitrary width $W_t$ still requires an invariant that resists the $e^{\Theta(NW)}$ entropy of time-varying graphs $(A_t, B_t, S_t)$ (or a deterministic propagation theorem on the affine/quadratic systems).
3. **Theorem 1 vs. global scale drift:** Theorem 1 gives zero-temperature edge consistency $\|\nu_t - \rho_t\|_1 \to 0$ without lower-bounding $w_{t,i}$, but using it to contradict an actual orbit still requires pairing it with a sign/angle/cyclotomic functional (as in `cp271/TILT` §2–3 and `cp273` Theorem E) on a subset where weights are comparable or separated.
4. **Theorem 2 vs. unbounded span:** Theorem 2 relies on an upper prime-span bound $\beta$ ($p \in [P, P^\beta]$); on an orbit with unbounded global span (e.g., a 1D necklace of slowly varying scales $u_1 < \dots < u_K$), $v_{t,p}$ has no finite ceiling $\beta$ unless localized.

## Checks

Run `.\computation\.venv\Scripts\python.exe -I -B research/experiments/cp274/verify_cp274.py`. The [script](../../experiments/cp274/verify_cp274.py) and [receipt](../../experiments/cp274/RESULT.json) verify:
- Theorem 1 across `136` extreme-weight random orbit instances (weight dynamic range up to `78.5x`, `max D_sum/RHS = 0.6264 <= 1`, `max logZ_var/RHS = 0.6262 <= 1`);
- Theorem 2 canonical DP ceiling (5) on `cp270/CONTROL`, `cp256`, and strictly superharmonic time-varying perturbations;
- Theorem 3 exhaustively across all residue classes mod 27, mod 25, and mod 125, on all `40` actual prime packets $q = G(p)$ with $p < 5000$, and across `782` Legendre-symbol edges $\left(\frac{p}{q}\right) = +1$.
