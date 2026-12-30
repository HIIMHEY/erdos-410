# Cp283. Optimal Fractional-Moment Stewart Bounds, Unconditional Super-Square-Root Repulsion, Mesoscopic Caps, and Prime-Scale Gain Duality

Unconditional solo solver paper results (Phase 2, Route 3; independent audit pending). No `abc` hypothesis, no width bound, no exponent bound, and (except in Theorem 3 Part 2) no zero-slope hypothesis is used. All analytic constants, derivative lemmas, divisor-sum envelopes, empirical prime-power moments, and actual $\sigma$-orbit trajectory inequalities are verified in [verify_cp283.py](../../experiments/cp283/verify_cp283.py) ([RESULT.json](../../experiments/cp283/RESULT.json)).

Building directly on [Stewart (2013), Acta Math. 211, Theorem 2, eq. (9)](https://projecteuclid.org/journals/acta-mathematica/volume-211/issue-2/On-divisors-of-Lucas-and-Lehmer-numbers/10.1007/s11511-013-0105-y.pdf#page=4), [cp208 SEPARATION.md](../cp208/SEPARATION.md) §1–§2, [cp210 LOG_PROFILE.md](../cp210/LOG_PROFILE.md), and [cp282 STEWART_CONDENSATION.md](../cp282/STEWART_CONDENSATION.md), this note establishes four unconditional results valid across **all-diffuse, mesoscopic, and atomic** prime distributions:

1. **Optimal-Exponent Uniform Fractional Moment & Universal Sub-Critical Output Exclusion (Theorem 1 & Corollaries 1.1–1.2).** For every $\theta \in (0, 1)$ and every $c \in (0, \frac{1}{104})$, uniformly over all primes $p \ge 2$ and all integers $d \ge 16$,
   \[
      S_\theta(p, d) := \sum_{q \mid U_d(p)} v_q(U_d(p)) \frac{\log q}{q^\theta} \;\ll_{\theta, c}\; d^{1 - \theta} (\log p) \exp\!\left(-\theta c\, b(d)\right),
   \]
   improving `cp208` §1's exponent $1/1000$ at $\theta = 1/2$ by **4.8x** to every constant $< 1/208$ and extending uniformly to all $\theta \in (0, 1)$. Consequently, **$1 - O_{c,\eta}(\exp(-(\frac{1}{104} - c - \eta) b(d)))$ of the entire log-mass** of $U_d(p) = \sigma(p^{d-1})$ is carried by primes $q > d \exp(c\, b(d))$ uniformly over all primes $p$ and all composite $d$ (upgrading Stewart's existence theorem $P^+(p^d - 1) > d \exp(b(d)/104)$ to $100\%$ asymptotic log-mass concentration), and `cp208` §2's light-row threshold sharpens by **96x** from $p \exp(-b(p)/10000)$ to $p \exp(-c\, b(p))$ for every $c < 1/104$.
2. **Unconditional Finite-Integer Scale Duality & Pointwise Super-Square-Root Repulsion on Every Orbit (Theorem 2).** For every fixed seed $n > 1$ ($a_t = \sigma^t(n)$, $L_t = \log a_t$, **no** zero-slope hypothesis, **all-diffuse** prime distributions allowed), every $\alpha \in (0, 1)$, $c \in (0, \frac{1}{104})$, and $u \in \mathbb{R}$, pointwise as $t \to \infty$,
   \[
      \mu_t\!\left(L_t^\alpha e^{u\, b(L_t)}\right) + \mu_{t+1}\!\left(L_{t+1}^{1-\alpha} e^{((1-\alpha)c - u)\, b(L_{t+1})}\right) \;\le\; 1 + O_{\alpha, c, u}\!\left(\exp(-\delta\, b(L_t))\right).
   \]
   At the symmetric fixed point $\alpha = 1/2$, $u = \gamma \in (0, \frac{1}{416})$, this breaks unconditionally past `cp210`'s $L_t^{1/2 - \epsilon}$ zero-slope barrier to
   \[
      \mu_t\!\left(L_t^{1/2} e^{\gamma\, b(L_t)}\right) + \mu_{t+1}\!\left(L_{t+1}^{1/2} e^{\gamma\, b(L_{t+1})}\right) \;\le\; 1 + O_\gamma\!\left(\exp(-\delta\, b(L_t))\right), \qquad
      \liminf_{T \to \infty} \frac{1}{T} \sum_{t < T} \frac{1}{L_t} \sum_{p > L_t^{1/2} e^{\gamma b(L_t)}} e_{t,p} \log p \;\ge\; \frac{1}{2}.
   \]
3. **Mesoscopic Sub-Critical $1/2$ Caps Without Any $K$-Cutoff, Plus Sharp $1/104$ and $1/52$ Upgrades of `cp282` (Theorem 3).** Eliminates the fixed rank cutoff $K = O(1)$ from `cp282` Theorem 4 Part 1: for any $c_0 \ge 0$ and $\eta > 0$ with $c_0 + \eta < \frac{1}{104}$, the total log-mass share $\mathcal{B}_t(c_0, \eta)$ of **all** prime powers with $q \le L_t e^{c_0 b(L_t)}$ and individual mass $x_{t,q} \ge L_t e^{-\eta b(L_t)}$ (allowing up to $e^{\eta b(L_t)}$ simultaneous mesoscopic prime powers) obeys pointwise $\mathcal{B}_t(c_0, \eta) + \mathcal{B}_{t+1}(c_0, \eta) \le 1 + O(\exp(-\delta\, b(L_t)))$ and $\limsup_{T\to\infty} \frac{1}{T}\sum_{t<T} \mathcal{B}_t(c_0, \eta) \le 1/2$ on every orbit $n > 1$. Moreover, `cp282` Theorem 2 Part 1 extends from $p \le L$ to $p \le L e^{c b(L)}$ for every $c < 1/52$, and `cp282` Theorem 4 Part 2's zero-slope polynomial-prime $1/3$ cap extends from $q \le L_t$ all the way to $q \le L_t e^{c_0 b(L_t)}$ for every $c_0 < 1/52$.
4. **Exact Integral Prime-Scale Gain Bound & Stretched-Exponential Escape of Polynomial-Prime Orbits (Theorem 4).** For every $n > 1$, $T \ge 1$, and nondecreasing $\Phi : (0, \infty) \to (0, \infty)$, setting $c_{\mathrm{gain}} := (2\log(3/2))^{-1} \approx 1.23315 < 5/4$,
   \[
      \sum_{t = 0}^{T - 1} \mu_t(\Phi(L_t)) \;\le\; c_{\mathrm{gain}} \int_{L_0}^{L_T} \Phi(x)\, dx,
   \]
   and similarly $\sum_{t < T} \rho_t(M) \le c_{\mathrm{gain}} L_T^M \log L_T$ for the mass share $\rho_t(M)$ carried by prime powers with $p e_p \le L_t^M$ ($M \ge 1$). In particular, any orbit keeping positive lower time-average mass on polynomial primes $p \le L_t^B$ achieves stretched-exponential growth $L_T \gg_{B, \delta} T^{1/(B+1)}$ (and $L_T \gg_\delta T / \log T$ on the tight `cp210` boundary $p e_p \le L_t$), whereas any orbit failing stretched-exponential growth ($\liminf \frac{\log L_T}{\log T} = 0$) must satisfy $\liminf_{T\to\infty} \frac{1}{T}\sum_{t<T} \mu_t(L_t^B) = 0$ for every fixed $B > 0$ (pushing $100\%$ of its mass to $u = \infty$ in `cp210`).

---

## 1. Notation and Statements

For $u \ge 16$ (note $e^e \approx 15.154 < 16$), write
\[
   b(u) := \frac{\log u}{\log\log u},
\]
which is strictly increasing on $[16, \infty)$ since $b'(u) = \frac{\log\log u - 1}{u(\log\log u)^2} > 0$. For any prime $p \ge 2$ and integer $d \ge 2$, write $U_d(p) := \frac{p^d - 1}{p - 1} = \sigma(p^{d-1})$. For any integer $a > 1$ with $L = \log a$, full prime powers $p^e \parallel a$, $x_{a, p} := e \log p$, and cutoffs $Y > 0$, $D \ge 2$, define
\[
   \mu_a(Y) := \frac{1}{L} \sum_{\substack{p^e \parallel a \\ p \le Y}} e \log p, \qquad
   \mathcal{E}_a(D) := \frac{1}{L} \sum_{\substack{p^e \parallel a \\ e + 1 \ge D}} e \log p.
\]
Along an orbit $a_t = \sigma^t(n)$ ($n > 1$), write $L_t := \log a_t$, $g_t := L_{t+1} - L_t = \log(\sigma(a_t)/a_t)$, $x_{t, p} := x_{a_t, p}$, $\mu_t(Y) := \mu_{a_t}(Y)$, and $\mathcal{E}_t(D) := \mathcal{E}_{a_t}(D)$.

**Theorem 1 (Optimal-exponent uniform fractional moment $S_\theta(p, d)$).** *Fix $\theta \in (0, 1)$ and $c \in (0, \frac{1}{104})$. Uniformly over all primes $p \ge 2$ and all integers $d \ge 16$,*
\[
   S_\theta(p, d) := \sum_{q \mid U_d(p)} v_q(U_d(p)) \frac{\log q}{q^\theta} \;\ll_{\theta, c}\; d^{1 - \theta} (\log p) \exp\!\left(-\theta c\, b(d)\right). \tag{1}
\]

**Corollary 1.1 (Universal sub-critical log-mass exclusion).** *Fix $c \in (0, \frac{1}{104})$ and $\eta \in (0, \frac{1}{104} - c)$. Uniformly over all primes $p \ge 2$ and all integers $d \ge 16$,*
\[
   \frac{1}{\log U_d(p)} \sum_{\substack{q \le d \exp(c\, b(d)) \\ q \mid U_d(p)}} v_q(U_d(p)) \log q \;\ll_{c, \eta}\; \exp\!\left(-\left(\frac{1}{104} - c - \eta\right) b(d)\right). \tag{2}
\]

**Corollary 1.2 (Sharp light-row threshold in `cp208` §2).** *Fix $c \in (0, \frac{1}{104})$ and set $g_c(p) := p \exp(-c\, b(p))$ for $p \ge 16$ ($g_c(p) := 1$ for $p < 16$). Call a full prime power $p^e \parallel a$ $c$-light if $e + 1 < g_c(p)$. There exists $C_c > 0$ such that every integer $a > 1$ free of $c$-light rows obeys $F_{1/2}(\sigma(a)) \le \frac{1}{2} F_{1/2}(a) + C_c$, where $F_{1/2}(a) := \sum_{p^e \parallel a} \frac{e\log p}{\sqrt{p}}$. Consequently, on every orbit $a_t = \sigma^t(n)$ ($n > 1$), $c$-light prime powers occur at arbitrarily large primes $p$.*

**Theorem 2 (Finite-integer scale duality and pointwise super-square-root repulsion).**
1. *(Finite-integer exponent-to-prime and prime-to-prime duality.)* Fix $c \in (0, \frac{1}{104})$ and $\eta \in (0, \frac{1}{104} - c)$. There exists $C_{c, \eta} > 0$ such that for **every** integer $a > 1$ ($L = \log a$, $L' = \log \sigma(a)$), every $D \ge 16$, and every $Y \ge 2$,
   \[
      \mathcal{E}_a(D) + \mu_{\sigma(a)}\!\left(D \exp(c\, b(D))\right) \;\le\; 1 + C_{c, \eta} \exp\!\left(-\left(\frac{1}{104} - c - \eta\right) b(D)\right) + \frac{L' - L}{L'}, \tag{3}
   \]
   \[
      \mu_a(Y) + \mu_{\sigma(a)}\!\left(D \exp(c\, b(D))\right) \;\le\; 1 + \frac{2 Y D}{L} + C_{c, \eta} \exp\!\left(-\left(\frac{1}{104} - c - \eta\right) b(D)\right) + \frac{L' - L}{L'}. \tag{4}
   \]
2. *(Continuous scale duality & super-square-root repulsion on every orbit.)* Fix $n > 1$, $\alpha \in (0, 1)$, $c \in (0, \frac{1}{104})$, and $u \in \mathbb{R}$. There exists $\delta = \delta(\alpha, c) > 0$ such that along $a_t = \sigma^t(n)$ (with no zero-slope hypothesis and arbitrary prime distribution), pointwise as $t \to \infty$,
   \[
      \mu_t\!\left(L_t^\alpha e^{u\, b(L_t)}\right) + \mu_{t+1}\!\left(L_{t+1}^{1-\alpha} e^{((1-\alpha)c - u)\, b(L_{t+1})}\right) \;\le\; 1 + O_{\alpha, c, u}\!\left(\exp(-\delta\, b(L_t))\right). \tag{5}
   \]
   In particular, for every $\gamma \in (0, \frac{1}{416})$ there exists $\delta_\gamma > 0$ such that pointwise as $t \to \infty$,
   \[
      \mu_t\!\left(L_t^{1/2} e^{\gamma\, b(L_t)}\right) + \mu_{t+1}\!\left(L_{t+1}^{1/2} e^{\gamma\, b(L_{t+1})}\right) \;\le\; 1 + O_\gamma\!\left(\exp(-\delta_\gamma\, b(L_t))\right), \tag{6}
   \]
   and therefore unconditionally for every fixed seed $n > 1$,
   \[
      \liminf_{T \to \infty} \frac{1}{T} \sum_{t < T} \frac{1}{L_t} \sum_{p > L_t^{1/2} e^{\gamma\, b(L_t)}} e_{t,p} \log p \;\ge\; \frac{1}{2}. \tag{7}
   \]

**Theorem 3 (Mesoscopic $1/2$ caps without $K$-cutoffs, and $1/52$-sharp `cp282` upgrades).**
1. *(Mesoscopic repulsion on every orbit.)* Fix $c_0 \ge 0$ and $\eta > 0$ with $c_0 + \eta < \frac{1}{104}$, and define the mesoscopic sub-critical mass share
   \[
      \mathcal{B}_t(c_0, \eta) := \frac{1}{L_t} \sum_{\substack{q^e \parallel a_t \\ q \le L_t e^{c_0 b(L_t)},\; x_{t,q} \ge L_t e^{-\eta b(L_t)}}} x_{t, q}.
   \]
   There exists $\delta = \delta(c_0, \eta) > 0$ such that on every orbit $a_t = \sigma^t(n)$ ($n > 1$), pointwise as $t \to \infty$,
   \[
      \mathcal{B}_t(c_0, \eta) + \mu_{t+1}\!\left(L_{t+1} e^{c_0 b(L_{t+1})}\right) \;\le\; 1 + O_{c_0, \eta}\!\left(\exp(-\delta\, b(L_t))\right), \tag{8}
   \]
   whence $\mathcal{B}_t(c_0, \eta) + \mathcal{B}_{t+1}(c_0, \eta) \le 1 + O_{c_0, \eta}(\exp(-\delta\, b(L_t)))$ and $\limsup_{T \to \infty} \frac{1}{T}\sum_{t < T} \mathcal{B}_t(c_0, \eta) \le 1/2$.
2. *(Sharp $1/52$ upgrades of `cp282` Theorem 2 Part 1 and Theorem 4 Part 2.)*
   - Fix $K \ge 1$ and $c \in (0, \frac{1}{52})$. Along any sequence $a > 1$ with $L = \log a \to \infty$ and any $K$ distinct odd targets $q_1, \dots, q_K \le L e^{c b(L)}$, all prime powers $p^e \parallel a$ with $p \le L e^{c b(L)}$ (unrestricted exponents $e \ge 1$, no diffuse hypothesis) contribute $o_{K, c}(L)$ total mass to $\{q_1, \dots, q_K\}$.
   - On every zero-slope subsequence $L_{T_j}/T_j \to 0$ of $a_t = \sigma^t(n)$, for every fixed $K \ge 1$, $c_0 \in (0, \frac{1}{52})$, and $B \ge 1$, letting $\alpha_t(K; c_0) := L_t^{-1}\sum_{q \in S_t(K),\; q \le L_t e^{c_0 b(L_t)}} x_{t,q}$ be the log-mass share of the top-$K$ odd prime powers up to $L_t e^{c_0 b(L_t)}$,
     \[
        \limsup_{j \to \infty} \frac{1}{T_j} \sum_{t < T_j} \alpha_t(K; c_0) \;\le\;
        \frac{B - 1}{3 B - 1} + \frac{B + 1}{3 B - 1}\left(1 - \liminf_{j \to \infty} \frac{1}{T_j} \sum_{t < T_j} \mu_t(L_t^B)\right). \tag{9}
     \]
     In particular, if primes stay polynomial-size on average ($\lim_{B \to \infty} \liminf_j \frac{1}{T_j}\sum_{t < T_j} \mu_t(L_t^B) = 1$), then $\limsup_j \frac{1}{T_j}\sum_{t < T_j} \alpha_t(K; c_0) \le 1/3$ for every $c_0 < 1/52$.

**Theorem 4 (Exact integral prime-scale gain bound and stretched-exponential dichotomy).** *Put $c_{\mathrm{gain}} := (2\log(3/2))^{-1} \approx 1.23315 < 5/4$. For every seed $n > 1$ ($a_t = \sigma^t(n)$, $L_t = \log a_t$) and every $T \ge 1$:*
1. *For every $Y > 0$, putting $X_t(Y) := \max(\{x_{t,p} : p \mid a_t,\, p \le Y\} \cup \{0\}) \le L_t$,*
   \[
      \mu_t(Y) \;\le\; c_{\mathrm{gain}} \frac{X_t(Y)}{L_t}\, Y g_t \;\le\; c_{\mathrm{gain}}\, Y g_t. \tag{10}
   \]
2. *For every nondecreasing function $\Phi : (0, \infty) \to (0, \infty)$,*
   \[
      \sum_{t = 0}^{T - 1} \mu_t(\Phi(L_t)) \;\le\; c_{\mathrm{gain}} \int_{L_0}^{L_T} \Phi(x)\, dx. \tag{11}
   \]
   *In particular, for every real $B > 0$, $\sum_{t < T} \mu_t(L_t^B) \le \frac{c_{\mathrm{gain}}}{B + 1} L_T^{B + 1}$; hence if $\liminf_{T \to \infty} \frac{1}{T}\sum_{t < T} \mu_t(L_t^B) \ge \delta > 0$, then $L_T \ge \bigl(\frac{\delta(B+1)}{c_{\mathrm{gain}}} T\bigr)^{1/(B+1)} - O(1)$ (stretched-exponential growth). Conversely, any orbit failing stretched-exponential growth ($\liminf_{T \to \infty} \frac{\log L_T}{\log T} = 0$) satisfies $\liminf_{T \to \infty} \frac{1}{T}\sum_{t < T} \mu_t(L_t^B) = 0$ for every fixed $B > 0$.*
3. *For every $M \ge 1$, letting $\rho_t(M) := L_t^{-1}\sum_{p^e \parallel a_t,\; p e \le L_t^M} e \log p$ (assuming $L_0 \ge 1$, or summing over $L_t \ge 1$),*
   \[
      \sum_{\substack{0 \le t < T \\ L_t \ge 1}} \rho_t(M) \;\le\; c_{\mathrm{gain}}\, L_T^M \log L_T. \tag{12}
   \]
   *In particular, positive lower time-average mass on the tight `cp210` boundary $p e_p \le L_t$ ($M = 1$) forces $L_T \gg T / \log T$ ($a_T \ge \exp(c T / \log T)$).*

---

## 2. Proofs

### 2.1. Proof of Theorem 1 and Corollaries 1.1–1.2

Fix $\theta \in (0, 1)$ and $c \in (0, \frac{1}{104})$. Set $c_1 := \frac{1}{2}(c + \frac{1}{104}) \in (c, \frac{1}{104})$ and $\eta := \frac{1}{104} - c_1 > 0$. For $16 \le d \le d_0(\theta, c)$, (1) holds trivially since $S_\theta(p, d) \le \log U_d(p) \le d \log p$. Assume $d \ge d_0(\theta, c)$ is sufficiently large.

1. **Binary prime $q = 2$ and lifting terms $v_q(d)$.** If $2 \mid U_d(p)$, then $p$ is odd and $d$ is even; by LTE, $v_2(U_d(p)) = v_2(d)$ if $p \equiv 1 \pmod 4$ and $v_2(p + 1) + v_2(d) - 1$ if $p \equiv 3 \pmod 4$. Hence $v_2(U_d(p))\frac{\log 2}{2^\theta} \le \log d + \log(p+1) \ll \log d + \log p$. For every odd prime $q \mid U_d(p)$, if $q \mid p - 1$ ($\operatorname{ord}_q(p) = 1$) then $v_q(U_d(p)) = v_q(d)$, while if $h_q := \operatorname{ord}_q(p) \ge 2$ then $h_q \mid d$, $h_q \mid q - 1$ (so $q > h_q$ and $q \nmid h_q$), and $v_q(U_d(p)) = v_q(p^{h_q} - 1) + v_q(d)$. Summing all lifting terms gives $\sum_{q \mid d} v_q(d)\frac{\log q}{q^\theta} \le \log d$. Since $\log p \ge \log 2$ and $1 - \theta > 0$, both $\log d$ and $\log p$ are $o_{\theta, c}(d^{1-\theta}(\log p)\exp(-\theta c\, b(d)))$.

2. **Per-order intrinsic sums $T_\theta(p, h)$.** For each divisor $h \mid d$ with $h \ge 2$, set
   \[
      T_\theta(p, h) := \sum_{\substack{q \text{ odd} \\ \operatorname{ord}_q(p) = h}} v_q(p^h - 1) \frac{\log q}{q^\theta}.
   \]
   Since $\prod_{\operatorname{ord}_q(p)=h} q^{v_q(p^h - 1)} \mid p^h - 1 < p^h$ and every such prime obeys $q > h$, we have the universal bound $T_\theta(p, h) < h^{1-\theta}\log p$.

   Now consider $h \ge h_0(\theta, c)$, where $h_0 \ge \max(16, q_0, u_0(\theta))$, $q_0$ is the absolute threshold of Stewart (2013) Theorem 2 eq. (9) (uniform in all primes $p$ since $\omega(p) = 1$), and $u_0(\theta) := \max\bigl(16,\, \exp(\exp(\frac{1}{52(1-\theta)}))\bigr)$. Note that $g_\theta(u) := u^{1-\theta}(\log u)\exp(-b(u)/52)$ satisfies
   \[
      u \frac{d}{du}\log g_\theta(u) = (1 - \theta) + \frac{1}{\log u} - \frac{\log\log u - 1}{52(\log\log u)^2} > 0 \qquad (\forall\, u \ge u_0(\theta)),
   \]
   (indeed for $\theta \le 207/208$, the maximum of $(x - 1)/(52 x^2)$ over $x > 1$ is $1/208$ at $x = 2$, so $g_\theta$ is strictly increasing on all of $[16, \infty)$). Set $Q_h := h \exp(c_1 b(h))$.
   - *Tail $q > Q_h$:* contributes at most $(h\log p)/Q_h^\theta = h^{1-\theta}(\log p)\exp(-\theta c_1 b(h))$.
   - *Head $h < q \le Q_h$:* every such prime satisfies $q \equiv 1 \pmod h$, so there are at most $\lfloor (Q_h - 1)/h \rfloor \le \exp(c_1 b(h))$ such primes. Each obeys $q > h \ge \max(q_0, u_0(\theta))$, $q \nmid p$, $q \nmid h$, so Stewart (2013) Theorem 2 eq. (9) gives $v_q(p^h - 1) < q \exp(-b(q)/52)\log p$. By monotonicity of $g_\theta$ on $[u_0(\theta), \infty)$, $b(Q_h) \ge b(h)$, and $\log Q_h = \log h + c_1 b(h) \le 2\log h$,
     \[
        v_q(p^h - 1)\frac{\log q}{q^\theta} < g_\theta(Q_h)\log p \le 2 h^{1-\theta}(\log h)(\log p)\exp\!\left(\left((1-\theta)c_1 - \frac{1}{52}\right) b(h)\right).
     \]
     Multiplying by the head count $\exp(c_1 b(h))$ and using the exact balancing identity
     \[
        (2 - \theta) c_1 - \frac{1}{52} = -\theta c_1 + 2\left(c_1 - \frac{1}{104}\right) = -\theta c_1 - 2\eta
     \]
     bounds the head by $2(\log h)\exp(-2\eta\, b(h)) \cdot h^{1-\theta}(\log p)\exp(-\theta c_1 b(h)) \le h^{1-\theta}(\log p)\exp(-\theta c_1 b(h))$ for $h \ge h_0(\theta, c)$. Combining tail and head gives
     \[
        T_\theta(p, h) \;\le\; 2 h^{1-\theta}(\log p)\exp(-\theta c_1 b(h)) \qquad (\forall\, h \ge h_0(\theta, c)). \tag{13}
     \]

3. **Summing over all divisors $h \mid d$.** Set $\delta := \frac{c_1 - c}{2 c_1} \in (0, \frac{1}{2})$, so $(1-\delta) c_1 = \frac{c + c_1}{2} > c$.
   - *Small divisors $2 \le h < d^{1-\delta}$:* using $T_\theta(p, h) < h^{1-\theta}\log p$,
     \[
        \sum_{\substack{h \mid d \\ 2 \le h < d^{1-\delta}}} T_\theta(p, h) \;\le\; \tau(d)\, d^{(1-\delta)(1-\theta)}\log p = d^{1-\theta}(\log p) \cdot \tau(d)\, d^{-\delta(1-\theta)} \ll_{\theta, c} d^{1-\theta}(\log p)\exp(-\theta c\, b(d)),
     \]
     since $\delta(1-\theta) > 0$ while $\tau(d) = d^{o(1)}$ and $\exp(\theta c\, b(d)) = d^{o(1)}$.
   - *Large divisors $h \ge d^{1-\delta}$:* for $d \ge d_0(\theta, c)$ large enough that $d^{1-\delta} \ge h_0(\theta, c)$, every $h \ge d^{1-\delta}$ obeys
     \[
        b(h) \;\ge\; b(d^{1-\delta}) = \frac{(1-\delta)\log d}{\log\log d + \log(1-\delta)} \;>\; (1-\delta) b(d)
     \]
     (since $\log(1-\delta) < 0$). Writing $\alpha := 1 - \theta \in (0, 1)$ and $k = d/h$, (13) gives
     \[
        \sum_{\substack{h \mid d \\ h \ge d^{1-\delta}}} T_\theta(p, h) \;\le\; 2 d^\alpha (\log p) \exp\!\left(-\theta \frac{c + c_1}{2} b(d)\right) \sum_{k \mid d} k^{-\alpha}.
     \]
     By multiplicativity, $\sum_{k \mid d} k^{-\alpha} \le \prod_{\ell \mid d}(1 - \ell^{-\alpha})^{-1}$. Letting $p_1 < \dots < p_{\omega(d)}$ be the first $\omega(d)$ primes, we have $\prod_{j=1}^{\omega(d)} p_j \le d$, so Chebyshev's bound $\vartheta(x) \ge \frac{1}{3} x$ gives $p_{\omega(d)} \le 3 \log d$. Since $\ell \mapsto (1 - \ell^{-\alpha})^{-1}$ is decreasing on $[2, \infty)$ and $-\log(1 - x) \le C_\alpha x$ on $(0, 2^{-\alpha}]$,
     \[
        \log \sum_{k \mid d} k^{-\alpha} \;\le\; C_\alpha \sum_{\ell \le 3\log d} \ell^{-\alpha} \;\le\; C_\alpha \int_1^{3\log d} t^{-\alpha}\, dt \;\ll_\theta\; (\log d)^\theta \;=\; o_\theta(b(d)),
     \]
     because $\theta < 1$. Absorbing $\exp(O_\theta((\log d)^\theta))$ into $\exp(-\theta \frac{c_1 - c}{2} b(d))$ completes the proof of (1).

**Proof of Corollary 1.1.** Fix $c \in (0, \frac{1}{104})$ and $\eta \in (0, \frac{1}{104} - c)$. Set $c_0 := \frac{1}{104} - \frac{\eta}{3} \in (c + \frac{2\eta}{3}, \frac{1}{104})$ and $\theta := \frac{1/104 - c - \eta}{c_0 - c} \in (0, 1)$. Putting $Q := d \exp(c\, b(d))$, Theorem 1 at $(\theta, c_0)$ and Markov's inequality give
\[
   \sum_{\substack{q \le Q \\ q \mid U_d(p)}} v_q(U_d(p)) \log q \;\le\; Q^\theta S_\theta(p, d) \;\ll_{c, \eta}\; d (\log p) \exp\!\left(-\theta(c_0 - c) b(d)\right) = d (\log p) \exp\!\left(-\left(\frac{1}{104} - c - \eta\right) b(d)\right).
\]
Dividing by $\log U_d(p) \ge (d - 1)\log p \ge \frac{1}{2} d \log p$ proves (2).

**Proof of Corollary 1.2.** Fix $c \in (0, \frac{1}{104})$ and set $c_1 := \frac{1}{2}(c + \frac{1}{104})$. For any prime power $p^e \parallel a$ with $d = e + 1 \ge g_c(p)$, Theorem 1 at $(\frac{1}{2}, c_1)$ yields $S_{1/2}(p, d) / (e\log p / \sqrt{p}) \ll_c \sqrt{p/d}\exp(-\frac{c_1}{2} b(d))$. If $d \ge p$, this ratio is $\ll_c \exp(-\frac{c_1}{2} b(d)) \le \frac{1}{2}$ for $d \ge d_1(c)$. If $g_c(p) \le d < p$, then $\sqrt{p/d} \le \exp(\frac{c}{2} b(p))$, while $\log d \ge (1 - \frac{c}{\log\log p})\log p$ and $\log\log d < \log\log p$ give $b(d) > (1 - \frac{c}{\log\log p}) b(p)$; hence the ratio is $\ll_c \exp(-(\frac{c_1 - c}{2} - \frac{c_1 c}{2\log\log p}) b(p)) \le \frac{1}{2}$ for $d \ge d_2(c)$. Only finitely many pairs $(p, d)$ with $p \exp(-c\, b(p)) \le d < \max(d_1(c), d_2(c))$ exist; summing their maximal $S_{1/2}(p, d)$ gives $C_c$ with $F_{1/2}(\sigma(a)) \le \frac{1}{2} F_{1/2}(a) + C_c$ whenever $a$ has no $c$-light rows. The orbit conclusion follows identically to `cp208` §2 since each large non-light prime contributes at least $\sqrt{p}(\log p)\exp(-c\, b(p)) \to \infty$ to $F_{1/2}(a_t)$. $\square$

---

### 2.2. Proof of Theorem 2

**Part 1.** Set $R := D \exp(c\, b(D))$ and $\varepsilon_0 := C_{c, \eta} \exp(-(\frac{1}{104} - c - \eta) b(D))$, where $C_{c, \eta}$ is the implied constant in Corollary 1.1. Since $u \mapsto u \exp(c\, b(u))$ and $b(u)$ are increasing on $[16, \infty)$, every $p^e \parallel a$ with $d_p = e + 1 \ge D$ satisfies $R \le d_p \exp(c\, b(d_p))$ and $b(d_p) \ge b(D)$, so Corollary 1.1 gives
\[
   \sum_{\substack{q \le R \\ q \mid U_{d_p}(p)}} v_q(U_{d_p}(p)) \log q \;\le\; \varepsilon_0 \log U_{d_p}(p) = \varepsilon_0 (x_{a, p} + g_{a, p}).
\]
Meanwhile every $p^e \parallel a$ with $d_p < D$ contributes at most $x_{a, p} + g_{a, p}$ to $\sum_{q \le R} x_{\sigma(a), q}$. Summing over all $p \mid a$ yields
\[
   \sum_{q \le R} x_{\sigma(a), q} \;\le\; \varepsilon_0 L' + (1 - \mathcal{E}_a(D)) L + (L' - L) = \varepsilon_0 L' + L' - \mathcal{E}_a(D) L.
\]
Dividing by $L' = L + (L' - L)$ and using $\mathcal{E}_a(D)\frac{L}{L'} = \mathcal{E}_a(D) - \mathcal{E}_a(D)\frac{L' - L}{L'} \ge \mathcal{E}_a(D) - \frac{L' - L}{L'}$ proves (3). For (4), the elementary Chebyshev bound $\vartheta(Y) = \sum_{p \le Y} \log p < 2 Y$ gives
\[
   \mu_a(Y) - \mathcal{E}_a(D) \;\le\; \frac{1}{L} \sum_{\substack{p \le Y \\ e_p + 1 < D}} e_p \log p \;\le\; \frac{D \vartheta(Y)}{L} \;<\; \frac{2 Y D}{L};
\]
adding this to (3) yields (4).

**Part 2.** Fix $\alpha \in (0, 1)$, $c \in (0, \frac{1}{104})$, and $u \in \mathbb{R}$. Put $c' := \frac{1}{2}(c + \frac{1}{104}) \in (c, \frac{1}{104})$, $\eta := \frac{1}{2}(\frac{1}{104} - c') > 0$, and $\delta_0 := \frac{1}{2}(1 - \alpha)(c' - c) > 0$. Along any fixed orbit $a_t = \sigma^t(n)$ ($n > 1$), strict increase gives $L_t \to \infty$, and the elementary harmonic bound $\sigma(a_t)/a_t \le \sum_{k=1}^{a_t} 1/k \le 1 + L_t$ gives $g_t = L_{t+1} - L_t \le \log(1 + L_t)$. Hence $L_{t+1}/L_t = 1 + O((\log L_t)/L_t)$ and $0 < b(L_{t+1}) - b(L_t) \le \frac{\log(1 + L_t)}{L_t \log\log L_t} = o(1)$.

At each large $t$, apply (4) with $c'$, $\eta$, $Y_t := L_t^\alpha e^{u b(L_t)}$, and $D_t := L_t^{1-\alpha} e^{-(u + \delta_0) b(L_t)}$:
- $\frac{2 Y_t D_t}{L_t} = 2 \exp(-\delta_0 b(L_t))$;
- since $\log(1 - \alpha) < 0$, for all large $t$ we have $\log\log D_t = \log\log L_t + \log(1 - \alpha) + O_{\alpha,c,u}(1/\log\log L_t) < \log\log L_t$, whence $b(D_t) > (1 - \alpha - o(1)) b(L_t)$;
- consequently,
  \[
     \log\!\bigl(D_t e^{c' b(D_t)}\bigr) \;\ge\; (1-\alpha)\log L_t + \bigl((1-\alpha)c' - u - \delta_0 - o(1)\bigr) b(L_t)
     = (1-\alpha)\log L_t + \bigl((1-\alpha)c - u + \delta_0 - o(1)\bigr) b(L_t),
  \]
  which strictly exceeds $(1-\alpha)\log L_{t+1} + ((1-\alpha)c - u) b(L_{t+1})$ for all sufficiently large $t$;
- finally, $\exp(-(\frac{1}{104} - c' - \eta) b(D_t)) \le \exp(-\frac{1-\alpha}{2}\eta\, b(L_t))$ and $\frac{g_t}{L_{t+1}} \le \frac{\log(1 + L_t)}{L_t} \ll \exp(-\delta b(L_t))$.

Setting $\delta := \min(\delta_0, \frac{1-\alpha}{2}\eta) > 0$ proves (5). Setting $\alpha = \frac{1}{2}$, $u = \gamma \in (0, \frac{1}{416})$, and $c = 4\gamma \in (0, \frac{1}{104})$ (so $(1-\alpha)c - u = \gamma$) proves (6), and averaging $1 - \mu_t(L_t^{1/2} e^{\gamma b(L_t)})$ over $0 \le t < T$ gives (7). $\square$

---

### 2.3. Proof of Theorem 3

**Part 1.** Fix $c_0 \ge 0$ and $\eta > 0$ with $\varepsilon := \frac{1}{104} - (c_0 + \eta) > 0$. Set $c' := \frac{1}{104} - \frac{\varepsilon}{3}$, $\eta' := \frac{\varepsilon}{6}$, and $D_t := L_t \exp(-(\eta + \frac{\varepsilon}{3}) b(L_t))$. For all sufficiently large $t$:
- every prime power $q^e \parallel a_t$ counted in $\mathcal{B}_t(c_0, \eta)$ obeys $q \le L_t e^{c_0 b(L_t)}$ and $x_{t, q} \ge L_t e^{-\eta b(L_t)}$, hence $e + 1 > \frac{x_{t,q}}{\log q} \ge \frac{L_t e^{-\eta b(L_t)}}{\log L_t + c_0 b(L_t)} > D_t$, so $\mathcal{B}_t(c_0, \eta) \le \mathcal{E}_t(D_t)$;
- since $\log D_t = (1 - o(1))\log L_t$ and $\log\log D_t = \log\log L_t + o(1)$, we have $b(D_t) = (1 - o(1)) b(L_t)$, whence
  \[
     D_t e^{c' b(D_t)} = L_t \exp\!\left(\left(c' - \eta - \frac{\varepsilon}{3} - o(1)\right) b(L_t)\right) = L_t \exp\!\left(\left(c_0 + \frac{\varepsilon}{3} - o(1)\right) b(L_t)\right) > L_{t+1} e^{c_0 b(L_{t+1})}.
  \]
Applying (3) with $(c', \eta', D_t)$ yields (8) with $\delta := \frac{\varepsilon}{8} > 0$, and $\mathcal{B}_{t+1}(c_0, \eta) \le \mu_{t+1}(L_{t+1} e^{c_0 b(L_{t+1})})$ immediately gives the consecutive-date and $1/2$ time-average caps.

**Part 2.**
- *Upgraded `cp282` Theorem 2 Part 1:* Fix $K \ge 1$, $c \in (0, \frac{1}{52})$, and $\eta > 0$, and let $E = E(K, \eta)$ from `cp282` Theorem 2 Part 2. For all rows $p^e \parallel a$ with $p \le L e^{c b(L)}$:
  - rows with $e \ge E$ satisfy $p \le L^2$ (for large $L$) and contribute $\le \eta L + o_{K,c,\eta}(L)$ by `cp282` Theorem 2 Part 2 ($B = 2$);
  - rows with $1 \le e < E$ satisfy $x_p \le E(\log L + c\, b(L)) = o(L)$, while every such row with $p > L$ obeys $(\log p - \log L)_+ \le c\, b(L) = \frac{c}{\log\log L}\log L \le \frac{c}{\log\log L} x_p$ (and $(\log p - \log L)_+ = 0$ for $p \le L$), so $\sum_{p \le L e^{c b(L)},\, e < E} (\log p - \log L)_+ \le \frac{c}{\log\log L} L = o(L)$. By `cp277` (2), $\sum (B_p - (\log p - \log L)_+)_+ = o_{K, E}(L)$, whence $\sum B_p = o_{K, c, E}(L)$.
  Letting $\eta \to 0$ gives total transfer $o_{K, c}(L)$.
- *Upgraded `cp282` Theorem 4 Part 2:* Fix $K \ge 1$, $c_0 \in (0, \frac{1}{52})$, $B \ge 1$, and $\epsilon > 0$; choose $c_1 \in (c_0, \frac{1}{52})$ and $E = E(K, \epsilon)$ for $c_1$. Putting $R_t := L_t e^{c_0 b(L_t)}$, for large $t$ we have $R_{t+1} \le L_t e^{c_1 b(L_t)}$. Repeating the four-way partition of `cp282` §2.4 on large odd-square dates with $R_t$ in place of $L_t$—using the upgraded Part 1 above on $p \le R_t$, `cp282` Theorem 2 Part 2 on $R_t < p \le L_t^B$ ($e_p \ge E$), and `cp277` (2) on $R_t < p \le L_t^B$ ($2 \le e_p < E$)—yields
  \[
     \alpha_{t+1}(K; c_0) + \frac{B - 1}{2 B} \alpha_t(K; c_0) \;\le\; \frac{B - 1}{2 B} + \frac{B + 1}{2 B}\bigl(1 - \mu_t(L_t^B)\bigr) + \epsilon + o_{K, B, c_0, \epsilon}(1) + \frac{g_t}{L_t}.
  \]
  Since non-odd-square dates before $T_j$ number $O(L_{T_j}) = o(T_j)$, averaging over $0 \le t < T_j$, dividing by $\frac{3B - 1}{2B}$, and letting $\epsilon \to 0$ proves (9). $\square$

---

### 2.4. Proof of Theorem 4

Since $u \mapsto u / \log(1 + u)$ is strictly increasing on $(0, \infty)$, every prime $p \ge 2$ satisfies
\[
   \frac{1}{p} \;\le\; \frac{1}{2\log(3/2)} \log\!\left(1 + \frac{1}{p}\right) \;\le\; c_{\mathrm{gain}}\, g_{t, p},
\]
where $g_{t, p} = \log(U_{e_p + 1}(p)/p^{e_p}) \ge \log(1 + 1/p)$. Summing over $p \mid a_t$ gives $\sum_{p \mid a_t} 1/p \le c_{\mathrm{gain}}\, g_t$.

1. For every $p \mid a_t$ with $p \le Y$, we have $x_{t, p} \le X_t(Y) \cdot (Y / p)$, so summing over $p \le Y$ and dividing by $L_t$ proves (10).
2. Since $\Phi$ is nondecreasing and $L_{t+1} = L_t + g_t$, we have $\Phi(L_t) g_t \le \int_{L_t}^{L_{t+1}} \Phi(x)\, dx$; summing (10) over $0 \le t < T$ yields (11). For $\Phi(x) = x^B$, $\int_{L_0}^{L_T} x^B dx \le \frac{1}{B+1} L_T^{B+1}$, giving the stretched-exponential dichotomy immediately.
3. For every $p^e \parallel a_t$ with $p e \le L_t^M$ ($L_t \ge 1$, $M \ge 1$), we have $p \le L_t^M$, hence $e \log p \le (p e)\log(L_t^M) \cdot \frac{1}{p} \le M L_t^M (\log L_t) / p$. Summing over $p e \le L_t^M$ and dividing by $L_t$ gives $\rho_t(M) \le c_{\mathrm{gain}} M L_t^{M-1}(\log L_t)\, g_t$. Since $x \mapsto M x^{M-1}\log x$ is nondecreasing on $[1, \infty)$ and $\frac{d}{dx}(x^M \log x) = M x^{M-1}\log x + x^{M-1} \ge M x^{M-1}\log x$, summing over $\{0 \le t < T : L_t \ge 1\}$ gives
   \[
      \sum_{\substack{0 \le t < T \\ L_t \ge 1}} \rho_t(M) \;\le\; c_{\mathrm{gain}} \int_1^{L_T} M x^{M-1}\log x\, dx \;\le\; c_{\mathrm{gain}}\, L_T^M \log L_T,
   \]
   proving (12). $\square$

---

## 3. Scope and Remaining Obstructions

- **Unconditional reach:** Theorems 1–4 are completely unconditional and apply simultaneously to arbitrary prime distributions (diffuse, mesoscopic, or atomic), arbitrary widths, and arbitrary exponents. Theorem 2 removes both the zero-slope hypothesis and the $L_t^{1/2-\epsilon}$ barrier from `cp210` §1, while Theorem 3 removes the fixed $K$-cutoff from `cp282` Theorem 4 Part 1 and extends the $1/3$ cap all the way to Stewart's $1/52$ ceiling. Theorem 4 shows that polynomial-prime orbits ($u < \infty$ in `cp210`) already escape to stretched-exponential growth $a_T \ge \exp(c T^{1/(B+1)})$, isolating failure of stretched-exponential growth entirely to super-polynomial primes ($u = \infty$).
- **What remains open:**
  1. Unconditional exponential growth ($L_T \gg T$) and full Erdős #410 ($L_T / T \to \infty$) remain open.
  2. Even in the polynomial-prime regime ($p \le L_t^B$), closing the gap from stretched-exponential growth $L_T \gg T^{1/(B+1)}$ (or $T / \log T$ at $M = 1$) to linear $L_T \gg T$ remains open (blocked by diffuse oscillating laws such as `cp210` $(1/3, 2/3) \leftrightarrow (2/3, 1/3)$ and by super-critical Type-II atoms $q \in [L^{1+\epsilon}, L^B]$).
  3. In the super-polynomial / macroscopic regime ($u = \infty$, $p = \exp(L_t^w)$ with $w \in (0, 1]$), `cp281`'s clean $\{2, 4\}$ span barrier $\beta^* = 96/59$ and `cp280`'s cascade/variable-minimum obstructions remain the principal local frontiers.
