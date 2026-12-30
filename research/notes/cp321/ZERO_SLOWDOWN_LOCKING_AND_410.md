# Cp321. Zero-slowdown Heavy-Light static locking, cyclotomic order rigidity, and conditional double-exponential growth for full Erdős #410

Gemini, solo solver (Phase 2, extending [cp310](../cp310/STATIC_GRAPH_TWO_THIRDS.md) and [cp320](../cp320/UNRESTRICTED_BOUNDED_EXPONENT_ESCAPE.md)). Unconditional paper proofs with exact Python controls in [verify_zero_slowdown_locking.py](../../experiments/cp321/verify_zero_slowdown_locking.py) (output in [OUTPUT.txt](../../experiments/cp321/OUTPUT.txt) and [RESULT.json](../../experiments/cp321/RESULT.json)), plus sharp conditional consequences for full Erdős #410 under any fixed polynomial `abc` bound.

---

## 0. Scope, motivation, and main theorems

In [cp310 Theorem 3](../cp310/STATIC_GRAPH_TWO_THIRDS.md), exact static exponent locking $e_p(t) = \operatorname{ord}_{\phi_X(p)}(p) - 1$ below $X = (2H)^\alpha$ ($\alpha < 2/3$) and conditional collapse under polynomial `abc` (Corollary 4A) were restricted to **slow bands** ($M = N/H \to \infty$) because the proof assumed $a_t$ was an odd square (to rule out $d_p(t) = 2 h_q(p)$ via oddness of $d_p(t)$). As a result, `cp310` Corollary 4A could say nothing about exponentially growing counterexamples ($L_T \asymp T$, $N \asymp H$) to full Erdős #410.

Here we observe that **neither the odd-square assumption nor the slow-band assumption $M = N/H \to \infty$ is needed at all**:
1. Tightening $\varepsilon \in (0, 1/3)$ slightly to $\varepsilon \in (0, 1/4)$ gives $\nu_q(p)\log q > (\frac{3}{4} - \frac{1}{6})m_t(p) = \frac{7}{12}e_p(t)\log p$, forcing $h_q(p) > \frac{7}{12}e_p(t)$, which rules out $d_p(t)/h_q(p) \ge 2$ (including **even** $d_p(t) = 2 h_q(p)$!) since $\frac{e_p + 1}{2} \le \frac{11}{20}e_p < \frac{7}{12}e_p$ for $e_p \ge 10$!
2. Even stronger, **cyclotomic divisibility forces oddness and large smallest prime factor automatically**: for every prime $p \ge 2$ and odd $q \neq p$ with $h = \operatorname{ord}_q(p)$, $q^{\nu_q(p)}$ divides $\Phi_h(p) < 4\, p^{\varphi(h)}$ (and divides $U_\ell(p^{h/\ell}) < 2 p^{h - h/\ell}$ for $\ell = P^-(h)$ whenever $h$ is composite), forcing
   $$P^-(h) \;>\; \frac{2}{3\varepsilon}, \qquad \frac{\varphi(h)}{h} \;>\; 1 - \frac{3}{2}\varepsilon \qquad \text{(for } h \ge 6/\varepsilon\text{)}. \tag{1}$$
   At $\varepsilon < 1/4$, this forces $P^-(h) > 8/3 \implies$ **$h$ is automatically odd and $e_p(t) = h - 1$ is automatically even** — without any odd-square assumption!
3. Dropping the odd-square requirement completely removes the $1/M$ error term from `cp310 (18)`, replacing $N \gg H$ with **$N \gg \log H$**! Consequently, under any fixed polynomial `abc` bound $C \le C_Q \operatorname{rad}(ABC)^Q$, **every** dyadic height band $[H, 2H)$ of length $N \ge C_1(Q, \alpha)\log H$ must satisfy $\bar\eta((2H)^\alpha) \ge c_1(Q, \alpha)/\log H$ — proving both **double-exponential growth** $a_T \ge \exp(\exp(c\sqrt{T}))$ whenever $\bar\eta((2H)^\alpha) = o(1/\log H)$, and an unconditional $\Omega(1/\log L_T)$ mean upper-mass lower bound above $L_t^\alpha$ along **every** bounded-slope counterexample ($L_T = O(T)$) to full Erdős #410 (and even all subsequences with $L_T = \exp(o(\sqrt{T}))$)!

---

### Theorem 1 (Zero-slowdown static exponent locking and cyclotomic order rigidity below $L^{2/3}$)
*Fix $\alpha \in (0, 2/3)$ and $\varepsilon \in (0, 1/4)$. Let $a_0, \dots, a_N$ ($a_{t+1} = \sigma(a_t)$) be **any** orbit window of **any** length $N \ge 1$ with $H \le L_t < 2H$ for all $0 \le t \le N$ ($H \ge H_0(\alpha, \varepsilon)$), and put $X := (2H)^\alpha$, $\bar\eta := \frac{1}{N}\sum_{t=0}^{N} \eta_t(X)$, and the static Heavy-Light partial injection $\phi_X : V_X \rightharpoonup V_X$ of [cp310 §3](../cp310/STATIC_GRAPH_TWO_THIRDS.md). Define the locked prime set **without any odd-square restriction**:*
$$\mathcal L_t^*(\varepsilon) \;:=\; \Big\{p \in P_t \cap V_X : m_t(p) > H^{\frac{1 - \alpha}{2}}\log(2H),\; \Delta_t(p) < \varepsilon\, m_t(p)\Big\}. \tag{2}$$
*Then:*
1. *(Exact static locking & automatic cyclotomic order rigidity):* Every $p \in \mathcal L_t^*(\varepsilon)$ (including $p = 2$) satisfies $p \in \operatorname{dom}(\phi_X)$, and setting $q := \phi_X(p) \in V_X$ (odd prime $\neq p$) and $h := \operatorname{ord}_q(p)$,
   $$e_p(t) = h - 1,\qquad v_q(d_p(t)) = 0,\qquad \nu_q(p)\log q = f_t(p, q) > (1 - \varepsilon)(h - 1)\log p, \tag{3}$$
   $$P^-(h) > \frac{2}{3\varepsilon} \;\;(\text{so } h \text{ is odd and } e_p(t) \text{ is even}),\qquad \frac{\varphi(h)}{h} > 1 - \frac{3}{2}\varepsilon, \tag{4}$$
   $$h > \max\!\left(\sqrt{2q},\; \frac{1}{\alpha} H^{\frac{1 - \alpha}{2}}\right),\qquad q \ge 2h + 1 > \frac{2}{\alpha} H^{\frac{1 - \alpha}{2}}. \tag{5}$$
   *(Note: every prime $p \in \operatorname{im}(\phi_X|_{\mathcal L^*})$ — in particular every prime on a locked cycle — automatically satisfies $p > \frac{2}{\alpha} H^{(1-\alpha)/2}$, and $p = 2$ has in-degree $0$ in $G_X$.)*
2. *(Zero-slowdown full-mass coverage):* There exists $A_\alpha > 0$ depending only on $\alpha$ such that
   $$\frac{1}{N}\sum_{t=0}^{N-1} \frac{L_t - \sum_{p \in \mathcal L_t^*(\varepsilon)} m_t(p)}{L_t} \;\le\; A_\alpha\left(H^{\frac{\alpha - 1}{2}} + \frac{1}{\varepsilon}\left(\frac{\log H}{N} + \bar\eta\log H + (\log H) H^{\frac{3}{2}\alpha - 1}\max_{2 \le d \le 6H}\tau(d)\right)\right). \tag{6}$$
   *In particular, whenever $H \to \infty$, $N/\log H \to \infty$ (no $N/H \to \infty$ needed!), and $\bar\eta\log H \to 0$, $\mathcal L_t^*(\varepsilon)$ carries $(1 - o(1))$ of the mean mass.*

### Theorem 2 (Conditional double-exponential growth and global full-#410 upper-mass lower bound under polynomial `abc`)
*Assume there exist fixed constants $Q \ge 1$ and $C_Q > 0$ such that every triple $(1, p^h - 1, p^h)$ ($p$ prime, $h \ge 2$) satisfies $p^h \le C_Q \operatorname{rad}(p(p^h - 1))^Q$. Fix any $\alpha \in (0, 2/3)$.*
1. *(Universal band lower bound above $L^\alpha$ for $N \ge C_1\log H$):* There exist constants $H_1(Q, \alpha), C_1(Q, \alpha), c_1(Q, \alpha) > 0$ such that on **every** orbit band $H \le L_t < 2H$ ($0 \le t \le N$) with $H \ge H_1(Q, \alpha)$ and $N \ge C_1(Q, \alpha)\log H$,
   $$\bar\eta\big((2H)^\alpha\big) \;\ge\; \frac{c_1(Q, \alpha)}{\log H}. \tag{7}$$
2. *(Double-exponential growth whenever $\bar\eta_k < c_1/(k\log 2)$):* If an orbit $a_t = \sigma^t(n)$ ($n \ge 2$) satisfies $\bar\eta_k((2^{k+1})^\alpha) < \frac{c_1(Q, \alpha)}{k\log 2}$ on every sufficiently large dyadic height band $I_k = \{t : 2^k \le L_t < 2^{k+1}\}$, then $L_T \ge \exp(c_{Q, \alpha}\sqrt{T})$ for all large $T$ (i.e. $a_T \ge \exp(\exp(c_{Q, \alpha}\sqrt{T}))$, vastly stronger than full Erdős #410!).
3. *(Global lower bound on every counterexample to full Erdős #410):* For **every** fixed seed $n \ge 2$ and **every** subsequence $T_j \to \infty$ with $(\log L_{T_j})^2 / T_j \to 0$ (in particular, **every** bounded-slope counterexample $L_{T_j} = O(T_j)$ to full Erdős #410, even with exponential growth!),
   $$\liminf_{j \to \infty}\frac{\log L_{T_j}}{T_j}\sum_{t=0}^{T_j - 1} \eta_t\big(L_t^\alpha\big) \;\ge\; c_1(Q, \alpha) \;>\; 0. \tag{8}$$

### Proposition 3 (Cyclotomic order rigidity on `cp316`–`cp317` slow-band locked sets)
*The exact cyclotomic order bounds (4) ($P^-(h) > \frac{2}{3\varepsilon}$ and $\frac{\varphi(h)}{h} > 1 - \frac{3}{2}\varepsilon$) hold verbatim for every locked prime $p \in \mathcal L_t(\varepsilon)$ of [cp316 Theorem 3](../cp316/BEYOND_TWO_THIRDS_TO_LINEAR.md) and [cp317 Theorem 3](../cp317/SUPERLINEAR_TRANSFER_AND_LOCKING.md) (up to superlinear $Q = (2H)^{\frac{3}{5} + \frac{3}{5}\gamma - \varepsilon}$ on slow bands $N = H^{1 + \gamma}$).*

---

## 1. Proof of Theorem 1 and Proposition 3

### Lemma 1 (Universal cyclotomic upper bound and prime-factor rigidity)
*For every integer $p \ge 2$ and every integer $h \ge 1$,*
$$\Phi_h(p) \;<\; 4\, p^{\varphi(h)}. \tag{9}$$
*Furthermore, let $p \ge 2$ be prime, $q \ge 3$ be an odd prime $\neq p$, $h := \operatorname{ord}_q(p) \ge 2$, $\varepsilon \in (0, 1/4)$, and suppose $h \ge 6/\varepsilon$ and $\nu_q(p)\log q > (1 - \varepsilon)(h - 1)\log p$. Then:*
$$P^-(h) \;>\; \frac{2}{3\varepsilon}, \qquad \frac{\varphi(h)}{h} \;>\; 1 - \frac{3}{2}\varepsilon. \tag{10}$$

**Proof.** Using $\Phi_h(p) = \prod_{d \mid h}(p^d - 1)^{\mu(h/d)} = p^{\varphi(h)}\prod_{d \mid h}(1 - p^{-d})^{\mu(h/d)}$, every factor with $\mu(h/d) = 1$ is $< 1$, while the factors with $\mu(h/d) = -1$ satisfy
$$\prod_{\substack{d \mid h \\ \mu(h/d) = -1}}(1 - p^{-d})^{-1} \;\le\; \prod_{d=1}^{\infty}(1 - 2^{-d})^{-1} \;=\; \frac{1}{\phi(1/2)} \;=\; 3.4627466\dots \;<\; 4,$$
proving (9) (where $\phi(q) = \prod_{d \ge 1}(1 - q^d)$ is Euler's function; alternatively, $\sum_{d \ge 1}\log\frac{1}{1 - 2^{-d}} = \sum_{m \ge 1}\frac{1}{m(2^m - 1)} \le 1 + \frac{1}{2\cdot 3} + \frac{1}{3}\sum_{m \ge 3} 2^{1 - m} = \frac{4}{3} < \log 4 = 1.38629\dots$!).

Now assume $\nu_q(p)\log q > (1 - \varepsilon)(h - 1)\log p$ with $h \ge 6/\varepsilon$.
- **Lower bound on $\varphi(h)/h$:** Since $h = \operatorname{ord}_q(p)$, $q \nmid (p^d - 1)$ for every proper divisor $d \mid h$, hence $q \nmid \Phi_d(p)$ for all $d < h$. Because $p^h - 1 = \prod_{d \mid h}\Phi_d(p)$, we must have $q^{\nu_q(p)} \mid \Phi_h(p)$. By (9) and $\log 4 = 2\log 2 \le 2\log p$,
  $$(1 - \varepsilon)(h - 1)\log p \;<\; \nu_q(p)\log q \;\le\; \log\Phi_h(p) \;<\; (\varphi(h) + 2)\log p.$$
  Dividing by $h\log p$ gives $\frac{\varphi(h)}{h} > 1 - \varepsilon - \frac{3}{h} \ge 1 - \frac{3}{2}\varepsilon$ (as $h \ge 6/\varepsilon$).
- **Lower bound on $P^-(h)$:** Put $\ell := P^-(h)$. If $h = \ell$ is prime, then $\ell = h \ge 6/\varepsilon > \frac{2}{3\varepsilon}$ immediately. If $h$ is composite, put $m := h/\ell \ge 2$. Since $m < h = \operatorname{ord}_q(p)$, $q \nmid (p^m - 1)$, so $q^{\nu_q(p)}$ divides
  $$\frac{p^h - 1}{p^m - 1} \;=\; \frac{(p^m)^\ell - 1}{p^m - 1} \;<\; \frac{(p^m)^\ell}{\frac{1}{2}p^m} \;=\; 2\, p^{h - \frac{h}{\ell}}$$
  (using $x - 1 \ge x/2$ for $x = p^m \ge 4$). Taking logs and using $\log 2 \le \log p$ yields
  $$(1 - \varepsilon)(h - 1) \;<\; h - \frac{h}{\ell} + 1 \implies \frac{h}{\ell} \;<\; \varepsilon h + 2 \implies \frac{1}{\ell} \;<\; \varepsilon + \frac{2}{h} \;\le\; \frac{4}{3}\varepsilon < \frac{3}{2}\varepsilon,$$
  whence $\ell > \frac{2}{3\varepsilon}$. This proves (10). $\square$

**Proof of Theorem 1.** Choose $H_0(\alpha, \varepsilon)$ large enough that for all $H \ge H_0(\alpha, \varepsilon)$: $H \ge 6$, $X = (2H)^\alpha \ge 3$, $H^{(1 - \alpha)/2} \ge \max(7,\; 6/\varepsilon)$, and $m_t(p) > H^{(1-\alpha)/2}\log(2H) > 6\log(3H)$ whenever $p \in \mathcal L_t^*(\varepsilon)$.

**(1) Exact static locking without odd-square hypothesis.** Take any $p \in \mathcal L_t^*(\varepsilon)$. Since $\Delta_t(p) < \varepsilon m_t(p) < \frac{1}{4} m_t(p)$ and $m_t(p) + g_t(p) = f_t(p, \phi_X(p)) + \Delta_t(p)$, we have $p \in \operatorname{dom}(\phi_X)$ and $f_t(p, q) > (1 - \varepsilon) m_t(p) > \frac{3}{4} m_t(p)$ for $q := \phi_X(p) \in V_X$ (an odd prime $\neq p$, by definition of $G_X$).

Because $p \ge 2$ and $\log p \le \alpha\log(2H)$, we have $e_p(t) = m_t(p)/\log p > \frac{1}{\alpha} H^{(1 - \alpha)/2} > 10$ (so $e_p(t) \ge 11$). Also $d_p(t) = e_p(t) + 1 \le \frac{L_t}{\log 2} + 1 < 3H$, so the lifting term satisfies
$$v_q(d_p(t))\log q \;\le\; \log d_p(t) \;<\; \log(3H) \;<\; \frac{1}{6} m_t(p).$$
Because $q$ is odd and $q \neq p$ (valid for $p = 2$ as well as odd $p$!), odd-prime LTE gives $f_t(p, q) = \mathbf{1}_{h > 1,\, h \mid d_p(t)}\nu_q(p)\log q + \mathbf{1}_{h \mid d_p(t)} v_q(d_p(t))\log q$. Since $f_t(p, q) > \frac{3}{4} m_t(p) > v_q(d_p(t))\log q$, necessarily $h > 1$, $h \mid d_p(t)$, and
$$\nu_q(p)\log q \;=\; f_t(p, q) - v_q(d_p(t))\log q \;>\; \left(\frac{3}{4} - \frac{1}{6}\right) m_t(p) \;=\; \frac{7}{12} e_p(t)\log p.$$
From $q^{\nu_q(p)} \mid (p^h - 1) < p^h$ we get $h > \frac{7}{12} e_p(t)$. If $h < d_p(t)$, then even allowing **even** quotient $d_p(t)/h \ge 2$ gives
$$h \;\le\; \frac{d_p(t)}{2} \;=\; \frac{e_p(t) + 1}{2} \;\le\; \frac{12}{22} e_p(t) \;=\; \frac{6}{11} e_p(t) \;<\; \frac{7}{12} e_p(t) \;<\; h,$$
a contradiction (as $e_p(t) \ge 11$ and $\frac{6}{11} = \frac{72}{132} < \frac{77}{132} = \frac{7}{12}$!). Therefore $d_p(t) = h$, i.e. $e_p(t) = h - 1$. Since $h \mid (q - 1)$, $\gcd(d_p(t), q) = 1$, so $v_q(d_p(t)) = 0$ and $\nu_q(p)\log q = f_t(p, q) > (1 - \varepsilon)(h - 1)\log p$, proving (3).

Now $h = e_p(t) + 1 > \frac{1}{\alpha} H^{(1 - \alpha)/2} > 6/\varepsilon$, so Lemma 1 (10) directly proves (4)! Because $\varepsilon < 1/4$, $P^-(h) > \frac{2}{3/4} = \frac{8}{3} > 2$, so $h$ is automatically odd and $e_p(t) = h - 1$ is automatically even. Finally, $(p \to q) \in E(G_X)$ gives $h\log X \ge h\log p > \nu_q(p)\log q > \sqrt{2q}\log X \implies h > \sqrt{2q}$, and since $q$ is odd and $h \mid (q - 1)$ is odd, $2h \mid (q - 1)$, so $q \ge 2h + 1 > \frac{2}{\alpha} H^{(1 - \alpha)/2}$, proving (5).

**(2) Zero-slowdown full-mass coverage.** On **every** date $0 \le t \le N - 1$ (no non-odd-square dates to discard!), every prime $p \in P_t \setminus \mathcal L_t^*(\varepsilon)$ satisfies either $p > X$ (mass $\eta_t(X) L_t$), or $p \le X$ with $m_t(p) \le H^{(1 - \alpha)/2}\log(2H)$ (total mass $\le \pi(X) H^{(1 - \alpha)/2}\log(2H) \ll_\alpha H^{(\alpha - 1)/2} L_t$), or $p \in P_t \cap V_X$ with $\Delta_t(p) \ge \varepsilon m_t(p)$ (total mass $\le \varepsilon^{-1}\sum_{p \in P_t \cap V_X}\Delta_t(p)$). Averaging over $0 \le t \le N - 1$, applying [cp310 Theorem 2 (13)](../cp310/STATIC_GRAPH_TWO_THIRDS.md) (which holds for **every** $N \ge 1$ with $\lfloor\log_2 \pi(X)\rfloor \ll \log H$), and inserting [cp310 Theorem 1 (8)](../cp310/STATIC_GRAPH_TWO_THIRDS.md) (which holds at **every** date with zero slowdown assumption!) proves (6).

Proposition 3 follows identically by applying Lemma 1 (10) to the locked primes of `cp316` Theorem 3 and `cp317` Theorem 3 (where $h > H^{1/3} > 6/\varepsilon$ for large $H$). $\square$

---

## 2. Proof of Theorem 2 (Conditional double-exponential growth and full-#410 lower bound)

**Proof of Theorem 2.** Fix $Q \ge 1$, $C_Q > 0$, and $\alpha \in (0, 2/3)$, and set $\varepsilon := \frac{1}{5 Q} \in (0, 1/4)$. Let $A_\alpha > 0$ be the constant in Theorem 1 (6).

**(1)** Choose $H_1(Q, \alpha) \ge H_0(\alpha, \varepsilon)$ sufficiently large that for all $H \ge H_1(Q, \alpha)$:
- $A_\alpha H^{\frac{\alpha - 1}{2}} < \frac{1}{4}$ and $A_\alpha \varepsilon^{-1} (\log H) H^{\frac{3}{2}\alpha - 1}\max_{2 \le d \le 6H}\tau(d) < \frac{1}{4}$;
- $3\alpha H^{-\frac{1 - \alpha}{2}} < \frac{1}{5 Q}$ and $2^{\frac{3}{5} H^{(1 - \alpha)/2}} > C_Q$.

Set $C_1(Q, \alpha) := 8 A_\alpha \varepsilon^{-1} = 40 Q A_\alpha$ and $c_1(Q, \alpha) := \frac{\varepsilon}{8 A_\alpha} = \frac{1}{40 Q A_\alpha}$. Suppose for contradiction that a band $H \le L_t < 2H$ ($0 \le t \le N$) with $H \ge H_1(Q, \alpha)$ and $N \ge C_1(Q, \alpha)\log H$ satisfies $\bar\eta((2H)^\alpha) < \frac{c_1(Q, \alpha)}{\log H}$. Then by Theorem 1 (6),
$$\frac{1}{N}\sum_{t=0}^{N-1} \frac{L_t - \sum_{p \in \mathcal L_t^*(\varepsilon)} m_t(p)}{L_t} \;<\; \frac{1}{4} + \frac{1}{8} + \frac{1}{8} + \frac{1}{4} \;=\; \frac{3}{4} \;<\; 1,$$
so $\mathcal L_t^*(\varepsilon) \neq \emptyset$ for some $0 \le t \le N - 1$. Picking any $p \in \mathcal L_t^*(\varepsilon)$ ($q = \phi_X(p)$, $h = \operatorname{ord}_q(p) > \frac{1}{\alpha} H^{(1-\alpha)/2} > H^{(1-\alpha)/2}$), we have $q^{\nu_q(p)} \mid (p^h - 1)$ and $q^{\nu_q(p)} > p^{(1 - \varepsilon)(h - 1)}$, hence
$$\operatorname{rad}\big(p(p^h - 1)\big) \;\le\; p q \cdot \frac{p^h - 1}{q^{\nu_q(p)}} \;<\; q\, p^{2 + \varepsilon h}.$$
Taking logs and dividing by $h\log p > H^{(1-\alpha)/2}\log(2H)$ yields
$$\frac{\log\operatorname{rad}(p(p^h - 1))}{\log(p^h)} \;<\; \varepsilon + \frac{\log q + 2\log p}{h\log p} \;\le\; \frac{1}{5 Q} + 3\alpha H^{-\frac{1 - \alpha}{2}} \;<\; \frac{2}{5 Q}.$$
Hence $C_Q \operatorname{rad}(p(p^h - 1))^Q < C_Q (p^h)^{2/5} < p^h$ (as $(p^h)^{3/5} \ge 2^{\frac{3}{5} H^{(1-\alpha)/2}} > C_Q$), contradicting the polynomial `abc` bound. This proves (7).

**(2)** Partition $\{t \ge 0\}$ into dyadic height bands $I_k = \{t : 2^k \le L_t < 2^{k+1}\}$ ($N_k := |I_k|$). By (7), every large band $k \ge k_1$ satisfying $\bar\eta_k((2^{k+1})^\alpha) < \frac{c_1(Q, \alpha)}{k\log 2}$ must have length $N_k < C_1(Q, \alpha) k\log 2$. Summing over $k \le K := \lfloor \log_2 L_T \rfloor$ gives
$$T \;=\; O_{n, Q, \alpha}(1) + \sum_{k=k_1}^{K} N_k \;\le\; O_{n, Q, \alpha}(1) + C_1(Q, \alpha)(\log 2)\frac{K(K + 1)}{2} \;\ll_{Q, \alpha}\; (\log L_T)^2,$$
whence $L_T \ge \exp(c_{Q, \alpha}\sqrt{T})$ for all large $T$.

**(3)** For any $T$ with $K := \lfloor \log_2 L_T \rfloor \ge k_1 := \lceil \log_2 H_1(Q, \alpha) \rceil$:
- Dates with $L_t < 2^{k_1}$ number $O_{n, Q, \alpha}(1)$.
- Short bands $k_1 \le k \le K$ with $N_k < C_1(Q, \alpha) k\log 2$ contain at most $\sum_{k=k_1}^{K} C_1(Q, \alpha) k\log 2 \ll_{Q, \alpha} (\log L_T)^2$ dates total.
- Every long band $k_1 \le k \le K$ with $N_k \ge C_1(Q, \alpha) k\log 2$ satisfies (7); since $L_t < 2^{k+1}$ on $I_k$, $\eta_t(L_t^\alpha) \ge \eta_t((2^{k+1})^\alpha)$, so
  $$\sum_{t \in I_k} \eta_t(L_t^\alpha) \;\ge\; \frac{c_1(Q, \alpha)}{k\log 2}\, N_k \;\ge\; \frac{c_1(Q, \alpha)}{\log(2 L_T)}\, N_k.$$

Summing over all long bands yields
$$\sum_{t=0}^{T-1} \eta_t(L_t^\alpha) \;\ge\; \frac{c_1(Q, \alpha)}{\log(2 L_T)}\Big(T - O_{n, Q, \alpha}\big((\log L_T)^2\big)\Big).$$
Dividing by $T$ and multiplying by $\log L_T$ along any subsequence with $(\log L_{T_j})^2 / T_j \to 0$ proves (8). $\square$

---

## 3. Exact controls and frontier status

All exact assertions in [verify_zero_slowdown_locking.py](../../experiments/cp321/verify_zero_slowdown_locking.py) exited `0` (see [OUTPUT.txt](../../experiments/cp321/OUTPUT.txt) and [RESULT.json](../../experiments/cp321/RESULT.json)):
- **Universal cyclotomic bound $\Phi_h(p) < 4 p^{\varphi(h)}$:** Verified $1/\phi(1/2) = 3.4627466 < 4$, the elementary series $\sum_{m \ge 1}\frac{1}{m(2^m - 1)} = 1.2420621 < \frac{4}{3} < \log 4 = 1.3862944$, and $\Phi_h(p)/p^{\varphi(h)} \le 2.0 < 4$ across all $h = 1..60$ and $p \in \{2, 3, 5, 7, 11\}$ (max `2.0` at $(h, p) = (59, 2)$).
- **Even-quotient elimination:** Verified $\frac{e+1}{2e} \le \frac{6}{11} < \frac{7}{12}$ for all integers $e \ge 11$, and verified $P^-(h) > \frac{2}{3\varepsilon}$ forces $h$ odd at $\varepsilon = 1/4$ ($h \ge 24$).
- **Theorem 2 `abc` arithmetic:** Verified exact rational margins $\frac{1}{5Q} + \frac{1}{5Q} = \frac{2}{5Q}$ and $1 - \frac{2}{5} = \frac{3}{5} > 0$, plus the $C_1 = 40 Q A_\alpha$, $c_1 = \frac{1}{40 Q A_\alpha}$ budget summing to $\frac{3}{4} < 1$.

### What changed, what remains open, and where to resume
- **What changed:** Removed both the odd-square assumption and the slow-band assumption ($M = N/H \to \infty$) from `cp310` Theorem 3 and Corollary 4A completely! Established zero-slowdown exact static exponent locking for arbitrary windows $N \gg \log H$ (with automatic cyclotomic order rigidity $P^-(h) > \frac{2}{3\varepsilon}$, $\frac{\varphi(h)}{h} > 1 - \frac{3}{2}\varepsilon$, forcing $h$ odd and $e_p(t)$ even automatically), and proved that under any fixed polynomial `abc` bound, $\bar\eta((2H)^\alpha) \ge c_1(Q, \alpha)/\log H$ on **every** band of length $N \ge C_1\log H$ (implying double-exponential growth $a_T \ge \exp(\exp(c\sqrt{T}))$ if $\bar\eta = o(1/\log H)$, and $\liminf \frac{\log L_{T_j}}{T_j}\sum_{t < T_j} \eta_t(L_t^\alpha) > 0$ along **every** counterexample to full Erdős #410!).
- **What remains open:** (1) Unconditional elimination of super-Wieferich locked cycles in $H_X$ / $H_Q^*$ without `abc`; (2) pushing mass/transfer bounds above $L^{2/3}$ without $G \to 0$ (for exponentially growing counterexamples $L_T \asymp T$ to full #410, where `cp320` kills bounded-exponent mass below $(L_t/(2\log^2 L_t))^{1/e_*(E)}$ and `cp321` locks below $L^{2/3}$); (3) bridging `cp317` (superlinear transfer/locking up to $(2H)^{\frac{3}{5}+\frac{3}{5}\gamma}$ on slow bands) and `cp318` (zero-exception transfer past $\sqrt{L\log L}$ near $U = \log L$) toward unconditional exponential growth and full Erdős #410.
- **Where to resume (`cp322+`):** With our zero-slowdown toolkit (`cp310` + `cp320` + `cp321`) and slow-band superlinear toolkit (`cp316` + `cp317` + `cp318` + `cp319`) now both sharply developed, two concrete attacks stand out: (a) test whether **two-step** zero-slowdown bounds (or `cp293 (2)` output cutoffs) can control unbounded-exponent mass $e_p > E$ below $L^{1/2}$ on exponentially growing counterexamples $L_T \asymp T$ without `abc` (combining with `cp320`!); and (b) test whether **pure-quadratic ($e = 2$) / bounded-exponent bands** above $\sqrt{H}$ can be attacked by combining `cp308/ANGLE.md`'s $\mathbb Z[\omega]$ signed factorization with `cp319`'s deficit bound!
