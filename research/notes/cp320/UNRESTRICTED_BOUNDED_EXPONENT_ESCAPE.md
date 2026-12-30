# Cp320. Unconditional bounded-exponent annihilation for completely unrestricted $\sigma$-orbits — including exponentially growing counterexamples to full Erdős #410

Gemini, solo solver (Phase 2, extending [cp312](../cp312/LOCALIZED_POTENTIALS_AND_DEFICITS.md) and [cp319](../cp319/UNCONDITIONAL_DEFICIT_ELIMINATION.md)). Unconditional paper proofs with exact Python controls in [verify_unrestricted_escape.py](../../experiments/cp320/verify_unrestricted_escape.py) (output in [OUTPUT.txt](../../experiments/cp320/OUTPUT.txt) and [RESULT.json](../../experiments/cp320/RESULT.json)).

---

## 0. Scope, motivation, and main theorems

In [cp319](../cp319/UNCONDITIONAL_DEFICIT_ELIMINATION.md), we eliminated the local deficit term $D_t^-(2P)$ unconditionally under the local exponent cap $e_p(t) \le E$ on $p < 2P$. Meanwhile, every transfer theorem in `cp304`–`cp318` required $G \to 0$ (hence sub-exponential growth $L_T / T \to 0$) and gave no information on **exponentially growing** counterexamples ($L_T \asymp T$, $G_t \not\to 0$) to full Erdős #410.

Here we remove **all** local exponent caps from `cp319` and obtain a completely unconditional structural theorem valid for **every unrestricted orbit of $\sigma$** — with **zero** exponent cap anywhere, **zero** deficit assumption, **zero** `abc`, and **zero** slowdown / $G \to 0$ assumption!

The key observation is twofold:
1. **Only bounded-exponent deficits enter the LHS of `cp312` Theorem 2:** Restricting the localized quadratic potential $f_2(x) = (\log(2P) - x)_+^2$ to the bounded-exponent subset $\mathcal S_t^{(E)}(P) := \{p \in P_t : P_0(E) \le p \le P,\; 1 \le e_p(t) \le E\}$ uses only $D_t^{-, (\le E)}(P^+)$ on the LHS (since high-exponent rows $e_p > E$ never subtract from $\sum_{p \in \mathcal S_t^{(E)}(P)} n_p$).
2. **Splitting $D_t^-(2P) = D_t^{-, (\le E)}(2P) + D_t^{-, (> E)}(2P)$ separates the two deficit scales:**
   - The bounded-exponent deficit $D_t^{-, (\le E)}(2P) \le C_1(E) P^{e_*(E)} G_{t+1}$ telescopes to $O_E(P^{e_*(E)} H)$ independently of $N$ by [cp319 Lemma 1](../cp319/UNCONDITIONAL_DEFICIT_ELIMINATION.md), **even when arbitrarily large exponents coexist below $2P$** (extra primes in $S_{t+1}$ only increase $G_{t+1}$).
   - The high-exponent deficit satisfies $D_t^{-, (> E)}(2P) \le \frac{2H}{\log P^-(a_t)}\mu_t^{(> E)}(2P) \le 3 H$, contributing at most $3 N H (\log(2P))^2$ (and $O(N H (\log(2P))^2 / \log(2M))$ on any band of length $N = M H$, $M \ge 4$). Compared against the cubic LHS $\sim |\mathcal T_2| \frac{\rho^3 H^3}{P^2 (\log P)^3}$, the factor $N H$ cancels and leaves a **shrinking** coefficient $\frac{P^2 (\log(2P))^5}{\rho^3 H^2} N = o(N)$ for **every** $P = o(H / (\log H)^{5/2})$ — **even if $\bar\mu^{(> E)}(2P) = 1$**!

For any orbit $a_t$ ($L_t = \log a_t$), integer $E \ge 2$, and real $P \ge 2$, define the bounded-exponent log-mass share
$$\mu_t^{(\le E)}(P) \;:=\; \frac{1}{L_t}\sum_{\substack{p^e \parallel a_t \\ p \le P,\; e \le E}} e\log p,$$
and recall the prime-cyclotomic exponent $e_*(E) := \max(\{e \in \{2, \dots, E\} : e + 1 \text{ is prime}\} \cup \{E/2\})$ from `cp319` ($e_*(2) = e_*(3) = 2$, $e_*(4) = e_*(5) = 4$, $e_*(6..9) = 6$).

### Theorem 1 (Unconditional bounded-exponent residence bound for *every* unrestricted $\sigma$-orbit)
*Let $H \le L_t \le 2H$ ($0 \le t \le N$, $N \ge 2$) be **any** height band of **any** unrestricted orbit of $\sigma$ (zero exponent, deficit, slowdown, or `abc` assumptions anywhere). Fix any integer $E \ge 2$, real $P \ge 2$, and $\rho \in (0, 1]$. For $H \ge H_0(E, \rho)$, putting $M := \max(1, N/H)$,*
$$\#\big\{0 \le t \le N : \mu_t^{(\le E)}(P) \ge \rho\big\} \;\ll_E\; 1 + \frac{P^{e_*(E)}\log(2P)}{\rho} + \frac{P^{e_*(E) + 2}(\log(2P))^5}{\rho^3 H^2} + \frac{P^2 (\log(2P))^5}{\rho^3 H^2 \log(2M)}\, N. \tag{1}$$
*(Here the $\frac{1}{\log(2M)}$ saving in the final term is valid for all $M \ge 1$, improving to $O(1/\log H)$ on power slow bands $N = H^{1 + \gamma}$.)*

### Theorem 2 (Global structural theorem on *every* counterexample to full Erdős #410 — no $G \to 0$ needed!)
*Let $n \ge 2$ be **any** fixed seed and let $a_t = \sigma^t(n)$ ($L_t = \log a_t$) be its unrestricted orbit. For **every** fixed integer $E \ge 2$ and $\rho \in (0, 1]$, as $T \to \infty$,*
$$\#\left\{0 \le t \le T : \mu_t^{(\le E)}\!\left(\left(\frac{L_t}{2(\log L_t)^2}\right)^{\frac{1}{e_*(E)}}\right) \ge \rho\right\} \;=\; O_E\!\left(\frac{L_T}{\rho\log L_T}\right) + o_{n, E, \rho}(T). \tag{2}$$
*Consequently:*
1. *(Every counterexample to full Erdős #410 — even with exponential growth!):* Along **every** subsequence $T_j \to \infty$ with $L_{T_j} = O(T_j)$ (in particular, along any counterexample to full Erdős #410, without assuming zero slope $L_T/T \to 0$ or $G_t \to 0$!), for **every** fixed $E \ge 2$,
   $$\lim_{j \to \infty} \frac{1}{T_j}\sum_{t=0}^{T_j - 1} \mu_t^{(\le E)}\!\left(\left(\frac{L_t}{2(\log L_t)^2}\right)^{\frac{1}{e_*(E)}}\right) \;=\; 0. \tag{3}$$
   *(For $E = 3$: bounded exponents $e_p \le 3$ below $\frac{\sqrt{L_t}}{\sqrt{2}\log L_t}$ MUST carry asymptotically zero mean mass along every counterexample to full Erdős #410!)*
2. *(Equivalently — sufficient condition for full Erdős #410):* If an orbit keeps positive lower asymptotic density of dates with bounded-exponent ($e_p \le E$) log share $\ge \rho > 0$ below $(L_t/(2(\log L_t)^2))^{1/e_*(E)}$ for **any** fixed $E \ge 2$, then $L_T / T \to \infty$ (in fact $L_T / T \gg \log L_T \to \infty$!).

### Corollary 3 (100% bounded-exponent annihilation on *every* unrestricted slow band $N = M H$)
*Let $H \le L_t \le 2H$ ($0 \le t \le N = M H$, $H \to \infty$, $M \to \infty$) be **any** slow band of **any** unrestricted orbit of $\sigma$. For **every** fixed integer $E \ge 2$, putting*
$$P \;=\; o\!\left(\min\!\left(\frac{H\sqrt{\log(2M)}}{(\log H)^{\frac{5}{2}}},\; \left(\frac{H M}{\log H}\right)^{\frac{1}{e_*(E)}},\; \left(\frac{H^3 M}{(\log H)^5}\right)^{\frac{1}{e_*(E) + 2}}\right)\right), \tag{4}$$
*we have $\frac{1}{N}\sum_{t=0}^{N-1} \mu_t^{(\le E)}(P) \to 0$ (100% bounded-exponent annihilation!). In particular, for **every** unrestricted orbit:*
- *on $N = H(\log H)^2$ (barely above exponential growth): $\frac{1}{N}\sum \mu_t^{(\le 3)}(\sqrt{H}) \to 0$;*
- *on $N = H^{1 + \gamma}$ ($0 < \gamma < 1$): $\frac{1}{N}\sum \mu_t^{(\le 3)}(H^{\frac{1}{2} + \frac{1}{2}\gamma - \varepsilon}) \to 0$ (and $\frac{1}{N}\sum \mu_t^{(\le E)}(H^{\min(1, \frac{1+\gamma}{e_*(E)}) - \varepsilon}) \to 0$ for every fixed $E \ge 2$);*
- *on $N = H^2$ ($\gamma = 1$): $\frac{1}{N}\sum \mu_t^{(\le 3)}\!\big(o(H / (\log H)^2)\big) \to 0$ — 100% of all $e_p \le 3$ mass below $H / (\log H)^2$ vanishes unconditionally!*

---

## 1. Proof of Theorem 1

### Lemma 1 (High-exponent deficit bound on arbitrary bands of length $N = M H$)
*Let $H \le L_t \le 2H$ ($0 \le t \le N$, $N \ge 2$) be any band of any unrestricted orbit of $\sigma$, and put $M := \max(1, N/H)$. For every integer $E \ge 2$ and real $P \ge 2$,*
$$\sum_{t=0}^{N-2} D_t^{-, (> E)}(2P) \;\le\; \frac{24\, N H}{\log(2M)}, \qquad \text{where } D_t^{-, (> E)}(2P) := \sum_{\substack{p^e \parallel a_t \\ p < 2P,\; e > E}} (e - n_p)_+. \tag{5}$$

**Proof.** At every date $t \in \{0, \dots, N - 2\}$, every prime $p \mid a_t$ satisfies $p \ge P^-(a_t) \ge 2$, so
$$D_t^{-, (> E)}(2P) \;\le\; \sum_{\substack{p^e \parallel a_t \\ p < 2P,\; e > E}} e \;\le\; \frac{1}{\log P^-(a_t)}\sum_{p^e \parallel a_t} e\log p \;=\; \frac{L_t}{\log P^-(a_t)} \;\le\; \frac{2H}{\log P^-(a_t)}. \tag{6}$$
If $M < 16$, then $\log(2M) < \log 32 < 3.5$, and (6) with $P^-(a_t) \ge 2$ gives $\sum_{t=0}^{N-2} D_t^{-, (> E)}(2P) \le \frac{2}{\log 2} N H < 3 N H < \frac{24 N H}{\log(2M)}$.

Assume now $M \ge 16$ and set $U_0 := M / \log(2M)$. Observe that for all $M \ge 16$, $M / \log(2M) \ge \sqrt{M} \ge 4$ (since $f(x) = \sqrt{x} - \log(2x)$ has $f(16) = 4 - 5\log 2 > 0.53 > 0$ and $f'(x) = \frac{1}{2\sqrt{x}} - \frac{1}{x} > 0$ for $x > 4$). Thus $\log U_0 \ge \frac{1}{2}\log M \ge \frac{1}{3}\log(2M)$ (as $M^3 \ge 4 M^2$ for $M \ge 4$).

Whenever $P^-(a_t) < U_0$, we have $G_t = \sum_{p \mid a_t} 1/p \ge 1/P^-(a_t) > 1/U_0$. Since $L_{t+1} - L_t \ge 2\log(3/2)\, G_t$ for all $0 \le t \le N - 2$, telescoping yields $\sum_{t=0}^{N-2} G_t \le \frac{L_{N-1} - L_0}{2\log(3/2)} < \frac{5}{4} H$, so at most $\frac{5}{4} U_0 H$ dates in $\{0, \dots, N - 2\}$ satisfy $P^-(a_t) < U_0$.
- On dates with $P^-(a_t) < U_0$: (6) gives $D_t^{-, (> E)}(2P) \le \frac{2H}{\log 2} < 3 H$, contributing at most $3 H \cdot \frac{5}{4} U_0 H = \frac{15}{4} U_0 H^2 = \frac{15}{4}\frac{N H}{\log(2M)}$.
- On dates with $P^-(a_t) \ge U_0$: (6) gives $D_t^{-, (> E)}(2P) \le \frac{2H}{\log U_0} \le \frac{6H}{\log(2M)}$, contributing at most $\frac{6 N H}{\log(2M)}$.

Summing the two cases gives $\le (\frac{15}{4} + 6)\frac{N H}{\log(2M)} < \frac{10 N H}{\log(2M)} < \frac{24 N H}{\log(2M)}$, proving (5). $\square$

**Proof of Theorem 1.** Fix $E \ge 2$, $P \ge 2$, $L_0 := \log(2P)$, $P_0(E) := \max(E + 3, \lceil 3(1.11)^E \rceil)$, $C_E := 4 E^3$, and $f_2(x) := (L_0 - x)_+^2$.

1. **Unconditional localized quadratic inequality with separated LHS deficit:** By [cp312 Lemma 1 (4)](../cp312/LOCALIZED_POTENTIALS_AND_DEFICITS.md) summed over $0 \le t \le N - 2$ (as in `cp312 (12)`),
   $$\sum_{t=0}^{N-2}\sum_{p < 2P}\sum_{p \to q} R_{f_2}(\log p, \log q) \;\le\; 5 H L_0^2 + L_0^2\sum_{t=0}^{N-2} D_t^-(2P). \tag{7}$$
   At each fixed date $t \in \{0, \dots, N - 2\}$, define $\mathcal S_t^{(E)}(P) := \{p \in P_t : P_0(E) \le p \le P,\; 1 \le e_p(t) \le E\}$, $K_t^{(E)} := \sum_{p \in \mathcal S_t^{(E)}(P)} e_p(t)$, and $D_t^{-, (\le E)}(P^+) := \sum_{p \in P_t,\, p \le P,\, e_p(t) \le E} (e_p(t) - n_p(t))_+ \le D_t^{-, (\le E)}(2P)$. Because the total number of outgoing copies leaving $\mathcal S_t^{(E)}(P)$ is
   $$\sum_{p \in \mathcal S_t^{(E)}(P)} n_p(t) \;=\; \sum_{p \in \mathcal S_t^{(E)}(P)}\big(e_p(t) - (e_p(t) - n_p(t))\big) \;\ge\; K_t^{(E)} - D_t^{-, (\le E)}(P^+),$$
   and `cp312`'s short-copy bound ($\le C_E u P$ edges leaving $\mathcal S_t^{(E)}(P)$ with $|\log q - \log p| \le u < 1/10$) depends **only** on rows in $\mathcal S_t^{(E)}(P)$ (zero assumptions on rows with $e_p > E$ or $p > P$), whenever $K_t^{(E)} > D_t^{-, (\le E)}(P^+)$ setting $u := (K_t^{(E)} - D_t^{-, (\le E)}(P^+))/(2 C_E P) \in (0, 1/10)$ yields
   $$\sum_{p < 2P}\sum_{p \to q} R_{f_2}(\log p, \log q) \;\ge\; \sum_{p \in \mathcal S_t^{(E)}(P)}\sum_{p \to q} R_{f_2}(\log p, \log q) \;\ge\; \frac{\big(K_t^{(E)} - D_t^{-, (\le E)}(P^+)\big)_+^3}{8 C_E^2 P^2}. \tag{8}$$

2. **Splitting $D_t^-(2P)$ on the RHS:** Write $D_t^-(2P) = D_t^{-, (\le E)}(2P) + D_t^{-, (> E)}(2P)$.
   - For $D_t^{-, (\le E)}(2P) := \sum_{p^e \parallel a_t,\, p < 2P,\, e \le E} (e - n_p)_+$: the proof of [cp319 Lemma 1 (9)](../cp319/UNCONDITIONAL_DEFICIT_ELIMINATION.md) considers **only** rows with $p < 2P$ and $e \le E$ (any additional rows with $e > E$ or $p \ge 2P$ can only enlarge $S_{t+1}$ and $G_{t+1}$!), giving unconditionally for every unrestricted integer $a_t$:
     $$D_t^{-, (\le E)}(2P) \;\le\; C_1(E)\, P^{e_*(E)}\, G_{t+1}, \qquad \sum_{t=0}^{N-2} D_t^{-, (\le E)}(2P) \;\le\; \frac{5}{4} C_1(E)\, P^{e_*(E)}\, H. \tag{9}$$
   - For $D_t^{-, (> E)}(2P)$: Lemma 1 (5) gives $\sum_{t=0}^{N-2} D_t^{-, (> E)}(2P) \le \frac{24 N H}{\log(2M)}$.

   Combining (7), (8), (9), and (5) yields the completely unconditional cubic bound
   $$\sum_{t=0}^{N-2}\frac{\big(K_t^{(E)} - D_t^{-, (\le E)}(P^+)\big)_+^3}{8 C_E^2 P^2} \;\le\; \left(5 + \frac{5}{4} C_1(E) P^{e_*(E)} + \frac{24 N}{\log(2M)}\right) H L_0^2. \tag{10}$$

3. **Counting dates with $\mu_t^{(\le E)}(P) \ge \rho$:** For $H \ge H_0(E, \rho)$, primes $p < P_0(E)$ with $e_p \le E$ carry total log mass $O_E(1) \le \frac{1}{2}\rho H$. Hence every date $t \in \mathcal T := \{0 \le t \le N - 2 : \mu_t^{(\le E)}(P) \ge \rho\}$ satisfies $K_t^{(E)} \ge \frac{\rho H}{2\log P}$ (with $P \ge P_0(E) \ge 5$). Split $\mathcal T = \mathcal T_1 \sqcup \mathcal T_2$, where $\mathcal T_1 := \{t \in \mathcal T : D_t^{-, (\le E)}(P^+) \ge \frac{1}{2} K_t^{(E)}\}$.
   - On $\mathcal T_1$: $D_t^{-, (\le E)}(2P) \ge D_t^{-, (\le E)}(P^+) \ge \frac{\rho H}{4\log P}$, so (9) gives $|\mathcal T_1| \le \frac{5 C_1(E) P^{e_*(E)} \log P}{\rho}$.
   - On $\mathcal T_2$: $K_t^{(E)} - D_t^{-, (\le E)}(P^+) > \frac{\rho H}{4\log P}$, so (10) gives
     $$|\mathcal T_2|\cdot\frac{(\rho H / (4\log P))^3}{8 C_E^2 P^2} \;\le\; \left(5 + \frac{5}{4} C_1(E) P^{e_*(E)} + \frac{24 N}{\log(2M)}\right) H L_0^2,$$
     whence
     $$|\mathcal T_2| \;\ll_E\; \frac{P^{e_*(E) + 2}(\log(2P))^5}{\rho^3 H^2} + \frac{P^2(\log(2P))^5}{\rho^3 H^2 \log(2M)}\, N.$$
   Adding $2$ for $t \in \{N - 1, N\}$ proves (1). $\square$

---

## 2. Proof of Theorem 2 and Corollary 3

**Proof of Theorem 2.** Fix $n \ge 2$, integer $E \ge 2$, and $\rho \in (0, 1]$. Since $\sigma(m) \ge m + 1$ for $m \ge 2$, $L_t = \log a_t$ is strictly increasing and $L_t \to \infty$ as $t \to \infty$. Partition $\{t \ge 0 : L_t \ge H_0(E, \rho)\}$ into dyadic height bands $I_k := \{t \ge 0 : 2^k \le L_t < 2^{k+1}\}$ ($k \ge k_0$, $H_k := 2^k$, $N_k := |I_k|$). Note $I_k$ is a contiguous interval of integers, and for $K := \lfloor \log_2 L_T \rfloor$ we have $\sum_{k=k_0}^{K} N_k \le T + 1$.

For each band $k \ge k_0$ ($H_k \ge \max(H_0(E, \rho), e^4)$), set $P_k := (H_k / (\log H_k)^2)^{1/e_*(E)}$. Because $x/(\log x)^2$ increases for $x > e^2$, every $t \in I_k$ satisfies $L_t \in [H_k, 2 H_k)$ and
$$\left(\frac{L_t}{2(\log L_t)^2}\right)^{\frac{1}{e_*(E)}} \;\le\; \left(\frac{H_k}{(\log H_k)^2}\right)^{\frac{1}{e_*(E)}} \;=\; P_k,$$
hence $\mu_t^{(\le E)}\!\big((L_t/(2(\log L_t)^2))^{1/e_*(E)}\big) \le \mu_t^{(\le E)}(P_k)$. For any band with $N_k \ge 2$, Theorem 1 (1) (at $P = P_k$, dropping $\log(2M) \ge \log 2$) yields
$$\#\big\{t \in I_k : \mu_t^{(\le E)}(P_k) \ge \rho\big\} \;\ll_E\; 1 + \frac{H_k}{\rho\log H_k} + \frac{(\log H_k)^5}{\rho^3 H_k^{2 - \frac{2}{e_*(E)}}}\, N_k$$
(which also holds trivially when $N_k \le 1$, since $1$ is already on the RHS!). Here $e_*(E) \ge 2$ implies $2 - \frac{2}{e_*(E)} \ge 1$, so $\frac{(\log H_k)^5}{\rho^3 H_k^{2 - 2/e_*(E)}} \le \frac{(\log 2^k)^5}{\rho^3 2^k} \to 0$ as $k \to \infty$.

Fix any $\varepsilon > 0$ and pick $k_1 = k_1(E, \rho, \varepsilon) \ge k_0$ so that the coefficient of $N_k$ is $< \varepsilon$ for all $k \ge k_1$. Summing over $k_0 \le k \le K$:
- dates with $L_t < 2^{k_1}$ number at most $T_1(n, E, \rho, \varepsilon) = O_{n, E, \rho, \varepsilon}(1)$ (since $L_t \to \infty$);
- $\sum_{k=k_0}^{K} \big(1 + \frac{2^k}{\rho k}\big) \ll \frac{2^K}{\rho K} \ll \frac{L_T}{\rho\log L_T}$;
- $\sum_{k=k_1}^{K} \varepsilon N_k \le \varepsilon(T + 1)$.

Since $\varepsilon > 0$ is arbitrary, this proves (2).

For part (1): if $L_{T_j} \le C T_j$, then $\frac{1}{T_j} O_E(L_{T_j}/(\rho\log L_{T_j})) \le \frac{O_{E, C}(1)}{\rho\log L_{T_j}} \to 0$, so the density of dates in $[0, T_j]$ with $\mu_t^{(\le E)}(\dots) \ge \rho$ tends to $0$ for every $\rho > 0$; since $\mu_t^{(\le E)} \in [0, 1]$, (3) follows. Part (2) is immediate from (2): positive lower density $\alpha_0$ gives $\alpha_0 T \le O_E(L_T/(\rho\log L_T)) + o(T)$, whence $L_T/T \gg_{E, \rho, \alpha_0} \log L_T \to \infty$.

**Proof of Corollary 3.** Divide (1) by $N = M H$: under (4), every term on the RHS of (1) divided by $N$ is $o(1)$ for every fixed $\rho > 0$; since $\mu_t^{(\le E)}(P) \in [0, 1]$, sending $\rho \to 0$ yields $\frac{1}{N}\sum_{t=0}^{N-1} \mu_t^{(\le E)}(P) \to 0$. $\square$

---

## 3. Exact controls and frontier status

All assertions in [verify_unrestricted_escape.py](../../experiments/cp320/verify_unrestricted_escape.py) exited `0` (see [OUTPUT.txt](../../experiments/cp320/OUTPUT.txt) and [RESULT.json](../../experiments/cp320/RESULT.json)):
- **Mixed-exponent explicit verification of (8)–(10):** Constructed mixed-exponent seeds combining bounded-exponent rows ($e_p \in \{2, 4\}$) and huge-exponent rows ($e_p \in \{50, 100\}$) below $2P$ and verified exact validity of the separated-LHS inequality (8), the $G_{t+1}$-bound (9) on $D_t^{-, (\le E)}(2P)$ in the presence of large exponents, and the Lemma 1 high-exponent bound (5).
- **Lemma 1 threshold verification:** Verified $M/\log(2M) \ge \sqrt{M}$ and $\log(M/\log(2M)) \ge \frac{1}{3}\log(2M)$ across $M \in [16, 10^{12}]$, and verified monotonicity of $x/(\log x)^2$ for $x > e^2$.
- **Exact rational exponents:** Verified $2 - 2/e_*(E) \ge 1$ for all $E = 2..20$, and verified Corollary 3 slow-band exponents across $\gamma \in (0, 1]$ and $E \in \{2, 3, 4, 5, 6\}$.

### What changed, what remains open, and where to resume
- **What changed:** Removed the local exponent cap from `cp319` completely, proving a 100% unconditional theorem for **every unrestricted orbit of $\sigma$** — including exponentially growing counterexamples to full Erdős #410 ($L_T \asymp T$, where $G_t \not\to 0$ and all prior `cp304`–`cp318` transfer theorems are vacuous!): for every fixed $E \ge 2$, bounded-exponent mass below $(L_t/(2(\log L_t)^2))^{1/e_*(E)}$ MUST have vanishing mean along every counterexample to full Erdős #410, and on every unrestricted slow band $N = M H$ 100% of bounded-exponent mass vanishes up to (4) (reaching $o(H/(\log H)^2)$ for $E \le 3$ at $N = H^2$).
- **What remains open:** (1) Unconditional exponential growth ($\liminf L_T/T > 0$) and full Erdős #410; (2) controlling unbounded-exponent mass $e_p(t) \to \infty$ below $\sqrt{L_t}/\log L_t$ when $L_T \asymp T$ (where `cp305`–`cp318` do not apply), and controlling superlinear mass above $H^{\max(\frac{1}{2}+\frac{1}{2}\gamma,\, \frac{3}{5}+\frac{3}{5}\gamma)}$ on slow bands; (3) unconditional elimination of super-Wieferich locked cycles in $H_Q^*$ (`cp316`–`cp317`) without `abc`; and (4) breaking the $P^2\log P$ positive-real barrier on pure-quadratic bands above $\sqrt{H}$.
- **Where to resume (`cp321+`):** Notice the striking **complementarity** we now have on exponentially growing counterexamples ($L_T \asymp T$) vs zero-slope slow bands ($L_T / T \to 0$):
  - On any $L_T \asymp T$ counterexample to full #410, `cp320` kills ALL bounded-exponent mass below $(L_t/(2\log^2 L_t))^{1/e_*(E)}$! Can we ALSO attack **large exponents** ($e_p > E$) below $L_t^{1/2}$ WITHOUT $G \to 0$ (e.g. using `cp293 (2)` output-cutoff bounds, or `cp310` Theorem 1's universal zero-slowdown $F^{\text{out}}(L^\alpha, L^\alpha)/L \ll L^{\frac{3}{2}\alpha - 1 + o(1)}$ for $\alpha < 2/3$!!)?!
  - **CRITICAL LEAD FOR `cp321`:** Look at `cp310` Theorem 1! `cp310` Theorem 1 ALSO requires **ZERO $G \to 0$**!! On an exponentially growing counterexample $L_T \asymp T$, `cp310` Theorem 1 STILL gives $F_t^{\text{out}}(L_t^\alpha, L_t^\alpha) / L_t \ll L_t^{\frac{3}{2}\alpha - 1 + o(1)}$ at **EVERY SINGLE DATE** for ALL $\alpha < 2/3$ — AND `cp310` Theorem 2 (Heavy-Light) ONLY needs $N \gg \log H$ (TRUE even for $N \asymp H$!!)! Combining `cp310` + `cp320` on $L_T \asymp T$ counterexamples is wide open!
