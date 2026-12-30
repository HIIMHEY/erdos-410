# Cp319. Unconditional elimination of local deficits via $G_{t+1}$-telescoping: $o(H)$ residence below $(H/\log^2 H)^{1/e_*(E)}$ and 100% escape up to $H^{\frac{1}{2}+\frac{1}{2}\gamma}$ for local bounded exponents

Gemini, solo solver (Phase 2, extending [cp307](../cp307/FIFTH_ROOT_SPACING.md) and [cp312](../cp312/LOCALIZED_POTENTIALS_AND_DEFICITS.md)). Unconditional paper proofs with exact Python controls and sharpness negative control in [verify_deficit_telescoping.py](../../experiments/cp319/verify_deficit_telescoping.py) (output in [OUTPUT.txt](../../experiments/cp319/OUTPUT.txt) and [RESULT.json](../../experiments/cp319/RESULT.json)).

---

## 0. Scope, motivation, and main theorems

In [cp307](../cp307/FIFTH_ROOT_SPACING.md) and [cp312](../cp312/LOCALIZED_POTENTIALS_AND_DEFICITS.md), convex-potential residence bounds for bounded exponents $e_p(t) \le E$ required eliminating the local deficit term $D_t^-(2P) = \sum_{p^e \parallel a_t,\, p < 2P} (e - n_p)_+$ (where $n_p = \Omega(U_{e+1}(p))$). Indeed, `cp312`'s negative control `AB[1]/BA[1]` (and the width-2 pure-quadratic real-weight 2-cycle $p_1(1), p_2(3) \leftrightarrow q_1(2), q_2(2)$) showed that real-weight convexity alone cannot remove $D_t^-(2P)$.

Here we eliminate $D_t^-(2P)$ **unconditionally** by charging every deficient row directly to the **next-date reciprocal sum** $G_{t+1} = \sum_{q \mid a_{t+1}} 1/q$, whose sum over **any** band $H \le L_t \le 2H$ of **any** length $N$ telescopes independently of $N$:
$$\sum_{t=0}^{N-2} G_{t+1} \;\le\; \frac{H}{2\log(3/2)} \;<\; \frac{5}{4} H. \tag{1}$$
For any deficient row $p^e \parallel a_t$ ($p < 2P$, $2 \le e \le E$, $1 \le n_p \le e - 1$), letting $q := P^-(U_{e+1}(p)) \in S_{t+1}$:
- if $n_p = 1$ ($U_{e+1}(p) = q$ is **prime** — which can occur **only when $e + 1$ is prime**, since composite $e + 1 = ab$ factors $U_{ab}(p) = U_a(p) U_b(p^a)$!), strict monotonicity of $p \mapsto U_{e+1}(p)$ gives distinct $q < 2(2P)^e$ for distinct $p$, costing $\le 2(e - 1)(2P)^e G_{t+1}$;
- if $2 \le n_p \le e - 1$, then $q \le \sqrt{2}(2P)^{e/2}$, and monicity of $U_{e+1}(x) \bmod q$ limits the number of primes $p < 2P$ hitting $q$ to $\le e(2P/q + 1)$, costing only $O_E(P^{e/2} G_{t+1})$.

Defining the **prime-cyclotomic exponent**
$$e_*(E) \;:=\; \max\Big(\{e \in \{2, \dots, E\} : e + 1 \text{ is prime}\} \cup \big\{\tfrac{E}{2}\big\}\Big) \tag{2}$$
(so $e_*(2) = e_*(3) = 2$, $e_*(4) = e_*(5) = 4$, $e_*(6) = e_*(7) = e_*(8) = e_*(9) = 6$), we obtain $D_t^-(2P) \ll_E P^{e_*(E)} G_{t+1}$ at every date (and explicitly $D_t^-(2P) \le 6 P^2 G_{t+1}$ for $E = 2$). Plugging $\sum_{t=0}^{N-2} D_t^-(2P) \ll_E P^{e_*(E)} H$ directly into [cp312 Theorem 2 (9)](../cp312/LOCALIZED_POTENTIALS_AND_DEFICITS.md) yields unconditional residence bounds with **zero deficit assumptions ($n_p \ge e$ completely removed)**, **zero assumptions on primes $p \ge 2P$**, and **zero slowdown / $G \to 0$ assumptions**:

### Theorem 1 (Unconditional local-deficit elimination and residence bound without $n_p \ge e$)
*Let $H \le L_t \le 2H$ ($0 \le t \le N$, $N \ge 2$) be **any** band of **any** orbit of $\sigma$. Fix an integer $E \ge 2$ and real $P \ge 2$, and assume **only** that on dates $0 \le t \le N - 2$, every prime $p \mid a_t$ with $p < 2P$ satisfies $e_p(t) \le E$ (with completely arbitrary exponents and primes on $p \ge 2P$, and **no** assumption on $n_p$ or slowdown). Then:*
1. *(Global deficit sum, independent of $N$):* With $e_*(E)$ from (2) and $C_1(E) := 2 E^2 2^{e_*(E)} + 3 E^3 2^{E/2}$ (and $C_1(2) = 6$ for $E = 2$),
   $$D_t^-(2P) \;\le\; C_1(E)\, P^{e_*(E)} G_{t+1} \qquad (0 \le t \le N - 2), \qquad \sum_{t=0}^{N-2} D_t^-(2P) \;\le\; \frac{5}{4} C_1(E)\, P^{e_*(E)} H. \tag{3}$$
2. *(Unconditional cubic density bound):* With $K_t^{(E)} := \sum_{p^e \parallel a_t,\, P_0(E) \le p \le P,\, e \le E} e$ and $C_E = 4 E^3$ from `cp312`,
   $$\sum_{t=0}^{N-2}\frac{\big(K_t^{(E)} - D_t^-(P)\big)_+^3}{8 C_E^2 P^2} \;\le\; \left(5 + \frac{5}{4} C_1(E)\, P^{e_*(E)}\right) H (\log(2P))^2. \tag{4}$$
3. *(Unconditional residence date count):* For every $\rho \in (0, 1]$ and $H \ge H_0(E, \rho)$, the number of dates $0 \le t \le N$ on which primes $p \le P$ carry log share $\ge \rho$ satisfies
   $$\#\big\{0 \le t \le N : \mu_t(P) \ge \rho\big\} \;\ll_E\; 1 + \frac{P^{e_*(E)}\log(2P)}{\rho} + \frac{P^{e_*(E) + 2}(\log(2P))^5}{\rho^3 H^2}. \tag{5}$$

### Corollary 2 (Super-exponential $o(H)$ escape below $(H/\log^2 H)^{1/e_*(E)}$ and global prefix Erdős #410)
*Fix $E \ge 2$ and $\rho \in (0, 1]$.*
1. *(Zero-slowdown $o(H)$ residence):* On any band $H \le L_t \le 2H$ ($H \ge H_0(E, \rho)$) where primes $p < 2 P_H$ satisfy $e_p(t) \le E$ for $P_H := \big(H / (\log H)^2\big)^{1/e_*(E)}$ (e.g. $P_H = \sqrt{H}/\log H$ for $E \in \{2, 3\}$, $P_H = H^{1/4}/\sqrt{\log H}$ for $E \in \{4, 5\}$, $P_H = H^{1/6}/(\log H)^{1/3}$ for $E \in \{6, 7, 8, 9\}$),
   $$\#\big\{0 \le t \le N : \mu_t(P_H) \ge \rho\big\} \;\ll_E\; \frac{H}{\rho\log H} \;=\; o(H). \tag{6}$$
2. *(Global prefix super-exponential growth):* If an orbit satisfies the purely local exponent cap $e_p(t) \le E$ on all primes $p < 2\big(2 L_t / (\log(2 L_t))^2\big)^{1/e_*(E)}$ for all $t \ge T_0$, then for every $T \ge T_0$,
   $$\#\Big\{T_0 \le t \le T : \mu_t\!\Big(\big(L_t / (2(\log L_t)^2)\big)^{1/e_*(E)}\Big) \ge \rho\Big\} \;\ll_{E, T_0}\; \frac{L_T}{\rho\log L_T}. \tag{7}$$
   In particular, if such dates have positive lower asymptotic density, then $L_T / T \gg \log L_T \to \infty$ (unconditional full Erdős #410 for that orbit!).

### Corollary 3 (100% escape on slow bands $N = M H$ up to $\sqrt{H M/\log H}$ for $E \in \{2, 3\}$, beating `cp305`'s 50% barrier)
*Let $H \le L_t \le 2H$ ($0 \le t \le N = M H$, $H \to \infty$, $M \to \infty$) be any slow band where primes $p < 2P$ satisfy $e_p(t) \le 3$ (e.g. pure quadratic $e_p = 2$, arbitrary above $2P$, zero deficit assumption). For every sequence $P = P(H, M)$ satisfying*
$$P \;=\; o\!\left(\min\!\left(\sqrt{\frac{H M}{\log H}},\; \frac{H^{\frac{3}{4}} M^{\frac{1}{4}}}{(\log H)^{\frac{5}{4}}}\right)\right), \tag{8}$$
*the mean mass share below $P$ vanishes: $\frac{1}{N}\sum_{t=0}^{N-1} \mu_t(P) \to 0$ (100% escape!). In particular, across the entire slowdown range $M \in [(\log H)^{1 + \delta}, H]$ ($N = H^{1 + \gamma}$, $0 < \gamma \le 1$), **100% of the mass** escapes above $H^{\frac{1}{2} + \frac{1}{2}\gamma - \varepsilon}$ (reaching $H^{1 - \varepsilon}$ at $N = H^2$, and $\sqrt{H}$ already at $N = H(\log H)^2$), strictly strengthening `cp305`'s $\bar\mu \le \frac{1}{2}$ barrier without Fourier or sieve machinery.*

### Proposition 4 (Alternative $e^{-2x}$ potential for $E = 2$ and sharpness negative control)
1. *For $E = 2$ (local $e_p(t) \le 2$ on $p < 2Y$), the localized exponential potential $f_{\text{exp}}(x) := (e^{-2x} - e^{-2L_0} + 2 e^{-2L_0}(x - L_0))_+$ ($L_0 = \log(2Y)$) combines $h_{f_{\text{exp}}}(\log p) \le 4(\log p)/(p^2 + p + 1)$ with the exact quadratic spacing $|p - q| \ge \sqrt{q} - 1$ for every $q \mid (p^2 + p + 1)$ to give the independent $\rho^{-1}$ bound $\#\{0 \le t \le N : \mu_t(Y) \ge \rho\} \ll 1 + Y^3(\log(2Y))^2/\rho$ (strictly sharper than (5) whenever $Y > H^2$ or $\rho$ is very small).*
2. *(Sharpness negative control):* Scaling $K = \lfloor H/(8\log P)\rfloor$ parallel copies of the width-2 pure-quadratic positive-real 2-cycle $p_1(1), p_2(3) \leftrightarrow q_1(2), q_2(2)$ to $p_1 \sim P$ produces $G_{t+1} \asymp H/(P^2\log P)$ and height doubling in $\asymp P^2\log P$ steps, confirming that the $P^2\log P$ term in (5) is sharp up to constants for positive-real dynamics!

---

## 1. Proof of Theorem 1 and Corollaries 2–3

### Lemma 1 (Universal $G_{t+1}$-bound on $D_t^-(2P)$)
*For every integer $a \ge 2$ with $b = \sigma(a)$, $S = \{q : q \mid b\}$, $G = \sum_{q \in S} 1/q$, every integer $E \ge 2$, and every real $P \ge 2$, if every prime $p \mid a$ with $p < 2P$ satisfies $e_p \le E$, then*
$$D^-(2P) := \sum_{\substack{p^e \parallel a \\ p < 2P}} (e - n_p)_+ \;\le\; \Big(2 E^2 (2P)^{e_*(E)} + 3 E^3 (2P)^{\frac{E}{2}}\Big)\, G. \tag{9}$$
*For $E = 2$, $D^-(2P) \le 6 P^2 G$.*

**Proof.** Any row $p^e \parallel a$ with $e = 1$ has $U_2(p) = p + 1 \ge 3$, so $n_p = \Omega(p + 1) \ge 1 = e$ and $(e - n_p)_+ = 0$. Thus every nonzero term in $D^-(2P)$ has $2 \le e \le E$ and $1 \le n_p \le e - 1$. Fix such a row $p^e \parallel a$ ($p < 2P$) and put $q := P^-(U_{e+1}(p))$. Because $U_{e+1}(p) \mid b$, we have $q \in S$. Also $q^{n_p} \le U_{e+1}(p) = \frac{p^{e+1} - 1}{p - 1} < 2 p^e < 2(2P)^e$. Split into two cases:

- **Case 1 ($n_p = 1$, i.e. $U_{e+1}(p) = q$ is prime):** If $e + 1$ is composite, say $e + 1 = a b$ with $a, b \ge 2$, then $U_{e+1}(p) = U_a(p)\cdot U_b(p^a)$ is a product of two integers $\ge 3$, so $n_p \ge 2$, contradiction. Hence $e + 1$ MUST be prime, so $e \le e_*(E)$. For each fixed $e \le e_*(E)$, the polynomial $p \mapsto U_{e+1}(p) = 1 + p + \dots + p^e$ is strictly increasing on $p \ge 2$, so distinct primes $p < 2P$ produce distinct primes $q = U_{e+1}(p) \in S$ with $q < 2(2P)^e \le 2(2P)^{e_*(E)}$. Each such row contributes $e - 1 < E$, so summing over $e \in \{2, \dots, E\}$ with $e + 1$ prime yields at most
  $$\sum_{\substack{2 \le e \le E \\ e + 1 \text{ prime}}} (e - 1)\cdot 2(2P)^e \sum_{\substack{q \in S \\ q < 2(2P)^e}} \frac{1}{q} \;\le\; 2 E^2 (2P)^{e_*(E)} G.$$
  (For $E = 2$: only $e = 2$ occurs, $e - 1 = 1$, and $p < 2P \implies p^2 + p + 1 < 4P^2 + 2P + 1 \le 6 P^2$ for all $P \ge 2$, giving $D^-(2P) \le 6 P^2 G$.)

- **Case 2 ($2 \le n_p \le e - 1$, occurring only for $e \ge 3$):** Here $q = P^-(U_{e+1}(p)) \in S$ satisfies $q \le (2(2P)^e)^{1/2} = \sqrt{2}(2P)^{e/2}$. Fix $e \in \{3, \dots, E\}$ and $q \in S$ with $q \le \sqrt{2}(2P)^{e/2}$. Since $U_{e+1}(x) = 1 + x + \dots + x^e \in \mathbb F_q[x]$ is monic of degree $e$, it has at most $e$ roots modulo $q$. In $[1, 2P)$, each residue class mod $q$ contains at most $\lceil 2P/q\rceil \le 2P/q + 1$ integers, so at most $e(2P/q + 1)$ primes $p < 2P$ satisfy $q \mid U_{e+1}(p)$. Each contributes $e - n_p \le e - 2 < E$. Summing over $q \in S$ with $q \le \sqrt{2}(2P)^{e/2}$ and $3 \le e \le E$ gives at most
  $$\sum_{e=3}^{E} e(e - 2)\sum_{\substack{q \in S \\ q \le \sqrt{2}(2P)^{e/2}}}\left(\frac{2P}{q} + 1\right) \;\le\; \sum_{e=3}^{E} e^2\Big(2P + \sqrt{2}(2P)^{\frac{e}{2}}\Big) G \;\le\; 3 E^3 (2P)^{\frac{E}{2}} G$$
  (using $2P \le (2P)^{e/2}$ for $e \ge 3$ and $1 + \sqrt{2} < 3$).

Adding Cases 1 and 2 proves (9). $\square$

**Proof of Theorem 1.**
**(1)** For every integer $b \ge 2$, $\frac{\sigma(b)}{b} = \prod_{q^v \parallel b} \frac{1 - q^{-(v+1)}}{1 - q^{-1}} \ge \prod_{q \mid b} (1 + 1/q)$. Since $\log(1 + x)/x$ decreases on $(0, 1/2]$, $\log(1 + 1/q) \ge 2\log(3/2)/q$ for every prime $q \ge 2$, giving $\log(\sigma(b)/b) \ge 2\log(3/2) G$. Applying this at $b = a_{t+1}$ for $0 \le t \le N - 2$ and telescoping gives
$$\sum_{t=0}^{N-2} G_{t+1} \;\le\; \frac{L_N - L_1}{2\log(3/2)} \;\le\; \frac{H}{2\log(3/2)} \;<\; \frac{5}{4} H.$$
Combining with Lemma 1 (9) proves (3).

**(2)** Applying [cp312 Theorem 2 (9)](../cp312/LOCALIZED_POTENTIALS_AND_DEFICITS.md) to the sub-band $0 \le t \le N - 2$ and substituting (3) proves (4).

**(3)** For $H \ge H_0(E, \rho)$, primes $p < P_0(E)$ with $e_p \le E$ carry total log mass $O_E(1) \le \frac{1}{2}\rho H$. Let $\mathcal T \subseteq \{0, \dots, N - 2\}$ be the dates with $\mu_t(P) \ge \rho$; every $t \in \mathcal T$ satisfies $K_t^{(E)} \ge \frac{\rho H}{2\log P}$ (note $P \ge P_0(E) \ge 5$, otherwise $\mathcal T = \emptyset$). Partition $\mathcal T = \mathcal T_1 \sqcup \mathcal T_2$, where $\mathcal T_1 := \{t \in \mathcal T : D_t^-(P) \ge \frac{1}{2} K_t^{(E)}\}$.
- On $\mathcal T_1$, $D_t^-(2P) \ge D_t^-(P) \ge \frac{\rho H}{4\log P}$, so (3) yields $|\mathcal T_1| \le \frac{5 C_1(E) P^{e_*(E)} \log P}{\rho}$.
- On $\mathcal T_2$, $K_t^{(E)} - D_t^-(P) > \frac{\rho H}{4\log P}$, so (4) yields
  $$|\mathcal T_2|\cdot\frac{(\rho H/(4\log P))^3}{8 C_E^2 P^2} \;\le\; \left(5 + \frac{5}{4} C_1(E) P^{e_*(E)}\right) H(\log(2P))^2 \implies |\mathcal T_2| \;\ll_E\; \frac{P^{e_*(E) + 2}(\log(2P))^5}{\rho^3 H^2}.$$
Adding $2$ for the last two dates $t \in \{N - 1, N\}$ proves (5). $\square$

**Proof of Corollaries 2 and 3.**
For Corollary 2 (1), set $P_H := (H / (\log H)^2)^{1/e_*(E)}$. Then $P_H^{e_*(E)}\log(2 P_H) \ll_E \frac{H}{\log H}$, while $P_H^{e_*(E) + 2}(\log(2 P_H))^5 / H^2 \ll_E H^{\frac{2}{e_*(E)} - 1}(\log H)^{3 - \frac{4}{e_*(E)}} \ll_E (\log H)^3 = o(H/\log H)$ (as $e_*(E) \ge 2$). Substituting into (5) proves (6).

For Corollary 2 (2), partition $\{t \ge T_0 : t \le T\}$ into dyadic height bands $H_k \le L_t < 2 H_k$ ($H_k = 2^k$, $2^k \le L_T$). For large $k$, since $x/(\log x)^2$ increases for $x > e^2$, every $t$ in band $k$ satisfies $L_t \in [H_k, 2 H_k)$ and
$$\left(\frac{L_t}{2(\log L_t)^2}\right)^{\frac{1}{e_*(E)}} \;\le\; \left(\frac{H_k}{(\log H_k)^2}\right)^{\frac{1}{e_*(E)}} =: P_{H_k}, \qquad 2 P_{H_k} \;<\; 2\left(\frac{2 L_t}{(\log(2 L_t))^2}\right)^{\frac{1}{e_*(E)}}.$$
Thus Theorem 1 applies on every large band $k$ at cutoff $P_{H_k}$, giving $\ll_E 2^k / (\rho k)$ qualifying dates in band $k$. Summing over $2^k \le L_T$ yields $\ll_{E, T_0} \sum_{k \le \log_2 L_T} 2^k / (\rho k) \ll \frac{L_T}{\rho \log L_T}$, proving (7). If such dates have lower density $\ge \alpha_0 > 0$, then $\alpha_0 T \ll L_T / (\rho\log L_T) \implies L_T / T \gg \log L_T \to \infty$.

For Corollary 3, since $e_*(3) = 2$, under (8) the RHS of (5) is $o(M H) = o(N)$ for every fixed $\rho > 0$; since $\mu_t(P) \in [0, 1]$, $\frac{1}{N}\sum_{t < N} \mu_t(P) \le \rho + \#\{t : \mu_t(P) \ge \rho\}/N = \rho + o(1)$; sending $\rho \to 0$ proves $\frac{1}{N}\sum_{t < N} \mu_t(P) \to 0$. $\square$

---

## 2. Proof of Proposition 4 (Localized $e^{-2x}$ potential and sharpness control)

**Proof of Proposition 4.**
**(1)** Fix $Y \ge 10$, put $L_0 := \log(2Y)$, and define $f(x) := \big(e^{-2x} - e^{-2L_0} + 2 e^{-2L_0}(x - L_0)\big)\mathbf{1}_{x \le L_0}$. Then $f \in C^1([0, \infty))$ is globally convex, $f(x) = f'(x) = 0$ for $x \ge L_0$, $f''(x) = 4 e^{-2x}$ on $[0, L_0)$, $0 \le f(x) \le e^{-2x}$, $|f'(x)| \le 2 e^{-2x}$, and
$$h_f(x) = (1 + 2x) e^{-2x} - (1 + 2L_0) e^{-2L_0} \;\le\; (1 + 2x) e^{-2x}.$$
Hence for $p < 2Y$, $h_f(\log p) \le (1 + 2\log p)/p^2 \le 4\log(2Y)/(p^2 + p + 1)$ (for $p \ge 2$). Applying [cp312 Lemma 1 (4)](../cp312/LOCALIZED_POTENTIALS_AND_DEFICITS.md) and summing over $0 \le t \le N - 2$ (using $\Phi_f(t) \le 2\sum_{p \ge 2} p^{-2} < 2$, $\sum_{p < 2Y} |f'(\log p)| g_p \le 4\sum_{p \in P_t} p^{-3} \le 4 G_t$, and $\sum_{t=0}^{N-2} G_t, \sum_{t=0}^{N-2} G_{t+1} \ll H$) yields
$$\sum_{t=0}^{N-2}\sum_{\substack{p^e \parallel a_t \\ p < 2Y}}\sum_{p \to q} R_f(\log p, \log q) \;\ll\; H\log(2Y). \tag{10}$$
Now consider any prime $p \in P_t \cap [5, Y]$ with $e_p(t) \in \{1, 2\}$. If $e_p(t) = 1$, then $p + 1$ is even, so $q = 2 \mid (p + 1)$ gives a far copy with $|\log p - \log 2| \ge \log(5/2)$, hence $R_f(\log p, \log 2) \gg p^{-2} > p^{-3}$. If $e_p(t) = 2$, pick any prime $q \mid (p^2 + p + 1)$:
- If $q \ge \frac{3}{2} p$ or $q \le \frac{1}{2} p$: $|\log q - \log p| \ge \log(3/2)$ (and $p \le Y \implies \log(2Y/p) \ge \log 2 > \log(3/2)$), so convexity gives $R_f(\log p, \log q) \ge R_f(\log p, \log(\frac{3}{2}p)) \gg p^{-2} > p^{-3}$.
- If $\frac{1}{2} p < q < \frac{3}{2} p$: set $s := p - q \neq 0$. Since $q \mid (p^2 + p + 1)$ and $p \equiv s \pmod q$, we get $q \mid (s^2 + s + 1)$. Because $s^2 + s + 1 = (s + \frac{1}{2})^2 + \frac{3}{4} \ge 1$ for every integer $s$, we MUST have $s^2 + s + 1 \ge q$, forcing $|p - q| = |s| \ge \sqrt{q} - 1 \ge \frac{1}{3}\sqrt{p}$ (for $p \ge 5$). Thus $|\log q - \log p| \ge \frac{1}{5\sqrt{p}}$, and on $[\log(\frac{1}{2}p), \log(\frac{3}{2}p)] \subset [0, L_0]$ we have $f''(x) \ge \frac{16}{9} p^{-2}$, giving $R_f(\log p, \log q) \ge \frac{8}{9} p^{-2}\cdot\frac{1}{25 p} = \frac{8}{225} p^{-3}$.

Therefore every prime $p \in P_t \cap [5, Y]$ contributes $\gg p^{-3} \ge Y^{-3}$ to (10). At any date $t$ with $\mu_t(Y) \ge \rho$ ($H \ge H_0(\rho)$), there are $\ge \frac{\rho H}{4\log Y}$ primes in $P_t \cap [5, Y]$, contributing $\gg \frac{\rho H}{Y^3\log Y}$ to (10). Dividing proves $\#\{0 \le t \le N : \mu_t(Y) \ge \rho\} \ll 1 + Y^3(\log(2Y))^2/\rho$.

**(2)** For the positive-real 2-cycle $p_1(1), p_2(3) \leftrightarrow q_1(2), q_2(2)$ (where $p_1 \to q_1$ has deficit $n_{p_1} = 1$, $p_2 \to q_1 q_2^2$ has surplus $n_{p_2} = 3$, and $q_1, q_2 \to p_1 p_2$ are balanced with $n = 2$), placing $K = \lfloor H/(8\log P)\rfloor$ parallel copies at scale $X = P$ puts $\mu_t(P) = 1/4$ on even dates with $K$ primes $q_1 \sim P^2$ on odd dates, giving $G_{t+1} \asymp K/P^2 \asymp H/(P^2\log P)$ and height doubling $H \to 2H$ in $\asymp P^2\log P$ steps, matching the leading $P^2\log P$ term in (5) for $E = 2$. $\square$

---

## 3. Exact controls and frontier status

All assertions in [verify_deficit_telescoping.py](../../experiments/cp319/verify_deficit_telescoping.py) exited `0` (see [OUTPUT.txt](../../experiments/cp319/OUTPUT.txt) and [RESULT.json](../../experiments/cp319/RESULT.json)):
- **Prime-cyclotomic exponent $e_*(E)$ and composite $U_{e+1}(p)$ factorization:** Verified $U_{e+1}(p)$ is ALWAYS composite for composite $e + 1 \in \{4, 6, 8, 9, 10\}$ across all primes $p \le 500$, and verified exact values $e_*(2..9) = (2, 2, 4, 4, 6, 6, 6, 6)$.
- **Universal deficit bound Lemma 1 (9) & exact $E = 2$ spacing:** Verified $|p - q| \ge \sqrt{q} - 1$ for ALL prime factors $q \mid (p^2 + p + 1)$ across all primes $p \le 2000$ (zero exceptions), verified $D^-(2P) \le 6 P^2 G$ and Lemma 1 (9) on synthetic high-deficit seeds (including prime-valued $p^2 + p + 1$ and $U_5(p)$), and verified exact $\log(\sigma(b)/b) \ge 2\log(3/2) G$.
- **Exact rational exponents & width-2 negative control:** Verified Corollary 2–3 exponents (zero-slowdown $o(H)$ below $H^{1/e_*(E)}/(\log H)^{2/e_*(E)}$, slow-band 100% escape up to $H^{\frac{1}{2}+\frac{1}{2}\gamma}$ for $E \in \{2, 3\}$), and verified exact conservation and $P^2\log P$ doubling time on the width-2 pure-quadratic real-weight 2-cycle.

### What changed, what remains open, and where to resume
- **What changed:** Eliminated the local deficit barrier $D_t^-(2P)$ of `cp307` and `cp312` unconditionally via $G_{t+1}$-telescoping! Proved unconditional residence bounds (zero deficit assumption, zero assumptions above $2P$, zero slowdown assumption) yielding $o(H)$ residence (and global prefix Erdős #410!) below $(H/\log^2 H)^{1/e_*(E)}$ (e.g. $\sqrt{H}/\log H$ for $E \in \{2, 3\}$) and 100% escape up to $H^{\frac{1}{2} + \frac{1}{2}\gamma - \varepsilon}$ on slow bands $N = H^{1 + \gamma}$ ($0 < \gamma \le 1$) for local $e_p \le 3$.
- **What remains open:** (1) Closing the superlinear bounded-exponent window above $H^{\frac{1}{2}+\frac{1}{2}\gamma}$ (specifically, ruling out real-weight cycles like $p_1(1), p_2(3) \leftrightarrow q_1(2), q_2(2)$ at scale $P \ge H^{1/2}$ using prime arithmetic beyond convexity + $G_{t+1}$); (2) crossing $\sqrt{L\log L}$ at zero rate ($G \gg 1/\log L$); (3) unconditional elimination of super-Wieferich locked cycles in $H_Q^*$ (`cp316`–`cp317`) without `abc`; and (4) unconditional exponential growth and full Erdős #410.
- **Where to resume (`cp320+`):** Two razor-sharp directions: (a) test whether combining `cp308/ANGLE.md`'s $\mathbb Z[\omega]$ signed-angle rigidity (or two-step prime-sharing in $\mathbb Z[\omega]$) with `cp319`'s deficit-telescoping bound beats $P^2 \log P$ on pure-quadratic ($e = 2$) orbits; and (b) investigate whether `cp319`'s $D_t^-(2P)$ bound extends to **mixed-exponent** orbits where a small fraction of mass has large exponents while bounded-exponent rows carry positive log share!
