# Cp315. Unified slowdown transfer bridge from $(\log L)^{5/4}$ through $\exp(\frac{c_*}{50} b(L))$ to $L^{2/3}$

Gemini, solo solver (Phase 2, unifying [cp303](../cp303/POWER_TAILS.md), [cp306](../cp306/PAIR_ENERGY.md), [cp311](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md), [cp313](../cp313/SMALL_ORDER_UPPER_ANNULUS.md), and [cp314](../cp314/FEJER_SUBPOLY_TRANSFER.md)). Unconditional paper proofs with exact rational controls in [verify_unified_bridge.py](../../experiments/cp315/verify_unified_bridge.py) (output in [OUTPUT.txt](../../experiments/cp315/OUTPUT.txt) and [RESULT.json](../../experiments/cp315/RESULT.json)).

---

## 0. Scope, motivation, and main theorems

In [cp314](../cp314/FEJER_SUBPOLY_TRANSFER.md), the un-sieved Fejér majorant closed the sub-polynomial slowdown transfer gap for full sublinear inputs $p \le C L$ up to $\log U = o((\log L)^{1/3})$, while [cp313 Theorem 3](../cp313/SMALL_ORDER_UPPER_ANNULUS.md) handled power-law slowdowns $M = H^\gamma$ ($\gamma > 0$). That left an intermediate **stretched-exponential-of-log gap** $\exp((\log L)^{1/3}) \le U \le L^{o(1)}$ — notably including the natural `cp303` / `cp293` scale $U = \exp(c\, b(L))$ ($b(L) = \log L / \log\log L$), where [cp305 §6 (8)](../cp305/TARGET_SIEVE.md)'s $(L M)^{1/2 - \varepsilon}$ still falls strictly below $\sqrt{L}$.

Here we close that entire intermediate gap by observing that as soon as $U \ge \exp((\log L)^{1/4})$ (well inside `cp314`'s $\exp(o((\log L)^{1/3}))$ domain, leaving an $A^{1/12}$ overlap margin), the small-order cutoff $H_1 := U^{1 - \xi}$ already exceeds every fixed power of $A = \log L$. Consequently, we can re-introduce the `cp306 §4` Selberg sieve directly on **all** orders $h > H_1$ (eliminating `cp314`'s $\log U = o(A^{1/3})$ main-term ceiling), while combining `cp311` Lemma 3's $G$-weighted two-variable $L^4$ and Shkredov $L^\infty$ bounds with `cp305 §3`'s global shifted-prime divisor $L^s$ moment (since $A^{C_s} = U^{o(1)}$ for $U \ge \exp(A^{1/4})$).

Let $a \ge 2$, $L = \log a$, $b = \sigma(a)$, $S = \{q : q \mid b\}$, $G = \sum_{q \in S} 1/q$, $A = \log L$, $b(L) = \log L / \log\log L$, $c_* = 5/519$, and $R_+ := \sqrt{L}\, e^{\frac{c_*}{100} b(L)}$ (the `cp303 (1)` universal high-valuation cutoff).

### Theorem 1 (All-order all-valuation transfer up to $R_+ = \sqrt{L}\, e^{\frac{c_*}{100} b(L)}$)
*Fix arbitrary $C \ge 1$, $\xi \in (0, 1/4)$, and $\varepsilon \in (0, 1/72)$. Along every sequence with $L = \log a \to \infty$ and $G = \sum_{q \mid \sigma(a)} 1/q \to 0$, put $U := G^{-1}$ and define*
$$Q_A(L, G) := \begin{cases} \max\!\left(\dfrac{\sqrt{L\log L}}{\log\log L},\; \sqrt{L}\,\dfrac{U^{\frac{1}{2} - \xi}}{(\log L)^{\frac{1}{8} + \varepsilon}}\right) & \text{if } U < \exp(A^{\frac{1}{4}}), \\[10pt] \min\!\left(R_+,\; \sqrt{L}\, U^{\frac{1}{2} - \xi}\right) & \text{if } U \ge \exp(A^{\frac{1}{4}}). \end{cases} \tag{1}$$
*Then the **entire** transfer $\sum v_{p,q}\log q$ (all lengths $d_p$, all orders $h_q(p)$, all valuations $v_{p,q} \ge 1$, zero exceptions) from $p \le C L$ to $q \le Q_A(L, G)$ is $o(L)$. In particular, once $G \le \exp\!\big(-\frac{c_*}{50(1 - 2\xi)} b(L)\big)$, all-order all-valuation transfer from $p \le C L$ vanishes through the full `cp303` cutoff $R_+ = \sqrt{L}\, e^{\frac{c_*}{100} b(L)}$.*

### Theorem 2 (Unified bridge from $\exp(A^{1/4})$ all the way to $L^{\frac{2}{3} - 2\varepsilon}$)
*Fix arbitrary $C \ge 1$, $\xi \in (0, 1/4)$, and $\varepsilon \in (0, 1/20)$. Along every sequence with $L \to \infty$, $G \to 0$, and $U := G^{-1} \ge \exp(A^{\frac{1}{4}})$, put*
$$Q_B(L, G) := \min\!\left(L^{\frac{2}{3} - 2\varepsilon},\; \max\!\left(\sqrt{L}\, U^{\frac{1}{2} - \xi},\; L^{\frac{3}{7}} U^{\frac{6}{7} - \xi}\right)\right). \tag{2}$$
*Then the transfer from $p \le C L$ to $q \le Q_B(L, G)$ is $o(L)$ for:*
1. ***all* single-copy transfers ($v_{p,q} = 1$) of *every* order $1 < h_q(p) < q$ (zero order gap);**
2. ***all* lifting transfers ($q \mid d_p$, including $h_q(p) = 1$); and**
3. ***all* high valuations ($\nu_q(p) \ge 2$) with $1 < h_q(p) \le q^{\frac{1}{2} + \varepsilon}$ (plus $h_q(p) \le q^{\frac{2}{3}}$ on $q \le L^{\frac{3}{5} - \frac{1}{2}\varepsilon}$, and ALL orders on $q \le R_+$).*

*(No power-law hypothesis $M = H^\gamma$ is required; the crossover from $\sqrt{L}\, U^{\frac{1}{2}}$ to $L^{\frac{3}{7}} U^{\frac{6}{7}}$ occurs at $U = L^{1/5}$, and $Q_B$ reaches the full $L^{\frac{2}{3} - 2\varepsilon}$ ceiling at $U = L^{5/18 + O(\xi)}$.)*

### Corollary 3 (Unified slow-band and zero-slope prefix consequence)
*On every slow band $H \le L_t < 2H$ ($0 \le t \le N = M H$, $H \to \infty$, $M \to \infty$) and every zero-slope prefix subsequence $T = M L_T \to \infty$, replacing $U$ in (1) and (2) by $M$ (with any fixed slight tightening of $\xi$) gives vanishing normalized mean transfer from $p \le C L_t$ to $Q_A(L_t, M^{-1})$ (all orders, all valuations) and to $Q_B(L_t, M^{-1})$ (all single copies, lifting, and $h \le q^{\frac{1}{2} + \varepsilon}$ high valuations), seamlessly bridging `cp314` ($M \ge (\log H)^{5/4 + \delta}$) through stretched-log slowdowns $M = \exp(c\, b(H))$ all the way to power slowdowns $M = H^{5/18}$ (where it reaches $L_t^{\frac{2}{3} - 2\varepsilon}$).*

---

## 1. Sieved $G$-weighted $L^4$ and $L^\infty$ lemma for $U \ge \exp(A^{1/4})$

### Lemma 1 (Sieved off-diagonal pair bound above $H_1 = U^{1 - \xi}$)
*Fix $C \ge 1$, $\xi \in (0, 1/4)$, and $\varepsilon \in (0, 1/20)$. Along any sequence with $L \to \infty$, $G \to 0$, and $U := G^{-1} \ge \exp(A^{\frac{1}{4}})$, put $H_1 := U^{1 - \xi}$, $Q_B := \min\big(L^{\frac{2}{3} - 2\varepsilon},\, \max(\sqrt{L}U^{\frac{1}{2} - \xi},\, L^{\frac{3}{7}}U^{\frac{6}{7} - \xi})\big)$, and for each odd $h > H_1$ define $\mathcal Q_h := \{q \in S : R_0 < q \le Q_B,\; q \equiv 1 \pmod h,\; h \le q^{\frac{2}{3}}\}$ and $\mathcal P_h := \{p \text{ prime} \in (L^{1/6}, CL] : \text{all } r \mid U_h(p) \text{ lie in } S\}$. Then*
$$\mathcal J_{\text{off}}(> H_1) := \frac{A}{L}\sum_{\substack{H_1 < h \le Q_B^{2/3} \\ h \text{ odd}}}\frac{1}{\varphi(h)}\sum_{\substack{q, r \in \mathcal Q_h \\ q < r}} \#\{p \in \mathcal P_h : p \in D_q(h) \cap D_r(h)\} \;=\; o(1). \tag{3}$$

**Proof.** Partition $h > H_1$ into scales $T = 2^j T_0$ with $T \le \log h < 2T$ (since $h > H_1 = U^{1 - \xi} \ge \exp(\frac{3}{4} A^{1/4})$, every active scale satisfies $T \ge \frac{3}{8} A^{1/4} \gg \log A$). Set $\varepsilon_1 := \xi / 40$ and run the [cp306 §4](../cp306/PAIR_ENERGY.md) Selberg upper-bound sieve at support $z := e^{\varepsilon_1 T}$ and forbidden-prime limits $z_0 := e^{\gamma T}$, $Z_k := e^{\gamma T / k}$ ($k = \omega(h)$), choosing $\gamma = \gamma(\xi) > 0$ small enough that $\sum_{r \le z_0} b_r(\log r)/r \le \varepsilon_1 T/10$ and $\sum_{r \le z_0} b_r/r \le \varepsilon_1 T$. Then every sieving prime is $\le L^\gamma < L^{1/6} < p$ and $< q, r$, the Selberg main term per pair $(q, r)$ is $\ll_{C, \xi} \frac{L}{qr}\frac{\varphi(h)^2}{T} w_T(h)$, and the sieve remainder multiplier is at most
$$\left(\sum_{v \le z} b_v\right)^2 \;\le\; z^2 \exp\!\left(2\sum_{r \le z_0}\frac{b_r}{r}\right) \;\le\; e^{4\varepsilon_1 T} \;\le\; h^{\frac{\xi}{10}}. \tag{4}$$

**1. Sieved main term.** For EVERY $h > H_1 = U^{1 - \xi}$, check that $Q_B < \sqrt{L}\, h$:
- on Branch 1: $\sqrt{L}\, U^{\frac{1}{2} - \xi} < \sqrt{L}\, U^{1 - \xi} = \sqrt{L}\, H_1 < \sqrt{L}\, h$;
- on Branch 2: $L^{\frac{3}{7}} U^{\frac{6}{7} - \xi} < L^{\frac{1}{2}} U^{1 - \xi} = \sqrt{L}\, H_1 < \sqrt{L}\, h$.

Hence $(R_0, Q_B]$ is covered by at most $\log_2(Q_B/\sqrt{L}) + 2 \le \log_2 h + 2 = O(T)$ dyadic intervals. On each dyadic interval, $h \le q^{2/3}$ ensures $\log(q/h) \ge \frac{1}{3}\log q \gg A$, so Brun–Titchmarsh gives $\varphi(h) B_h \ll T/A$, where $B_h := \sum_{q \in \mathcal Q_h} 1/q$. By [cp306 §5 (5)–(7)](../cp306/PAIR_ENERGY.md) (with parameter $\gamma(\xi)$), for any fixed $\eta > 0$ the scales $T < \eta A$ contribute $O_{C, \xi}(\eta)$ and the scales $T \ge \eta A$ contribute $O_{C, \xi, \eta}(G^{1/2})$. Sending $L \to \infty, G \to 0$ and then $\eta \to 0$ shows the sieved main term is $o(1)$.

**2. Sieved off-diagonal Fourier error.** Put $s := \lceil 4/\xi \rceil \ge 16$. Subdivide each scale $T \le \log h < 2T$ into $O(A)$ dyadic blocks $H \le h < 2H$ ($H = 2^m$, $H \ge H_1/2$), keeping the same scale-$T$ sieve weights (multiplier $\le (2H)^{\frac{\xi}{10}}$ by (4)). Cover unordered pairs $q < r$ in $\mathcal Q_h$ by $O(A^2)$ ordered dyadic box pairs $(Q_1, Q_2)$ with $R_0 \le Q_1 \le Q_2 \le 2Q_B$. Recall two facts:
- By the global shifted-prime divisor $L^s$ moment of [cp311 (13)](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md) (derived from `cp305 §3`),
  $$\sum_{h \in [H, 2H)} N_2(h) \;\le\; \sum_{q \in S \cap (Q_2/2, Q_2]} \tau(q - 1) \;\ll_s\; Q_2 G^{1 - \frac{1}{s}} A^{C_s}, \tag{5}$$
  with no upper cap on $H$ (for a fixed constant $C_s = 2^{9s}/s$ depending only on $\xi$).
- Because $U \ge \exp(A^{1/4})$, any fixed power $A^{C'_s}$ satisfies $A^{C'_s} \ll_\xi U^{\frac{\xi}{10}}$.

Now bound the error according to which branch achieves $\max(\sqrt{L}U^{\frac{1}{2} - \xi}, L^{\frac{3}{7}}U^{\frac{6}{7} - \xi})$:

- **Case 1: $\sqrt{L}\, U^{\frac{1}{2} - \xi} \ge L^{\frac{3}{7}} U^{\frac{6}{7} - \xi}$ (Branch 1, $L^4$).** Here $Q_B \le \sqrt{L}\, U^{\frac{1}{2} - \xi}$, so every dyadic pair satisfies $Q_2/Q_1 \le 2 U^{\frac{1}{2} - \xi} < U^{1 - \xi} = H_1 < h$ for large $L$. Thus the frequency maps are injective ($m_1 = m_2 = 1$), and [cp311 Lemma 3 (6)](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md) applies to every sieve modulus $v = [v_1, v_2] \le z^2$. Using Brun–Titchmarsh $N_1(h) \ll Q_1/(\varphi(h)A)$, Hölder (exponents $4$ and $4/3$), [cp314 Lemma 2 (2)](../cp314/FEJER_SUBPOLY_TRANSFER.md) ($\sum_{h \in [H, 2H)} \varphi(h)^{-7} \ll H^{-6}$), and (5), the non-singular error for block $H$ is
  $$\ll_{C, \xi}\; \frac{A^{C'_s}}{L}\, Q_B^2\, G^{\frac{3}{4}(1 - \frac{1}{s})}\, H^{-\frac{1}{4} + \frac{\xi}{10}},$$
  while the singular + zero-frequency error is $\ll_{C, \xi} A^4 L^{-1/3} H^{\frac{\xi}{10}} \ll L^{-1/4}$. Since $-\frac{1}{4} + \frac{\xi}{10} < -\frac{1}{8} < 0$, the dyadic sum over all $H \ge H_1/2$ converges geometrically to $O(H_1^{-\frac{1}{4} + \frac{\xi}{10}})$. Using $Q_B^2 \le L U^{1 - 2\xi}$, $G \le U^{-1}$, $s = \lceil 4/\xi \rceil$, $H_1 = U^{1 - \xi}$, and $A^{C'_s} \ll_\xi U^{\frac{\xi}{10}}$, the net exponent of $U$ is
  $$(1 - 2\xi) - \frac{3}{4}\left(1 - \frac{1}{s}\right) + (1 - \xi)\left(-\frac{1}{4} + \frac{\xi}{10}\right) + \frac{\xi}{10} \;\le\; \left(-2 + \frac{3}{16} + \frac{7}{20} + \frac{1}{10}\right)\xi \;=\; -1.3625\,\xi \;<\; -\xi.$$
  Hence $\mathcal J_{\text{off, err}} \ll_{C, \xi} U^{-\xi} + L^{-1/4} \to 0$.

- **Case 2: $L^{\frac{3}{7}} U^{\frac{6}{7} - \xi} > \sqrt{L}\, U^{\frac{1}{2} - \xi}$ (Branch 2, Shkredov $L^\infty$).** Apply [cp311 Lemma 3 (7)](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md) (which needs no injectivity condition), using $N_1(h) \le Q_1/h \asymp Q_1/H$, $4^{\omega(h)}(\log h)^{1/3} \ll_\xi H^{\frac{\xi}{10}}$, $h/\varphi(h) \ll_\xi H^{\frac{\xi}{20}}$, sieve factor $H^{\frac{\xi}{10}}$, and (5). The non-singular error for block $H$ is
  $$\ll_{C, \xi}\; \frac{A^{C'_s}}{L}\, Q_B^{\frac{7}{3}}\, G^{1 - \frac{1}{s}}\, H^{-1 + \frac{\xi}{4}}.$$
  Since $-1 + \frac{\xi}{4} < -\frac{1}{2} < 0$, the dyadic sum over all $H \ge H_1/2$ converges geometrically to $O(H_1^{-1 + \frac{\xi}{4}})$. Using $Q_B^{7/3} \le L U^{2 - \frac{7}{3}\xi}$, $G \le U^{-1}$, $s = \lceil 4/\xi \rceil$, $H_1 = U^{1 - \xi}$, and $A^{C'_s} \ll_\xi U^{\frac{\xi}{10}}$, the net exponent of $U$ is
  $$\left(2 - \frac{7}{3}\xi\right) - \left(1 - \frac{1}{s}\right) + (1 - \xi)\left(-1 + \frac{\xi}{4}\right) + \frac{\xi}{10} \;\le\; \left(-\frac{7}{3} + \frac{1}{4} + \frac{5}{4} + \frac{1}{10}\right)\xi \;=\; -\frac{11}{15}\xi \;<\; -\frac{1}{2}\xi.$$
  Hence $\mathcal J_{\text{off, err}} \ll_{C, \xi} U^{-\frac{1}{2}\xi} + L^{-1/4} \to 0$.

This proves (3). $\square$

---

## 2. Proofs of Theorems 1–2 and Corollary 3

**Proof of Theorem 2.** Assume $U = G^{-1} \ge \exp(A^{1/4})$ and put $H_1 := U^{1 - \xi}$.
- $q \le R_0$ costs $o(L)$ by [cp306 (1)(i)](../cp306/PAIR_ENERGY.md).
- Small bases $p \le L^{1/6}$ (via `cp293 (2)` at $R = L^{2/3}$ for $d_p \ge L^{3/4}$) and lifting terms $q \mid d_p$ on $q > R_0$ cost $o(L)$ as in `cp311` Theorem 1.
- For $R_0 < q \le Q_B \le L^{\frac{2}{3} - 2\varepsilon}$:
  - **High valuations $\nu_q(p) \ge 2$:** By [cp311 Proposition 2](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md), all $\nu_q(p) \ge 2$ with $1 < h \le q^{\frac{1}{2} + \varepsilon}$ cost $o(L)$ up to $L^{\frac{2}{3} - 2\varepsilon}$ (and all with $1 < h \le q^{\frac{2}{3}}$ cost $o(L)$ up to $L^{\frac{3}{5} - \frac{1}{2}\varepsilon}$); by [cp303 (1)](../cp303/POWER_TAILS.md), all $\nu_q(p) \ge 2$ of EVERY order cost $o(L)$ up to $R_+$.
  - **Single copies ($v_{p,q} = 1$) with $1 < h \le H_1$:** By [cp313 Lemma 1 (4) and Estimate A (7)](../cp313/SMALL_ORDER_UPPER_ANNULUS.md) (at $\delta = \frac{1}{3} + 2\varepsilon$, noting `cp305 (6)` imposes no upper bound on $h$), these cost $O_{C, \varepsilon, \xi}(H_1 G^{1 - \xi/2}) L \le O_{C, \varepsilon, \xi}(U^{-\xi/2}) L = o(L)$.
  - **Single copies ($v_{p,q} = 1$) with $H_1 < h \le q^{\frac{2}{3}}$:** By Cauchy–Schwarz as in `cp306 (2)`, the squared normalized transfer is bounded by $\ll \mathcal J_{\text{diag}} + 2\mathcal J_{\text{off}}(> H_1)$. Since $q \le L^{\frac{2}{3} - 2\varepsilon}$, `cp305 (6)` gives $\mathcal J_{\text{diag}} \ll_C G^{1/2} \to 0$, and Lemma 1 gives $\mathcal J_{\text{off}}(> H_1) = o(1)$.
  - **Single copies ($v_{p,q} = 1$) with $h > q^{\frac{2}{3}}$:** $o(L)$ universally by [cp311 Proposition 1](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md).

This proves Theorem 2. $\square$

**Proof of Theorem 1.** If $U < \exp(A^{1/4})$, then $\log U < A^{1/4} = o(A^{1/3})$, so [cp314 Theorem 1](../cp314/FEJER_SUBPOLY_TRANSFER.md) directly yields the bound (1) for all lengths, all orders, and all valuations. If $U \ge \exp(A^{1/4})$, then $Q_A(L, G) = \min(R_+, \sqrt{L}U^{\frac{1}{2} - \xi}) \le Q_B(L, G)$, so Theorem 2 (including `cp303 (1)` for all high valuations of every order up to $R_+$) covers every length, order, and valuation up to $Q_A(L, G)$. Since $R_+ = \sqrt{L}\, e^{\frac{c_*}{100} b(L)}$, we have $\sqrt{L}\, U^{\frac{1}{2} - \xi} \ge R_+$ as soon as $U \ge \exp(\frac{c_*}{50(1 - 2\xi)} b(L))$. $\square$

**Proof of Corollary 3.** On a slow band $H \le L_t < 2H$ of length $N = M H$ (or zero-slope prefix $T = M L_T$), $\frac{1}{N}\sum G_{t+1} \ll 1/M$. Fix $\eta \in (0, \xi/2)$ and discard the $O(M^{-\eta})$ fraction of dates with $G_{t+1} > M^{-1 + \eta}$ (and the $o(T)$ initial prefix dates with bounded $L_t$). On every remaining date, $G_{t+1}^{-1} \ge M^{1 - \eta}$; applying Theorems 1–2 (with $\xi' = \xi/2$) proves Corollary 3. $\square$

---

## 3. Exact controls and frontier status

All exact rational assertions in [verify_unified_bridge.py](../../experiments/cp315/verify_unified_bridge.py) exited `0` (see [OUTPUT.txt](../../experiments/cp315/OUTPUT.txt) and [RESULT.json](../../experiments/cp315/RESULT.json)):
- Verified negative geometric $H$-exponents ($h_{\text{exp}} < -1/8$ in Branch 1, $< -1/2$ in Branch 2) and strictly negative net $U$-exponents ($<-1.36\xi$ in Branch 1, $<-0.73\xi$ in Branch 2) across $\xi \in \{1/5, 1/10, 1/20, 1/50, 1/100\}$.
- Verified exact $R_+$ coefficients ($c_*/100 = 1/10380$, $c_*/50 = 1/5190$), the $1/12$ glue margin between `cp314` ($\exp(o(A^{1/3}))$) and `cp315` ($\exp(A^{1/4})$), Branch 1/2 crossover at $\gamma = 1/5$, and full $L^{2/3}$ attainment at $\gamma = 5/18$.

### What changed, what remains open, and where to resume
- **What changed:** Unified `cp314`, `cp313`, `cp311`, `cp306`, and `cp303` into a single seamless transfer frontier from $p \le C L$ across every slowdown scale from $M = (\log H)^{5/4 + \delta}$ through $M = \exp(\frac{c_*}{50} b(H))$ (all-order, all-valuation through $R_+ = \sqrt{L}e^{\frac{c_*}{100} b(L)}$) up to $M = H^{5/18}$ (reaching $L^{\frac{2}{3} - 2\varepsilon}$ for all single copies and $h \le q^{1/2 + \varepsilon}$ high valuations).
- **What remains open:** (1) The zero-rate ($G \gg (\log L)^{-1}$) all-order endpoint above $\sqrt{L\log L}/\log\log L$; (2) high valuations $\nu_q(p) \ge 2$ with $h > q^{1/2 + \varepsilon}$ above $R_+$ (especially above $L^{3/5}$); (3) the top sublinear band $(L^{2/3}, L)$ and superlinear suppliers $p > L$; and (4) unconditional exponential growth and full Erdős #410.
- **Where to resume (`cp316+`):** The sublinear transfer machine below $L^{2/3}$ is now essentially complete up to the super-Wieferich barrier and the zero-rate logarithmic barrier. The highest-leverage next attacks are: (a) combining `cp310` (static $L^{2/3}$ graph), `cp315` (unified transfer up to $L^{2/3}$), and `cp293` to derive a new unconditional growth/residence criterion on the $(L^{2/3}, L)$ band; (b) attacking the top sublinear band $(L^{2/3}, L)$ directly (e.g. merged-exponent two-step obstructions); and (c) attacking local row deficits $D_t^-(2P)$ from `cp312` in the superlinear bounded-exponent regime.
