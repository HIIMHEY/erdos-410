# Cp313. Small-order transfer bounds up to $L^{1 - \delta}$ and closing the slow-band order gap up to $L^{2/3}$

Gemini, solo solver (Phase 2, extending [cp305](../cp305/TARGET_SIEVE.md), [cp306](../cp306/PAIR_ENERGY.md), and [cp311](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md)). Unconditional paper proofs with exact Python controls in [verify_small_orders.py](../../experiments/cp313/verify_small_orders.py) (output in [OUTPUT.txt](../../experiments/cp313/OUTPUT.txt) and [RESULT.json](../../experiments/cp313/RESULT.json)).

---

## 0. Scope and summary of results

In [cp306](../cp306/PAIR_ENERGY.md) and [cp311](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md), the Fourier pair-discrepancy method required large multiplicative orders ($h \ge A^{512}$ or $h \ge A^{\lceil 4/\varepsilon \rceil}$, or $h \ge L^{\delta_0}$ in the $G$-weighted slow-band version), leaving small orders $h = 3, 5, 7, \dots$ open above $R_0 = \sqrt{L\log L}/\log\log L$.

Here we observe that **small orders do not need pair-discrepancy analysis at all**: applying [cp305 (6)](../cp305/TARGET_SIEVE.md) directly at a **single prime modulus** $q \le L^{1 - \delta}$ (first moment, without squaring $n_h(p)$) together with a direct Hensel/Teichmüller count for high valuations $\nu_q(p) \ge 2$ yields unconditional transfer bounds all the way up to **$q \le L^{1 - \delta}$** for all lengths $d_p$ (even $d_p \asymp L/\log L$) and all valuations $v_{p,q} \ge 1$. Combining this with [cp311](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md) completely closes the small-order gap on slow bands of length $N = H^{1 + \gamma}$ ($\gamma > 0$).

Let $a \ge 2$, $L = \log a$, $b = \sigma(a)$, $S = \{q : q \mid b\}$, $G = \sum_{q \in S} 1/q$, $p^{e_p} \parallel a$, $d_p = e_p + 1$, $v_{p,q} = v_q(U_{d_p}(p))$, $h_q(p) = \operatorname{ord}_q(p)$, and $\nu_q(p) = v_q(p^{h_q(p)} - 1)$ for odd $q \neq p$ with $h_q(p) > 1$. Fix $C \ge 1$ and $\delta \in (0, 1/4)$.

1. **Theorem 1 (Universal small-order kill on $(L^\delta, L^{1 - \delta}]$ with only $G \le C_0$, no $G \to 0$).** Using Siegel–Walfisz + Brun–Titchmarsh on the single-modulus sieve weight $w(h)$, for every $a \ge 2$ satisfying $G \le C_0$ (no slowdown or $G \to 0$ hypothesis):
   - for every fixed $H_0 \ge 2$, the total transfer (all lengths $d_p$, all valuations $v_{p,q} \ge 1$) from $p \le C L$ to $q \in (L^\delta, L^{1 - \delta}]$ at orders $1 < h_q(p) \le H_0$ is $O_{C, C_0, \delta, H_0}(L / \log L)$;
   - up to $H_0 = \frac{1}{2 C_0}\log\log L$, the total transfer is $O_{C, C_0, \delta}(L (\log\log L)^3 (\log L)^{-1/2}) = o(L)$.
2. **Theorem 2 (Extended small-order kill on $(1, L^{1 - \delta}]$ as $L \to \infty$, $G \to 0$).** For every fixed $\varepsilon \in (0, 1/4)$ and $\xi \in (0, 1/2)$, along every sequence with $L \to \infty$ and $G \to 0$, the total transfer (all lengths, all valuations) from $p \le C L$ to **all** $q \le L^{1 - \delta}$ at orders
   $$1 < h_q(p) \;\le\; H_*(L, G) := \min\!\left(L^{\frac{\delta}{3}},\; \max\!\left(G^{-(1 - \xi)},\; \min\!\left(G^{-1},\; (\log L)^{1 - \varepsilon}\right)\right)\right) \tag{1}$$
   is $o(L)$ (with no rate assumption on $G \to 0$).
3. **Theorem 3 (Closing the order gap on slow bands $N = H^{1 + \gamma}$, beating `cp305 §6` (8) on $\gamma \in (1/5, 1/3)$).** On any slow band $H \le L_t < 2H$ ($0 \le t \le N = H^{1 + \gamma}$, $\gamma \in (0, 1/3)$), combining Theorem 2 with [cp311 Propositions 1–2 and Theorem 2](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md) shows that for every fixed $\varepsilon' > 0$ and $\varepsilon \in (0, \varepsilon'/5)$, **all single-copy transfers of every order $1 < h < q$** (zero order gap) and **all high valuations $\nu_q(p) \ge 2$ with $h \le q^{\frac{1}{2} + \varepsilon}$** from $p \le C H$ to
   $$q \;\le\; H^{\min\!\left(\frac{2}{3} - 2\varepsilon,\; \frac{3}{7} + \frac{6}{7}\gamma - \varepsilon'\right)} \tag{2}$$
   have vanishing mean $o(H)$. On $\gamma \in (\frac{1}{5}, \frac{1}{3})$, the exponent $\min(\frac{2}{3}, \frac{3}{7} + \frac{6}{7}\gamma)$ strictly exceeds `cp305 §6` (8)'s $\frac{1}{2} + \frac{1}{2}\gamma$, reaching the full $H^{\frac{2}{3} - 2\varepsilon}$ ceiling already at **$\gamma = \frac{5}{18} \approx 0.2778$** (vs $\gamma = \frac{1}{3}$ in `cp305 §6`).

---

## 1. Single-modulus first moment and Hensel high-valuation lemma

### Lemma 1 (Single-modulus small-order transfer bound)
*Fix $C \ge 1$ and $\delta \in (0, 1/4)$. There exists $\gamma = \gamma(\delta) \in (0, \delta/3)$ such that for every integer $a \ge 2$ (large $L = \log a$) and every real $2 \le H_0 \le L^{\delta/3}$, defining $w(h) := \prod_{\ell \mid h} A_\ell(L^{\gamma/\omega(h)}; S)$ (for all $h > 1$, even or odd, where $A_\ell(Z; S) = \exp(-(\ell - 1)\sum_{\ell^3 < r \le Z,\, r \equiv 1 \pmod \ell,\, r \notin S} 1/r)$), the total transfer from $p \le C L$ to $q \in S \cap (L^\delta, L^{1 - \delta}]$ at orders $1 < h_q(p) \le H_0$ (all lengths $d_p$, all valuations $v_{p,q} \ge 1$) satisfies*
$$\frac{1}{L}\sum_{\substack{p \in P \cap [2, CL] \\ q \in S \cap (L^\delta, L^{1 - \delta}] \\ 1 < h_q(p) \le H_0}} v_{p,q}\log q \;\ll_{C, \delta}\; L^{-\frac{\delta}{9}} + e^{-\frac{c_*}{200} b(L)} + H_0^2 L^{-\delta}\log L + \sum_{1 < h \le H_0} \varphi(h)\, w(h) \sum_{\substack{q \in S \cap (L^\delta, L^{1 - \delta}] \\ q \equiv 1 \pmod h}} \frac{1}{q}. \tag{3}$$

**Proof.** Decompose the left-hand side into four pieces (none requiring $G \to 0$):
1. **Small bases $p \le L^{\delta/3}$:** Rows with $d_p < L^{1 - 2\delta/3}$ have total mass $\le \pi(L^{\delta/3}) L^{1 - 2\delta/3}\log L \ll L^{1 - \delta/3}$. Rows with $d_p \ge L^{1 - 2\delta/3}$ send $O(L^{-\delta/9})L$ to all $q \le L^{1 - \delta}$ by [cp293 (2)](../cp293/OUTPUT_CUTOFF.md) at $R = L^{1 - \delta}$ and $u = \frac{\delta}{3}\log L$ (since $\rho(R) < L^{1-\delta}$).
2. **Lifting terms ($q \mid d_p$):** Every hit has $d_p \ge q > L^\delta$; since $\sum_{p \in P} d_p < 3L$, at most $3 L^{1 - \delta}$ rows qualify, each contributing $\le \log d_p \le \log(3L)$, totaling $O(L^{1 - \delta}\log L)$.
3. **High valuations ($\nu_q(p) \ge 2$):**
   - For $q \in (L^\delta, \sqrt{CL}]$: since $V^4 = e^{\frac{4c_*}{100} b(L)} < L^\delta < \sqrt{CL} < R_+ = \sqrt{L} e^{\frac{c_*}{100} b(L)}$ eventually, [cp303 (1)](../cp303/POWER_TAILS.md) (which requires no $G \to 0$) bounds all transfers with $v_{p,q} \ge 2$ on this range by $O(L e^{-\frac{c_*}{200} b(L)})$.
   - For $q \in (\sqrt{CL}, L^{1 - \delta}]$: here $q^{\nu_q(p)} \ge q^2 > CL =: Y$. Set $r_1 := \lfloor \log Y / \log q \rfloor + 1$, so $q^{r_1} > Y$. By Hensel/Teichmüller lifting as in `cp311` Proposition 2, at most $J_q(H_0) = \sum_{1 < h \le H_0,\, h \mid q-1}\varphi(h)$ primes $p \le Y$ satisfy $1 < h_q(p) \le H_0$ and $q^{\nu_q(p)} > Y$, and each contributes $\nu_q(p)\log q < h_q(p)\log p \le H_0\log Y$. Summing over $q \in (\sqrt{CL}, L^{1 - \delta}]$ yields at most
     $$H_0\log Y \sum_{1 < h \le H_0}\varphi(h)\cdot \#\{q \le L^{1 - \delta} : q \equiv 1 \pmod h\} \;\le\; L^{1 - \delta} H_0^2\log(CL).$$
4. **Remaining single copies ($v_{p,q} = 1$, $L^{\delta/3} < p \le C L$, $q \in S \cap (L^\delta, L^{1 - \delta}]$, $1 < h \le H_0$):**
   Since $q$ is odd and $h > 1$, LTE gives $h \mid d_p$, so $U_h(p) \mid U_{d_p}(p) \mid b$, meaning every prime divisor of $U_h(p)$ lies in $S$. Thus $p \in \mathcal P_h := \{p \in (L^{\delta/3}, CL] \text{ prime} : \text{all } r \mid U_h(p) \text{ lie in } S\}$.

   Fix $q \in S \cap (L^\delta, L^{1 - \delta}]$ and $1 < h \mid (q - 1)$ ($h \le H_0$). Apply the Selberg upper-bound sieve of [cp305 §4 (6)](../cp305/TARGET_SIEVE.md) at the **single prime modulus** $m = q$ (progression length $N = CL/q \ge CL^\delta$) with support $z := L^{\delta/8}$ and forbidden-prime cutoff $z_0 := L^\gamma$, $Z_k := L^{\gamma/k}$ ($k = \omega(h)$), choosing $\gamma = \gamma(\delta) \in (0, \delta/3)$ small enough that $\sum_{r \le z_0} b_r(\log r)/r \le \frac{\delta}{32}\log L$ and $\sum_{r \le z_0} b_r/r \le \frac{\delta}{16}\log L$. Note that if $2 \mid h$, forbidding $p \equiv -1 \pmod r$ (exact order $2$, $\varphi(2) = 1$ class) at primes $8 < r \le Z_k, r \notin S$ is equally sound since $p + 1 = U_2(p) \mid U_h(p)$. Every sieving prime satisfies $r \le L^\gamma < L^{\delta/3} < p$ and $r < L^\delta < q$, so $\gcd(r, q) = 1$. The Selberg remainder per class is $\le z^2 \exp(2\sum b_r/r) \le L^{3\delta/8}$, absorbed by the main term $\gg \frac{L}{q\log L}w(h) \ge L^{15\delta/16}/\log L$. Summing over the $\varphi(h)$ exact-order classes of $D_q(h) \bmod q$ yields
   $$\#\{p \in \mathcal P_h : p \in D_q(h)\} \;\ll_{C, \delta}\; \frac{L\,\varphi(h)}{q\,\log L}\, w(h). \tag{4}$$
   Multiplying by $\log q \le \log L$, summing over $1 < h \le H_0$ and $q \in S \cap (L^\delta, L^{1 - \delta}]$ with $q \equiv 1 \pmod h$, and dividing by $L$ gives the final sum in (3). $\square$

---

## 2. Siegel–Walfisz bound on $w(h)$ and Theorems 1–2

### Lemma 2 (Uniform Siegel–Walfisz upper bound on $A_\ell(Z_k; S)$)
*Fix any real $B \ge 2$ and $\gamma > 0$. For every integer $h > 1$ with $k = \omega(h)$, $Z_k = L^{\gamma/k}$, and every prime $\ell \mid h$ satisfying $\max(3\log\ell, \ell^{1/B}) < \frac{1}{2}\log Z_k$,*
$$A_\ell(Z_k; S) \;\ll_{B, \gamma}\; \frac{\max(3\log\ell,\; \ell^{1/B})\,\omega(h)}{\log L}\, e^{\ell G}. \tag{5}$$

**Proof.** Put $x_0 := \max(\ell^3, \exp(\ell^{1/B}))$, so $\ell^3 \le x_0 < Z_k$ and $\ell \le (\log t)^B$ for every $t \in [x_0, Z_k]$. By the Siegel–Walfisz theorem, $\pi(t; \ell, 1) = \frac{\operatorname{li}(t)}{\ell - 1} + O_B(t e^{-c_B\sqrt{\log t}})$ uniformly on $[x_0, Z_k]$. Dropping positive terms in $(\ell^3, x_0]$ and integrating by parts gives
$$(\ell - 1)\sum_{\substack{\ell^3 < r \le Z_k \\ r \equiv 1 \pmod \ell}} \frac{1}{r} \;\ge\; (\ell - 1)\int_{x_0}^{Z_k} \frac{d\pi(t; \ell, 1)}{t} = \log\!\left(\frac{\log Z_k}{\log x_0}\right) + O_B\!\left(\ell e^{-c_B\sqrt{\log x_0}} + \ell\int_{\log x_0}^{\log Z_k} e^{-c_B\sqrt{v}}\,dv\right).$$
Since $\log x_0 \ge \ell^{1/B}$, the $O_B$-error is $O_B(\ell^{1 + \frac{1}{2B}} e^{-c_B \ell^{1/(2B)}}) = O_B(1)$ uniformly in $\ell \ge 2$. Meanwhile the omitted primes $r \in S$ satisfy $(\ell - 1)\sum_{r \in S,\, r \equiv 1 \pmod \ell} \frac{1}{r} \le \ell G$. Exponentiating the negative of their difference yields (5). $\square$

### Theorem 1 (Universal small-order kill for $G \le C_0$, no $G \to 0$)
*Fix $C \ge 1$, $C_0 \ge 1$, and $\delta \in (0, 1/4)$. For every integer $a \ge 2$ with $G = \sum_{q \mid \sigma(a)} 1/q \le C_0$:*
1. *For every fixed $H_0 \ge 2$, the total transfer (all lengths, all valuations) from $p \le C L$ to $q \in (L^\delta, L^{1 - \delta}]$ at orders $1 < h_q(p) \le H_0$ is $O_{C, C_0, \delta, H_0}(L / \log L)$.*
2. *For $H_0 = \frac{1}{2 C_0}\log\log L$, the total transfer is $O_{C, C_0, \delta}\!\left(L\,(\log\log L)^3 (\log L)^{-1/2}\right) = o(L)$.*

**Proof.** Apply Lemma 1. Since $H_0 \le L^{\delta/3}$, for every $1 < h \le H_0$ and $q \in (L^\delta, L^{1 - \delta}]$, we have $\log(q/h) \ge \frac{2\delta}{3}\log L$, so Brun–Titchmarsh summed over $O(\log L)$ dyadic intervals gives
$$\sum_{\substack{q \in S \cap (L^\delta, L^{1 - \delta}] \\ q \equiv 1 \pmod h}} \frac{1}{q} \;\le\; \sum_{\substack{q \in (L^\delta, L^{1 - \delta}] \\ q \equiv 1 \pmod h}} \frac{1}{q} \;\ll_\delta\; \frac{1}{\varphi(h)}. \tag{6}$$
Hence the last term of (3) is $O_\delta(\sum_{1 < h \le H_0} w(h))$. Apply Lemma 2 with $B = 2$ to the smallest prime divisor $\ell = P^-(h) \le h \le H_0$ (using $A_r \le 1$ for all other prime factors $r \mid h$):
- For fixed $H_0$: $w(h) \le A_\ell(Z_k; S) \ll_{C_0, \delta, H_0} (\log L)^{-1}$, giving (1).
- For $H_0 = \frac{1}{2C_0}\log\log L$: $\ell G \le \frac{1}{2}\log\log L \implies e^{\ell G} \le (\log L)^{1/2}$, while $\ell^{1/2}\omega(h) \ll (\log\log L)^2$, so $w(h) \ll_{C_0, \delta} (\log\log L)^2 (\log L)^{-1/2}$. Summing over $1 < h \le H_0$ proves (2). $\square$

### Theorem 2 (Small-order kill on $(1, L^{1 - \delta}]$ as $L \to \infty$, $G \to 0$)
*Fix $C \ge 1$, $\delta \in (0, 1/4)$, $\varepsilon \in (0, 1/4)$, and $\xi \in (0, 1/2)$. Along every sequence with $L \to \infty$ and $G \to 0$, the total transfer (all lengths, all valuations) from $p \le C L$ to **all** $q \le L^{1 - \delta}$ at orders $1 < h_q(p) \le H_*(L, G)$ defined in (1) is $o(L)$.*

**Proof.** The range $q \le L^\delta < R_0 = \sqrt{L\log L}/\log\log L$ is already $o(L)$ for all orders and valuations by [cp306 (1)(i)](../cp306/PAIR_ENERGY.md). On $q \in (L^\delta, L^{1 - \delta}]$, apply Lemma 1 with $H_0 \le L^{\delta/3}$, bounding the last sum in (3) by the minimum of two estimates:
- **Estimate A (`cp305 (5)`):** Using $\varphi(h) \le H_0$ and [cp305 (5)](../cp305/TARGET_SIEVE.md) (valid for $G \le 1$, since $\log q / \log L \ge \delta$),
  $$\sum_{1 < h \le H_0}\varphi(h)w(h)\sum_{\substack{q \in S \cap (L^\delta, L^{1 - \delta}] \\ q \equiv 1 \pmod h}}\frac{1}{q} \;\le\; H_0\sum_{\substack{q \in S \\ L^\delta < q \le L^{1 - \delta}}}\frac{W(q - 1)}{q} \;\ll_{\delta, \xi}\; H_0\, G^{1 - \xi}. \tag{7}$$
  This is $o(1)$ whenever $H_0 \le \min(L^{\delta/3}, G^{-(1 - 2\xi)})$ (relabeling $\xi \mapsto \xi/2$).
- **Estimate B (Brun–Titchmarsh + Lemma 2):** Put $B := \lceil 4/\varepsilon \rceil$. Whenever $H_0 \le \min(G^{-1}, (\log L)^{1 - \varepsilon})$, every $1 < h \le H_0$ has $\ell = P^-(h) \le H_0 \le G^{-1}$ (so $e^{\ell G} \le e$), $\ell^{1/B} \le H_0^{\varepsilon/4}$, and $\omega(h) \le 2\log\log L$. By (6) and Lemma 2,
  $$\sum_{1 < h \le H_0} w(h) \;\ll_{\delta, \varepsilon}\; \sum_{1 < h \le H_0} \frac{H_0^{\varepsilon/4}\log\log L}{\log L} \;\le\; \frac{H_0^{1 + \varepsilon/4}\log\log L}{\log L} \;\le\; (\log L)^{-\frac{\varepsilon}{2}} \;\to\; 0.$$

Combining Estimates A and B (splitting the transfer into $1 < h \le \min(L^{\delta/3}, G^{-(1-\xi)})$ and $1 < h \le \min(G^{-1}, (\log L)^{1 - \varepsilon})$) proves Theorem 2. $\square$

---

## 3. Closing the slow-band order gap up to $L^{2/3}$ (Theorem 3)

### Theorem 3 (Full single-copy and $h \le q^{1/2 + \varepsilon}$ transfer bound on slow bands $N = H^{1 + \gamma}$)
*Fix $C \ge 1$, $\gamma \in (0, 1/3)$, $\varepsilon' \in (0, 1/10)$, and $\varepsilon \in (0, \varepsilon'/5)$. On any slow band $H \le L_t < 2H$ ($0 \le t \le N = H^{1 + \gamma}$, $H \to \infty$), put*
$$Q := H^{\min\!\left(\frac{2}{3} - 2\varepsilon,\; \frac{3}{7} + \frac{6}{7}\gamma - \varepsilon'\right)}.$$
*Then as $H \to \infty$, the normalized mean transfer $\frac{1}{N}\sum_{t=0}^{N-1} L_t^{-1}(\cdots)$ from $p \le C H$ to $q \le Q$ vanishes for:*
1. ***all* single-copy transfers ($v_{p,q} = 1$) of *every* order $1 < h_q(p) < q$ (with zero order gap);**
2. ***all* lifting transfers ($q \mid d_p$, including $h_q(p) = 1$); and**
3. ***all* high valuations ($\nu_q(p) \ge 2$) with $1 < h_q(p) \le q^{\frac{1}{2} + \varepsilon}$ (plus $h_q(p) \le q^{\frac{2}{3}}$ on $q \le H^{\frac{3}{5} - \frac{1}{2}\varepsilon}$).**

*In particular, on $\gamma \in (\frac{1}{5}, \frac{1}{3})$, the exponent $\min(\frac{2}{3}, \frac{3}{7} + \frac{6}{7}\gamma)$ strictly improves [cp305 §6 (8)](../cp305/TARGET_SIEVE.md)'s $\frac{1}{2} + \frac{1}{2}\gamma$ (e.g., $\frac{9}{14} \approx 0.6429$ vs $\frac{5}{8} = 0.625$ at $\gamma = \frac{1}{4}$), reaching the full $H^{\frac{2}{3} - 2\varepsilon}$ ceiling at $\gamma = \frac{5}{18} \approx 0.2778$ (vs $\gamma = \frac{1}{3}$ in `cp305 §6`).*

**Proof.** As in `cp305 §6`, telescoping $L_{t+1} - L_t \ge 2\log(3/2) G_t$ across the band gives $\frac{1}{N}\sum_{t=0}^{N-1} G_{t+1} \ll H^{-\gamma}$. Put $\eta := \min(\gamma/4, \varepsilon'/20)$ and $\xi := \min(\eta/(2\gamma), \varepsilon'/40)$. By Markov's inequality, at most $O(H^{-\eta})N$ dates satisfy $G_{t+1} > H^{-\gamma + \eta}$; discard them at $O(H^{-\eta})$ mean cost.

On every remaining date $t$, we have $L = L_t \in [H, 2H]$ and $G = G_{t+1} \le H^{-\gamma + \eta}$. Set $H_1 := H^{\gamma - 2\eta}$ (so $H_1 G^{1 - \xi} \le H^{-\eta + \gamma\xi} \le H^{-\eta/2} \to 0$).
- $q \le R_0 = \sqrt{L\log L}/\log\log L$ and all lifting terms $q \mid d_p$ on $q > R_0$ cost $o(H)$ by `cp306 (1)(i)` and Lemma 1.
- For $R_0 < q \le Q$ (so $\sqrt{CH} < q \le H^{\frac{2}{3} - 2\varepsilon}$ eventually), partition by exact order $h = h_q(p)$:
  - **$1 < h \le \min(q^{\frac{1}{2} + \varepsilon},\, H_1)$:** Single copies cost $o(H)$ by Lemma 1 + Estimate A (7) (at $\delta = \frac{1}{3} + 2\varepsilon$, since $q \le L^{1 - \delta}$ and $H_1 G^{1 - \xi} \to 0$); high valuations $\nu_q(p) \ge 2$ cost $o(H)$ universally by [cp311 Proposition 2](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md).
  - **$H_1 < h \le q^{\frac{1}{2} + \varepsilon}$:** Since $\delta_0 := \gamma - 2\eta > 0$ and
    $$\frac{3}{7}\big(1 + (1 - \xi)(\gamma - \eta)\big) + (\gamma - 2\eta)\left(\frac{3}{7} - \varepsilon\right) \;\ge\; \frac{3}{7} + \frac{6}{7}\gamma - \frac{9}{7}\eta - \frac{3}{7}\xi - \frac{1}{3}\varepsilon \;>\; \frac{3}{7} + \frac{6}{7}\gamma - \varepsilon',$$
    we have $Q \le \min\big(L^{\frac{2}{3} - 2\varepsilon},\, (L G^{-(1 - \xi)})^{\frac{3}{7}} h^{\frac{3}{7} - \varepsilon}\big)$ for large $H$. Thus all valuations in this range cost $o(H)$ by [cp311 Theorem 2](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md).
  - **$h > q^{\frac{1}{2} + \varepsilon}$:** All single copies ($v_{p,q} = 1$) cost $o(H)$ universally by [cp311 Proposition 1](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md) (and high valuations with $h \le q^{2/3}$ on $q \le H^{\frac{3}{5} - \frac{1}{2}\varepsilon}$ cost $o(H)$ by `cp311` Proposition 2).

Averaging over all dates completes the proof. $\square$

---

## 4. Exact computational controls and frontier status

All assertions in [verify_small_orders.py](../../experiments/cp313/verify_small_orders.py) exited `0` (see [OUTPUT.txt](../../experiments/cp313/OUTPUT.txt) and [RESULT.json](../../experiments/cp313/RESULT.json)):
- **Hensel/Teichmüller bound:** Verified $\sum_{q \le R} J_q(H_0) \le R H_0$ up to $R = 10{,}000$, $H_0 = 100$ (observed ratio `0.1200`).
- **Even and odd forbidden classes:** Verified soundness of $r \mid U_h(p)$ whenever $\ell \mid h$ and $\operatorname{ord}_r(p) = \ell$ (including $\ell = 2$, $p \equiv -1 \pmod r$) across 191 prime/order pairs.
- **Sieving factor $A_\ell(Z; S)$:** Computed exact values at $Z = 50{,}000$ under an adversarial set $S$ with $G = 0.1$ for $\ell \in \{2, 3, 5, 7, 11, 13\}$ and verified $(\ell - 1)\sum_{r \in S,\, r \equiv 1 \pmod \ell} 1/r \le \ell G$.
- **Slow-band exponents:** Verified exact rational crossover $\gamma = 1/5$ ($\beta = 3/5$), full $L^{2/3}$ attainment at $\gamma = 5/18$ vs `cp305`'s $\gamma = 1/3$, and gains $+1/126, +1/56, +1/36$ at $\gamma = 2/9, 1/4, 5/18$.

### What changed, what remains open, and where to resume
- **What changed:** Proved unconditional small-order transfer bounds up to $q \le L^{1 - \delta}$ via a direct single-modulus first moment (valid even for $G \le C_0$ without $G \to 0$ up to $H_0 = \frac{1}{2C_0}\log\log L$, and up to $H_*(L, G)$ for $G \to 0$), and combined them with `cp311` to close the entire single-copy order gap on slow bands $N = H^{1 + \gamma}$, strictly beating `cp305 §6` (8) on $\gamma \in (1/5, 1/3)$ and reaching $L^{2/3 - 2\varepsilon}$ at $\gamma = 5/18$.
- **What remains open:** (1) On slow bands with slowly decaying $M \to \infty$ (no power rate, e.g. $M = (\log H)^{10}$), the narrow intermediate-order band $(\log H)^{1 - \varepsilon} < h < (\log H)^{\lceil 4/\varepsilon \rceil}$ above $R_0 = \sqrt{L\log L}/\log\log L$; (2) high valuations $\nu_q(p) \ge 2$ with $h > q^{1/2 + \varepsilon}$ above $L^{3/5}$ (super-Wieferich barrier); (3) primes in $(L^{2/3}, L)$ and superlinear suppliers $p > L$; and (4) unconditional exponential growth and full Erdős #410.
- **Where to resume (`cp314+`):** Check whether the remaining logarithmic order gap $(\log L)^{1 - \varepsilon} < h < (\log L)^{K}$ above $R_0$ can be closed (e.g., via refined Brun–Titchmarsh / Bombieri–Vinogradov averages on $w(h)$ without losing $\ell^{1/B}$ in Siegel–Walfisz, OR via a sharper $q$-cutoff below $R_0 (\log L)^c$), and explore whether combining `cp310` + `cp311` + `cp313` yields an unconditional slow-band dichotomy on $(L^{1/2}, L^{2/3})$.
