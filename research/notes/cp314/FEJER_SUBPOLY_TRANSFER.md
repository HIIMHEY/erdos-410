# Cp314. Fejér-smoothed pair discrepancy and all-order all-valuation transfer beyond $\sqrt{L\log L}$ in the sub-polynomial slowdown regime

Gemini, solo solver (Phase 2, extending [cp306](../cp306/PAIR_ENERGY.md), [cp311](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md), and [cp313](../cp313/SMALL_ORDER_UPPER_ANNULUS.md)). Unconditional paper proofs with exact Python controls in [verify_fejer_subpoly.py](../../experiments/cp314/verify_fejer_subpoly.py) (output in [OUTPUT.txt](../../experiments/cp314/OUTPUT.txt) and [RESULT.json](../../experiments/cp314/RESULT.json)).

---

## 0. Scope, motivation, and main theorem

For full sublinear inputs $p \le C L$ ($L = \log a$, $b = \sigma(a)$, $S = \{q : q \mid b\}$, $G = \sum_{q \in S} 1/q$, $A = \log L$), prior all-order all-valuation transfer bounds leave a wide gap across the entire **sub-polynomial slowdown regime** $M = L^{o(1)}$ (including every polylogarithmic slowdown $M = (\log L)^B$ and every stretched-log slowdown $M = \exp((\log L)^c)$):
- [cp305 §6 (8)](../cp305/TARGET_SIEVE.md) has cutoff $(L M)^{1/2 - \varepsilon}$, which stays strictly below $L^{1/2 - \varepsilon}$ whenever $M = L^{o(1)}$;
- [cp306 Theorem (1)(i)](../cp306/PAIR_ENERGY.md) stops at $R_0 = o(\sqrt{L\log L / \log\log L})$ regardless of $M$, because its leftover small-order range $h < A^{512}$ dispenses with both the sieve and $q \in S$;
- [cp311](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md) and [cp313](../cp313/SMALL_ORDER_UPPER_ANNULUS.md) leave an order gap between $H_*(L, G)$ and $A^{K(\varepsilon)}$ when $M = L^{o(1)}$.

Here we close that entire intermediate-order gap cleanly using three ingredients:
1. **Exact Fejér triangle majorant** $w(n) = M^{-1}(\mathbf{1}_{[1, 2M]} * \mathbf{1}_{[-M+1, M]})(n)$ ($M = \lceil CL \rceil$) on the un-sieved ($v = 1$) off-diagonal pair count, eliminating both the $O(1)$ zero-frequency rounding error and the entire $\log L$ loss from $\sum_{1 \le |t| \le qr/2} 1/|t|$ (uniform kernel sum $\le 12$ across every dyadic box pair $(Q_1, Q_2)$).
2. **Truncated-divisor $L^s$ Euler majorant** on $\tau_{2H}(q - 1) = \#\{1 < h < 2H : h \mid q - 1\}$ together with the convergent moment $\sum_{h \in [H, 2H)} \varphi(h)^{-7} \ll H^{-6}$, saving $G^{\frac{3}{4}(1 - 1/s)} A^{-\frac{3}{4}(1 + 1/s)} H^{-\frac{1}{4}}$ inside the two-variable $L^4$ Fourier error.
3. **Gluing all four order ranges with zero gaps:** `cp313` Theorem 2 on $1 < h \le H_1$, Fejér + $G$-weighted $L^4$ on $H_1 < h \le H_2$, `cp311` Theorem 1 on $H_2 < h \le q^{2/3}$, `cp311` Proposition 1 (single copies) + `cp303 (1)` (all high valuations up to $R_+ = \sqrt{L} e^{\frac{c_*}{100} b(L)}$) on $h > q^{2/3}$.

### Theorem 1 (All-order all-valuation transfer beyond $\sqrt{L\log L}$)
*Fix arbitrary $C \ge 1$, $\xi \in (0, 1/4)$, and $\varepsilon \in (0, 1/72)$. Along every sequence of integers $a \ge 2$ with $L = \log a \to \infty$ and $G = \sum_{q \mid \sigma(a)} 1/q \to 0$, let $U = U(a)$ be any parameter satisfying $1 \le U \le G^{-1}$ and $\log U = o((\log L)^{1/3})$. Then the **entire** transfer $\sum v_{p,q}\log q$ (all lengths $d_p$, all orders $h_q(p)$, all valuations $v_{p,q} \ge 1$) from $p \le C L$ to*
$$q \;\le\; \max\!\left(\frac{\sqrt{L\log L}}{\log\log L},\; \sqrt{L}\,\frac{U^{\frac{1}{2} - \xi}}{(\log L)^{\frac{1}{8} + \varepsilon}}\right) \tag{1}$$
*is $o(L)$.*

### Corollary 2 (Slow bands and zero-slope prefixes in the sub-polynomial regime)
*Fix $C \ge 1$, $\xi \in (0, 1/4)$, $\varepsilon \in (0, 1/72)$, and any function $\psi(x) \to \infty$.*
1. *On any slow band $H \le L_t < 2H$ ($0 \le t \le N = M H$, $H \to \infty$, $M \to \infty$), putting $\widetilde M := \min\!\big(M,\; \exp((\log H)^{1/3}/\psi(H))\big)$, the mean normalized transfer (all lengths, all orders, all valuations) from $p \le C L_t$ to $q \le \sqrt{L_t}\,\widetilde M^{\frac{1}{2} - \xi}(\log L_t)^{-\frac{1}{8} - \varepsilon}$ vanishes. In particular, for every polylogarithmic slowdown $M = (\log H)^B$ with $B > \frac{5}{4}$, the cutoff $\sqrt{L_t}(\log L_t)^{\frac{B}{2} - \frac{1}{8} - O(\xi, \varepsilon)}$ strictly beats `cp306`'s $\sqrt{L_t\log L_t}/\log\log L_t$ by a power of $\log L_t$.*
2. *On every zero-slope prefix subsequence $T = M L_T \to \infty$ ($M \to \infty$), the same vanishing mean holds at cutoff $q \le \sqrt{L_t}\,\widetilde M(L_t)^{\frac{1}{2} - \xi}(\log L_t)^{-\frac{1}{8} - \varepsilon}$, where $\widetilde M(x) := \min\!\big(M,\; \exp((\log x)^{1/3}/\psi(x))\big)$.*

---

## 1. Exact Fejér triangle majorant and uniform dyadic kernel bound

### Lemma 1 (Fejér-smoothed pair count without $\log L$ loss)
*Let $M := \lceil C L \rceil \ge 1$, $1 < h \le Q_1 \le Q_2 \le L$ with $Q_2 < Q_1 h$, and let $\mathcal Q_i \subseteq \{q \in (Q_i/2, Q_i] \text{ prime} : q \equiv 1 \pmod h,\; h \le q^{2/3}\}$ ($i = 1, 2$) with $N_i := |\mathcal Q_i| \le Q_i/h$. Define the Fejér triangle weight on $\mathbb Z$ by*
$$w(n) := \frac{1}{M}\sum_{x=1}^{2M}\sum_{y=-M+1}^{M} \mathbf{1}_{x + y = n}.$$
*Then $w(n) \ge \mathbf{1}_{[1, M]}(n)$ for all $n \in \mathbb Z$, and*
$$\sum_{\substack{q \in \mathcal Q_1,\; r \in \mathcal Q_2 \\ q < r}} \#\big(D_q(h) \cap D_r(h) \cap [1, M]\big) \;\le\; \sum_{\substack{q \in \mathcal Q_1,\; r \in \mathcal Q_2 \\ q < r}}\frac{4 M \varphi(h)^2}{qr} + O\!\left(Q_2 + (N_1 N_2)^{\frac{3}{4}}(Q_1 Q_2)^{\frac{1}{4}} h^{\frac{5}{4}}\right). \tag{2}$$

**Proof.** Clearly $w(n) \ge 0$ for all $n \in \mathbb Z$. For every $n \in [1, M]$ and every $y \in [-M + 1, 0]$, $x := n - y \in [n, n + M - 1] \subseteq [1, 2M]$, giving at least $M$ representations, so $w(n) \ge 1$. Moreover $\widehat{w}(0) = \sum_{n \in \mathbb Z} w(n) = 4M$, and for every $\theta \notin \mathbb Z$,
$$|\widehat{w}(\theta)| = \frac{1}{M}\left|\sum_{x=1}^{2M} e(x\theta)\right|\left|\sum_{y=-M+1}^{M} e(y\theta)\right| \;\le\; \frac{1}{M}\min\!\left(2M,\; \frac{1}{2\|\theta\|}\right)^2.$$
For each pair $q < r$ in $\mathcal Q_1 \times \mathcal Q_2$, expanding $\mathbf{1}_{D_q(h)}(n)\mathbf{1}_{D_r(h)}(n)$ modulo $qr$ gives the **exact** identity
$$\sum_{n \in \mathbb Z} w(n)\mathbf{1}_{D_q(h)}(n)\mathbf{1}_{D_r(h)}(n) = \frac{4 M \varphi(h)^2}{qr} + \frac{1}{qr}\sum_{1 \le |t| \le qr/2} B_q(-t\overline{r})B_r(-t\overline{q})\,\widehat{w}\!\left(\frac{t}{qr}\right), \tag{3}$$
where $t \equiv u r + w' q \pmod{qr}$ ($-qr/2 < t \le qr/2$).

Put $K_{M, qr}(t) := \frac{1}{M qr}\min\!\big(2M, \frac{qr}{2|t|}\big)^2 \ge \frac{1}{qr}|\widehat{w}(t/(qr))|$.
- **Singular frequencies ($q \mid t$ or $r \mid t$):** For $t = q k$ ($1 \le |k| \le r/2$), $K_{M, qr}(qk) = \frac{1}{q}\cdot\frac{1}{Mr}\min\!\big(2M, \frac{r}{2|k|}\big)^2$. Splitting at $T_r := \frac{r}{4M}$ gives $\sum_{1 \le |k| \le T_r} \frac{4M}{r} \le 2$ and $\sum_{|k| > T_r} \frac{r}{4Mk^2} \le 4$ (also $\le \frac{r}{4M}\cdot\frac{\pi^2}{3} < 4$ if $T_r < 1$), so $\sum_{1 \le |k| \le r/2} K_{M, qr}(qk) \le \frac{6}{q}$. Bounding $|B_q(0)|, |B_r| \le \varphi(h) \le h$ and summing over $\mathcal Q_1 \times \mathcal Q_2$ yields $\ll Q_1^{-1} N_1 N_2 h^2 \le Q_2$; symmetrically $r \mid t$ gives $O(Q_1) \le O(Q_2)$.
- **Non-singular frequencies ($q \nmid t$ and $r \nmid t$):** Because $\frac{1}{4}Q_1 Q_2 < qr \le Q_1 Q_2$, every pair $(q, r) \in \mathcal Q_1 \times \mathcal Q_2$ and $1 \le |t| \le Q_1 Q_2/2$ satisfies
  $$K_{M, qr}(t) \;\le\; \overline K_{M, Q_1 Q_2}(t) := \min\!\left(\frac{16 M}{Q_1 Q_2},\; \frac{Q_1 Q_2}{4 M t^2}\right).$$
  Splitting at $T'_* := \frac{Q_1 Q_2}{8M}$ gives $\sum_{1 \le |t| \le Q_1 Q_2/2} \overline K_{M, Q_1 Q_2}(t) \le 4 + 8 = 12$ uniformly. Pulling $\overline K_{M, Q_1 Q_2}(t)$ outside the $(q, r)$-sum and applying the injective two-variable $L^4$ bound $S_h(t) \ll (N_1 N_2)^{3/4}(Q_1 Q_2)^{1/4} h^{5/4}$ from [cp311 Lemma 3 (6)](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md) (valid since $Q_2 < Q_1 h$, independent of $t$) yields (2). $\square$

---

## 2. Truncated-divisor $L^s$ moment and proof of Theorem 1

### Lemma 2 (Truncated-divisor $L^s$ moment and $\varphi^{-7}$ sum)
1. *For every fixed integer $s \ge 2$ and real $2 \le H \le Q^{\frac{1}{2s}}/2$, setting $\tau_{2H}(n) := \#\{1 < h < 2H : h \mid n\}$,*
   $$\sum_{Q/2 < q \le Q} \tau_{2H}(q - 1)^s \;\ll_s\; \frac{Q}{\log Q}\,(\log(2H))^{2^s - 1}, \tag{4}$$
   *and hence for any subset $S$ with $G = \sum_{q \in S} 1/q$,*
   $$\sum_{h \in [H, 2H)} \#\{q \in S \cap (Q/2, Q] : q \equiv 1 \pmod h\} \;\ll_s\; Q\, G^{1 - \frac{1}{s}} (\log Q)^{-\frac{1}{s}} (\log(2H))^{\frac{2^s - 1}{s}}. \tag{5}$$
2. *For all $H \ge 1$, $\sum_{h \in [H, 2H)} \varphi(h)^{-7} \ll H^{-6}$.*

**Proof.**
**(1)** Expanding $\tau_{2H}(q - 1)^s$ gives $\sum_{1 < h_1, \dots, h_s < 2H} \#\{q \in (Q/2, Q] : q \equiv 1 \pmod{\operatorname{lcm}(h_1, \dots, h_s)}\}$. Since $\operatorname{lcm}(h_1, \dots, h_s) \le (2H)^s \le Q^{1/2}$, Brun–Titchmarsh gives $\ll \frac{Q}{\varphi(\operatorname{lcm}(h_1, \dots, h_s))\log Q}$ per tuple. At each prime $p < 2H$, there are exactly $(a + 1)^s - a^s$ tuples $(a_1, \dots, a_s) \in \{0, \dots, a\}^s$ with $\max a_i = a \ge 1$, so
$$\sum_{1 \le h_1, \dots, h_s < 2H} \frac{1}{\varphi(\operatorname{lcm}(h_1, \dots, h_s))} \;\le\; \prod_{p < 2H}\left(1 + \sum_{a \ge 1}\frac{(a + 1)^s - a^s}{\varphi(p^a)}\right) \;\ll_s\; (\log(2H))^{2^s - 1}$$
by Mertens' theorem (as the $a = 1$ term is $(2^s - 1)/(p - 1)$ and $a \ge 2$ contributes $O_s(p^{-2})$). This proves (4). Applying Hölder's inequality to $\sum_{q \in S \cap (Q/2, Q]} \tau_{2H}(q - 1)$ with $|S \cap (Q/2, Q]| \le Q G$ proves (5).

**(2)** Writing $(h/\varphi(h))^7 = \prod_{p \mid h}(1 + (p - 1)^{-1})^7 = \sum_{d \mid h} \mu^2(d) g_7(d)$ with $g_7(p) = (1 + (p - 1)^{-1})^7 - 1 = O(1/p)$, summing over $1 \le h < 2H$ gives $\le 2H\prod_p (1 + g_7(p)/p) \ll H$. Dividing by $H^7$ on $[H, 2H)$ proves (2). $\square$

### Proof of Theorem 1 and Corollary 2
Put $M_0 := U^{\frac{1}{2} - \xi} A^{-\frac{1}{8} - \varepsilon}$ and $R := \sqrt{L}\, M_0$. If $R \le R_0 = \sqrt{L\log L}/\log\log L$, the claim is [cp306 (1)(i)](../cp306/PAIR_ENERGY.md). Assume $R > R_0$ (so $M_0 > 1$, $U > A^{1/4} \to \infty$, and $\log(2 M_0) \le \log(2U) = o(A^{1/3})$, whence $R = \sqrt{L}\exp(o(A^{1/3})) \ll R_+ = \sqrt{L}e^{\frac{c_*}{100} b(L)}$). Set
$$H_1 := U^{1 - \xi}, \qquad H_2 := \max\!\left(A^{\lceil 4/\varepsilon \rceil},\; M_0^9\right), \qquad s := \lceil 4/\xi \rceil \ge 16.$$
Check all parameter inequalities for large $L$:
- $H_1 G^{1 - \xi/2} \le U^{1 - \xi} U^{-(1 - \xi/2)} = U^{-\xi/2} \to 0$ and $H_1 = L^{o(1)} \ll L^{1/12}$;
- $2 M_0 = 2 U^{\frac{1}{2} - \xi} A^{-\frac{1}{8} - \varepsilon} < U^{1 - \xi} = H_1$, so every dyadic pair $(Q_1, Q_2)$ in $(R_0, R]$ satisfies $Q_2/Q_1 \le 2 M_0 < H_1$;
- $(2 H_2)^s = L^{o(1)} \ll L^{1/4} < R_0^{1/2}$;
- for $h > H_2$ with $h \le q^{2/3}$, $L^{1/2} h^{\frac{1}{8} - \varepsilon} \ge L^{1/2} M_0^{9(\frac{1}{8} - \varepsilon)} > L^{1/2} M_0 = R$ (since $\varepsilon < 1/72$).

Now partition ALL transfers from $p \le C L$ to $q \le R$ (all lengths, all valuations):
1. **$q \le R_0$:** $o(L)$ by `cp306 (1)(i)`.
2. **Lifting ($q \mid d_p$, $q > R_0$) and small bases ($p \le L^{1/6}$):** $O(L^{1/2}A) + o(L)$ as in `cp311` Theorem 1 (since $R < L^{2/3}$).
3. **All high valuations ($\nu_q(p) \ge 2$, $R_0 < q \le R$, ALL orders $h$ including $h > q^{2/3}$):** Since $V^4 < R_0 < R < R_+$, [cp303 (1)](../cp303/POWER_TAILS.md) gives $O(L V^{-1/2}) = o(L)$.
4. **Orders $1 < h \le H_1$:** $o(L)$ by [cp313 Theorem 2](../cp313/SMALL_ORDER_UPPER_ANNULUS.md) (since $H_1 \le \min(L^{\delta/3}, G^{-(1 - \xi)})$).
5. **Orders $H_2 < h \le q^{2/3}$:** $o(L)$ by [cp311 Theorem 1](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md) (since $h \ge A^{\lceil 4/\varepsilon \rceil}$ and $R < L^{1/2} h^{\frac{1}{8} - \varepsilon}$).
6. **Single copies with $h > q^{2/3}$:** $o(L)$ universally by [cp311 Proposition 1](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md).
7. **Remaining single copies ($v_{p,q} = 1$, $L^{1/6} < p \le C L$, $R_0 < q \le R$, $H_1 < h \le H_2$):**
   Using Cauchy–Schwarz as in `cp306 (2)`, bound the squared normalized transfer by $\ll \mathcal J_{\text{diag}} + 2\mathcal J_{\text{off}}$.
   - *Diagonal:* `cp305 (6)` at $q \le R < L^{0.51}$ gives $\mathcal J_{\text{diag}} \ll_C G^{1/2} \to 0$.
   - *Off-diagonal (un-sieved Fejér majorant):* Apply Lemma 1 across the $O((\log(2 M_0))^2)$ ordered dyadic box pairs $(Q_1, Q_2)$ covering $R_0 < q < r \le R$, and partition $(H_1, H_2]$ into dyadic blocks $H \le h < 2H$:
     - **Main term:** On $(R_0, R]$, Brun–Titchmarsh gives $\varphi(h) B_h \ll \frac{\log(2 M_0)}{A}$ (as $h \le H_2 = L^{o(1)}$). Hence
       $$\mathcal J_{\text{off, main}} \;\ll_C\; \frac{A}{L}\sum_{H_1 < h \le H_2} \frac{4 C L \varphi(h) B_h^2}{1} \;\ll_C\; \frac{(\log(2 M_0))^2 \log(2 H_2)}{A} \;=\; o(1),$$
       since $\log(2 M_0), \log(2 H_2) = o(A^{1/3})$.
     - **Singular error:** $\ll \frac{A}{L}(\log(2 M_0))^2 R \log(2 H_2) = L^{-\frac{1}{2} + o(1)} = o(1)$.
     - **Non-singular $L^4$ Fejér error:** For each dyadic box pair $(Q_1, Q_2)$ and each dyadic block $H \le h < 2H$, apply Brun–Titchmarsh $N_1(h) \ll \frac{Q_1}{\varphi(h) A}$ together with Hölder (exponents $4$ and $4/3$) and Lemma 2 (1)–(2):
       $$\sum_{h \in [H, 2H)} \frac{(N_1(h) N_2(h))^{\frac{3}{4}}}{\varphi(h)} \;\ll\; \left(\frac{Q_1}{A}\right)^{\frac{3}{4}}\left(\sum_{h \in [H, 2H)} \frac{1}{\varphi(h)^7}\right)^{\frac{1}{4}}\left(\sum_{h \in [H, 2H)} N_2(h)\right)^{\frac{3}{4}}$$
       $$\ll_s\; \left(\frac{Q_1}{A}\right)^{\frac{3}{4}} H^{-\frac{3}{2}} \left(Q_2 G^{1 - \frac{1}{s}} A^{-\frac{1}{s}} (\log(2H))^{\frac{2^s - 1}{s}}\right)^{\frac{3}{4}}.$$
       Multiplying by $\frac{A}{L}(Q_1 Q_2)^{\frac{1}{4}} H^{\frac{5}{4}}$ and summing over $O((\log(2 M_0))^2)$ box pairs and dyadic blocks $H \ge H_1/2$ (geometric convergence $\sum H^{-1/4}(\log(2H))^{O_s(1)} \ll_s H_1^{-1/4}(\log(2H_1))^{O_s(1)}$) yields
       $$\mathcal J_{\text{off, err}} \;\ll_{C, s}\; M_0^2 (\log(2 M_0))^2\, G^{\frac{3}{4}(1 - \frac{1}{s})}\, A^{\frac{1}{4} - \frac{3}{4s}}\, H_1^{-\frac{1}{4}}\, (\log(2 H_1))^{\frac{2^s}{s}}.$$
       Since $s = \lceil 4/\xi \rceil$, $G \le U^{-1}$, $H_1 = U^{1 - \xi}$, and $M_0 = U^{\frac{1}{2} - \xi} A^{-\frac{1}{8} - \varepsilon}$, the net exponent of $U$ is $2(\frac{1}{2} - \xi) - \frac{3}{4}(1 - \frac{1}{s}) - \frac{1}{4}(1 - \xi) \le -\frac{7}{4}\xi + \frac{3}{16}\xi < -\frac{3}{2}\xi$, and the net exponent of $A$ is $-2\varepsilon - \frac{3}{4s} < -2\varepsilon$. Hence $\mathcal J_{\text{off, err}} \ll_{C, \xi} U^{-\frac{3}{2}\xi} A^{-2\varepsilon}(\log(2U))^{O_\xi(1)} \to 0$.

This proves Theorem 1. For Corollary 2, on a slow band $H \le L_t < 2H$ of length $N = M H$ (or zero-slope prefix $T = M L_T$), $\frac{1}{N}\sum G_{t+1} \ll 1/M$. Discarding the $O(M^{-\eta})$ fraction of dates with $G_{t+1} > M^{-1 + \eta}$ (choosing $\eta \ll \xi$) and applying Theorem 1 with $U = \min(M^{1 - \eta}, \exp((\log L_t)^{1/3}/\psi(L_t)))$ (after omitting the $o(T)$ initial prefix dates with bounded $L_t$) proves both parts of Corollary 2. $\square$

---

## 3. Exact controls and frontier status

All assertions in [verify_fejer_subpoly.py](../../experiments/cp314/verify_fejer_subpoly.py) exited `0` (see [OUTPUT.txt](../../experiments/cp314/OUTPUT.txt) and [RESULT.json](../../experiments/cp314/RESULT.json)):
- **Fejér majorant:** Verified $w(n) \ge 1$ on $[1, M]$ and $\sum w(n) = 4M$ for $M \in \{10, 37, 100\}$; verified exact DFT identity (3) (`error = 0.0`) on $(q, r, h, M) = (19, 37, 3, 25)$; verified uniform sums $\max \sum K_{M, qr}(t) = 3.974 \le 6$, $\max \sum \overline K_{M, Q_1 Q_2}(t) = 7.937 \le 12$, and $\max q\sum K_{M, qr}(qk) = 3.163 \le 6$.
- **Truncated-divisor Euler majorant & $\varphi^{-7}$:** Verified the exact Euler product bound for $s = 2$ ($33.794 \le 263.964$) and $s = 3$ ($114.583 \le 7147.746$), and verified $\max H^6 \sum_{h \in [H, 2H)} \varphi(h)^{-7} = 194.794 \le 2 \cdot 1208.034$ up to $H = 4096$.
- **Exponents:** Verified negative $U$-exponent for all $\xi$ with $s = \lceil 4/\xi \rceil$ and the exact threshold $B = 5/4$ where $M = (\log H)^B$ beats $\sqrt{L\log L}$.

### What changed, what remains open, and where to resume
- **What changed:** Closed the entire sub-polynomial slowdown transfer gap for full sublinear inputs $p \le C L$ (all lengths, all orders, all valuations), pushing the all-order cutoff beyond `cp306`'s $\sqrt{L\log L}/\log\log L$ to $\sqrt{L}\, U^{\frac{1}{2} - \xi} (\log L)^{-\frac{1}{8} - \varepsilon}$ for any $U \le \min(G^{-1}, \exp(o((\log L)^{1/3})))$, strictly beating both `cp305 §6` (8) and `cp306` whenever $M \ge (\log H)^{\frac{5}{4} + \delta}$.
- **What remains open:** (1) Pushing the **zero-rate** ($G \to 0$ arbitrarily slowly, $G \gg (\log L)^{-1}$) all-order endpoint past $\sqrt{L\log L}/\log\log L$; (2) extending the stretched-log ceiling $\exp(o((\log L)^{1/3}))$ toward $\exp(c b(L))$ (where the un-sieved main term $(\log M_0)^2\log H_2 / A$ currently bites); (3) high valuations above $R_+$ at $h > q^{1/2+\varepsilon}$, the top sublinear band $(L^{2/3}, L)$, and superlinear suppliers $p > L$; and (4) unconditional exponential growth and full Erdős #410.
- **Where to resume (`cp315+`):** Investigate whether combining `cp314` (sub-polynomial slowdowns), `cp313` (power slowdowns $M = H^\gamma$), `cp310` ($L^{2/3}$ static graph & Heavy-Light locking), and `cp312` (localized superlinear deficit forcing) yields a new unified slow-band dichotomy or pushes the stretched-log ceiling $\exp(o((\log L)^{1/3}))$ higher by re-introducing the Selberg sieve $w_T(h)$ on the Fejér main term.
