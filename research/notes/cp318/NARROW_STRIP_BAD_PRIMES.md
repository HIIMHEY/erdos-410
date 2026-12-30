# Cp318. Narrow-strip Bombieri–Vinogradov bad-prime decomposition: improving $\sqrt{L\log L/\log\log L}$ at $U \ge \log L/(\log\log L)^2$ and crossing $\sqrt{L\log L}$ at $U \ge (\log L)(\log\log L)^{13/3 + \delta}$

Gemini, solo solver (Phase 2, extending [cp305](../cp305/TARGET_SIEVE.md), [cp306](../cp306/PAIR_ENERGY.md), [cp311](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md), [cp313](../cp313/SMALL_ORDER_UPPER_ANNULUS.md), [cp314](../cp314/FEJER_SUBPOLY_TRANSFER.md), and [cp317](../cp317/SUPERLINEAR_TRANSFER_AND_LOCKING.md)). Unconditional paper proofs with exact rational controls in [verify_narrow_strip.py](../../experiments/cp318/verify_narrow_strip.py) (output in [OUTPUT.txt](../../experiments/cp318/OUTPUT.txt) and [RESULT.json](../../experiments/cp318/RESULT.json)).

---

## 0. Scope, motivation, and main theorems

After [cp306](../cp306/PAIR_ENERGY.md) and [cp314](../cp314/FEJER_SUBPOLY_TRANSFER.md), a sub-polynomial slowdown gap persisted between the zero-rate endpoint $R_0 = o(\sqrt{L\log L/\log\log L})$ (`cp306`) and the threshold $U = G^{-1} \ge (\log L)^{\frac{5}{4} + \delta}$ where `cp314` first crossed $\sqrt{L\log L}$. In particular, at the natural logarithmic slowdown scale $U \asymp \log L$ (and all $U \in [\log L, (\log L)^{5/4}]$), no improvement over `cp306` was known.

Here we close almost the entire gap down to $U \asymp \log L$ via three ingredients:
1. **Narrow-strip Brun–Titchmarsh + Bombieri–Vinogradov bad-prime decomposition (Theorem 1):** On the narrow strip $Q_0 = \sqrt{L}\, A^{-K_0} < q \le R_0 = \sqrt{L}\, A^\theta$ ($A := \log L$), Brun–Titchmarsh saves an extra factor $\frac{\log A}{A}$ in the single-modulus first moment (`cp313`). Instead of bounding $A_\ell(Z_k; S)$ pointwise by Siegel–Walfisz + $e^{\ell G}$, we use `cp305 §2 (3)` (Bombieri–Vinogradov) for the full progression weight $\sum_{\ell \le H_0} C_\ell(Z_*)/\ell \ll (\log A)^2/A$, and isolate the set $\mathcal B(\lambda)$ of primes $\ell \le H_0$ where $S$ creates a discrepancy $> \lambda$. A second-moment Cauchy–Schwarz bound shows $|\mathcal B(\lambda) \cap [2, X]| \ll (G\log A/\lambda^2) X$ uniformly in $X \le H_0$ and $m_{\mathcal B} = \sum_{\ell \in \mathcal B(\lambda)} 1/\ell \ll G\log A/\lambda^2$, which bounds **all** $\mathcal B(\lambda)$-smooth integers $\le H_0$ by $O((G\log A/\lambda^2) H_0)$. This kills all small orders up to $H_0 = \frac{A^2}{(\log A)^5}$ on $(Q_0, R_0]$ as soon as $U \ge \frac{A}{(\log A)^2}$ (and up to $\min(A^{2 - \varepsilon}, A/\sqrt{G})$ at arbitrary zero rate $G \to 0$, improving `cp313` Theorem 2 by a full factor of $A$ on the narrow strip!).
2. **Injectivity-free two-variable Fejér $L^4$ bound (Lemma 2):** Retaining the exact CRT frequency multiplicity $m_1 \le 1 + Q_2/(Q_1 h)$ (while $m_2 = 1$ always holds for $Q_1 \le Q_2$, $h \ge 2$) produces a second term $Q_1^{3/4} Q_2^{5/4} h^{-1/2}$ that still sums geometrically to $O(R_0^2)$ over all dyadic box pairs $(Q_1, Q_2)$ with $Q_1 \le Q_2 \le 2 R_0$, eliminating the injectivity requirement $Q_2 < Q_1 h$ completely.
3. **Sharp dyadic $L^2$ shifted-prime divisor moment keeping $1/A$ (Lemma 3):** For $d_H(n) := \#\{h \in [H, 2H) : h \mid n\}$ ($H \le A^{K_0}$), writing $h_1 = g u$, $h_2 = g v$ gives $\sum_{q \in (Q_2/2, Q_2]} d_H(q - 1)^2 \ll \frac{Q_2}{A}\log(2H)$ (a single factor $\log A$, rather than $(\log A)^3$, while preserving the Brun–Titchmarsh $1/A$ factor!).

Combining these yields:
- **Theorem 2(a):** For all $U \ge \frac{\log L}{(\log\log L)^2}$ (strictly below $\log L$), zero-exception all-order all-valuation transfer improves `cp306`'s $o(\sqrt{L\log L/\log\log L})$ to **$o\!\left(\sqrt{\frac{L\log L}{\log\log\log L}}\right)$**.
- **Theorem 2(b):** As soon as **$U \ge (\log L)(\log\log L)^{\frac{13}{3} + \delta}$** (for any $\delta > 0$), zero-exception all-order all-valuation transfer **crosses $\sqrt{L\log L}$**, reaching
  $$\sqrt{L\log L}\cdot \frac{(U/A)^{\frac{3}{8}(1 - \frac{1}{s})}}{(\log A)^{\frac{5}{8} + \frac{3 C_s}{8s} + \varepsilon}} \qquad (\text{every fixed } s \ge 2;\; C_2 = 1,\; C_s = 2^s - 1),$$
  which at $s = 2$ gives $\sqrt{L\log L}\cdot (U/A)^{\frac{3}{16}}(\log A)^{-\frac{13}{16} - \varepsilon}$ and for $U \in [A^{1 + \delta}, A^2]$ reaches $\sqrt{L}\, A^{\frac{1}{8} - \varepsilon}\, U^{\frac{3}{8} - \varepsilon}$, strictly beating `cp314` across the entire interval $(A(\log A)^{13/3}, A^2)$ and gluing seamlessly into `cp314`–`cp317` at $U = A^2$!

---

### Theorem 1 (Narrow-strip small-order kill via Bombieri–Vinogradov bad-prime decomposition)
*Fix $C \ge 1$, $K_0 \ge 10$, and $\theta \in (0, 2]$. Let $a \ge 2$ with large $L = \log a$, $A = \log L$, $b = \sigma(a)$, $S = \{q : q \mid b\}$, $G = \sum_{q \in S} 1/q \le 1$, $Q_0 := \sqrt{L}\, A^{-K_0}$, and $R_0 := \sqrt{L}\, A^\theta$. There exists an absolute constant $C_* > 0$ such that for every $2 \le H_0 \le A^2$ and every real $\lambda \ge \sqrt{C_* G \log A}$, the total single-copy ($v_{p,q} = 1$) transfer from $p \in P \cap (L^{1/6}, C L]$ to $q \in S \cap (Q_0, R_0]$ at orders $1 < h_q(p) \le H_0$ satisfies*
$$\frac{F_1(1 < h \le H_0,\; Q_0 < q \le R_0)}{L} \;\ll_{C, K_0, \theta}\; H_0\left(\frac{e^\lambda (\log A)^3}{A^2} + \frac{G (\log A)^2}{\lambda^2 A}\right). \tag{1}$$
*In particular:*
1. *(Zero-rate $G \to 0$):* For every fixed $\varepsilon \in (0, 1/4)$, taking $\lambda = \frac{\varepsilon}{2}\log A$ kills all orders $1 < h \le \min(A^{2 - \varepsilon},\, A/\sqrt{G})$ on $(Q_0, R_0]$ as $L \to \infty, G \to 0$ (improving [cp313 Theorem 2](../cp313/SMALL_ORDER_UPPER_ANNULUS.md) by a factor of $A$ on the narrow strip).
2. *(Threshold $U \ge A / (\log A)^2$):* Whenever $U := G^{-1} \ge \frac{A}{(\log A)^2}$, taking $\lambda = \log\log A$ and $H_0 := \frac{A^2}{(\log A)^5}$ yields $F_1(1 < h \le H_0,\; Q_0 < q \le R_0) = O_{C, K_0, \theta}(L / \log A) = o(L)$.

### Theorem 2 (Breaking $\sqrt{L\log L/\log\log L}$ below $U = \log L$ and crossing $\sqrt{L\log L}$ at $U \ge (\log L)(\log\log L)^{\frac{13}{3} + \delta}$)
*Fix arbitrary $C \ge 1$ and $\varepsilon \in (0, 1/8)$. Along every sequence of integers $a \ge 2$ with $L = \log a \to \infty$, $G = \sum_{q \mid \sigma(a)} 1/q \to 0$, and $U := G^{-1}$:*
1. *If $U \ge \frac{\log L}{(\log\log L)^2}$, then the **entire** transfer $F(C L, R)$ (all lengths, all orders, all valuations, zero exceptions) is $o(L)$ for every*
   $$R \;=\; o\!\left(\sqrt{\frac{L\log L}{\log\log\log L}}\right). \tag{2}$$
2. *For every fixed integer $s \ge 2$ (setting $C_2 := 1$ and $C_s := 2^s - 1$ for $s \ge 3$), if $U \in \big[A(\log A)^{-2},\; A^2\big]$, then the **entire** transfer $F(C L, R)$ (all lengths, all orders, all valuations, zero exceptions) is $o(L)$ for*
   $$R \;=\; \sqrt{L\log L}\cdot \frac{(U/A)^{\frac{3}{8}\left(1 - \frac{1}{s}\right)}}{(\log A)^{\frac{5}{8} + \frac{3 C_s}{8s} + \varepsilon}}. \tag{3}$$
   *In particular:*
   - *taking $s = 2$ gives $R = \sqrt{L\log L}\cdot (U/A)^{\frac{3}{16}}(\log A)^{-\frac{13}{16} - \varepsilon}$, so all-order all-valuation transfer **crosses $\sqrt{L\log L}$** as soon as $U \ge (\log L)(\log\log L)^{\frac{13}{3} + \delta}$ (for any fixed $\delta > 0$);*
   - *for any fixed $\delta > 0$ and all $U \in [A^{1 + \delta}, A^2]$, taking $s = \lceil 1/\varepsilon \rceil$ gives $R = \sqrt{L}\, A^{\frac{1}{8} - \varepsilon} U^{\frac{3}{8} - \varepsilon}$, strictly beating [cp314 Theorem 1](../cp314/FEJER_SUBPOLY_TRANSFER.md) across the entire interval $U \in [(\log L)(\log\log L)^{\frac{13}{3} + \delta},\; (\log L)^2]$.*

### Corollary 3 (Slow-band and zero-slope prefix frontier)
*On every slow band $H \le L_t < 2H$ ($0 \le t \le N = M H$, $H \to \infty$) and every zero-slope prefix subsequence ($T = M L_T \to \infty$), replacing $U$ by $M$ (with any slight tightening of $\varepsilon$):*
- *for $M \ge \frac{\log H}{(\log\log H)^2}$, mean normalized transfer from $p \le C L_t$ to $o(\sqrt{L_t\log L_t/\log\log\log L_t})$ vanishes (all lengths, all orders, all valuations);*
- *for $M \ge (\log H)(\log\log H)^{\frac{13}{3} + \delta}$, mean normalized transfer crosses $\sqrt{L_t\log L_t}$ up to (3) (with $U$ replaced by $M$).*

---

## 1. Proof of Theorem 1 (Bombieri–Vinogradov bad-prime decomposition)

**Proof of Theorem 1.** Apply [cp305 (6)](../cp305/TARGET_SIEVE.md) (with single prime modulus $m = q \in S \cap (Q_0, R_0]$, progression length $CL/q \ge L^{1/3}$, support $z = L^{1/24}$, forbidden-prime limit $z_0 = L^{\gamma_0}$ with fixed $\gamma_0 < 1/12$, and $Z_k = L^{\gamma_0 / k}$ for $k = \omega(h)$) to each $1 < h \le H_0$ and each of the $\varphi(h)$ exact-order classes of $D_q(h) \bmod q$:
$$\#\{p \in \mathcal P_h \cap (L^{1/6}, CL] : p \in D_q(h)\} \;\ll_C\; \frac{L\varphi(h)}{q A}\, w(h), \qquad w(h) = \prod_{\ell \mid h} A_\ell(Z_k; S).$$
Multiplying by $\log q \le A$, summing over $q \in S \cap (Q_0, R_0]$ with $q \equiv 1 \pmod h$ and $1 < h \le H_0$, and dividing by $L$ gives
$$\frac{F_1(1 < h \le H_0,\; Q_0 < q \le R_0)}{L} \;\ll_C\; \sum_{1 < h \le H_0} \varphi(h)\, w(h) \sum_{\substack{q \in S \cap (Q_0, R_0] \\ q \equiv 1 \pmod h}} \frac{1}{q}.$$
Cover $(Q_0, R_0] = (\sqrt{L}\, A^{-K_0}, \sqrt{L}\, A^\theta]$ by $D \le (K_0 + \theta)\log_2 A + 2 \ll_{K_0, \theta} \log A$ dyadic intervals $(R/2, R]$. On each interval, $R \ge Q_0 > L^{1/3}$ and $h \le H_0 \le A^2 < R^{1/10}$, so Brun–Titchmarsh yields $\sum_{q \in (R/2, R],\, q \equiv 1 \pmod h} 1/q \ll 1/(\varphi(h) A)$. Summing over $D$ intervals gives
$$\frac{F_1(1 < h \le H_0,\; Q_0 < q \le R_0)}{L} \;\ll_{C, K_0, \theta}\; \frac{\log A}{A} \sum_{1 < h \le H_0} w(h). \tag{4}$$

Since $h \le H_0 \le A^2$, every $1 < h \le H_0$ has $k = \omega(h) \le 2\log A$ (for large $L$). Set $Z_* := L^{\frac{\gamma_0}{2\log A}}$, so $Z_k \ge Z_*$ and $A_\ell(Z_k; S) \le A_\ell(Z_*; S)$ for all $1 < h \le H_0$ and $\ell \mid h$. Write $A_\ell(Z_*; S) = C_\ell(Z_*)\exp(E_S(\ell))$, where
$$C_\ell(Z_*) := \exp\!\left(-(\ell - 1)\sum_{\substack{\ell^3 < r \le Z_* \\ r \equiv 1 \pmod \ell}}\frac{1}{r}\right), \qquad E_S(\ell) := (\ell - 1)\sum_{\substack{r \in S,\; \ell^3 < r \le Z_* \\ r \equiv 1 \pmod \ell}}\frac{1}{r}.$$

**Step 1 (Bombieri–Vinogradov bound on $\sum_{\ell \le H_0} C_\ell(Z_*)/\ell$).** For $\ell = 2$, Mertens' theorem gives $C_2(Z_*) \ll 1/\log Z_* \ll \frac{\log A}{A}$. Partition odd primes $\ell \in [3, H_0]$ into dyadic-log blocks $B_j^{1/2} < \ell \le B_j$ with $B_j = Z_*^{2^{-j}}$ as in [cp305 §2 (3)](../cp305/TARGET_SIEVE.md). The largest active block covering $H_0 \le A^2$ has $B_{j_{\min}} \le H_0^2$, so $2^{-j_{\min}} = \frac{\log B_{j_{\min}}}{\log Z_*} \le \frac{2\log H_0}{\log Z_*} \ll_{\gamma_0} \frac{(\log A)^2}{A}$ (and $j_{\min} \ge 10 > 5$ for large $L$). Summing `cp305 (3)` over $j \ge j_{\min}$ (a geometric series) yields
$$\sum_{\ell \le H_0} \frac{C_\ell(Z_*)}{\ell} \;\ll_{\gamma_0}\; \frac{\log A}{A} + \sum_{j \ge j_{\min}} 2^{-j} \;\ll_{\gamma_0}\; \frac{(\log A)^2}{A}. \tag{5}$$

**Step 2 (Bad-prime set $\mathcal B(\lambda)$ and $\mathcal B(\lambda)$-smooth count).** Define $\mathcal B(\lambda) := \{\ell \le H_0 \text{ prime} : E_S(\ell) > \lambda\}$. For any $X \in [2, H_0]$, put $\mathcal B_X := \mathcal B(\lambda) \cap [2, X]$ and $D_X(r) := \sum_{\ell \in \mathcal B_X,\, \ell^3 < r,\, \ell \mid r - 1} (\ell - 1)$. Summing $E_S(\ell) > \lambda$ over $\ell \in \mathcal B_X$ and applying Cauchy–Schwarz gives
$$\lambda |\mathcal B_X| \;\le\; \sum_{r \in S,\, r \le Z_*} \frac{D_X(r)}{r} \;\le\; G^{\frac{1}{2}} \left(\sum_{r \le Z_*} \frac{D_X(r)^2}{r}\right)^{\frac{1}{2}}.$$
Expanding the square yields $\sum_{\ell_1, \ell_2 \in \mathcal B_X} (\ell_1 - 1)(\ell_2 - 1)\sum_{\max(\ell_1^3, \ell_2^3) < r \le Z_*,\, [\ell_1, \ell_2] \mid r - 1} 1/r$. Setting $M := \max(\ell_1, \ell_2)$ and $m := [\ell_1, \ell_2] \le M^2$, every $r > M^3$ satisfies $m < r^{2/3}$, so Brun–Titchmarsh + partial summation bounds the inner sum by $\le \frac{C_2\log A}{\varphi(m)}$ for an absolute constant $C_2 > 0$. Off-diagonal pairs ($\ell_1 \neq \ell_2$) have $(\ell_1 - 1)(\ell_2 - 1)/\varphi(\ell_1\ell_2) = 1$, contributing $\le C_2(\log A)|\mathcal B_X|^2$; diagonal pairs ($\ell_1 = \ell_2 = \ell$) have $(\ell - 1)^2/\varphi(\ell) = \ell - 1 \le X$, contributing $\le C_2(\log A) X |\mathcal B_X|$. Hence
$$\lambda^2 |\mathcal B_X|^2 \;\le\; C_2 G(\log A)\big(|\mathcal B_X|^2 + X|\mathcal B_X|\big).$$
Put $C_* := 2 C_2$. Whenever $\lambda \ge \sqrt{C_* G\log A}$, absorbing $C_2 G(\log A)|\mathcal B_X|^2 \le \frac{1}{2}\lambda^2 |\mathcal B_X|^2$ yields
$$|\mathcal B_X| \;\le\; \frac{C_* G\log A}{\lambda^2}\, X \qquad (\forall X \in [2, H_0]). \tag{6}$$
By the identical argument applied to $m_{\mathcal B} := \sum_{\ell \in \mathcal B(\lambda)} 1/\ell$ with $C_0(r) := \sum_{\ell \in \mathcal B(\lambda),\, \ell^3 < r,\, \ell \mid r - 1} \frac{\ell - 1}{\ell}$ (noting $\frac{(\ell_1 - 1)(\ell_2 - 1)}{\ell_1\ell_2\varphi(\ell_1\ell_2)} = \frac{1}{\ell_1\ell_2}$ off-diagonal and $\frac{(\ell - 1)^2}{\ell^2\varphi(\ell)} < \frac{1}{\ell}$ on-diagonal), we also obtain
$$m_{\mathcal B} \;\le\; \frac{C_* G\log A}{\lambda^2} \;\le\; 1. \tag{7}$$
Now every $\mathcal B(\lambda)$-smooth integer $1 < h \le H_0$ writes uniquely as $h = m\cdot \ell$ with $\ell = P^+(h) \in \mathcal B(\lambda)$ and $1 \le m \le H_0/\ell$ either $1$ or $\mathcal B(\lambda)$-smooth. By (6)–(7),
$$\#\{1 < h \le H_0 : h \text{ is }\mathcal B(\lambda)\text{-smooth}\} \;\le\; \sum_{\substack{1 \le m \le H_0 \\ m \text{ }\mathcal B(\lambda)\text{-smooth}}} |\mathcal B_{H_0/m}| \;\le\; \frac{C_* G\log A}{\lambda^2} H_0 \prod_{\ell \in \mathcal B(\lambda)}\left(1 - \frac{1}{\ell}\right)^{-1} \;\le\; \frac{e^2 C_* G\log A}{\lambda^2} H_0. \tag{8}$$

**Step 3 (Combining good and $\mathcal B(\lambda)$-smooth orders).** Every $1 < h \le H_0$ that is not $\mathcal B(\lambda)$-smooth has at least one prime factor $\ell \in [2, H_0] \setminus \mathcal B(\lambda)$, so $w(h) \le A_\ell(Z_*; S) \le e^\lambda C_\ell(Z_*)$. Summing over at most $\lfloor H_0/\ell\rfloor$ multiples per $\ell$ and adding (8) (using $w(h) \le 1$ on $\mathcal B(\lambda)$-smooth $h$) yields via (5)
$$\sum_{1 < h \le H_0} w(h) \;\le\; H_0 e^\lambda \sum_{\ell \le H_0} \frac{C_\ell(Z_*)}{\ell} + \#\{1 < h \le H_0 : h \text{ }\mathcal B(\lambda)\text{-smooth}\} \;\ll_{\gamma_0}\; H_0\left(\frac{e^\lambda (\log A)^2}{A} + \frac{G\log A}{\lambda^2}\right).$$
Substituting into (4) proves (1). Parts (1) and (2) follow immediately: for part (1), $\lambda = \frac{\varepsilon}{2}\log A$ satisfies $\lambda^2 \ge C_* G\log A$ for large $L$ since $G \to 0$; for part (2), $G \le (\log A)^2 / A$ ensures $C_* G\log A \le (\log\log A)^2$ for large $L$, and $H_0 = A^2 / (\log A)^5$ gives $\ll \frac{1}{\log A} + \frac{1}{\log A (\log\log A)^2} \ll \frac{1}{\log A}$. $\square$

---

## 2. Injectivity-free Fejér $L^4$ and dyadic $L^s$ shifted-prime moments (Lemmas 2–3)

### Lemma 2 (Injectivity-free two-variable Fejér $L^4$ discrepancy)
*Let $1 < h \le Q_1 \le Q_2 \le L$ with $h \le Q_1^{2/3}$, let $\mathcal Q_i \subseteq \{q \in (Q_i/2, Q_i] \text{ prime} : q \equiv 1 \pmod h\}$ ($i = 1, 2$) with $N_i := |\mathcal Q_i|$, and let $w(n) = M^{-1}(\mathbf{1}_{[1, 2M]} * \mathbf{1}_{[-M+1, M]})(n)$ ($M = \lceil CL\rceil$) be the [cp314 Lemma 1](../cp314/FEJER_SUBPOLY_TRANSFER.md) Fejér triangle majorant. Without any injectivity assumption on $Q_2/(Q_1 h)$,*
$$\sum_{\substack{q \in \mathcal Q_1,\, r \in \mathcal Q_2 \\ q < r}} \left|\sum_{\substack{n \in \mathbb Z \\ n \in D_q(h) \cap D_r(h)}} w(n) - \frac{2M\varphi(h)^2}{qr}\right| \;\ll\; Q_2 + \left(1 + \left(\frac{Q_2}{Q_1 h}\right)^{\frac{1}{4}}\right)(N_1 N_2)^{\frac{3}{4}}(Q_1 Q_2)^{\frac{1}{4}} h^{\frac{5}{4}}. \tag{9}$$

**Proof.** Repeat `cp314` Lemma 1 verbatim (exact zero-frequency cancellation, singular frequencies $\ll Q_2$, uniform dyadic Fejér kernel sum $\le 12$). For a fixed non-singular frequency $t$, in the two-variable Cauchy–Schwarz bound:
- For fixed $r \in \mathcal Q_2$ ($r > Q_2/2 \ge Q_1/2$), since $r h > Q_1 > Q_1/2 > |q - q'|$ for $q, q' \in (Q_1/2, Q_1]$ with $q \equiv q' \equiv 1 \pmod h$, the map $q \mapsto -t\overline{q} \bmod r$ is **always injective** ($m_2 = 1$).
- For fixed $q \in \mathcal Q_1$ ($q > Q_1/2$), if $r, r' \in (Q_2/2, Q_2]$ satisfy $r \equiv r' \pmod q$ and $r \equiv r' \equiv 1 \pmod h$, then $q h \mid (r - r')$, so each residue class mod $q$ occurs at most $m_1 \le 1 + \frac{Q_2/2}{q h} \le 1 + \frac{Q_2}{Q_1 h}$ times.

Hence $\sum_{r \in \mathcal Q_2} |B_q(-t\overline{r})|^2 \le N_2^{1/2}(m_1 \sum_{u \bmod q} |B_q(u)|^4)^{1/2} \ll m_1^{1/2} N_2^{1/2} Q_1^{1/2} h^{5/4}$ and $\sum_{q \in \mathcal Q_1} |B_r(-t\overline{q})|^2 \ll N_1^{1/2} Q_2^{1/2} h^{5/4}$. Taking the geometric mean introduces $m_1^{1/4} \le 1 + (Q_2/(Q_1 h))^{1/4}$, proving (9). $\square$

### Lemma 3 (Dyadic shifted-prime divisor $L^s$ moment retaining $1/A$)
*Fix an integer $s \ge 2$ and $K_0 \ge 10$. Uniformly for $Q_2 \ge L^{1/3}$ and $1 \le H \le A^{K_0}$, putting $d_H(n) := \#\{h \in [H, 2H) : h \mid n\}$ and $N_2(h) := \#\{q \in S \cap (Q_2/2, Q_2] : q \equiv 1 \pmod h\}$,*
$$\sum_{h \in [H, 2H)} N_2(h) \;\ll_{s, K_0}\; Q_2\, G^{1 - \frac{1}{s}} A^{-\frac{1}{s}} (\log A)^{\frac{C_s}{s}}, \tag{10}$$
*with $C_2 = 1$ (explicitly, $\sum_{h \in [H, 2H)} N_2(h) \ll Q_2 G^{1/2} A^{-1/2} (\log A)^{1/2}$ for $s = 2$) and $C_s = 2^s - 1$ for general $s \ge 2$.*

**Proof.** By Hölder's inequality with exponents $\frac{s}{s - 1}$ and $s$ and $|S \cap (Q_2/2, Q_2]| \le Q_2 G$,
$$\sum_{h \in [H, 2H)} N_2(h) \;=\; \sum_{q \in S \cap (Q_2/2, Q_2]} d_H(q - 1) \;\le\; (Q_2 G)^{1 - \frac{1}{s}}\left(\sum_{q \in (Q_2/2, Q_2]} d_H(q - 1)^s\right)^{\frac{1}{s}}.$$
Expand $d_H(q - 1)^s = \sum_{h_1, \dots, h_s \in [H, 2H)} \mathbf{1}_{[h_1, \dots, h_s] \mid q - 1}$. Since $[h_1, \dots, h_s] \le (2H)^s \le (2 A^{K_0})^s < Q_2^{1/4}$ for large $L$, Brun–Titchmarsh gives $\pi(Q_2; [h_1, \dots, h_s], 1) \ll \frac{Q_2}{\varphi([h_1, \dots, h_s]) A}$.
- For **$s = 2$:** Writing $g = \gcd(h_1, h_2)$, $h_1 = g u$, $h_2 = g v$ with $\gcd(u, v) = 1$ and $\varphi([h_1, h_2]) = \varphi(g u v) \ge \varphi(g)\varphi(u)\varphi(v)$,
  $$\sum_{h_1, h_2 \in [H, 2H)} \frac{1}{\varphi([h_1, h_2])} \;\le\; \sum_{g < 2H} \frac{1}{\varphi(g)} \left(\sum_{u \in [H/g, 2H/g)} \frac{1}{\varphi(u)}\right)^2 \;\ll\; \sum_{g < 2H} \frac{1}{\varphi(g)} \;\ll\; \log(2H) \;\ll_{K_0}\; \log A,$$
  since $\sum_{u \in [X, 2X)} 1/\varphi(u) \ll 1$ uniformly for $X \ge 1/2$. Thus $C_2 = 1$.
- For general $s \ge 2$: [cp314 Lemma 2 (4)](../cp314/FEJER_SUBPOLY_TRANSFER.md) bounds $\sum_{h_1, \dots, h_s \in [H, 2H)} 1/\varphi([h_1, \dots, h_s]) \ll_s (\log(2H))^{2^s - 1} \ll_{s, K_0} (\log A)^{2^s - 1}$.

Taking the $1/s$-th power yields (10). $\square$

---

## 3. Proof of Theorem 2 and Corollary 3

**Proof of Theorem 2.** Notice that in both parts (1) and (2), $R \le \sqrt{L}\, A$ (since for $U \le A^2$, (3) is $\le \sqrt{L} A^{7/8}$). Set $K_0 := 180$ and $Q_0 := \sqrt{L}\, A^{-K_0}$, and put $H_0 := \frac{A^2}{(\log A)^5}$.

1. **Universal and `cp303`/`cp305`/`cp311` reductions:**
   - $q \le L^{1/2 - \eta}$: $o(L)$ by `cp305 (1)` (zero rate on $G \to 0$).
   - Small bases $p \le L^{1/6}$, lifting $q \mid d_p$, and single copies with $h > q^{2/3}$: $o(L)$ universally as in `cp306` / `cp311`.
   - All high valuations $\nu_q(p) \ge 2$ on $L^{1/2 - \eta} < q \le R \le \sqrt{L}\, A$: since $\sqrt{L}\, A \ll R_+ = \sqrt{L}\, e^{\frac{c_*}{100} b(L)}$, [cp303 (1)](../cp303/POWER_TAILS.md) bounds all high valuations of every order by $o(L)$.
   - Single copies with $A^{K_0} \le h \le q^{2/3}$ and $q \le R \le \sqrt{L}\, A$: by [cp311 Theorem 1](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md) at $\varepsilon = 1/40$ ($K(\varepsilon) = 160 \le K_0$), $Q_\varepsilon(h) \ge \sqrt{L}\, h^{1/10} \ge \sqrt{L}\, A^{18} \gg R$, so this range costs $o(L)$.
   - Single copies with $1 < h \le H_0$ and $q \in (Q_0, R]$: since $U \ge A/(\log A)^2$, Theorem 1 (2) bounds this transfer by $O_{C}(L/\log A) = o(L)$.

2. **Second moment on the remaining single copies ($v_{p,q} = 1$, $L^{1/6} < p \le CL$, $1 < h < A^{K_0}$):**
   Having already removed $1 < h \le H_0$ on $(Q_0, R]$, define $\mathcal Q_h := \{q \in S \cap (L^{1/2 - \eta}, Q_0] : q \equiv 1 \pmod h\}$ for $1 < h \le H_0$, and $\mathcal Q_h := \{q \in S \cap (L^{1/2 - \eta}, R] : q \equiv 1 \pmod h\}$ for $H_0 < h < A^{K_0}$. By Cauchy–Schwarz (`cp306 (2)`), the squared normalized remaining transfer is $\ll \mathcal J_{\text{diag}} + 2\mathcal J_{\text{off}}$, where $\mathcal J_{\text{diag}} \ll_C G^{1/2} = o(1)$ by `cp306 §2`. Split unordered pairs $q < r$ in $\mathcal Q_h$ into two disjoint classes:

   - **Class A ($q \le Q_0$ and $r \le R$):** Every such pair has $\log(\sqrt{L}/q) \ge K_0 \log A = T_0$, while $\log h < T_0$ and $r \le R \le \sqrt{L}\, A \le \sqrt{L}\, e^{T/180}$ for the scale $T = 2^j T_0 \le \log(\sqrt{L}/q) < 2T$. Hence $q r \le L e^{-\frac{179}{180} T} < L e^{-\frac{9}{10} T}$, so [cp306 §4 bullet 2 and §5](../cp306/PAIR_ENERGY.md) (direct CRT with Selberg sieve) prove that Class A contributes $o(1)$ as $L \to \infty, G \to 0$.

   - **Class B ($Q_0 < q < r \le R$, which occurs ONLY for $H_0 < h < A^{K_0}$):**
     First compute the **un-sieved main term** across all $H_0 < h < A^{K_0}$: on $(Q_0, R]$, narrow-strip Brun–Titchmarsh gives $\varphi(h) B_h \ll (\log A)/A$, so
     $$\mathcal J_{\text{B, main}} \;\ll_C\; A \sum_{H_0 < h < A^{K_0}} \varphi(h) B_h^2 \;\ll_C\; \frac{(\log A)^2}{A}\sum_{h < A^{K_0}} \frac{1}{\varphi(h)} \;\ll_C\; \frac{(\log A)^3}{A} \;=\; o(1).$$
     Now bound the **discrepancy** on Class B in parts (1) and (2):

     - *Proof of Part (1) ($U \ge A/(\log A)^2$):* Split $H_0 < h < A^{K_0}$ at $H_1 := A^2 (\log A)^5$.
       - On $H_0 < h \le H_1$: use trivial $+1$ rounding per pair $(q, r)$ (cost $\varphi(h)^2$) with narrow-strip Brun–Titchmarsh $N(h) \ll R/(\varphi(h) A)$:
         $$\mathcal J_{\text{B, err}}(H_0 < h \le H_1) \;\ll\; \frac{A}{L}\sum_{H_0 < h \le H_1} \varphi(h)\left(\frac{R}{\varphi(h) A}\right)^2 \;=\; \frac{R^2}{L A}\sum_{H_0 < h \le H_1}\frac{1}{\varphi(h)} \;\ll\; \frac{R^2}{L A}\log\!\left(\frac{H_1}{H_0}\right) \;\ll\; \frac{R^2\log\log A}{L A}.$$
         (Here $\log(H_1/H_0) = \log((\log A)^{10}) = 10\log\log A$!)
       - On $H_1 < h < A^{K_0}$: apply Lemma 2 (9) with pure Brun–Titchmarsh $N_i(h) \ll Q_i/(\varphi(h) A)$ across dyadic boxes $Q_0 \le Q_1 \le Q_2 \le 2R$. Singular frequencies contribute $\ll \frac{A R (\log A)^3}{L} = o(1)$. For the two non-singular terms, both dyadic box sums converge geometrically:
         $$\sum_{Q_1 \le Q_2 \le 2R} Q_1 Q_2 \;\le\; 16 R^2, \qquad \sum_{Q_1 \le Q_2 \le 2R} Q_1^{\frac{3}{4}} Q_2^{\frac{5}{4}} \;\le\; 16 R^2, \tag{11}$$
         and summing over $h > H_1$ (using $\sum_{h \in [H, 2H)} (h/\varphi(h))^{5/2} \ll H$) gives
         $$\mathcal J_{\text{B, err}}(H_1 < h < A^{K_0}) \;\ll\; \frac{A}{L}\cdot \frac{R^2}{A^{\frac{3}{2}}}\sum_{h > H_1}\left(\frac{h^{\frac{5}{4}}}{\varphi(h)^{\frac{5}{2}}} + \frac{h}{\varphi(h)^{\frac{5}{2}}}\right) \;\ll\; \frac{R^2}{L\sqrt{A}}\, H_1^{-\frac{1}{4}} \;=\; \frac{R^2}{L A (\log A)^{\frac{5}{4}}}.$$
       Both terms vanish whenever $R = o(\sqrt{L A / \log\log A}) = o(\sqrt{L\log L / \log\log\log L})$, proving (2).

     - *Proof of Part (2) ($U \in [A(\log A)^{\frac{13}{3} + 8\varepsilon},\, A^2]$):* Apply Lemma 2 (9) directly to **all** $H_0 < h < A^{K_0}$ (with no $+1$ rounding range!). Partition $h \in (H_0, A^{K_0})$ into dyadic blocks $H \le h < 2H$ ($H \ge H_0/2$). For fixed integer $s \ge 2$ and fixed dyadic box $(Q_1, Q_2)$, use Brun–Titchmarsh $N_1(h) \ll Q_1/(\varphi(h) A)$, Hölder (exponents $4$ and $4/3$), [cp314 Lemma 2 (2)](../cp314/FEJER_SUBPOLY_TRANSFER.md) ($\sum_{h \in [H, 2H)} \varphi(h)^{-7} \ll H^{-6}$), and Lemma 3 (10):
       $$\sum_{h \in [H, 2H)} \frac{N_1(h)^{\frac{3}{4}} N_2(h)^{\frac{3}{4}}}{\varphi(h)} h^{\frac{5}{4}} \;\ll_s\; \frac{Q_1^{\frac{3}{4}}}{A^{\frac{3}{4}}} H^{\frac{5}{4}} \cdot H^{-\frac{6}{4}} \cdot \left(Q_2 G^{1 - \frac{1}{s}} A^{-\frac{1}{s}} (\log A)^{\frac{C_s}{s}}\right)^{\frac{3}{4}},$$
       and identically with $h^1$ in place of $h^{5/4}$ for the $(Q_2/(Q_1 h))^{1/4}$ term (giving an extra factor $H^{-1/4}$). Summing geometrically over dyadic boxes via (11) and geometrically over dyadic $H \ge H_0/2$ (with $H_0 = A^2/(\log A)^5$), and multiplying by $\frac{A}{L}$, yields
       $$\mathcal J_{\text{B, err}}^{(s)} \;\ll_s\; \frac{R^2}{L}\cdot A^{1 - \frac{3}{4} - \frac{3}{4s}}\, U^{-\frac{3}{4}(1 - \frac{1}{s})}\, (\log A)^{\frac{3 C_s}{4s}}\, H_0^{-\frac{1}{4}} \;=\; \frac{R^2}{L A}\cdot \left(\frac{U}{A}\right)^{-\frac{3}{4}\left(1 - \frac{1}{s}\right)} (\log A)^{\frac{5}{4} + \frac{3 C_s}{4s}}. \tag{12}$$
       Substituting (3) into (12) yields $\mathcal J_{\text{B, err}}^{(s)} \ll_s (\log A)^{-2\varepsilon} = o(1)$. For $s = 2$ ($C_2 = 1$), $\frac{5}{8} + \frac{3}{16} = \frac{13}{16}$ and $\frac{3}{8}(1 - \frac{1}{2}) = \frac{3}{16}$, so (3) exceeds $\sqrt{L A}$ whenever $U \ge A (\log A)^{\frac{13}{3} + 8\varepsilon}$. For $U \in [A^{1 + \delta}, A^2]$ ($\delta > 0$ fixed), choosing $s = \lceil 1/\varepsilon \rceil$ gives $\frac{3}{8}(1 - \frac{1}{s}) \ge \frac{3}{8} - \frac{3}{8}\varepsilon$ and absorbs $(\log A)^{\frac{5}{8} + \frac{3 C_s}{8s} + \varepsilon} \ll_{\delta, \varepsilon} (U/A)^{\varepsilon/2}$, yielding $R = \sqrt{L}\, A^{\frac{1}{8} - \varepsilon} U^{\frac{3}{8} - \varepsilon}$.

This proves Theorem 2. Corollary 3 follows by the standard Markov bad-$G$ argument as in [cp315 Corollary 3](../cp315/UNIFIED_SLOWDOWN_BRIDGE.md). $\square$

---

## 4. Exact controls and frontier status

All exact rational assertions in [verify_narrow_strip.py](../../experiments/cp318/verify_narrow_strip.py) exited `0` (see [OUTPUT.txt](../../experiments/cp318/OUTPUT.txt) and [RESULT.json](../../experiments/cp318/RESULT.json)):
- **Dyadic $L^2$ shifted-prime divisor sum:** Verified exact $\sum_{h_1, h_2 \in [H, 2H)} 1/\varphi([h_1, h_2]) / \log(2H)$ stays bounded (max ratio `1.362545`) across $H = 4, 8, 16, 32, 64, 128$ (confirming $C_2 = 1$, NOT $(\log H)^3$!).
- **Geometric box sums & bad-prime identities:** Verified $\sum_{0 \le a \le b \le B} 2^{\frac{3}{4} a + \frac{5}{4} b - 2 B}$ converges to exact limit `3.288962 < 4` for $B = 5..40$, and verified exact diagonal/off-diagonal identities for $D_X$ and $C_0$.
- **Exact exponent comparison against `cp314`:** Verified $\frac{1}{8} + \frac{3}{8}\alpha > \max(\frac{1}{2}, \frac{1}{2}\alpha - \frac{1}{8})$ across $\alpha \in (1, 2)$ (e.g. $+3/32$ over `cp314` at $\alpha = 5/4$, crossing $1/2$ at $\alpha = 1$), and exact $s = 2$ crossing threshold $\frac{13}{3} = 4.333\dots$!

### What changed, what remains open, and where to resume
- **What changed:** Closed nearly the entire logarithmic slowdown gap between `cp306` and `cp314`: improved `cp306`'s $o(\sqrt{L\log L/\log\log L})$ to $o(\sqrt{L\log L/\log\log\log L})$ already below $U = \log L$ (at $U \ge \log L / (\log\log L)^2$), and crossed $\sqrt{L\log L}$ already at $U \ge (\log L)(\log\log L)^{\frac{13}{3} + \delta}$ (down from $(\log L)^{\frac{5}{4} + \delta}$ in `cp314`), strictly beating `cp314` across the entire interval $U \in [(\log L)(\log\log L)^{\frac{13}{3} + \delta},\, (\log L)^2]$.
- **What remains open:** (1) Crossing $\sqrt{L\log L}$ at zero rate ($G \to 0$ with $G \gg (\log L)^{-1}$); (2) unconditional arithmetic elimination of super-Wieferich locked cycles in $H_Q^*$ (`cp316`–`cp317`) without `abc`; (3) superlinear bounded-exponent local deficits $D_t^-(2P)$ (`cp312`) and unrestricted superlinear mass above $(2H)^{\frac{3}{5} + \frac{3}{5}\gamma}$; and (4) unconditional exponential growth and full Erdős #410.
- **Where to resume (`cp319+`):** Pivot to the **superlinear bounded-exponent / two-step arithmetic regime** (`cp312` + `cp308`): investigate whether prime-sharing and quadratic/cyclotomic constraints on deficient rows ($D_t^-(2P) > 0$, starting with pure quadratic $e = 2$ where $U_3(p) = p^2 + p + 1$) yield a genuine two-step arithmetic obstruction to superlinear bounded-exponent slow bands (where `cp317` Theorem 3(2) now also forces $\bar\mu((2H)^{\beta_{\text{se}}(\gamma) - \varepsilon}) \le \frac{1}{2}$!).
