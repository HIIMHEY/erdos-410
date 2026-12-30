# Cp297. Uniform Composite-Length Selberg $\Lambda^2$ Sieve for $U_d(p)$ and Growing-Exponent Extinction on Unrestricted Slow Bands

Unconditional solo solver results (Phase 2, Unrestricted Slow Band; independent audit pending). No `abc` hypothesis, no width bound, no weight-floor assumption, and no bounded-exponent assumption is used. All residue counts ($\omega_d(q) = \gcd(d, q - 1)$ on `4,128` pairs), exact rational `Fraction` Selberg $\Lambda^2$ diagonalizations ($|\lambda_m| \le 1$, $S_1 S_2 \le G(z)$, exact remainder product bound for composite $d \in \{9, 15, 21\}$), Jensen/Montgomery–Vaughan dyadic harmonic & log-harmonic constants, Rankin and remainder thresholds ($X \ge 500$, $M \ge 100$), exceptional-modulus avoidance counts (`62,001` pairs), and empirical prime counts up to $X = 300{,}000$ are verified in [verify_composite_sieve.py](../../experiments/cp297/verify_composite_sieve.py) ([CP297_RECEIPT.json](../../experiments/cp297/CP297_RECEIPT.json)).

Building directly on [cp291 SELBERG_SIEVE_AND_MESOSCOPIC_FUSION.md](../cp291/SELBERG_SIEVE_AND_MESOSCOPIC_FUSION.md) (audited in [cp292 AUDIT_CP289_291.md](../cp292/AUDIT_CP289_291.md) and [cp293 OUTPUT_CUTOFF.md](../cp293/OUTPUT_CUTOFF.md)), this note upgrades the prime-length Selberg sieve for $\Phi_\ell(p)$ to **arbitrary odd composite lengths $d = e_p + 1 \ge 3$ and growing divisor sets $\mathcal{H} \subseteq \{h \mid d : h > 1\}$**, eliminating the $\tau_\ell$ exponential blow-up in the remainder term via Montgomery–Vaughan's unconditional Brun–Titchmarsh theorem and breaking past `cp291`'s bounded-exponent barrier on unrestricted slow bands:

1. **Explicit Master Composite-Length Selberg $\Lambda^2$ Sieve (Proposition 1) and Fixed-Length Theorem (Theorem 1).** For every odd $d \ge 3$ and every nonempty divisor subset $\mathcal{H} \subseteq \{h \mid d : h > 1\}$ of size $k = |\mathcal{H}|$ with $H_{\max} = \max \mathcal{H}$,
   \[
      \#\bigl\{p \le X : p \text{ prime},\; P^-(U_d(p)) > Y\bigr\}
      \;\le\; \frac{17\, X}{(\log X)\,\exp\bigl(\Sigma(\mathcal{H}; Y')\bigr)}
   \]
   uniformly with **explicit absolute constants** for $X \ge 500$, $Y' = \min(Y, X^{1/(264 k)}) \ge 3$, $k \le \frac{\log X}{264\log\log(16 X)}$, and $H_{\max} \le \exp\bigl(\frac{\log Y'}{\log\log(16 Y')}\bigr)$, where $\Sigma(\mathcal{H}; Y') := \sum_{h \in \mathcal{H}} \varphi(h)\sum_{H_{\max} < q \le Y',\, q \equiv 1 \pmod h} \frac{1}{q}$. For any fixed odd $d \ge 3$, elementary Mertens in APs yields the sharp $(\log Y')^{-(\tau(d) - 1)}$ decay (Theorem 1), upgrading `cp291` Theorem 1 from $(\log Y')^{-1}$ to $(\log Y')^{-(\tau(d) - 1)}$.
2. **Uniform Growing-Length Bounds via Siegel–Walfisz and Effective Landau–Page (Theorem 2).**
   - *Siegel–Walfisz regime (zero exceptional modulus):* For any fixed $A_0 > 0$, $\varepsilon \in (0, \frac{1}{2})$, and $\mathcal{H} \subseteq \{h \mid d : 1 < h \le (\log Y')^{A_0}\}$ of size $k$, $\#\{p \le X : P^-(U_d(p)) > Y\} \le \frac{17\, X}{(\log X)(c_1(A_0, \varepsilon)\log Y')^{(1 - \varepsilon) k}}$.
   - *Effective Landau–Page regime (moduli up to $\exp(c_1 (\log Y')^{1/4})$):* Avoiding the single possible exceptional real primitive conductor $r_1(Q) \ge 3$, any odd $d_0 \mid d$ with $d_0 \le \exp(c_1 (\log Y')^{1/4})$ and $\tau^*(d_0) := \min_{p \mid d_0} \tau(d_0 / p^{v_p(d_0)}) - 1 \ge k \ge 1$ (for squarefree $d_0$, $\tau^*(d_0) = 2^{\omega(d_0) - 1} - 1$) satisfies $\#\{p \le X : P^-(U_d(p)) > Y\} \le \frac{17\, X}{(\log X)(c_2 \log Y')^{k / 2}}$ with **effective** absolute constants $c_1, c_2, Y_0 > 0$.
3. **Unconditional Growing-Exponent & Composite-Length Extinction on Unrestricted Slow Bands (Theorem 3).** On every nonempty dyadic slow band $[l, r) = [s(H), s(2H))$ of length $N = M H$ ($U := \min(M, H)$):
   - *Fixed odd divisor $d_0 \ge 3$:* $\frac{1}{N}\sum_{t = l}^{r - 1} \mu_t^{\le D,\, (d_0)}(L_t \Psi) \ll_{d_0} \frac{D \Psi}{\max(1, \log U)^{\tau(d_0) - 1}} + \frac{1}{\max(1, \log M)^2}$ for all $D \ge 2, \Psi \ge 1$, giving an unconditional exponential-growth criterion whenever $D(u)\Psi(u) = o((\log u)^{\tau(d_0) - 1})$.
   - *Unrestricted growing exponents up to $(\log U)^{1/2 - \delta}$ and ALL composite lengths up to $(\log U)^{4/3 - \delta}$ (zero divisibility hypothesis on $e_p + 1$):* For every fixed $\delta \in (0, \frac{1}{2})$,
     \[
        \frac{1}{N}\sum_{t = l}^{r - 1} \mu_t^{\le (\log U)^{1/2 - \delta}}(L_t) \;\ll_\delta\; (\log U)^{-\frac{3}{2}\delta} + \frac{1}{(\log M)^2},
        \qquad
        \frac{1}{N}\sum_{t = l}^{r - 1} \mu_t^{\le (\log U)^{4/3 - \delta},\, \mathrm{comp}}(L_t) \;\ll_\delta\; (\log U)^{-\min(\delta, 1/12)} + \frac{1}{(\log M)^2}.
     \]
     More generally, for any fixed $A, A_0 > 0$ and $k_0 := \lfloor A + A_0 \rfloor + 1$, all prime powers on $p \le L_t$ with $e_p \le (\log U)^A$ whose length $e_p + 1$ has an odd divisor $d_0 \le (\log U)^{A_0}$ with $\tau(d_0) \ge k_0 + 1$ carry $O_{A, A_0}((\log U)^{-\eta/2} + (\log M)^{-2}) \to 0$ mean mass.
   - *Super-polynomial / near-exponential smooth-length extinction (beating `cp291` Theorem 2's gain bound $M/\log H$ across the entire regime $1 \ll M \le \exp(c_3\sqrt{\log H \log\log H})$):* Setting $Y_* := \min(M/(\log M)^2, H^{1/(264 k)})$ and $Q_* := \exp(c_1 (\log Y_*)^{1/4})$, the mass on $p \le L_t \Psi$, $e_p \le D$ having a squarefree odd divisor $d_0 \mid (e_p + 1)$ with $d_0 \le Q_*$ and $2^{\omega(d_0) - 1} - 1 \ge k$ is at most $\frac{9\, D \Psi\, Q_*}{(c_2 \log Y_*)^{k/2}} + \frac{5}{(\log M)^2}$. On `cp291` §3's critical near-exponential band $M = (\log H)^B$ ($B > 0$, where `cp291` Theorem 2's gain bound is blind to $D \ge \log H$ at $B = 2$ and blind even to $D = 2$ for $B \le 1$), this extinguishes all $D \Psi \le (\log H)^A$ (any fixed $A > 0$) whenever $e_p + 1$ has a squarefree odd divisor $d_0 \le Q_*$ with $\omega(d_0) \ge (1 + o(1))\log_2\log\log H$.

---

## 1. Notation and Statements

Maintain the notation of [cp291](../cp291/SELBERG_SIEVE_AND_MESOSCOPIC_FUSION.md): for $a > 1$, $L := \log a$, $g_a := \log(\sigma(a)/a)$, $x_{a,p} := e\log p$ for $p^e \parallel a$, $U_d(x) := (x^d - 1)/(x - 1) = \prod_{1 < h \mid d} \Phi_h(x)$, $P^-(m) := \min\{q \text{ prime} : q \mid m\}$ ($m \ge 2$), $\tau(m) := \sum_{h \mid m} 1$, and $\omega(m) := \#\{q \text{ prime} : q \mid m\}$. For an odd integer $d_0 \ge 3$, define the exceptional-avoidance divisor count
\[
   \tau^*(d_0) \;:=\; \min_{p \mid d_0} \tau\!\left(\frac{d_0}{p^{v_p(d_0)}}\right) - 1 \;=\; \min_{p \mid d_0} \frac{\tau(d_0)}{v_p(d_0) + 1} - 1.
\]
Note that $\tau^*(d_0) = 2^{\omega(d_0) - 1} - 1$ whenever $d_0$ is squarefree, and $\tau^*(d_0) \ge 1$ whenever $\omega(d_0) \ge 2$. Along an orbit $a_t = \sigma^t(n)$ ($n > 1$), set $L_t := \log a_t$, and for $H \ge 16$ let $[l, r) := [s(H), s(2H))$ be a nonempty dyadic band with $L_t \in [H, 2H)$ for all $t \in [l, r)$, length $N := r - l$, slowdown factor $M := N / H$, and $U := \min(M, H)$.

Define the restricted mass shares on $p \le X$:
\[
   \mu_a^{\le D}(X) := \frac{1}{L}\sum_{\substack{p^e \parallel a \\ p \le X,\; e \le D}} x_{a,p}, \qquad
   \mu_a^{\le D,\, (d_0)}(X) := \frac{1}{L}\sum_{\substack{p^e \parallel a \\ p \le X,\; e \le D \\ d_0 \mid (e + 1)}} x_{a,p}, \qquad
   \mu_a^{\le D,\, \mathrm{comp}}(X) := \frac{1}{L}\sum_{\substack{p^e \parallel a \\ p \le X,\; e \le D \\ e + 1\text{ odd composite}}} x_{a,p},
\]
and for parameters $Q \ge 3$, $k \ge 1$,
\[
   \mu_a^{\le D,\, (Q, \tau \ge k + 1)}(X) := \frac{1}{L}\sum_{\substack{p^e \parallel a \\ p \le X,\; e \le D \\ \exists\, d_0 \mid (e+1)\text{ odd}:\; d_0 \le Q,\; \tau(d_0) \ge k + 1}} x_{a,p},
   \qquad
   \mu_a^{\le D,\, (Q, \tau^* \ge k)}(X) := \frac{1}{L}\sum_{\substack{p^e \parallel a \\ p \le X,\; e \le D \\ \exists\, d_0 \mid (e+1)\text{ odd}:\; d_0 \le Q,\; \tau^*(d_0) \ge k}} x_{a,p}.
\]

**Proposition 1 (Explicit Master Composite-Length Selberg $\Lambda^2$ Sieve).** *Let $d \ge 3$ be an odd integer and let $\mathcal{H} \subseteq \{h \mid d : h > 1\}$ be nonempty, with $k := |\mathcal{H}| \ge 1$ and $H_{\max} := \max\mathcal{H}$. Let $X \ge 500$ and $Y \ge 3$ be real numbers, and set $Y' := \min\bigl(Y,\, X^{1/(264 k)}\bigr)$. Assume*
\[
   Y' \;\ge\; 3, \qquad k \;\le\; \frac{\log X}{264\log\log(16 X)}, \qquad H_{\max} \;\le\; \exp\!\left(\frac{\log Y'}{\log\log(16 Y')}\right). \tag{1}
\]
*Then*
\[
   \#\bigl\{p \le X : p \text{ prime},\; P^-(U_d(p)) > Y\bigr\}
   \;\le\; \frac{17\, X}{(\log X)\,\exp\bigl(\Sigma(\mathcal{H}; Y')\bigr)},
   \qquad
   \Sigma(\mathcal{H}; Y') \;:=\; \sum_{h \in \mathcal{H}} \varphi(h)\sum_{\substack{H_{\max} < q \le Y' \\ q \equiv 1 \pmod h}} \frac{1}{q}. \tag{2}
\]

**Theorem 1 (Fixed composite odd length $d \ge 3$).** *Fix an odd integer $d \ge 3$. There exists a constant $C_d > 0$ depending only on $d$ such that for all real $X \ge 2$ and all real $Y \ge 2$,*
\[
   \#\bigl\{p \le X : p \text{ prime},\; P^-(U_d(p)) > Y\bigr\}
   \;\le\; C_d\, \frac{X}{(\log X)\,\max\!\left(1,\; \log\min\!\left(Y,\, X^{1/(264(\tau(d) - 1))}\right)\right)^{\tau(d) - 1}}. \tag{3}
\]

**Theorem 2 (Uniform growing-length bounds via Siegel–Walfisz and Landau–Page).**
1. *(Siegel–Walfisz regime, zero exceptional modulus.)* *For every fixed $A_0 > 0$ and $\varepsilon \in (0, \frac{1}{2})$, there exist constants $c_1(A_0, \varepsilon) > 0$ and $Y_1(A_0, \varepsilon) \ge 16$ (depending only on $A_0, \varepsilon$) such that for every odd $d \ge 3$, every $X \ge 500$, every $Y \ge 3$, every integer $k$ with $1 \le k \le \frac{\log X}{264\log\log(16 X)}$ such that $Y' := \min(Y, X^{1/(264 k)}) \ge Y_1(A_0, \varepsilon)$, and every subset $\mathcal{H} \subseteq \{h \mid d : 1 < h \le (\log Y')^{A_0}\}$ of size $|\mathcal{H}| = k$,*
   \[
      \#\bigl\{p \le X : p \text{ prime},\; P^-(U_d(p)) > Y\bigr\}
      \;\le\; \frac{17\, X}{(\log X)\,\bigl(c_1(A_0, \varepsilon)\,\log Y'\bigr)^{(1 - \varepsilon) k}}. \tag{4}
   \]
2. *(Effective Landau–Page regime.)* *There exist **effective** absolute constants $c_1, c_2 > 0$ and $Y_0 \ge 16$ such that for every odd $d \ge 3$, every odd divisor $d_0 \mid d$, every $X \ge 500$, every $Y \ge 3$, and every integer $k$ satisfying*
   \[
      1 \;\le\; k \;\le\; \min\!\left(\tau^*(d_0),\; \frac{\log X}{264\log\log(16 X)}\right),
      \qquad Y' := \min\!\left(Y,\, X^{1/(264 k)}\right) \;\ge\; Y_0,
      \qquad d_0 \;\le\; \exp\!\bigl(c_1 (\log Y')^{1/4}\bigr), \tag{5}
   \]
   *we have*
   \[
      \#\bigl\{p \le X : p \text{ prime},\; P^-(U_d(p)) > Y\bigr\}
      \;\le\; \frac{17\, X}{(\log X)\,\bigl(c_2 \log Y'\bigr)^{k / 2}}. \tag{6}
   \]

**Theorem 3 (Unconditional growing-exponent and composite-length extinction on unrestricted slow bands).** *Fix any seed $n > 1$ ($a_t = \sigma^t(n)$, $L_t = \log a_t$) and let $[l, r) = [s(H), s(2H))$ be any nonempty dyadic band with $H \ge 16$, length $N = M H$, $M \ge 2$, and $U := \min(M, H)$.*
1. *(Fixed odd divisor $d_0 \ge 3$, elementary & effective.)* *For every fixed odd $d_0 \ge 3$, every $D \ge 2$, and every $\Psi \ge 1$,*
   \[
      \frac{1}{N}\sum_{t = l}^{r - 1} \mu_t^{\le D,\, (d_0)}(L_t \Psi)
      \;\ll_{d_0}\; \frac{D \Psi}{\max(1, \log U)^{\tau(d_0) - 1}} + \frac{1}{\max(1, \log M)^2}. \tag{7}
   \]
   *Along every zero-slope subsequence $T_j \to \infty$ ($M_j := T_j / L_{T_j} \to \infty$), putting $u_t := \min(M_j, L_t)$, if $D, \Psi : [1, \infty) \to [1, \infty)$ satisfy $D(u)\Psi(u) = o((\log u)^{\tau(d_0) - 1})$, then $\lim_{j \to \infty} \frac{1}{T_j}\sum_{t < T_j} \mu_t^{\le D(u_t),\, (d_0)}(L_t \Psi(u_t)) = 0$. In particular, for any fixed $E \ge 2$, positive lower time-average mass on $p \le L_t \Psi(L_t)$ with $e_p \le E$, $d_0 \mid (e_p + 1)$, and $\Psi(u) = o((\log u)^{\tau(d_0) - 1})$ forces **unconditional exponential growth** $\liminf_{T \to \infty} L_T / T > 0$.*
2. *(Unrestricted growing exponents and composite lengths via Siegel–Walfisz.)*
   - *For every fixed $\delta \in (0, \frac{1}{2})$ (with **no divisibility condition** on $e_p + 1$),*
     \[
        \frac{1}{N}\sum_{t = l}^{r - 1} \mu_t^{\le (\log U)^{1/2 - \delta}}(L_t)
        \;\ll_\delta\; \max(1, \log U)^{-\frac{3}{2}\delta} + \frac{1}{\max(1, \log M)^2}, \tag{8}
     \]
     *and for every fixed $\delta \in (0, \frac{4}{3})$ (all odd composite lengths $e_p + 1$, including prime squares),*
     \[
        \frac{1}{N}\sum_{t = l}^{r - 1} \mu_t^{\le (\log U)^{4/3 - \delta},\, \mathrm{comp}}(L_t)
        \;\ll_\delta\; \max(1, \log U)^{-\min(\delta,\, 1/12)} + \frac{1}{\max(1, \log M)^2}. \tag{9}
     \]
   - *For any fixed $A > 0$ and $A_0 > 0$, setting $k_0 := \lfloor A + A_0 \rfloor + 1$ and $\eta := k_0 - (A + A_0) \in (0, 1]$,*
     \[
        \frac{1}{N}\sum_{t = l}^{r - 1} \mu_t^{\le (\log U)^A,\, \bigl((\log U)^{A_0},\, \tau \ge k_0 + 1\bigr)}(L_t)
        \;\ll_{A, A_0}\; \max(1, \log U)^{-\eta/2} + \frac{1}{\max(1, \log M)^2}. \tag{10}
     \]
3. *(Effective Landau–Page smooth-length extinction, beating `cp291` gain on near-exponential bands.)* *Let $c_1, c_2, Y_0$ be the effective absolute constants of Theorem 2(2). Suppose $H \ge 500$, $M \ge 100$, $1 \le k \le \frac{\log H}{264\log\log(16 H)}$, and $Y_* := \min\bigl(M/(\log M)^2,\; H^{1/(264 k)}\bigr) \ge Y_0$. Set $Q_* := \exp\bigl(c_1 (\log Y_*)^{1/4}\bigr)$. Then for every $D \ge 2$ and every $\Psi \ge 1$,*
   \[
      \frac{1}{N}\sum_{t = l}^{r - 1} \mu_t^{\le D,\, (Q_*,\, \tau^* \ge k)}(L_t \Psi)
      \;\le\; \frac{9\, D \Psi\, \exp\!\bigl(c_1 (\log Y_*)^{1/4}\bigr)}{(c_2 \log Y_*)^{k / 2}} + \frac{5}{(\log M)^2}. \tag{11}
   \]
   *Consequently:*
   - *On any near-exponential band with $M \ge (\log H)^B$ ($B > 0$ fixed, including $M = \log H$ where `cp291` Theorem 2's gain bound is vacuous and $M = (\log H)^2$ where it is blind to $e_p \ge \log H$), for every fixed $A > 0$, taking $k = \lfloor \frac{4 A \log\log H}{\log\log\log H} \rfloor$ extinguishes all prime powers with $p \le L_t \Psi$, $D \Psi \le (\log H)^A$ whose length $e_p + 1$ has a squarefree odd divisor $d_0 \le Q_*$ with $\omega(d_0) \ge \lceil \log_2(k + 1) \rceil + 1 = (1 + o(1))\log_2\log\log H$.*
   - *Across the entire sub-exponential regime $M \to \infty$ with $\log M \le c_3\sqrt{(\log H)(\log\log H)}$ (for a sufficiently small effective $c_3 > 0$), taking $k = \lfloor \frac{4 \log M}{\log\log M} \rfloor$ gives $(c_2 \log Y_*)^{k/2} / Q_* \ge M^{2 - o(1)}$, strictly dominating `cp291` Theorem 2's gain saving $M / \log H$ by a power of $M$.*

---

## 2. Proofs

### 2.1. Proof of Proposition 1 and Theorem 1

**Lemma 2.1 (Uniform Montgomery–Vaughan dyadic harmonic & log-harmonic bounds).** *For every odd integer $h \ge 3$ and every real $Y' \ge 3$,*
\[
   \varphi(h)\sum_{\substack{h < q \le Y' \\ q \equiv 1 \pmod h}} \frac{1}{q} \;<\; 6 \log\log(16 Y'),
   \qquad
   \varphi(h)\sum_{\substack{h < q \le Y' \\ q \equiv 1 \pmod h}} \frac{\log q}{q} \;<\; 6\log Y' + 6(\log h)\log\log(16 Y'). \tag{12}
\]

*Proof.* Since $h \ge 3$ is odd, the unique integer in $(h, 2h]$ congruent to $1 \pmod h$ is the even composite integer $h + 1 \ge 4$. Hence if $Y' \le 2h$, both sums are empty and (12) is trivial ($\log\log(16 Y') > \log\log 48 > 1.35 > 0$). Assume $Y' > 2h \ge 6$ and put $J := \lfloor \log_2(Y'/h) \rfloor \ge 1$. Partition $(2h, Y']$ into $I_j := (2^j h,\, \min(2^{j+1} h, Y')]$ for $1 \le j \le J$.

By Montgomery–Vaughan (1973, *Mathematika* 20, Theorem 2), for every $x > h$, $\pi(x; h, 1) < \frac{2 x}{\varphi(h)\log(x/h)}$. Since $\min(2^{j+1} h, Y') \le 2^{j+1} h$, the number of primes $q \in I_j$ with $q \equiv 1 \pmod h$ is at most
\[
   \pi(2^{j+1} h; h, 1) \;<\; \frac{2 \cdot 2^{j+1} h}{\varphi(h)\log(2^{j+1})} \;=\; \frac{4 \cdot 2^j h}{\varphi(h)\,(j + 1)\log 2}.
\]
Because $1/t$ is strictly convex on $(0, \infty)$, Jensen's inequality gives $\frac{1}{m} < \int_{m - 1/2}^{m + 1/2}\frac{dt}{t}$ for every integer $m \ge 2$, whence
\[
   \sum_{j = 1}^{J} \frac{1}{j + 1} \;<\; \int_{3/2}^{J + 3/2}\frac{dt}{t} \;=\; \log\!\left(\frac{2 J + 3}{3}\right).
\]
Since $h \ge 3$, $J \le \log_2(Y'/3) = (\log Y' - \log 3)/\log 2$, so $2 J + 3 \le \frac{2\log Y' + \log 8 - \log 9}{\log 2} < \frac{2\log Y'}{\log 2}$; because $3\log 2 = \log 8 > 2$, we obtain $\frac{2 J + 3}{3} < \frac{2}{3\log 2}\log Y' < \log Y'$ and therefore $\sum_{j = 1}^{J}\frac{1}{j + 1} < \log\log Y' < \log\log(16 Y')$.

Since $q > 2^j h$ on $I_j$ and $\frac{4}{\log 2} < 6$, the first bound in (12) follows immediately:
\[
   \varphi(h)\sum_{\substack{h < q \le Y' \\ q \equiv 1 \pmod h}} \frac{1}{q}
   \;<\; \frac{4}{\log 2}\sum_{j = 1}^{J} \frac{1}{j + 1} \;<\; 6\log\log Y' \;<\; 6\log\log(16 Y').
\]
For the second bound, since $2^j h \ge 6 > e$ and $t \mapsto (\log t)/t$ is strictly decreasing on $[e, \infty)$, every $q \in I_j$ obeys $\frac{\log q}{q} < \frac{\log(2^j h)}{2^j h} = \frac{j\log 2 + \log h}{2^j h}$. Multiplying by $\pi(2^{j+1} h; h, 1)$ and summing $1 \le j \le J$ gives
\[
   \varphi(h)\sum_{\substack{h < q \le Y' \\ q \equiv 1 \pmod h}} \frac{\log q}{q}
   \;<\; 4\sum_{j = 1}^{J} \frac{j}{j + 1} + \frac{4\log h}{\log 2}\sum_{j = 1}^{J} \frac{1}{j + 1}
   \;<\; 4 J + 6(\log h)\log\log(16 Y')
   \;<\; 6\log Y' + 6(\log h)\log\log(16 Y'),
\]
since $4 J \le \frac{4}{\log 2}\log Y' < 6\log Y'$. $\square$

**Proof of Proposition 1.** Set $z := X^{1/4}$ and $P(z) := \prod_{q \le z} q$. Notice $Y' \le X^{1/(264 k)} = z^{1/(66 k)} < z$ (since $z = X^{1/4} \ge 500^{1/4} > 4.7$).

1. *Sifting setup and exact residue counts.* For each prime $q \le z$, define $\Omega_q \subset \mathbb{Z}/q\mathbb{Z}$ by
   \[
      \Omega_q := \begin{cases}
         \{0\} \cup \bigcup_{h \in \mathcal{H}} \{a \in \mathbb{F}_q^\times : \Phi_h(a) = 0\}, & H_{\max} < q \le Y', \\
         \{0\}, & \text{otherwise},
      \end{cases}
   \]
   and set $\omega(q) := |\Omega_q|$. Whenever $H_{\max} < q \le Y'$, we have $q \nmid h$ for every $h \in \mathcal{H}$, so $X^h - 1 = \prod_{m \mid h}\Phi_m(X)$ is separable over $\overline{\mathbb{F}}_q$, and the roots of $\Phi_h$ in $\mathbb{F}_q^\times$ are precisely the elements of exact multiplicative order $h$. Since $\mathbb{F}_q^\times$ is cyclic of order $q - 1$, there are $\varphi(h)$ such roots if $h \mid (q - 1)$ and $0$ otherwise; elements of distinct orders $h \in \mathcal{H}$ are pairwise disjoint, and $1 \in \mathbb{F}_q^\times$ has order $1 \notin \mathcal{H}$. Therefore
   \[
      \omega(q) \;=\; 1 + \sum_{\substack{h \in \mathcal{H} \\ h \mid (q - 1)}} \varphi(h) \;\in\; [1, q - 1]
      \qquad (H_{\max} < q \le Y').
   \]
   (For $\mathcal{H} = \{h \mid d : h > 1\}$, this simplifies to $\omega(q) = \gcd(d, q - 1)$.) Thus $1 \le \omega(q) \le q - 1$ for every prime $q \le z$. Every prime $p \le X$ with $P^-(U_d(p)) > Y$ either has $p \le z$ or satisfies $p > z$ and $p \bmod q \notin \Omega_q$ for all $q \le z$ (since $q \mid \Phi_h(p)$ implies $q \mid U_d(p)$ for $1 < h \mid d$, contradicting $P^-(U_d(p)) > Y \ge Y' \ge q$).

2. *Selberg $\Lambda^2$ diagonalization.* Extend $\omega$ multiplicatively to squarefree $m \mid P(z)$, put $g(m) := \omega(m)/m$, $h(q) := (q - \omega(q))/\omega(q) > 0$, and $G(z) := \sum_{m \le z,\, m \mid P(z)} 1/h(m)$. By the exact Selberg $\Lambda^2$ diagonalization of `cp291` Theorem 1 Step 2 (which uses only $1 \le \omega(q) < q$), the optimal weights satisfy $\lambda_1 = 1$, $|\lambda_m| \le 1$, and
   \[
      \#\{p \le X : P^-(U_d(p)) > Y\} \;\le\; z + \frac{X}{G(z)} + |R|,
      \qquad |R| \;\le\; \left(\sum_{\substack{m \le z \\ m \mid P(z)}} \omega(m)\right)^2. \tag{13}
   \]

3. *Partition into $Q_1, Q_2$ and sums over $Q_2$.* Set $Q_2 := \{q \text{ prime} : H_{\max} < q \le Y',\; \omega(q) > 1\}$ and $Q_1 := \{q \le z : q \notin Q_2\}$. Every $q \in Q_2$ has some odd $h \in \mathcal{H}$ with $h \mid (q - 1)$, hence $\varphi(h) \ge 2$ and $\omega(q) - 1 \ge 2$, so $\omega(q) \le \frac{3}{2}(\omega(q) - 1) = \frac{3}{2}\sum_{h \in \mathcal{H},\, h \mid (q - 1)} \varphi(h)$. Summing over $q \in Q_2$ and applying Lemma 2.1 gives
   \[
      \sum_{q \in Q_2} \frac{\omega(q)}{q} \;<\; 9 k \log\log(16 Y'),
      \qquad
      \sum_{q \in Q_2} \frac{\omega(q)\log q}{q} \;<\; 9 k \log Y' + 9 k (\log H_{\max})\log\log(16 Y') \;\le\; 18 k \log Y', \tag{14}
   \]
   using the third hypothesis in (1) in the last step. Likewise, Lemma 2.1 directly gives $\Sigma(\mathcal{H}; Y') < 6 k \log\log(16 Y') \le 6 k \log\log(16 X)$.

4. *Remainder bound.* Factor each squarefree $m \le z$ dividing $P(z)$ uniquely as $m = m_1 m_2$ with $m_1$ $Q_1$-smooth and $m_2$ $Q_2$-smooth. Since $\omega(q) = 1$ on $Q_1$, we have $\omega(m) = \omega(m_2)$, and the count of $m_1 \le z/m_2$ is at most $z/m_2$. Therefore
   \[
      \sum_{\substack{m \le z \\ m \mid P(z)}} \omega(m)
      \;\le\; z \sum_{\substack{m_2 \le z \\ q \mid m_2 \Rightarrow q \in Q_2}} \frac{\mu^2(m_2)\,\omega(m_2)}{m_2}
      \;\le\; z \prod_{q \in Q_2}\left(1 + \frac{\omega(q)}{q}\right)
      \;\le\; z \exp\!\left(\sum_{q \in Q_2} \frac{\omega(q)}{q}\right)
      \;<\; z\, (\log(16 Y'))^{9 k}.
   \]
   Squaring and using $Y' \le X$ and $k \le \frac{\log X}{264\log\log(16 X)}$ yields $|R| < X^{1/2}(\log(16 X))^{18 k} \le X^{1/2 + 18/264} = X^{25/44}$, hence $z + |R| < 2 X^{25/44}$. Meanwhile $\exp(\Sigma(\mathcal{H}; Y')) < (\log(16 X))^{6 k} \le X^{6/264} = X^{1/44}$, so
   \[
      (z + |R|)(\log X)\exp\bigl(\Sigma(\mathcal{H}; Y')\bigr) \;<\; 2 X^{13/22}\log X \;<\; X \qquad (\forall\, X \ge 500),
   \]
   since $X \mapsto X^{9/22}/\log X$ is strictly increasing on $[12, \infty)$ and equals $2.0447\ldots > 2$ at $X = 500$. Thus $z + |R| < \frac{X}{(\log X)\exp(\Sigma(\mathcal{H}; Y'))}$.

5. *Lower bound on $G(z)$ and exact product cancellation.* As in `cp291` Step 4, $G(z) \ge S_1 S_2$ where $S_j := \sum_{m \le \sqrt{z},\, q \mid m \Rightarrow q \in Q_j} \mu^2(m)/h(m)$, and $S_1 \ge \frac{1}{8}(\log X)\prod_{q \in Q_2}(1 - 1/q)$. Put $P_2 := \prod_{q \in Q_2}(1 + 1/h(q))$ and $T_2 := P_2 - S_2$. If $Q_2 = \varnothing$ then $S_2 = P_2 = 1 > \frac{1}{2} P_2$. Otherwise apply Rankin's trick with $\alpha := 1/\log Y'$: since $h(q) + 1 = q/\omega(q)$ and $q^\alpha - 1 \le (e - 1)\alpha\log q$ for $q \le Y'$,
   \[
      \frac{T_2}{P_2}
      \;\le\; z^{-\alpha/2}\prod_{q \in Q_2}\left(1 + \frac{\omega(q)(q^\alpha - 1)}{q}\right)
      \;\le\; \exp\!\left(-\frac{\log X}{8\log Y'} + \frac{e - 1}{\log Y'}\sum_{q \in Q_2}\frac{\omega(q)\log q}{q}\right).
   \]
   By (14) and $Y' \le X^{1/(264 k)}$ (so $\frac{\log X}{8\log Y'} \ge 33 k$), the exponent is less than $(-33 + 18(e - 1)) k < -2 k \le -2 < -\log 2$, whence $S_2 > \frac{1}{2} P_2$. Multiplying $S_1$ and $S_2$, each factor $q \in Q_2$ satisfies $\bigl(1 - \frac{1}{q}\bigr)\bigl(1 + \frac{\omega(q)}{q - \omega(q)}\bigr) = \frac{q - 1}{q - \omega(q)}$, and since $0 < \frac{\omega(q) - 1}{q - 1} < 1$,
   \[
      \log\!\left(\frac{q - 1}{q - \omega(q)}\right) \;=\; -\log\!\left(1 - \frac{\omega(q) - 1}{q - 1}\right) \;>\; \frac{\omega(q) - 1}{q - 1} \;>\; \frac{\omega(q) - 1}{q}.
   \]
   Summing over $q \in Q_2$ gives $\log\prod_{q \in Q_2}\frac{q - 1}{q - \omega(q)} > \sum_{q \in Q_2}\frac{\omega(q) - 1}{q} = \Sigma(\mathcal{H}; Y')$, so $G(z) > \frac{1}{16}(\log X)\exp(\Sigma(\mathcal{H}; Y'))$. Substituting this and the Step 4 bound for $z + |R|$ into (13) yields (2) with $16 + 1 = 17$. $\square$

**Proof of Theorem 1.** Fix odd $d \ge 3$, put $\mathcal{H} := \{h \mid d : h > 1\}$, so $k = \tau(d) - 1 \ge 1$ and $H_{\max} = d$. Choose $Y_0(d) \ge 3$ so that $d \le \exp(\frac{\log Y'}{\log\log(16 Y')})$ for all $Y' \ge Y_0(d)$, and $X_0(d) \ge \max(500, Y_0(d)^{264 k})$ so that $k \le \frac{\log X}{264\log\log(16 X)}$ for all $X \ge X_0(d)$. Cases $X < X_0(d)$ or $Y' < Y_0(d)$ follow from $\pi(X) \ll X/\log X$ by adjusting $C_d$. For $X \ge X_0(d)$ and $Y' \ge Y_0(d)$, Proposition 1 applies; for each $h \in \mathcal{H}$, Mertens' 1874 theorem in arithmetic progressions (see e.g. Williams 1974, *J. Number Theory* 6) gives $\varphi(h)\sum_{d < q \le Y',\, q \equiv 1 \pmod h}\frac{1}{q} = \log\log Y' + O_d(1)$, so $\Sigma(\mathcal{H}; Y') = (\tau(d) - 1)\log\log Y' + O_d(1)$ and (2) gives (3). $\square$

---

### 2.2. Proof of Theorem 2

For any integer $h \ge 1$ and real $2 \le t_0 < Y'$, write $E_h(t) := \theta(t; h, 1) - \frac{t}{\varphi(h)}$, where $\theta(t; h, 1) := \sum_{q \le t,\, q \equiv 1 \pmod h}\log q$. Stieltjes partial summation yields
\[
   \varphi(h)\sum_{\substack{t_0 < q \le Y' \\ q \equiv 1 \pmod h}} \frac{1}{q}
   \;=\; \log\log Y' - \log\log t_0 + \varphi(h)\left[\frac{E_h(t)}{t\log t}\right]_{t_0}^{Y'} + \varphi(h)\int_{t_0}^{Y'} E_h(t)\,\frac{\log t + 1}{t^2 (\log t)^2}\, dt. \tag{15}
\]

**Part 1 (Siegel–Walfisz).** Fix $A_0 > 0$ and $\varepsilon \in (0, \frac{1}{2})$, and set $B := A_0 / \varepsilon$. Choose $Y_1(A_0, \varepsilon) \ge 16$ so that for all $Y' \ge Y_1$, $t_0 := \exp((\log Y')^\varepsilon)$ satisfies $t_0 \ge e$ and $(\log Y')^{A_0} \le \min\bigl(t_0,\, \exp(\frac{\log Y'}{\log\log(16 Y')})\bigr)$. By the Siegel–Walfisz theorem (Davenport, *Multiplicative Number Theory*, 3rd ed., Ch. 22; Iwaniec–Kowalski, *Analytic Number Theory*, Corollary 5.29), there exist $c_0(B), C_0(B) > 0$ such that $|E_h(t)| \le C_0(B)\, t \exp(-c_0(B)\sqrt{\log t})$ for all $t \ge 3$ and all $1 \le h \le (\log t)^B$ (absorbing prime powers $q^m \le t, m \ge 2$ into the error term). For every $h \in \mathcal{H}$, $h \le (\log Y')^{A_0} = (\log t_0)^B \le (\log t)^B$ for all $t \in [t_0, Y']$. Substituting into (15) and using $\varphi(h) \le (\log t)^B$, $\frac{\log t + 1}{t^2(\log t)^2} \le \frac{2}{t^2\log t}$, and the substitution $v = \sqrt{\log t}$ gives
\[
   \varphi(h)\sum_{\substack{H_{\max} < q \le Y' \\ q \equiv 1 \pmod h}} \frac{1}{q}
   \;\ge\; \varphi(h)\sum_{\substack{t_0 < q \le Y' \\ q \equiv 1 \pmod h}} \frac{1}{q}
   \;\ge\; (1 - \varepsilon)\log\log Y' - C_1(A_0, \varepsilon),
\]
where $C_1(A_0, \varepsilon) := 2 C_0(B)\sup_{u \ge 1} u^{B - 1} e^{-c_0(B)\sqrt{u}} + 4 C_0(B)\int_0^\infty v^{2 B - 1} e^{-c_0(B) v}\, dv < \infty$. Summing over $h \in \mathcal{H}$ ($|\mathcal{H}| = k$) and putting $c_1(A_0, \varepsilon) := \exp(-C_1(A_0, \varepsilon)/(1 - \varepsilon))$ gives $\exp(\Sigma(\mathcal{H}; Y')) \ge (c_1(A_0, \varepsilon)\log Y')^{(1 - \varepsilon) k}$, and Proposition 1 yields (4).

**Part 2 (Effective Landau–Page).** By Page's theorem and the classical explicit-formula bound for primes in arithmetic progressions (Davenport, Ch. 14 & Ch. 20, pp. 121–125; Montgomery–Vaughan, *Multiplicative Number Theory I*, Ch. 11, §11.2–11.3; Iwaniec–Kowalski, Theorems 5.26–5.27), there exist **effective** absolute constants $c_0, c_P, C_P > 0$ such that for every cutoff $Q \ge 3$, there is at most one modulus $r_1 = r_1(Q) \in [3, Q]$ (the conductor of an exceptional real primitive character) for which any $h \in [1, Q]$ with $r_1(Q) \nmid h$ can fail to obey
\[
   |E_h(t)| \;\le\; C_P\, t \exp\!\bigl(-c_P\sqrt{\log t}\bigr)
   \qquad \text{for all } t \ge \exp\!\bigl((\log Q / c_0)^2\bigr).
\]
Set $c_1 := \min(c_0, c_P / 2) > 0$, and choose an effective absolute constant $Y_0 \ge 16$ so that for all $Y' \ge Y_0$, $Q := \exp(c_1 (\log Y')^{1/4})$ and $t_0 := \exp((\log Y')^{1/2})$ satisfy $Q \le \min\bigl(t_0,\, \exp(\frac{\log Y'}{\log\log(16 Y')})\bigr)$ and $t_0 \ge e$. For every $t \in [t_0, Y']$, we have $\sqrt{\log t} \ge (\log Y')^{1/4}$, so $Q \le \exp(c_0\sqrt{\log t})$ and $\varphi(h) \le Q \le \exp(\frac{c_P}{2}\sqrt{\log t})$ for every $h \le Q$. Substituting into (15) yields, for every $h \in [3, Q]$ with $r_1(Q) \nmid h$,
\[
   \varphi(h)\sum_{\substack{Q < q \le Y' \\ q \equiv 1 \pmod h}} \frac{1}{q}
   \;\ge\; \frac{1}{2}\log\log Y' - C_P',
   \qquad C_P' := 2 C_P e^{-c_P/2} + \frac{8 C_P}{c_P} e^{-c_P/2}.
\]
Now let $d_0 \mid d$ be odd with $d_0 \le Q$ and $\tau^*(d_0) \ge k \ge 1$. If no exceptional modulus $r_1(Q)$ exists or $r_1(Q) \nmid d_0$, all $\tau(d_0) - 1 \ge \tau^*(d_0)$ nontrivial divisors of $d_0$ avoid $r_1(Q)$. If $r_1(Q) \mid d_0$, pick any prime $p \mid r_1(Q)$ (which exists since $r_1(Q) \ge 3$); then $p \mid d_0$, and every nontrivial divisor $h \mid (d_0 / p^{v_p(d_0)})$ satisfies $p \nmid h$ and hence $r_1(Q) \nmid h$, giving at least $\tau(d_0 / p^{v_p(d_0)}) - 1 \ge \tau^*(d_0) \ge k$ nontrivial divisors avoiding $r_1(Q)$. Choosing any subset $\mathcal{H}$ of $k$ such divisors gives $H_{\max} \le d_0 \le Q$, $\Sigma(\mathcal{H}; Y') \ge k(\frac{1}{2}\log\log Y' - C_P')$, and setting $c_2 := \exp(-2 C_P')$ in Proposition 1 proves (6). $\square$

---

### 2.3. Proof of Theorem 3

On any nonempty dyadic band $[l, r) = [s(H), s(2H))$ ($H \ge 16$, $N = M H$), recall from `cp291` eqs. (15)–(16) that $L_r - L_l < 2 H$ and $L_{r+1} - L_{l+1} < H + \log(1 + 2H) + \log(1 + 3H) < 2 H$ (checked at $H = 16$: $\log 33 + \log 49 < 7.4 < 16$). Thus for any $Y \ge 2$, the fraction of **bad dates** $t \in [l, r)$ on which either $a_t$ is not an odd square or $P^-(a_{t+1}) \le Y$ is at most
\[
   \frac{1}{M H}\left(\frac{4 H}{\log(3/2)} + \left(Y + \frac{1}{2}\right)\cdot 2 H\right) \;<\; \frac{2 Y + 11}{M}. \tag{16}
\]
Whenever $M \ge 100$, setting $Y := M / (\log M)^2 \ge 4.7$ yields $\log Y > \frac{1}{3}\log M$ (at $M = 100$, $\frac{\log Y}{\log M} = 0.3367\ldots > \frac{1}{3}$, strictly increasing on $[21, \infty)$) and $\frac{2 Y + 11}{M} \le \frac{5}{(\log M)^2}$ (since $11 (\log M)^2 / M$ decreases on $[e^2, \infty)$ and equals $2.33\ldots < 3$ at $M = 100$). On every **good date** $t \in [l, r)$, $a_t$ is an odd square (so every $p^e \parallel a_t$ has odd $e + 1 \ge 3$) and $P^-(a_{t+1}) > Y$; if $d_0 \mid (e + 1)$, then $U_{d_0}(p) \mid U_{e+1}(p) \mid a_{t+1}$ and hence $P^-(U_{d_0}(p)) > Y$.

**Part 1.** If $2 \le M < 100$, (7) is trivial (since $\mu_t \le 1$ and $(\log M)^{-2} > 0.047$). For $M \ge 100$, on every good date $t \in [l, r)$ put $X_t := L_t \Psi \ge H$; Theorem 1 gives
\[
   \mu_t^{\le D,\, (d_0)}(L_t \Psi)
   \;\le\; \frac{D \log X_t}{L_t}\,\#\{p \le X_t : P^-(U_{d_0}(p)) > Y\}
   \;\le\; C_{d_0}\,\frac{D \Psi}{\max\!\bigl(1,\, \log\min(Y, X_t^{1/(264(\tau(d_0) - 1))})\bigr)^{\tau(d_0) - 1}}.
\]
Since $\log Y > \frac{1}{3}\log M \ge \frac{1}{3}\log U$ and $\frac{\log X_t}{264(\tau(d_0) - 1)} \ge \frac{\log U}{264(\tau(d_0) - 1)}$, adding the bad-date fraction $\le 5/(\log M)^2$ yields (7). The zero-slope extinction and exponential-growth criterion follow identically to `cp291` Corollary 1.1 Part 1 (choosing $Y_j := \max(2, M_j^{1/2})$, bad dates $O(T_j / M_j^{1/2}) = o(T_j)$, and $u_t = \min(M_j, L_t) \to \infty$ uniformly on $[\epsilon T_j, T_j)$).

**Part 2.** For each of (8)–(10), adjust the implied constant to cover $U < U_0$ (where $U_0 \ge 500$ depends only on the stated fixed parameters), and assume $U = \min(M, H) \ge U_0$ (so $H \ge 500$ and $M \ge 100$). On any good date $t \in [l, r)$, set $X_t := L_t \ge H$ and $Y := M/(\log M)^2$.
- *Proof of (8):* Put $D_1 := (\log U)^{1/2 - \delta}$. Apply Theorem 2(1) with $A_0 = \frac{1}{2}$, $\varepsilon = \frac{\delta}{2}$, $k = 1$, $\mathcal{H} = \{d\}$ to each odd $d \in [3, D_1 + 1]$. Here $\log Y' \ge \frac{1}{264}\log U$, so for $U \ge U_0(\delta)$ we have $Y' \ge Y_1(\frac{1}{2}, \frac{\delta}{2})$ and $d \le D_1 + 1 \le (\log Y')^{1/2}$. Summing over odd $d = e + 1 \le D_1 + 1$ gives
  \[
     \mu_t^{\le D_1}(L_t) \;\le\; \frac{\log L_t}{L_t}\sum_{\substack{3 \le d \le D_1 + 1 \\ d\text{ odd}}} (d - 1)\,\#\{p \le L_t : P^-(U_d(p)) > Y\}
     \;\ll_\delta\; \frac{(D_1 + 1)^2}{(\log U)^{1 - \delta/2}} \;\ll\; (\log U)^{-\frac{3}{2}\delta}.
  \]
- *Proof of (9):* Put $D_2 := (\log U)^{4/3 - \delta}$. Partition odd composite $d \in [9, D_2 + 1]$ into (a) prime squares $d = q^2$ ($\tau(d) - 1 = 2$) and (b) non-prime-square odd composites ($\tau(d) - 1 \ge 3$). In (a), apply Theorem 2(1) with $A_0 = \frac{4}{3}$, $\varepsilon = \frac{\delta}{4}$, $k = 2$, $\mathcal{H} = \{q, q^2\}$; summing over primes $q \le \sqrt{D_2 + 1}$ gives $\sum (q^2 - 1) \le (D_2 + 1)^{3/2} \ll (\log U)^{2 - \frac{3}{2}\delta}$, divided by $(\log U)^{2 - \delta/2}$, yielding $\ll_\delta (\log U)^{-\delta}$. In (b), apply Theorem 2(1) with $A_0 = \frac{4}{3}$, $\varepsilon = \frac{1}{12}$, $k = 3$ (picking any 3 nontrivial divisors of $d$); summing $(d - 1) \le (D_2 + 1)^2 \ll (\log U)^{8/3 - 2\delta}$ divided by $(\log U)^{11/4}$ gives $\ll_\delta (\log U)^{-1/12 - 2\delta}$. Adding (a), (b), and bad dates gives (9).
- *Proof of (10):* Put $k_0 := \lfloor A + A_0 \rfloor + 1$, $\eta := k_0 - (A + A_0) \in (0, 1]$, $\varepsilon := \frac{\eta}{2 k_0} \in (0, \frac{1}{2}]$, and $A_0' := A_0 + \frac{1}{10}$. For $U \ge U_0(A, A_0)$, $\log Y' \ge \frac{1}{264 k_0}\log U$ obeys $(\log U)^{A_0} \le (\log Y')^{A_0'}$. Taking a union bound over all odd $d_0 \le (\log U)^{A_0}$ with $\tau(d_0) \ge k_0 + 1$ (at most $\frac{1}{2}(\log U)^{A_0}$ choices) and applying Theorem 2(1) with $(A_0', \varepsilon, k_0)$ to a fixed $k_0$-element subset $\mathcal{H} \subseteq \{h \mid d_0 : h > 1\}$ gives $\mu_t^{\le (\log U)^A,\, ((\log U)^{A_0}, \tau \ge k_0 + 1)}(L_t) \ll_{A, A_0} \frac{(\log U)^{A + A_0}}{(\log U)^{(1 - \varepsilon) k_0}} = (\log U)^{-\eta/2}$. Adding bad dates gives (10).

**Part 3.** Since $u \mapsto \frac{u}{\log(u + \log 16)}$ is strictly increasing on $[\log 500, \infty)$ and $X_t := L_t \Psi \ge H \ge 500$, the hypothesis $k \le \frac{\log H}{264\log\log(16 H)}$ implies $k \le \frac{\log X_t}{264\log\log(16 X_t)}$ and $Y'_t := \min(Y, X_t^{1/(264 k)}) \ge Y_* \ge Y_0$ on every date $t \in [l, r)$. Thus $Q_* \le \exp(c_1 (\log Y'_t)^{1/4})$, so Theorem 2(2) applies to every odd $d_0 \le Q_*$ with $\tau^*(d_0) \ge k$. Taking a union bound over all such $d_0$ (at most $\frac{1}{2} Q_*$ odd integers) on every good date $t \in [l, r)$ yields
\[
   \mu_t^{\le D,\, (Q_*,\, \tau^* \ge k)}(L_t \Psi)
   \;\le\; \frac{D \log X_t}{L_t} \cdot \frac{Q_*}{2} \cdot \frac{17\, X_t}{(\log X_t)(c_2 \log Y'_t)^{k/2}}
   \;\le\; \frac{9\, D \Psi\, Q_*}{(c_2 \log Y_*)^{k/2}}.
\]
Adding the bad-date fraction $\le 5/(\log M)^2$ proves (11). The two asymptotic corollaries follow directly by checking $264 k \log Y \le \log H$ (so $Y_* = Y$) and comparing $\frac{k}{2}\log(c_2 \log Y)$ with $\log(D \Psi) + c_1 (\log Y)^{1/4}$. $\square$

---

## 3. Verification Receipt, Scope, and Remaining Open Gap

- **Exact verification (`verify_composite_sieve.py`, `CP297_RECEIPT.json`, exit `0`, `3.4s`):**
  - Verified $\omega_d(q) = 1 + \sum_{1 < h \mid d,\, h \mid (q - 1)} \varphi(h) = \gcd(d, q - 1) \in [1, q - 1]$ and $\log\frac{q - 1}{q - \omega} > \frac{\omega - 1}{q}$ by brute force across all `4,128` pairs $(d, q)$ ($3 \le d \le 105$ odd, prime $q \in (d, 500]$).
  - Verified exact `Fraction` Selberg $\Lambda^2$ diagonalization, $|\lambda_m| \le 1$, $S_1 S_2 \le G(z)$, and the remainder product bound $\sum_{m \le z} \omega(m) \le z \prod_{q \in Q_2}(1 + \omega(q)/q)$ for composite $d \in \{9, 15, 21\}$.
  - Verified Lemma 2.1 Jensen/Montgomery–Vaughan constants (`max_jensen_ratio_over_loglogY = 0.990207`, `max_harm_ratio_over_6loglog16Y = 0.951082`, `max_log_ratio_over_rhs = 0.946888`, `rankin_pos_coeff = 30.929073 < 32`, `rankin_net_per_k = -2.070927 < -log 2`), the Master Proposition threshold $2 X^{13/22}\log X < X$ at $X \ge 500$ (`0.977957`), bad-date bounds for $M \ge 100$, and exceptional-modulus avoidance $\tau^*(d_0)$ across all `62,001` pairs $(d_0, r_1)$ ($3 \le d_0 < 500$ odd, $3 \le r_1 \le d_0$).
  - Empirical prime counts $\#\{p \le 300{,}000 : P^-(U_d(p)) > Y\}$ across $d \in \{3, 9, 15, 21, 25, 27, 45\}$ and $Y \in \{10, 30, 100, 300, 1000\}$ confirm clean stabilization of the $(\log Y)^{-(\tau(d) - 1)}$-normalized ratios (e.g. $d = 45, \tau(45) - 1 = 5$: `6524 -> 1839 -> 383 -> 123 -> 52`, normalized ratio `31.2–35.2`).
- **Exact residual gap and what remains open:** Unconditional exponential growth ($\liminf L_T / T > 0$) and full Erdős #410 ($L_T / T \to \infty$) remain open. On $p \le L_t$, Theorem 3 eliminates all exponents up to $(\log U)^{1/2 - \delta}$, all composite lengths up to $(\log U)^{4/3 - \delta}$, and all higher-exponent smooth/highly composite lengths up to $Q_*$; the surviving sub-linear cloud is thus forced onto **growing prime (or small-divisor-poor almost-prime) lengths** $e_p + 1 > (\log U)^{1/2 - \delta}$ (together with the unrestricted super-linear regime $p > L_t$ above `cp291`/`cp293`'s repulsion cutoffs).
