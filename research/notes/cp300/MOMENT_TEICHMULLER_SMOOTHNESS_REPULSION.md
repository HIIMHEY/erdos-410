# Cp300. Unconditional $k$-th Moment & Teichmüller Power-Scale Smoothness Repulsion for $U_d(p)$, Super-Linear Slow-Band Fusion with `cp297`, and Dyadic / Large-Sieve Barriers

Unconditional solo solver paper results (Phase 2, Option A — Unconditional Attack on Regime II; independent audit pending). No `abc` hypothesis, no GRH, no width bound, no weight-floor assumption, and (in Theorem 1 and Theorem 3) no slow-band or odd-square assumption is used. All algebraic Hensel/LTE/Teichmüller residue identities (`9,690` LTE triples, `1,872` Hensel prime-power triples, `48` Teichmüller prime-power pairs, `675` even-$d$ 2-adic pairs), combinatorial idempotent partition identities (`k = 1..6`), exact Dirichlet-series binomial inequalities (`1,206` pairs), explicit 3rd-moment checks ($X = 40{,}000, R = 31$), Regime A/B zero-$\log\log$ split and Theorem 2(2) exponent tables, empirical $B(p, d, R)$ statistics ($X = 50{,}000, R = 37$), and Multiplicative Large Sieve incidence controls ($X = 20{,}000, Q = 200$) are verified in [verify_moment_repulsion.py](../../experiments/cp300/verify_moment_repulsion.py) ([CP300_RECEIPT.json](../../experiments/cp300/CP300_RECEIPT.json)).

Following `cp299`'s architectural negative control on `constantterm/gln`, this note attacks the residual growing prime-length sub-linear cloud of [cp297 COMPOSITE_SIEVE_DIFFUSE_EXTINCTION.md](../cp297/COMPOSITE_SIEVE_DIFFUSE_EXTINCTION.md) unconditionally by replacing single-prime sieving with **$k$-th moment prime-power statistics of $U_d(p)$ combined with a $d$-independent Teichmüller high-power barrier**, fused with [cp293 OUTPUT_CUTOFF.md](../cp293/OUTPUT_CUTOFF.md) (Stewart repulsion) and `cp297` Theorem 2(1) (Siegel–Walfisz):

1. **Universal $k$-th Moment & Teichmüller Power-Scale Smoothness Repulsion (Theorem 1 — zero slow-band or odd-square hypothesis).** For every fixed integer $k \ge 3$ and $\varepsilon \in (0, \frac{1}{8 k})$, uniformly for **every** integer $a > 1$ with $L = \log a \ge L_0(k, \varepsilon)$ ($L' = \log \sigma(a)$, $g_a = L' - L$), every $D \ge 3$, and every $\Psi \in [1,\, \exp(\frac{1}{12} b(L))]$,
   \[
      \mu_a(L \Psi) + \mu_{\sigma(a)}\!\left(L'^{\,\frac{1}{k} - \varepsilon}\right)
      \;\le\; 1 + \mu_a^{\le D}(L \Psi) + C_{k, \varepsilon}\!\left(\frac{\Psi^{\frac{1}{k + 1}}\, (2 + \log D)^{\frac{2^k}{k + 1}}}{D^{\frac{k - 2}{k + 1}}} + \exp\!\bigl(-c_{k, \varepsilon}\, b(L)\bigr)\right) + \frac{2 g_a}{L'}.
   \]
   Notably, splitting $d \in [D, R]$ at $H_0 := \exp\bigl(\frac{\log R}{\log\log(16 R)}\bigr)$ eliminates the $(\log\log L)^k$ factor completely from the $D$-term, so at $k = 3, \Psi = 1$ **any** $D \to \infty$ (however slowly relative to $L$) yields $\mu_a(L) + \mu_{\sigma(a)}(L'^{\,\frac{1}{3} - \varepsilon}) \le 1 + \mu_a^{\le D}(L) + O_\varepsilon((\log D)^2 D^{-1/4} + e^{-c_\varepsilon b(L)}) + 2 g_a / L'$.
2. **Unconditional Slow-Band Fusion with `cp297` and Super-Linear Input Cutoff $L_t(\log U)^{1 - \delta}$ (Theorem 2).** On every nonempty dyadic slow band $[l, r) = [s(H), s(2H))$ ($H \ge 16$, $N = M H$, $M \ge 2$, $U := \min(M, H)$), fusing Theorem 1 with `cp297` Theorem 2(1) eliminates $\mu_t^{\le D}$ unconditionally at **arbitrary** slowness $M \to \infty$ (even $M = \log\log\log H$):
   - *Full $1/3 - \varepsilon$ repulsion at input scale $L_t$:* $\frac{1}{N}\sum_{t = l}^{r - 1}\bigl(\mu_t(L_t) + \mu_{t+1}(L_{t+1}^{\frac{1}{3} - \varepsilon})\bigr) \le 1 + O_\varepsilon(\max(1, \log U)^{-\frac{1}{10}} + \max(1, \log M)^{-2})$. Consequently, for every fixed seed $n > 1$ and every $\varepsilon \in (0, \frac{1}{24})$,
     \[
        \liminf_{T \to \infty} \frac{1}{T}\sum_{t = 0}^{T - 1}\Bigl(\mu_t(L_t) + \mu_{t+1}\!\bigl(L_{t+1}^{\,\frac{1}{3} - \varepsilon}\bigr)\Bigr) \;>\; 1
        \quad\Longrightarrow\quad
        \liminf_{T \to \infty} \frac{L_T}{T} \;>\; 0
     \]
     (**unconditional exponential growth** with zero exponent, width, weight, or prime-divisibility hypotheses—upgrading `cp291` eq. (13)'s sub-polynomial input cutoff $e^{\eta b(L_t)}$ on slow bands $M = (\log H)^B$ to full $L_t^1$ at output scale $L_{t+1}^{1/3 - \varepsilon}$, and beating `cp293` at $Y = L_t$ across the entire sub-cubic polynomial slowness regime $0 \le \gamma < \frac{1}{3}$ where $M = H^\gamma$).
   - *Breaking into super-linear inputs $p \le L_t (\log U)^{1 - \delta}$:* For every fixed $\delta \in (0, \frac{1}{2})$, setting $k := \lceil 5/\delta \rceil + 2$,
     \[
        \frac{1}{N}\sum_{t = l}^{r - 1}\Bigl(\mu_t\!\bigl(L_t (\log U)^{1 - \delta}\bigr) + \mu_{t+1}\!\bigl(L_{t+1}^{\,\frac{1}{2 k}}\bigr)\Bigr)
        \;\le\; 1 + O_\delta\!\left(\max(1, \log U)^{-\frac{1}{5(k + 1)}} + \frac{1}{\max(1, \log M)^2}\right).
     \]
3. **Dyadic Prime-Length $L_t^{\frac{1}{2} - \varepsilon}$ Repulsion & Multiplicative Large Sieve Super-Root-Scale Barrier (Theorem 3).**
   - For any dyadic block of prime lengths $\ell \in [D, 2 D]$ with $3 \le D \le L^{\frac{1}{4} - \varepsilon}$, the $k = 2$ moment lifts the output repulsion cutoff all the way to **$L'^{\,\frac{1}{2} - \varepsilon}$**, bounding the smooth output mass of $p \in (L^{1/2}, L]$ with $e_p + 1 = \ell \in [D, 2 D]$ by $O_\varepsilon\bigl((\log D)^{-1/3} + (\log L)^{-1/3}\log\log L\bigr) L$.
   - Above $L^{1/2}$, applying the Multiplicative Large Sieve to the character-subgroup indicator $\mathbf{1}_{p^\ell \equiv 1 \pmod q} = \frac{\ell}{q - 1}\sum_{\chi^{(q - 1)/\ell} = \chi_0} \chi(p)$ proves that for any single odd prime length $\ell$ and any dyadic output scale $Q \in [L^{1/2}, L]$ with $Q > \ell$, the set $S_\ell(Q, \theta)$ of primes $p \in (L^{1/2}, L]$ sending $\ge \theta(\ell - 1)\log p$ into squarefree primes $q \in (Q, 2 Q]$ obeys $|S_\ell|\,\ell\log L \ll \frac{Q^2 \log L}{\theta^2 \ell \log(2 Q / \ell)}$ (killing monochromatic/sparse prime lengths across $Q^2 / L \ll \ell \ll Q$, beating Stewart's cutoff $Q e^{-c_* b(Q)}$ by a full power of $L$ on $(L^{1/2}, L)$). An explicit negative control records why summing over all $\sim Q/\log Q$ primes $\ell$ loses the $\ell$-saving above $L^{1/2}$, pinpointing the surviving Regime II window $(L_t^{1/3 - \varepsilon}, L_t]$.

---

## 1. Notation and Statements

Keep the notation of `cp291`, `cp293`, and `cp297`: for $a > 1$, $L := \log a$, $L' := \log \sigma(a)$, $g_a := L' - L \le \log(1 + L)$, $b(u) := (\log u)/(\log\log u)$ ($u \ge 16$), $c_* := \frac{5}{519}$, $\rho(R) := R\exp(-c_* b(R))$, $U_d(p) := (p^d - 1)/(p - 1)$, $B(p, d, R) := (\log U_d(p))^{-1}\sum_{q \le R} v_q(U_d(p))\log q$, $\mu_a(Y) := L^{-1}\sum_{p^e \parallel a,\, p \le Y} e\log p$, $\mu_a^{\le D}(Y) := L^{-1}\sum_{p^e \parallel a,\, p \le Y,\, e \le D} e\log p$. For an integer $d \ge 2$ and odd prime $q$, write $d'(q) := d / q^{v_q(d)}$, $v_q^*(U_d(p)) := v_q(U_{d'(q)}(p))$, $\omega_d^*(q) := \gcd(d, q - 1) - 1$, and $\tau_R(d) := \#\{h \mid d : 1 < h \le R\} \le \tau(d)$.

**Lemma 1 (Exact LTE / Hensel / Teichmüller Decomposition).** *Let $d \ge 2$ be any integer and $p$ be a prime.*
1. *For every odd prime $q \ne p$ with $s := v_q(d)$ and $d' := d / q^s$:*
   - *If $p^{d'} \not\equiv 1 \pmod q$, then $v_q(U_d(p)) = 0$.*
   - *If $p^{d'} \equiv 1 \pmod q$, then $v_q(U_d(p)) = s + v_q(U_{d'}(p))$, and $v_q(U_{d'}(p)) = 0$ if $p \equiv 1 \pmod q$.*
   - *For every integer $a \ge 1$, the set of residue classes $x \in (\mathbb{Z}/q^a \mathbb{Z})^\times$ satisfying $q^a \mid U_{d'}(x)$ has exact cardinality $\omega_d^*(q) = \gcd(d, q - 1) - 1$, and every such class obeys the $d$-independent Teichmüller condition $x^{q - 1} \equiv 1 \pmod{q^a}$ with $x \not\equiv 1 \pmod q$ (whose total count in $(\mathbb{Z}/q^a \mathbb{Z})^\times$ is exactly $q - 2$).*
2. *For $q = 2$ and any odd prime $p$, $v_2(U_d(p)) \le v_2(d) + \log_2(p + 1)$ (with $v_2(U_d(p)) = 0$ when $d$ is odd).*
3. *Hence for every $R \ge 2$ and odd prime $p$,*
   \[
      \sum_{q \le R} v_q(U_d(p))\log q \;\le\; \log(p + 1) + \log d + \sum_{3 \le q \le R} v_q^*(U_d(p))\log q. \tag{1}
   \]

**Lemma 2 (Uniform $k$-th Moment and Dirichlet-Tail Bounds).**
1. *For every $d \ge 2$ and $R \ge 3$, setting $M(d, R) := \sum_{3 \le q \le R,\, b \ge 1,\, q^b \le R} \frac{\omega_d^*(q)\log q}{\varphi(q^b)}$ and $H_0(R) := \exp\!\left(\frac{\log R}{\log\log(16 R)}\right)$,*
   \[
      M(d, R) \;\le\; \begin{cases}
         29\, \tau_R(d)\log R, & d \le H_0(R), \\
         29\, \tau_R(d)(\log R)\log\log(16 R), & \text{all } d \ge 2.
      \end{cases} \tag{2}
   \]
2. *For every integer $k \ge 1$, every $d \ge 2$, every $X \ge 16$, and every $R \ge 3$ with $R^k < X$, putting $S_{d, R}(p) := \sum_{3 \le q \le R,\, a \ge 1,\, q^a \le R,\, q^a \mid U_{d'(q)}(p)} \log q$,*
   \[
      \sum_{p \le X} S_{d, R}(p)^k \;\le\; \frac{2 X}{\log(X / R^k)}\, k^k \bigl(M(d, R) + \log R\bigr)^k. \tag{3}
   \]
3. *For every integer $k \ge 1$ and every real $D \ge 2$,*
   \[
      \sum_{d \ge D} \frac{\tau(d)^k}{d^{k - 1}} \;\le\; \frac{e\,(2 + \log D)^{2^k}}{D^{k - 2}} \qquad (k \ge 3),
      \qquad
      \sum_{1 \le d \le R} \frac{\tau(d)^k}{d} \;\le\; e\,(2 + \log R)^{2^k} \qquad (k \ge 1,\; R \ge 2). \tag{4}
   \]

**Theorem 1 (Universal $k$-th Moment & Teichmüller Power-Scale Smoothness Repulsion).** *Fix an integer $k \ge 3$ and $\varepsilon \in (0, \frac{1}{8 k})$. There exist effective constants $C_{k, \varepsilon}, L_0(k, \varepsilon) > 0$ and $c_{k, \varepsilon} > 0$ such that for **every** integer $a > 1$ with $L = \log a \ge L_0(k, \varepsilon)$ ($L' = \log\sigma(a)$, $g_a = L' - L$), **every** real $D \ge 3$, and **every** real $\Psi \in \bigl[1,\, \exp(\frac{1}{12} b(L))\bigr]$,*
\[
   \mu_a(L \Psi) + \mu_{\sigma(a)}\!\left(L'^{\,\frac{1}{k} - \varepsilon}\right)
   \;\le\; 1 + \mu_a^{\le D}(L \Psi) + C_{k, \varepsilon}\!\left(\frac{\Psi^{\frac{1}{k + 1}}\, (2 + \log D)^{\frac{2^k}{k + 1}}}{D^{\frac{k - 2}{k + 1}}} + \exp\!\bigl(-c_{k, \varepsilon}\, b(L)\bigr)\right) + \frac{2 g_a}{L'}. \tag{5}
\]
*In particular, at $k = 3, \Psi = 1$, for every $\varepsilon \in (0, \frac{1}{24})$, every $a > 1$ with $L \ge L_0(3, \varepsilon)$, and every $D \ge 3$,*
\[
   \mu_a(L) + \mu_{\sigma(a)}\!\left(L'^{\,\frac{1}{3} - \varepsilon}\right)
   \;\le\; 1 + \mu_a^{\le D}(L) + C_{3, \varepsilon}\!\left(\frac{(2 + \log D)^2}{D^{1/4}} + \exp\!\bigl(-c_{3, \varepsilon}\, b(L)\bigr)\right) + \frac{2 g_a}{L'}. \tag{6}
\]

**Theorem 2 (Unconditional Slow-Band Fusion with `cp297` and Super-Linear Input Repulsion).** *Fix any seed $n > 1$ ($a_t = \sigma^t(n)$, $L_t = \log a_t$) and let $[l, r) = [s(H), s(2 H))$ be any nonempty dyadic band with $H \ge 16$, length $N = M H$, $M \ge 2$, and $U := \min(M, H)$.*
1. *(Full $1/3 - \varepsilon$ repulsion at $L_t$ and unconditional exponential-growth criterion.)* *For every fixed $\varepsilon \in (0, \frac{1}{24})$,*
   \[
      \frac{1}{N}\sum_{t = l}^{r - 1} \Bigl(\mu_t(L_t) + \mu_{t+1}\!\bigl(L_{t+1}^{\,\frac{1}{3} - \varepsilon}\bigr)\Bigr)
      \;\le\; 1 + O_\varepsilon\!\left(\max(1, \log U)^{-\frac{1}{10}} + \frac{1}{\max(1, \log M)^2}\right). \tag{7}
   \]
   *Consequently, along every zero-slope subsequence $T_j \to \infty$ ($M_j := T_j / L_{T_j} \to \infty$), $\limsup_{j \to \infty} \frac{1}{T_j}\sum_{t < T_j}\bigl(\mu_t(L_t) + \mu_{t+1}(L_{t+1}^{\frac{1}{3} - \varepsilon})\bigr) \le 1$. Equivalently, if $\liminf_{T \to \infty} \frac{1}{T}\sum_{t < T}\bigl(\mu_t(L_t) + \mu_{t+1}(L_{t+1}^{\frac{1}{3} - \varepsilon})\bigr) > 1$, then $\liminf_{T \to \infty} L_T / T > 0$.*
2. *(Super-linear input repulsion up to $L_t (\log U)^{1 - \delta}$.)* *For every fixed $\delta \in (0, \frac{1}{2})$, setting $k := \lceil 5/\delta \rceil + 2$,*
   \[
      \frac{1}{N}\sum_{t = l}^{r - 1} \Bigl(\mu_t\!\bigl(L_t (\log U)^{1 - \delta}\bigr) + \mu_{t+1}\!\bigl(L_{t+1}^{\,\frac{1}{2 k}}\bigr)\Bigr)
      \;\le\; 1 + O_\delta\!\left(\max(1, \log U)^{-\frac{1}{5(k + 1)}} + \frac{1}{\max(1, \log M)^2}\right). \tag{8}
   \]
   *Along every zero-slope subsequence $T_j \to \infty$ ($u_t := \min(M_j, L_t)$), $\limsup_{j \to \infty} \frac{1}{T_j}\sum_{t < T_j}\bigl(\mu_t(L_t (\log u_t)^{1 - \delta}) + \mu_{t+1}(L_{t+1}^{\frac{1}{2 k}})\bigr) \le 1$.*

**Theorem 3 (Dyadic Prime-Length $L'^{\,\frac{1}{2} - \varepsilon}$ Repulsion & Multiplicative Large Sieve Super-Root-Scale Barrier).**
1. *(Dyadic prime-length $k = 2$ repulsion up to $L'^{\,\frac{1}{2} - \varepsilon}$.)* *Fix $\varepsilon \in (0, \frac{1}{12})$. For every $a > 1$ with $L = \log a \ge L_1(\varepsilon)$ ($L' = \log\sigma(a)$) and every $D \in [3,\, L^{\frac{1}{4} - \varepsilon}]$,*
   \[
      \frac{1}{L}\sum_{\substack{p^e \parallel a \\ L^{1/2} < p \le L \\ e + 1 = \ell \in [D, 2 D]\text{ prime}}} \sum_{q \le L'^{\,\frac{1}{2} - \varepsilon}} v_q(U_\ell(p))\log q
      \;\ll_\varepsilon\; (\log D)^{-1/3} + (\log L)^{-1/3}\log\log L. \tag{9}
   \]
2. *(Multiplicative Large Sieve super-root-scale bound on $(L^{1/2}, L]$.)* *Let $X \ge 16$, $Q \in [X^{1/2}, X]$, $\ell \ge 3$ be an odd prime with $\ell < 2 Q$, $\theta \in (0, 1]$, and $\mathcal{Q} := \{q \in (Q, 2 Q] \text{ prime} : q \equiv 1 \pmod \ell\}$. For any subset $S \subseteq (X^{1/2}, X]$ of primes such that every $p \in S$ satisfies $\sum_{q \in \mathcal{Q},\, q \mid \Phi_\ell(p)} \log q \ge \theta(\ell - 1)\log p$:*
   \[
      \text{whenever } \ell \;\ge\; \frac{48 \log(2 Q)}{\theta (\log X)\log(2 Q / \ell)},
      \qquad
      |S|\,\ell\log X \;\le\; \frac{1920\, Q^2 (\log(2 Q))^2}{\theta^2\, \ell\, (\log X)\, \log(2 Q / \ell)}. \tag{10}
   \]
   *In particular, at $X = L$ and $Q = L^\alpha$ ($\alpha \in [\frac{1}{2}, 1)$), any single prime length $\ell$ (or $K$ prime lengths) with $\frac{K L^{2\alpha - 1}}{\theta^2} \ll \ell \le Q^{1 - \delta}$ contributes $o(L)$ squarefree mass to $(Q, 2 Q]$, beating Stewart's cutoff $Q e^{-c_* b(Q)}$ by a power of $L$.*

---

## 2. Proofs

### 2.1. Proof of Lemma 1 and Lemma 2

**Proof of Lemma 1.**
1. Let $q \ne p$ be an odd prime, $d = q^s d'$ with $q \nmid d'$. Factor $U_d(p) = U_{d'}(p)\cdot U_{q^s}(p^{d'})$. If $p^{d'} \not\equiv 1 \pmod q$, then $(p^{d'})^{q^s} \equiv p^{d'} \not\equiv 1 \pmod q$, so $q \nmid U_d(p)$ and $v_q(U_d(p)) = 0$. If $p^{d'} \equiv 1 \pmod q$, then odd-prime Lifting The Exponent gives $v_q(U_{q^s}(p^{d'})) = v_q(\frac{(p^{d'})^{q^s} - 1}{p^{d'} - 1}) = s$, so $v_q(U_d(p)) = s + v_q(U_{d'}(p))$. If $p \equiv 1 \pmod q$, then $U_{d'}(p) = \sum_{j = 0}^{d' - 1} p^j \equiv d' \not\equiv 0 \pmod q$, so $v_q(U_{d'}(p)) = 0$. Now fix $a \ge 1$ and $x \in (\mathbb{Z}/q^a \mathbb{Z})^\times$. If $x \equiv 1 \pmod q$ then $q \nmid U_{d'}(x)$; if $x \not\equiv 1 \pmod q$, then $\gcd(x - 1, q) = 1$, so $q^a \mid U_{d'}(x) \iff x^{d'} \equiv 1 \pmod{q^a}$. Under the group isomorphism $(\mathbb{Z}/q^a \mathbb{Z})^\times \cong \mathbb{Z}/(q - 1)\mathbb{Z} \times \mathbb{Z}/q^{a - 1}\mathbb{Z}$, since $\gcd(d', q) = 1$, multiplication by $d'$ is an automorphism of $\mathbb{Z}/q^{a - 1}\mathbb{Z}$ and has kernel of order $\gcd(d', q - 1) = \gcd(d, q - 1)$ in $\mathbb{Z}/(q - 1)\mathbb{Z}$. Removing the unique element $x \equiv 1 \pmod{q^a}$ (the only solution with $x \equiv 1 \pmod q$) leaves exactly $\gcd(d, q - 1) - 1 = \omega_d^*(q)$ classes. Every such class has zero $\mathbb{Z}/q^{a - 1}\mathbb{Z}$-component and nonzero $\mathbb{Z}/(q - 1)\mathbb{Z}$-component, hence satisfies $x^{q - 1} \equiv 1 \pmod{q^a}$ and $x \not\equiv 1 \pmod q$; there are exactly $(q - 1) - 1 = q - 2$ such Teichmüller classes in $(\mathbb{Z}/q^a \mathbb{Z})^\times$.
2. For odd prime $p$ and $d = 2^s d'$ ($d'$ odd), $U_{d'}(p) \equiv d' \equiv 1 \pmod 2$ is odd, and $U_d(p) = U_{d'}(p)\prod_{i = 0}^{s - 1}(p^{2^i d'} + 1)$. Since $p^{d'} + 1 = (p + 1)\sum_{j = 0}^{d' - 1}(-p)^j$ has odd second factor, $v_2(p^{d'} + 1) = v_2(p + 1) \le \log_2(p + 1)$, while $p^{2^i d'} + 1 \equiv 2 \pmod 4$ gives $v_2(p^{2^i d'} + 1) = 1$ for $1 \le i \le s - 1$. Thus $v_2(U_d(p)) = v_2(p + 1) + \max(0, s - 1) \le v_2(d) + \log_2(p + 1)$ (and $0$ when $s = 0$).
3. Summing parts 1 and 2 over $q \le R$ (noting $v_p(U_d(p)) = 0$ and $\sum_{q \mid d} v_q(d)\log q = \log d$) gives (1). $\square$

**Proof of Lemma 2.**
1. For every prime $q \ge 5$, $\sum_{b \ge 1,\, q^b \le R} \frac{1}{\varphi(q^b)} = \frac{1}{q - 1}\sum_{b \ge 1,\, q^b \le R} \frac{1}{q^{b - 1}} < \frac{q}{(q - 1)^2} \le \frac{25}{16 q}$, while for $q = 3$ (which can only satisfy $h \mid (q - 1)$ at $h = 2$, where $q = h + 1$) $\sum_{b \ge 1} \frac{1}{\varphi(3^b)} = \frac{3}{4}$. Write $\omega_d^*(q) = \sum_{1 < h \mid d,\, h \mid (q - 1)} \varphi(h)$; only divisors $1 < h \mid d$ with $h \le R$ contribute to $3 \le q \le R$. For any integer $h \ge 2$ (odd or even), $(h, 2 h]$ contains at most one integer $\equiv 1 \pmod h$, namely $h + 1$, contributing at most $\frac{\varphi(h)\log(h + 1)}{h}\cdot \frac{3}{2} < \frac{3}{2}\log R$ (if $h + 1 \le R$). On $(2 h, R]$ (where $q \ge 5$), the dyadic Montgomery–Vaughan argument of `cp297` Lemma 2.1 holds identically for every integer $h \ge 2$ (replacing $h \ge 3$ by $h \ge 2$ gives $J \le \log_2(R/2)$ and $\frac{2 J + 3}{3} < \frac{2}{3\log 2}(\log R + \frac{\log 2}{2}) < \log(16 R)$, yielding $\varphi(h)\sum_{2h < q \le R,\, q \equiv 1 \pmod h}\frac{\log q}{q} < 6\log R + 6(\log h)\log\log(16 R)$). Multiplying by $\frac{25}{16}$ and adding the single possible $q = h + 1$ term gives
   \[
      M(d, R) \;\le\; \sum_{\substack{1 < h \mid d \\ h \le R}} \bigl(11\log R + 10(\log h)\log\log(16 R)\bigr) \;\le\; \tau_R(d)\bigl(11\log R + 10(\log h_{\max})\log\log(16 R)\bigr),
   \]
   which is at most $21\,\tau_R(d)\log R \le 29\,\tau_R(d)\log R$ for $d \le H_0(R)$ and at most $21\,\tau_R(d)(\log R)\log\log(16 R) \le 29\,\tau_R(d)(\log R)\log\log(16 R)$ for all $d \ge 2$. This proves (2).
2. Expand $\sum_{p \le X} S_{d, R}(p)^k = \sum_{q_1^{a_1}, \dots, q_k^{a_k} \le R} (\prod_{i = 1}^k \log q_i)\cdot \#\{p \le X : \operatorname{lcm}(q_1^{a_1}, \dots, q_k^{a_k}) \mid U_{d'(q_i)}(p)\ \forall i\}$. Group tuples by the set partition $\pi = \{B_1, \dots, B_s\}$ of $\{1, \dots, k\}$ induced by equality of primes ($i \sim j \iff q_i = q_j$). For each block $B_j$ of size $r_j = |B_j| \ge 1$, let $q^{(j)}$ be its common prime and $b_j := \max_{i \in B_j} a_i$ (so $(q^{(j)})^{b_j} \le R$). Given $q^{(j)}$ and $b_j$, at most $r_j b_j^{r_j - 1}$ choices of $(a_i)_{i \in B_j} \in \{1, \dots, b_j\}^{r_j}$ attain maximum $b_j$, and $(b_j \log q^{(j)})^{r_j - 1} \le (\log R)^{r_j - 1}$. Meanwhile $m := \prod_{j = 1}^s (q^{(j)})^{b_j} \le R^s \le R^k < X$. By Lemma 1(1) and the Chinese Remainder Theorem, the condition on $p$ restricts $p$ to exactly $\prod_{j = 1}^s \omega_d^*(q^{(j)})$ coprime residue classes mod $m$; by Montgomery–Vaughan's Brun–Titchmarsh theorem, each class contains at most $\frac{2 X}{\varphi(m)\log(X/m)} \le \frac{2 X}{\varphi(m)\log(X/R^k)}$ primes $p \le X$. Factoring $\varphi(m) = \prod_{j = 1}^s \varphi((q^{(j)})^{b_j})$ and relaxing distinctness of $q^{(1)}, \dots, q^{(s)}$ yields
   \[
      \sum_{p \le X} S_{d, R}(p)^k \;\le\; \frac{2 X}{\log(X / R^k)} \sum_{s = 1}^k \sum_{\pi = \{B_1, \dots, B_s\}} \left(\prod_{j = 1}^s |B_j|\right) (\log R)^{k - s} M(d, R)^s.
   \]
   Each pair consisting of a set partition $\pi = \{B_1, \dots, B_s\}$ and a tuple of chosen representatives $(i_1, \dots, i_s) \in B_1 \times \dots \times B_s$ corresponds bijectively to an idempotent function $f : \{1, \dots, k\} \to \{1, \dots, k\}$ (sending every element of $B_j$ to $i_j$). Hence $\sum_\pi \prod_{j = 1}^s |B_j| \le k^k$, and since $(\log R)^{k - s} M(d, R)^s \le (M(d, R) + \log R)^k$ for every $1 \le s \le k$, we obtain (3).
3. For every integer $k \ge 1$ and $a \ge 0$, the binomial expansion $(1 + \frac{1}{a + 1})^k = 1 + \sum_{j = 1}^k \binom{k}{j}(a + 1)^{-j} \le 1 + \frac{2^k - 1}{a + 1} = \frac{a + 2^k}{a + 1}$ implies by induction on $a \ge 0$ that $(a + 1)^k \le \binom{a + 2^k - 1}{2^k - 1}$. Consequently, for every prime $p$ and $s > 1$, $\sum_{a = 0}^\infty (a + 1)^k p^{-a s} \le \sum_{a = 0}^\infty \binom{a + 2^k - 1}{2^k - 1} p^{-a s} = (1 - p^{-s})^{-2^k}$, whence $\sum_{d = 1}^\infty \tau(d)^k d^{-s} \le \zeta(s)^{2^k} \le (1 + \frac{1}{s - 1})^{2^k}$. Setting $s := 1 + \frac{1}{\log(e D)}$ in Rankin's trick gives $\sum_{d \ge D} \tau(d)^k d^{-(k - 1)} \le D^{-(k - 2 - \frac{1}{\log(e D)})} (2 + \log D)^{2^k} \le e\, D^{-(k - 2)}(2 + \log D)^{2^k}$ for $k \ge 3$, and setting $s := 1 + \frac{1}{\log(e R)}$ gives $\sum_{d \le R} \tau(d)^k d^{-1} \le R^{\frac{1}{\log(e R)}}(2 + \log R)^{2^k} \le e\,(2 + \log R)^{2^k}$. $\square$

---

### 2.2. Proof of Theorem 1

Fix $k \ge 3$ and $\varepsilon \in (0, \frac{1}{8 k})$, and set $\varepsilon' := \frac{\varepsilon}{2} \in (0, \frac{1}{16 k})$. For $L \ge L_0(k, \varepsilon)$ sufficiently large, we have $g_a \le \log(1 + L) \le L$, $L' \le 2 L$, $R := L'^{\,\frac{1}{k} - \varepsilon} \le L^{\frac{1}{k} - \varepsilon'}$, and $X := L \Psi \in [L,\, L \exp(\frac{1}{12} b(L))] \subseteq [L, L^2]$ (so $\log L \le \log X \le 2\log L$). Note also $R^k \le L^{1 - k\varepsilon'} \le X \cdot L^{-k\varepsilon'}$, hence $\log(X / R^k) \ge k\varepsilon'\log L \ge \frac{k\varepsilon'}{2}\log X$.

Start from the exact mass identity: since $\sum_{p > X} \sum_{q \le R} v_q(U_{e+1}(p))\log q \le \sum_{p > X} \log U_{e+1}(p) = L' - \sum_{p \le X} (e\log p + g_{a, p}) \le L' - L\,\mu_a(X)$, dividing by $L'$ and using $1 - \frac{L}{L'} = \frac{g_a}{L'}$ yields
\[
   \mu_a(X) + \mu_{\sigma(a)}(R) \;\le\; 1 + \frac{g_a}{L'} + \frac{1}{L'}\sum_{\substack{p^e \parallel a \\ p \le X}} \sum_{q \le R} v_q(U_{e+1}(p))\log q. \tag{11}
\]
Put $u := \frac{c_*}{2} b(R)$ and $D_S := \rho(R) e^u = R \exp(-\frac{c_*}{2} b(R)) < R$. For $L \ge L_0(k, \varepsilon)$, $(\log R)^{2/3} \le u \le \log R$, so `cp293` eq. (2) gives $B(p, d, R) \ll e^{-u/3} = \exp(-\frac{c_*}{6} b(R))$ uniformly for all $p$ and all $d \ge D_S$. Partition the prime powers $p^e \parallel a$ with $p \le X$ into four disjoint groups (bounding $\frac{1}{L'} \le \frac{1}{L}$ on Groups A, B, D):
- **Group A ($e + 1 \ge D_S$):** By `cp293` eq. (2), $\frac{1}{L'}\sum_{e + 1 \ge D_S} \sum_{q \le R} v_q(U_{e+1}(p))\log q \ll e^{-u/3} = \exp(-\frac{c_*}{6} b(R))$.
- **Group B ($p \le L^{1/2}$, $e + 1 < D_S$):** Since $D_S < R$ and $\vartheta(L^{1/2}) < 2 L^{1/2}$, $\frac{1}{L'}\sum_{p \le L^{1/2},\, e+1 < D_S} \log U_{e+1}(p) \le \frac{2 R L^{1/2}}{L} \le 2 L^{\frac{1}{k} - \frac{1}{2} - \varepsilon'} \le 2 L^{-\frac{1}{6} - \varepsilon'}$.
- **Group C ($L^{1/2} < p \le X$, $e + 1 < D$):** Using $\log U_{e+1}(p) = e\log p + g_{a, p}$ and $L \le L'$, this group contributes at most $\frac{1}{L'}\sum_{p \le X,\, e+1 < D} (e\log p + g_{a, p}) \le \frac{L}{L'}\mu_a^{\le D}(X) + \frac{g_a}{L'} \le \mu_a^{\le D}(X) + \frac{g_a}{L'}$, combining with (11) to give $\mu_a^{\le D}(X) + \frac{2 g_a}{L'}$.
- **Group D ($L^{1/2} < p \le X$, $D \le d := e + 1 < D_S < R$):** Note $\log p > \frac{1}{2}\log L \ge \frac{1}{4}\log X$. Let $\theta \in (0, 1]$ be a parameter chosen below. For every $p^e \parallel a$ in Group D, Lemma 1(3) gives $\sum_{q \le R} v_q(U_d(p))\log q \le \log(p + 1) + \log d + \sum_{3 \le q \le R} v_q^*(U_d(p))\log q$, where $\log(p + 1) + \log d \le 3\log L \le \frac{9}{D}\log U_d(p)$ (total contribution $\le \frac{18}{D}$ across all $p \mid a$). Split the intrinsic sum $\sum_{3 \le q \le R} v_q^*(U_d(p))\log q$ into three parts:
  1. **Part 1 ($q^a \le R$, i.e. $S_{d, R}(p)$):** Put $\mathcal{B}_1(d) := \{p \in (L^{1/2}, X] : S_{d, R}(p) \ge \frac{\theta}{4}(d - 1)\log p\}$. By Markov's inequality on Lemma 2(2), noting $\frac{\theta}{4}(d - 1)\log p \ge \frac{\theta}{8}(d - 1)\log L \ge \frac{\theta}{16} d \log L$ ($d \ge 3$),
     \[
        |\mathcal{B}_1(d)| \;\le\; \frac{4 X}{k \varepsilon' \log X} \left(\frac{16 k (M(d, R) + \log R)}{\theta d \log L}\right)^k.
     \]
     Split $d \in [D, R]$ at $H_0 := H_0(R) = \exp(\frac{\log R}{\log\log(16 R)})$:
     - For $D \le d \le H_0$: Lemma 2(1) gives $M(d, R) + \log R \le 30\,\tau(d)\log R \le \frac{30}{k}\tau(d)\log L$, so $k$ cancels and the parenthesized ratio is at most $\frac{480\,\tau(d)}{\theta d}$. Weighting each bad prime by $\log U_d(p) \le 2 d \log X$, dividing by $L$, and applying Lemma 2(3) gives
       \[
          \frac{1}{L}\sum_{D \le d \le H_0} 2 d (\log X)\,|\mathcal{B}_1(d)| \;\le\; \frac{8 \Psi}{k \varepsilon'} \left(\frac{480}{\theta}\right)^k \sum_{d \ge D} \frac{\tau(d)^k}{d^{k - 1}} \;\ll_{k, \varepsilon}\; \frac{\Psi\,(2 + \log D)^{2^k}}{\theta^k\, D^{k - 2}}.
       \]
     - For $H_0 < d \le R$: Lemma 2(1) gives an extra factor $\log\log(16 R)$, so Lemma 2(3) at cutoff $H_0$ gives
       \[
          \frac{1}{L}\sum_{H_0 < d \le R} 2 d (\log X)\,|\mathcal{B}_1(d)| \;\ll_{k, \varepsilon}\; \frac{\Psi\,(\log\log L)^k (2 + \log H_0)^{2^k}}{\theta^k\, H_0^{k - 2}}.
       \]
  2. **Part 2 ($R < q^a \le X$ with $3 \le q \le R$):** For each odd prime $q \le R$, let $b(q) := \lfloor \frac{\log R}{\log q} \rfloor + 1 \ge 2$ (so $R < q^{b(q)} \le q R$) and $c(q) := \lfloor \frac{\log X}{\log q} \rfloor + 1 \ge k + 1$ (so $q^{c(q)} > X$). If $q^{c(q)} \nmid U_{d'(q)}(p)$, then $v_q^*(U_d(p))\log q \le \log X < 4\log p$; thus if Part 2 exceeds $\frac{3}{8}\theta(d - 1)\log p$, then at least one of three sub-counts $N_{2j, d}(p) := \#\{q \in I_j : q^{b(q)} \mid U_{d'(q)}(p)\}$ ($j \in \{a, b, c\}$) must be at least $\frac{\theta}{32}(d - 1) \ge \frac{\theta}{48} d$, where $I_a := [3, R^{1/2}]$, $I_b := (R^{1/2}, \min(R, X^{1/4 - \varepsilon'})]$, and $I_c := (\min(R, X^{1/4 - \varepsilon'}), R]$ (note $I_c = \varnothing$ for all $k \ge 4$).
     - Recall two elementary bounds for every $d \ge 2$: (i) $\sum_{q \le T} \omega_d^*(q) = \sum_{1 < h \mid d,\, h \le T} \varphi(h)\#\{q \le T : q \equiv 1 \pmod h\} < \tau(d) T$; (ii) for every $T \ge 1$, $\sum_{q > T} \frac{\omega_d^*(q)}{\varphi(q^2)} \le \frac{3}{2}\sum_{1 < h \mid d} \varphi(h)\sum_{q > \max(h, T),\, q \equiv 1 \pmod h} \frac{1}{q^2} \le 3\sum_{1 < h \mid d} \frac{1}{\max(h, T)} \le \frac{3\tau(d)}{T}$.
     - *Sub-range $I_a$:* For $q \in I_a$, $R < q^{b(q)} \le R^{3/2}$, so for any distinct $q_1, q_2 \in I_a$, $q_1^{b(q_1)} q_2^{b(q_2)} \le R^3 \le L^{1 - 3\varepsilon'} \le X \cdot L^{-3\varepsilon'}$ (since $k \ge 3$). Also $\sum_{q \in I_a} \frac{\omega_d^*(q)}{\varphi(q^{b(q)})} \le \frac{3}{2 R}\sum_{q \le R^{1/2}} \omega_d^*(q) \le \frac{3\tau(d)}{2 R^{1/2}}$. Applying Brun–Titchmarsh to the 2nd moment $\sum_{p \le X} N_{2a, d}(p)^2$ (diagonal + off-diagonal), applying Markov at $\frac{\theta}{48} d$, weighting by $2 d \log X$, summing over $d \in [D, R]$, and applying Lemma 2(3) gives normalized mass
       \[
          \ll_{k, \varepsilon}\; \frac{\Psi}{\theta^2}\left(\frac{(2 + \log R)^4}{R^{1/2}} + \frac{(2 + \log R)^{16}}{R}\right) \;\ll_{k, \varepsilon}\; \frac{\Psi (\log L)^4}{\theta^2\, R^{1/2}}.
       \]
     - *Sub-range $I_b$:* For $q \in I_b$, $q^2 > R$, so $b(q) = 2$, and for distinct $q_1, q_2 \in I_b$, $q_1^2 q_2^2 \le X^{1 - 4\varepsilon'}$. By (ii) with $T = R^{1/2}$, $\sum_{q \in I_b} \frac{\omega_d^*(q)}{\varphi(q^2)} \le \frac{3\tau(d)}{R^{1/2}}$. The exact same 2nd-moment Markov sum gives $\ll_{k, \varepsilon} \frac{\Psi (\log L)^4}{\theta^2 R^{1/2}}$.
     - *Sub-range $I_c$ (only $k = 3$):* Here $R \le L^{\frac{1}{3} - \varepsilon'}$ and $b(q) = 2$. Diagonal ($q^2 \le R^2 \le X^{2/3}$): Brun–Titchmarsh and (ii) with $T = X^{1/4 - \varepsilon'}$ give $\sum_{p \le X} N_{2c, d}(p) \ll_\varepsilon \frac{\tau(d) X}{X^{1/4 - \varepsilon'}\log X}$. Off-diagonal ($q_1 \ne q_2 \in I_c$): $q_1^2 q_2^2 > X^{1 - 4\varepsilon'}$, so each residue class mod $q_1^2 q_2^2$ contains at most $X^{4\varepsilon'} + 1 \le 2 X^{4\varepsilon'}$ integers in $[1, X]$, whence the off-diagonal sum is at most $2 X^{4\varepsilon'}(\sum_{q \le R} \omega_d^*(q))^2 \le 2 X^{4\varepsilon'} \tau(d)^2 R^2$. Applying 2nd-moment Markov, weighting by $2 d\log X$, summing over $d \in [D, R]$, and dividing by $L$ gives
       \[
          \ll_\varepsilon\; \frac{1}{\theta^2}\left(\frac{X^{4\varepsilon'} R^2 (\log X)^5}{L} + \frac{\Psi\, X^{3/4 + \varepsilon'} (\log X)^2}{L}\right) \;\ll_\varepsilon\; \frac{\Psi (\log L)^5}{\theta^2\, L^{1/6 - \varepsilon'}}.
       \]
  3. **Part 3 ($q \le R$, $q^{c(q)} \mid U_{d'(q)}(p)$):** Let $\mathcal{B}_3 := \{p \le X : \exists q \in [3, R],\; \exists d \ge 2,\; q^{c(q)} \mid U_{d'(q)}(p)\}$. By Lemma 1(1), every $p \in \mathcal{B}_3$ satisfies $p^{q - 1} \equiv 1 \pmod{q^{c(q)}}$ and $p \not\equiv 1 \pmod q$ for some $q \le R$ ($q - 2$ residue classes mod $q^{c(q)}$). Since $q^{c(q)} > X$, each residue class contains at most one integer in $[1, X]$. Hence $|\mathcal{B}_3| \le \sum_{3 \le q \le R} (q - 2) < \pi(R) R < \frac{2 R^2}{\log R}$. Every $p \in \mathcal{B}_3$ in Group D has $d < R$, so weighting by $2 d\log X \le 2 R\log X$ and dividing by $L$ bounds the total Part 3 normalized mass by $\frac{4 R^3 \log X}{L\log R} \ll_{k, \varepsilon} L^{\frac{3}{k} - 1 - 3\varepsilon'} \le L^{-3\varepsilon'}$.

- **Assembly and optimization of $\theta$:** On every good Group D row, Parts 1 + 2 contribute $< (\frac{1}{4} + \frac{3}{8})\theta(d - 1)\log p < \theta e\log p$ (total $\le \theta$ after dividing by $L$). Set
  \[
     \theta \;:=\; \min\!\left(1,\; \max\!\left(\frac{\Psi^{\frac{1}{k + 1}} (2 + \log D)^{\frac{2^k}{k + 1}}}{D^{\frac{k - 2}{k + 1}}},\; \exp\!\bigl(-c'_{k, \varepsilon}\, b(L)\bigr)\right)\right),
  \]
  where $c'_{k, \varepsilon} := \min\bigl(\frac{1}{24 k},\, \frac{c_*}{12 k}\bigr) > 0$. Since $\Psi \le \exp(\frac{1}{12} b(L))$ and $\log H_0(R) = \frac{\log R}{\log\log(16 R)} \ge \frac{1}{2 k} b(L)$ ($L \ge L_0(k, \varepsilon)$), we have $H_0^{k - 2} \ge \exp(\frac{k - 2}{2 k} b(L)) \ge \exp(\frac{1}{6} b(L))$ (as $k \ge 3$), so Regime B gives $\Psi \theta^{-k} H_0^{-(k - 2)} (\log\log L)^k (\log H_0)^{2^k} \ll_{k, \varepsilon} \exp(-(\frac{1}{24} - o(1)) b(L))$, while Part 2 gives $\Psi \theta^{-2} R^{-1/2} (\log L)^5 \ll_{k, \varepsilon} L^{-\frac{1}{2 k} + \varepsilon'}$. Choosing $c_{k, \varepsilon} := \min(c'_{k, \varepsilon}, \frac{1}{30})$ yields (5), and setting $k = 3, \Psi = 1$ gives (6). $\square$

---

### 2.3. Proof of Theorem 2

Let $[l, r) = [s(H), s(2 H))$ ($H \ge 16$, $N = M H$, $M \ge 2$, $U = \min(M, H)$). For $U < U_0$ (depending only on the fixed parameters), (7) and (8) hold trivially by adjusting the implied constants (since $\mu_t + \mu_{t+1} \le 2$). Assume $U \ge U_0$ (in particular $H \ge \max(500, L_0)$ and $M \ge 100$). As in `cp297` §2.3, on all but at most $\frac{5 N}{(\log M)^2}$ bad dates $t \in [l, r)$, $a_t$ is an odd square and $P^-(a_{t+1}) > Y := M / (\log M)^2$ (with $\log Y > \frac{1}{3}\log M \ge \frac{1}{3}\log U$). Also $\frac{1}{N}\sum_{t = l}^{r - 1} \frac{2 g_t}{L_{t+1}} \le \frac{4 H}{N H} = \frac{4}{N} \le \frac{4}{M H}$.

- **Part 1:** Fix $\varepsilon \in (0, \frac{1}{24})$ and choose the balanced threshold $D := (\log U)^{\frac{3}{7}} = (\log U)^{\frac{1}{2} - \frac{1}{14}}$. By `cp297` Theorem 3 eq. (8) (with $\delta = \frac{1}{14}$), $\frac{1}{N}\sum_{t = l}^{r - 1} \mu_t^{\le D}(L_t) \ll (\log U)^{-\frac{3}{28}} + (\log M)^{-2}$. Averaging Theorem 1 eq. (6) over $t \in [l, r)$ adds $O_\varepsilon\bigl((2 + \log D)^2 D^{-1/4} + e^{-c_{3, \varepsilon} b(H)}\bigr) \ll_\varepsilon (\log\log U)^2 (\log U)^{-\frac{3}{28}} \ll_\varepsilon (\log U)^{-\frac{1}{10}}$ (since $\frac{3}{28} > \frac{1}{10}$), proving (7).
  For the zero-slope subsequence $T_j \to \infty$ ($M_j = T_j / L_{T_j} \to \infty$), fix $\epsilon \in (0, \frac{1}{2})$ and set $Y_j := \max(2, M_j^{1/2})$. As in `cp291` Corollary 1.1 Part 1, $L_t \ge \log(\epsilon T_j + 2) \to \infty$ uniformly on $[\epsilon T_j, T_j)$, bad dates on $[0, T_j)$ are $O(Y_j L_{T_j}) = O(T_j / M_j^{1/2}) = o(T_j)$, and on every good date $t \in [\epsilon T_j, T_j)$ setting $u_t := \min(M_j, L_t) \to \infty$ and $D_t := (\log u_t)^{3/7}$ yields $\mu_t^{\le D_t}(L_t) \ll (\log u_t)^{-3/28} \to 0$ (by `cp297` Theorem 2(1)) and Theorem 1 eq. (6) error $\ll_\varepsilon (\log u_t)^{-1/10} \to 0$. Averaging over $[0, T_j)$ and letting $\epsilon \to 0$ proves $\limsup \frac{1}{T_j}\sum_{t < T_j}(\mu_t(L_t) + \mu_{t+1}(L_{t+1}^{\frac{1}{3} - \varepsilon})) \le 1$, and contraposition gives the exponential-growth criterion.
- **Part 2:** Fix $\delta \in (0, \frac{1}{2})$, set $k := \lceil 5/\delta \rceil + 2 \ge 13$, $\varepsilon := \frac{1}{16 k} < \frac{1}{8 k}$ (so $\frac{1}{k} - \varepsilon = \frac{15}{16 k} > \frac{1}{2 k}$), $\Psi := (\log U)^{1 - \delta}$, and $D := (\log U)^{\delta/4}$. For $U \ge U_0(\delta)$, $\Psi \le \log H \le \exp(\frac{1}{12} b(H))$, and on every good date $t \in [l, r)$, $X_t := L_t \Psi \ge H$ satisfies $Y'_t := \min(Y, X_t^{1/264}) \ge U^{1/264}$, so every odd $d \in [3, D + 1]$ satisfies $d \le (\log Y'_t)^{1/2}$. Applying `cp297` Theorem 2(1) with $A_0 = \frac{1}{2}$, $\varepsilon_{\mathrm{SW}} = \frac{\delta}{4}$, $k_{\mathrm{SW}} = 1$, $\mathcal{H} = \{d\}$ and summing $(d - 1)\log X_t$ over odd $d \in [3, D + 1]$ yields
  \[
     \mu_t^{\le D}(L_t \Psi) \;\ll_\delta\; \frac{D^2 \Psi}{(\log U)^{1 - \delta/4}} \;=\; (\log U)^{-\delta/4}.
  \]
  Meanwhile, since $k - 2 \ge 5/\delta$, we have $(1 - \delta) - (k - 2)\frac{\delta}{4} \le 1 - \delta - \frac{5}{4} < -\frac{1}{4}$, so Theorem 1 eq. (5) gives error
  \[
     \ll_\delta\; (\log U)^{-\frac{1}{4(k + 1)}} (\log\log U)^{\frac{2^k}{k + 1}} + e^{-c_{k, \varepsilon} b(H)} \;\ll_\delta\; (\log U)^{-\frac{1}{5(k + 1)}},
  \]
  which strictly dominates $(\log U)^{-\delta/4}$ (as $5(k + 1) > 25/\delta > 4/\delta$). Averaging over $t \in [l, r)$ and adding bad dates gives (8); the zero-slope statement follows identically to Part 1. $\square$

---

### 2.4. Proof of Theorem 3

**Part 1.** Put $X := L$, $R := L'^{\,\frac{1}{2} - \varepsilon} \le L^{\frac{1}{2} - \varepsilon'}$ ($\varepsilon' := \frac{\varepsilon}{2}$), and fix $D \in [3, L^{\frac{1}{4} - \varepsilon}]$ and $\theta \in (0, 1]$. For every prime $\ell \in [D, 2 D]$ and $p \in (L^{1/2}, L]$, Lemma 1(3) gives Piece 0 $\le \frac{9}{D}\log U_\ell(p)$ (total $\ll 1/D$). Split $\sum_{3 \le q \le R} v_q^*(U_\ell(p))\log q$ into the same three parts:
1. *Part 1 ($q^a \le R$, $k = 2$ moment):* Since $R^2 \le L^{1 - 2\varepsilon'}$ and $\tau_R(\ell) = 1$, Lemma 2(2) at $k = 2$ gives $\sum_{p \le L} S_{\ell, R}(p)^2 \le \frac{4 L}{\varepsilon' \log L}(M(\ell, R) + \log R)^2$. By Markov at $\frac{\theta}{4}(\ell - 1)\log p \ge \frac{\theta}{16}\ell\log L$, weighting by $2\ell\log L$ and summing over primes $\ell \in [D, 2 D]$ (using Mertens' $\sum_{D \le \ell \le 2 D} \frac{1}{\ell} \ll \frac{1}{\log D}$):
   - If $2 D \le H_0(R)$: Lemma 2(1) gives $M(\ell, R) + \log R \le 30\log R \le 15\log L$, yielding normalized mass $\ll_\varepsilon \frac{1}{\theta^2 \log D}$.
   - If $2 D > H_0(R)$: then $\log D \gg \frac{\log L}{\log\log L}$ and $M(\ell, R) + \log R \ll (\log L)\log\log L$, yielding $\ll_\varepsilon \frac{(\log\log L)^2}{\theta^2 \log D} \ll \frac{(\log\log L)^3}{\theta^2 \log L}$.
2. *Part 2 ($R < q^a \le L$, $3 \le q \le R$):* With $b(q) := \lfloor \frac{\log R}{\log q} \rfloor + 1 \ge 2$, every $q \le R$ obeys $q^{b(q)} \le q R \le R^2 \le L^{1 - 2\varepsilon'}$, so Brun–Titchmarsh applies to the **1st moment** of $N_{2, \ell}(p) := \#\{q \le R : q^{b(q)} \mid \Phi_\ell(p)\}$. Splitting at $R^{1/2}$ gives $\sum_{q \le R} \frac{\omega_\ell^*(q)}{\varphi(q^{b(q)})} \le \frac{3}{2 R}\cdot R^{1/2} + \frac{3}{R^{1/2}} = \frac{9}{2 R^{1/2}}$, so 1st-moment Markov at $\frac{\theta}{16}\ell$, weighted by $2\ell\log L$ and summed over primes $\ell \in [D, 2 D]$ ($\le \frac{2 D}{\log D}$ primes), gives normalized mass $\ll_\varepsilon \frac{D}{\theta R^{1/2}\log D} \le \frac{L^{-\varepsilon'/2}}{\theta\log D}$.
3. *Part 3 ($q \le R$, $q^{c(q)} > L$, $q^{c(q)} \mid \Phi_\ell(p)$):* For each fixed prime $\ell \in [D, 2 D]$ and each $q \le R$ with $q \equiv 1 \pmod \ell$, Lemma 1(1) gives at most $\ell - 1$ integers $p \le L$ with $q^{c(q)} \mid \Phi_\ell(p)$. Summing over $q \le R$ gives at most $\sum_{q \le R} \omega_\ell^*(q) < R$ bad primes per $\ell$. Weighting by $2\ell\log L$ and summing over primes $\ell \in [D, 2 D]$ gives normalized mass $\le \frac{1}{L}\cdot \frac{2 D}{\log D}\cdot (4 D\log L)\cdot R \ll \frac{D^2 R\log L}{L\log D} \le \frac{L^{-2\varepsilon'}\log L}{\log D}$.

Optimizing $\theta := \min(1, \max((\log D)^{-1/3},\, (\log L)^{-1/3}\log\log L))$ proves (9).

**Part 2.** For every prime $q \in \mathcal{Q}$ (so $q \equiv 1 \pmod \ell$, $q > Q \ge 4$) and every $p \in S$, since $q \nmid \Phi_\ell(q)$, the indicator obeys $\mathbf{1}_{q \mid \Phi_\ell(p)} \le \frac{\ell}{q - 1}\sum_{\chi \bmod q,\, \chi^{(q - 1)/\ell} = \chi_0} \chi(p)$ (both sides vanish at $p = q$). Summing over $q \in \mathcal{Q}$ and $p \in S$, separating $\chi_0$ ($\sum_{p \in S} \chi_0(p) \le |S|$), and applying Cauchy–Schwarz and Montgomery–Vaughan's Multiplicative Large Sieve $\sum_{q \le 2 Q} \frac{q}{\varphi(q)}\sum_{\chi \bmod q}^* |\sum_{p \in S} \chi(p)|^2 \le (X + 4 Q^2)|S|$ (every $\chi \ne \chi_0 \bmod q$ is primitive for prime $q$) yields
\[
   E(S, \mathcal{Q}) \;:=\; \sum_{p \in S}\sum_{\substack{q \in \mathcal{Q} \\ q \mid \Phi_\ell(p)}} 1
   \;\le\; \Lambda\, |S| + \sqrt{\Lambda\,(X + 4 Q^2)\, |S|},
   \qquad \Lambda \;:=\; \sum_{q \in \mathcal{Q}} \frac{\ell}{q - 1}.
\]
Since $q \ge Q + 1$ on $\mathcal{Q}$, Brun–Titchmarsh gives $\Lambda \le \frac{\ell}{Q}\cdot \frac{4 Q}{(\ell - 1)\log(2 Q / \ell)} \le \frac{6}{\log(2 Q / \ell)}$. By hypothesis, since $\ell \ge 3$ implies $\ell - 1 \ge \frac{2}{3}\ell$ and $p > X^{1/2}$ implies $\log p > \frac{1}{2}\log X$, every $p \in S$ obeys $\sum_{q \in \mathcal{Q},\, q \mid \Phi_\ell(p)} \log q \ge \theta(\ell - 1)\log p > \frac{\theta \ell \log X}{3} > \frac{\theta \ell \log X}{4}$; dividing by $\log(2 Q)$ gives $E(S, \mathcal{Q}) \ge \frac{\theta \ell \log X}{4\log(2 Q)} |S|$. Whenever $\ell \ge \frac{48 \log(2 Q)}{\theta (\log X)\log(2 Q / \ell)}$, we have $\Lambda |S| \le \frac{1}{2} E(S, \mathcal{Q})$, so $\frac{\theta \ell \log X}{8\log(2 Q)}|S| \le \sqrt{\Lambda (X + 4 Q^2)|S|}$. Squaring, using $X + 4 Q^2 \le 5 Q^2$ ($Q \ge X^{1/2}$), and multiplying by $\ell \log X$ gives $|S|\,\ell\log X \le \frac{1920\, Q^2 (\log(2 Q))^2}{\theta^2 \ell (\log X)\log(2 Q / \ell)}$, proving (10). $\square$

---

## 3. Exact Verification, Negative Control, and Remaining Open Gap

- **Exact verification (`verify_moment_repulsion.py`, `CP300_RECEIPT.json`, exit `0`, `0.843s`):**
  - Verified Lemma 1 LTE decomposition (`9,690` triples), Hensel prime-power residue counts $\omega_d^*(q) = \gcd(d, q - 1) - 1$ (`1,872` triples), $d$-independent Teichmüller counts $q - 2$ (`48` prime-power pairs), and even-$d$ 2-adic bounds (`675` pairs) with zero exceptions.
  - Verified exact idempotent partition counts (`1, 3, 10, 41, 196, 1057` for $k = 1..6$), exact Dirichlet binomial inequality $\binom{a + 2^k - 1}{2^k - 1} \ge (a + 1)^k$ (`1,206` pairs), explicit 3rd-moment inequality on primes $p \le 40{,}000, R = 31$ (`ratio_actual_to_bound = 0.002979..0.004438` across $d \in \{3, 5, 7, 9, 15, 21\}$), Regime A ratio $\le 1$, Dirichlet tail bounds ($k = 3, 4$), and Theorem 2(2) exact `Fraction` exponents across 19 grid values of $\delta \in (0, \frac{1}{2})$.
  - Empirical $B(p, d, 37)$ on primes $p \in (223, 50{,}000]$ confirms rapid decay with $d$ (`max_B`: `0.336` at $d=5$, `0.177` at $d=7$, `0.110` at $d=11$, `0.037` at $d=13$, `0.030` at $d=19$; zero primes with $B \ge 0.50$ across all tested $d$), and adversarial Large Sieve counts at $X = 20{,}000, Q = 200$ satisfy (10) with ratio `0.048..0.058`.
- **Negative control (why $L_t^{\frac{1}{3} - \varepsilon}$ and $L_t^{\frac{1}{2} - \varepsilon}$ are structural walls of the moment / Large Sieve methods):**
  1. In Theorem 1, **two independent mechanisms** pin $R$ at $L^{\frac{1}{3} - \varepsilon}$: the $k = 3$ moment requires $R^3 \le L^{1 - 3\varepsilon'}$ to keep $\operatorname{lcm}(q_1^{a_1}, q_2^{a_2}, q_3^{a_3}) < X$ for Brun–Titchmarsh, and the Teichmüller bound $|\mathcal{B}_3| \cdot R \ll R^3$ simultaneously hits $L$ at $R = L^{1/3}$.
  2. In Theorem 3(2), the Multiplicative Large Sieve is an $L^2$ bound giving $Q^2 / (\ell \log Q)$ per prime $\ell$; summing over all $\pi(Q/2) \sim Q / \log Q$ prime lengths $\ell$ multiplies by $\log\log Q$ (losing the $\ell$-saving) and gives $Q^2 \log\log Q$, which exceeds $L$ for every $Q > L^{1/2}$.
- **Exact remaining open gap:** Unconditional exponential growth ($\liminf L_T / T > 0$) and full Erdős #410 ($L_T / T \to \infty$) remain open. On $p \le L_t$, Theorems 1–2 unconditionally rule out mass staying below $L_{t+1}^{\frac{1}{3} - \varepsilon}$ (and force any 100% sub-linear slow-band orbit to keep $o(1)$ mean mass on $p \le L_t^{\frac{1}{3} - \varepsilon}$); the surviving sub-linear Regime II cloud is now pinned inside the **annulus $p \in (L_t^{\frac{1}{3} - \varepsilon},\, L_t]$** with growing prime (or small-divisor-poor) lengths $e_p + 1 > (\log U)^{\frac{1}{2} - \delta}$ passing mass among primes in $(L_{t+1}^{\frac{1}{3} - \varepsilon},\, L_{t+1}]$, alongside the super-linear Regime III quadratic cloud ($p \approx L_t^B, B > 1, e_p = 2$).
