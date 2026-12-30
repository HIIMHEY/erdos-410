# Cp291. Self-Contained Selberg Sieve Extinction of Bounded-Exponent Sub-Linear Mass, Exact $p\, x_{t,p}$ Gain Identity, and Dynamic Gain–Stewart Repulsion

Unconditional solo solver paper results (Phase 2, Route C — Unrestricted Slow Band; independent audit pending). No `abc` hypothesis, no width bound, no weight-floor assumption, and (except where explicitly stated in zero-slope / slow-band corollaries) no exponent bound or zero-slope hypothesis is used. All Selberg $\Lambda^2$ sieve mechanics (exact rational `Fraction` checks of $|\lambda_d| \le 1$, quadratic-form diagonalization, $S_1 S_2 \le G(z)$, and Rankin tail bounds), empirical prime counts for $\Phi_\ell(p)$ ($\ell \in \{3, 5, 7\}$), exact $p\, x_{t,p}$ gain inequalities on $\sigma$-orbits, synthetic Gain–Mesoscopic splits, and Theorem 3 integral calculus bounds are verified in [verify_cp291.py](../../experiments/cp291/verify_cp291.py) ([CP291_RECEIPT.json](../../experiments/cp291/CP291_RECEIPT.json)).

Building directly on [cp210 LOG_PROFILE.md](../cp210/LOG_PROFILE.md), [cp283 FRACTIONAL_MOMENT_AND_REPULSION.md](../cp283/FRACTIONAL_MOMENT_AND_REPULSION.md), and [cp285 REPAIRS.md](../cp285/REPAIRS.md) §2, this note establishes three unconditional mechanisms on the unrestricted slow band:

1. **Self-Contained Selberg $\Lambda^2$ Sieve for $\Phi_\ell(p)$ & Exponential Growth for Bounded-Exponent Sub-Linear Mass (Theorem 1 & Corollary 1.1).** A self-contained 25-line Selberg $\Lambda^2$ sieve (using only Mertens' 1874 theorem in arithmetic progressions) proves
   \[
      \#\{p \le X : p \text{ prime},\; P^-(\Phi_\ell(p)) > Y\} \;\le\; C_\ell \frac{X}{(\log X)\,\max\!\left(1,\, \log\min(Y, X^{1/(40\ell)})\right)}
   \]
   uniformly for all $X, Y \ge 2$ and every fixed odd prime $\ell \ge 3$. Consequently, on every zero-slope subsequence $L_{T_j}/T_j \to 0$ (and every dyadic slow band $[s(H), s(2H))$ of length $N = M H$, $M \to \infty$), for every fixed $E \ge 2$ the mean log-mass on bounded-exponent primes $p \le L_t \Psi(\min(M_j, L_t))$ ($\Psi(u) = o(\log u)$) vanishes identically—killing the bounded-exponent realization of `cp210` §7's $u = 1, v = 0$ boundary law. Equivalently, positive lower time-average mass on bounded-exponent primes $p \le L_t$ forces **unconditional exponential growth** $\liminf_{T \to \infty} L_T / T > 0$ (upgrading `cp283`/`cp285`'s $T^{1/2}$ to linear $T$ for bounded exponents). The same bound eliminates slowly growing exponents $e_p \le o(\log\min(M, L_t))$ whenever $e_p + 1$ has a prime factor in any fixed finite odd prime set $S$.
2. **Exact $p\, x_{t,p}$ Gain Identity & Refined Bounded-Exponent Integral Gain (Theorem 2).** For **every** integer $a > 1$ ($L = \log a$, **unrestricted exponents**) and every threshold $\Theta > 0$, the product-weighted mass share $\nu_a(\Theta) := L^{-1}\sum_{p\, e \log p \le \Theta} e\log p$ obeys $\nu_a(\Theta) \le c_{\mathrm{gain}} (\Theta / L) g_a$ with $c_{\mathrm{gain}} := (2\log(3/2))^{-1} \approx 1.23315$. Hence $\sum_{t < T} \nu_t(C L_t) \le c_{\mathrm{gain}} C (L_T - L_0)$: positive lower time-average mass on $p\, e_p \log p \le C L_t$ (unrestricted exponents!) forces **unconditional exponential growth** $\liminf_{T \to \infty} L_T / T \ge \delta / (c_{\mathrm{gain}} C) > 0$, removing the $\log T$ loss from `cp283` Theorem 4 Part 3 ($p e_p \le L_t \implies T/\log T$) and sharpening $\sum \nu_t(L_t^B) \le \frac{c_{\mathrm{gain}}}{B} L_T^B$ across all $B \ge 1$. Moreover, on $p \le L_t^B$ ($B \ge 1$) with bounded exponents $e_p \le E$, refining `cp285` §2 with $X_t^{\le E}(L_t^B) \le E B \log L_t$ yields $\sum_{t < T, L_t \ge 1} \mu_t^{\le E}(L_t^B) \le E L_T^B \log L_T + \frac{E B}{2e} L_T$, forcing $L_T \gg_{E, B, \delta} (T/\log T)^{1/B}$ (a full power of $L_T$ stronger than `cp285` §2's $T^{1/(B+1)}$).
3. **Dynamic Gain–Stewart Scale Duality & Gain–Mesoscopic Fusion (Theorem 3).** Replacing Chebyshev's $\vartheta(Y) < 2 Y$ in `cp283` Theorem 2 by Theorem 2's $\nu_a(Y D \log Y)$ identity, and fusing Theorem 2 with `cp283` Theorem 3's mesoscopic repulsion $\mathcal{B}_t(c_0, \eta)$, breaks dynamically past `cp283`'s static $L_t^{1/2}$ repulsion barrier across **all** slowness regimes (unrestricted exponents, arbitrary diffuse distributions):
   - *Continuous global growth–repulsion dichotomy:* For every fixed seed $n > 1$, every $\beta \in (\frac{1}{2}, 1]$, every $\gamma < \frac{\beta}{208}$, and every $\sigma \in (0, \frac{\beta}{104} - 2\gamma)$,
     \[
        \frac{1}{T}\sum_{t = 0}^{T - 1} \mu_t\!\left(L_t^\beta e^{\gamma b(L_t)}\right) \;\le\; \frac{1}{2} + \frac{c_{\mathrm{gain}}}{4\beta}\, \frac{L_T^{2\beta} \exp(-\sigma\, b(L_T))}{T} + o(1).
     \]
     Thus keeping $> 1/2$ mean mass on $p \le L_t^\beta e^{\gamma b(L_t)}$ forces $L_T \gg T^{\frac{1}{2\beta}} \exp\bigl(\frac{\sigma}{2\beta} b(T^{\frac{1}{2\beta}})\bigr)$ (beating `cp285` §2's $T^{\frac{1}{\beta+1}}$ for every $\beta \in (\frac{1}{2}, 1]$, jumping e.g. from $T^{3/5}$ to $T^{3/4}$ at $\beta = 2/3$ and beating $T^{1/2}$ by a Stewart sub-exponential factor at $\beta = 1$), while every orbit with $L_T = o(T^{\frac{1}{2\beta}} e^{\frac{\sigma}{2\beta} b(T^{\frac{1}{2\beta}})})$ obeys $\limsup \bar{\mu}_T(L_t^\beta e^{\gamma b(L_t)}) \le \frac{1}{2}$ (lifting the $1/2$ repulsion cap all the way to $L_t e^{c_0 b(L_t)}$ on all orbits with $L_T = O(T^{1/2})$!). At $\beta = 1/2$ and any $\gamma \ge 1/416$, $> 1/2$ mean mass on $p \le L_t^{1/2} e^{\gamma b(L_t)}$ forces near-exponential growth $L_T \gg T \exp(-(2\gamma - \frac{1}{208} + \varepsilon) b(T))$.
   - *Dyadic slow bands ($N = M H$, $M \to \infty$):* The $1/2$ repulsion cutoff leaps to the geometric-mean scale $\sqrt{\frac{\kappa M L_t}{\log(2 + M L_t)}} \exp\bigl(\frac{c}{2} b(\sqrt{M L_t})\bigr)$ for $1 \ll M \le H$, while Gain–Mesoscopic Fusion couples $\mu_t(\min(R_t e^{\eta b(L_t)}, L_t e^{c_0 b(L_t)})) + \mu_{t+1}(L_{t+1} e^{c_0 b(L_{t+1})}) \le 1 + c_{\mathrm{gain}} R_t g_t + O(e^{-\delta b(L_t)})$ (yielding an exponential-growth criterion at $R_t = 1$ and saturating the $1/2$ cap at $L_t e^{c_0 b(L_t)}$ even on sub-quadratic bands $N \ge H^2 e^{-(\eta - c_0 - \varepsilon) b(H)} \ll H^2$).

---

## 1. Notation and Statements

Let $a > 1$, $L = \log a$, $L' = \log \sigma(a)$, and $g_a = L' - L = \log(\sigma(a)/a)$. For each full prime power $p^e \parallel a$, write $x_{a, p} := e\log p$, $d_p := e + 1$, $U_d(p) := \sigma(p^{d-1}) = (p^d - 1)/(p - 1)$, and $g_{a, p} := \log(U_{d_p}(p)/p^e) \ge \log(1 + 1/p)$. Put $c_{\mathrm{gain}} := (2\log(3/2))^{-1} \approx 1.23315$, $b(u) := (\log u)/(\log\log u)$ for $u \ge 16$, and $P^-(m) := \min\{q \text{ prime} : q \mid m\}$ for integers $m \ge 2$. For an odd prime $\ell \ge 3$, $\Phi_\ell(x) := 1 + x + \dots + x^{\ell - 1} = (x^\ell - 1)/(x - 1)$ is the $\ell$-th cyclotomic polynomial.

For cutoffs $Y > 0$, $D \ge 2$, $\Theta > 0$, $E \ge 2$, and a finite set $S$ of odd primes, define:
\[
   \mu_a(Y) := \frac{1}{L}\sum_{\substack{p^e \parallel a \\ p \le Y}} x_{a,p}, \qquad
   \mu_a^{\le E}(Y) := \frac{1}{L}\sum_{\substack{p^e \parallel a \\ p \le Y,\; e \le E}} x_{a,p}, \qquad
   \mu_a^{\le D,\, S}(Y) := \frac{1}{L}\sum_{\substack{p^e \parallel a \\ p \le Y,\; e \le D \\ \exists \ell \in S:\; \ell \mid (e+1)}} x_{a,p},
\]
\[
   \mathcal{E}_a(D) := \frac{1}{L}\sum_{\substack{p^e \parallel a \\ e + 1 \ge D}} x_{a,p}, \qquad
   \nu_a(\Theta) := \frac{1}{L}\sum_{\substack{p^e \parallel a \\ p\, x_{a,p} \le \Theta}} x_{a,p}.
\]
Along an orbit $a_t = \sigma^t(n)$ ($n > 1$), abbreviate $L_t := \log a_t$, $g_t := g_{a_t} = L_{t+1} - L_t$, $x_{t,p} := x_{a_t, p}$, $\mu_t := \mu_{a_t}$, $\mu_t^{\le E} := \mu_{a_t}^{\le E}$, $\mathcal{E}_t := \mathcal{E}_{a_t}$, and $\nu_t := \nu_{a_t}$. For $H \ge 16$, a dyadic band $[l, r) := [s(H), s(2H))$ is the maximal integer interval with $L_t \in [H, 2H)$ for all $t \in [l, r)$, of length $N := r - l$ and slowdown factor $M := N / H$.

**Theorem 1 (Self-contained Selberg $\Lambda^2$ sieve bound for $\Phi_\ell(p)$).** *Fix an odd prime $\ell \ge 3$. There exists a constant $C_\ell > 0$ depending only on $\ell$ such that for all real $X \ge 2$ and all real $Y \ge 2$,*
\[
   \#\bigl\{p \le X : p \text{ prime},\; P^-(\Phi_\ell(p)) > Y\bigr\} \;\le\; C_\ell\, \frac{X}{(\log X)\,\max\!\left(1,\; \log\min\!\left(Y,\, X^{1/(40\ell)}\right)\right)}. \tag{1}
\]

**Corollary 1.1 (Extinction of bounded-exponent sub-linear mass and exponential growth criterion).** *Fix any seed $n > 1$ ($a_t = \sigma^t(n)$, $L_t = \log a_t$) and any fixed integer $E \ge 2$.*
1. *(Zero-slope extinction and exponential growth criterion.)* *Along every zero-slope subsequence $T_j \to \infty$ with $M_j := T_j / L_{T_j} \to \infty$, and for every function $\Psi : [1, \infty) \to [1, \infty)$ obeying $\Psi(u) = o(\log u)$ as $u \to \infty$,*
   \[
      \lim_{j \to \infty} \frac{1}{T_j} \sum_{t = 0}^{T_j - 1} \mu_t^{\le E}\!\Bigl(L_t\, \Psi\!\bigl(\min(M_j, L_t)\bigr)\Bigr) \;=\; 0. \tag{2}
   \]
   *Equivalently, if $\liminf_{T \to \infty} \frac{1}{T}\sum_{t = 0}^{T - 1} \mu_t^{\le E}(L_t) > 0$, then the orbit achieves unconditional exponential growth $\liminf_{T \to \infty} L_T / T > 0$ (i.e. $\liminf_{T \to \infty} a_T^{1/T} > 1$).*
2. *(Quantitative dyadic slow-band rate and $S$-divisible growing exponents.)* *On every nonempty dyadic band $[l, r) = [s(H), s(2H))$ with $H \ge 16$ and $M = N/H \ge 2$,*
   \[
      \frac{1}{N} \sum_{t = l}^{r - 1} \mu_t^{\le E}(L_t) \;\ll_E\; \frac{1}{\max\!\bigl(1,\; \log\min(M, H)\bigr)}. \tag{3}
   \]
   *More generally, for any fixed nonempty finite set $S$ of odd primes and any threshold $D \ge 2$,*
   \[
      \frac{1}{N} \sum_{t = l}^{r - 1} \mu_t^{\le D,\, S}(L_t) \;\ll_S\; \frac{D}{\max\!\bigl(1,\; \log\min(M, H)\bigr)} + \frac{1}{\max(1, \log M)^2}. \tag{4}
   \]
   *In particular, on any zero-slope subsequence, prime powers with $p \le L_t$, $e_p = o(\log\min(M_j, L_t))$, and $\gcd(e_p + 1, \prod_{\ell \in S}\ell) > 1$ carry $o(1)$ mean log-mass.*

**Theorem 2 (Exact $p\, x_{t,p}$ gain identity and refined bounded-exponent integral gain).** *Put $c_{\mathrm{gain}} := (2\log(3/2))^{-1} \approx 1.23315$.*
1. *(Pointwise and integral product-weighted gain, unrestricted exponents.)* *For every integer $a > 1$ ($L = \log a$) and every $\Theta > 0$,*
   \[
      \nu_a(\Theta) \;\le\; c_{\mathrm{gain}}\, \frac{\Theta}{L}\, g_a. \tag{5}
   \]
   *Consequently, for every fixed seed $n > 1$, every $T \ge 1$, and every nondecreasing function $\Psi : (0, \infty) \to (0, \infty)$,*
   \[
      \sum_{t = 0}^{T - 1} \nu_t\!\bigl(\Psi(L_t)\, L_t\bigr) \;\le\; c_{\mathrm{gain}} \int_{L_0}^{L_T} \Psi(x)\, dx. \tag{6}
   \]
   *In particular:*
   - *At $\Psi(x) = C > 0$: $\sum_{t < T} \nu_t(C L_t) \le c_{\mathrm{gain}} C (L_T - L_0)$. Thus if $\liminf_{T \to \infty} \frac{1}{T}\sum_{t < T} \nu_t(C L_t) \ge \delta > 0$, then $\liminf_{T \to \infty} \frac{L_T}{T} \ge \frac{\delta}{c_{\mathrm{gain}} C} > 0$ (unconditional exponential growth with unrestricted exponents, closing the $\log T$ gap of `cp283` Theorem 4 Part 3).*
   - *At $\Psi(x) = x^{B - 1}$ ($B \ge 1$): $\sum_{t < T} \nu_t(L_t^B) \le \frac{c_{\mathrm{gain}}}{B} L_T^B$ (removing the $\log L_T$ factor of `cp283` eq. (12)).*
   - *On any nonempty dyadic band $[l, r) = [s(H), s(2H))$ ($H \ge 16$, $N = M H$) and any $\kappa > 0$: $\frac{1}{N}\sum_{t = l}^{r - 1} \nu_t(\kappa M L_t) \le 2 c_{\mathrm{gain}} \kappa$. Thus as $M \to \infty$, $100\%$ of mean log-mass resides on prime powers obeying $p\, e_p \log p > (M/\omega(M)) L_t$ (forcing diverging exponents $e_p > M/(\omega(M)\log L_t)$ on $p \le L_t$ whenever $M/\log H \to \infty$).*
2. *(Refined bounded-exponent integral gain on $p \le L_t^B$.)* *For every seed $n > 1$, every fixed $E \ge 2$, every $B \ge 1$, and every $T \ge 1$,*
   \[
      \sum_{\substack{0 \le t < T \\ L_t \ge 1}} \mu_t^{\le E}(L_t^B) \;\le\; E\, L_T^B \log L_T + \frac{E B}{2 e}\, L_T. \tag{7}
   \]
   *Hence if $\liminf_{T \to \infty} \frac{1}{T}\sum_{t < T} \mu_t^{\le E}(L_t^B) \ge \delta > 0$ for fixed $E \ge 2$ and $B > 1$, then $L_T \gg_{E, B, \delta} (T/\log T)^{1/B}$ (a full power of $L_T$ stronger than `cp285` §2's $T^{1/(B+1)}$).*

**Theorem 3 (Dynamic Gain–Stewart scale duality and Gain–Mesoscopic fusion).**
1. *(Finite-integer Dynamic Gain–Stewart Duality.)* *Fix $c \in (0, \frac{1}{104})$ and $\eta \in (0, \frac{1}{104} - c)$, and let $C_{c, \eta} > 0$ be the constant of `cp283` Theorem 2 eq. (3). For **every** integer $a > 1$ ($L = \log a$, $L' = \log\sigma(a)$), every $Y \ge 2$, and every $D \ge 16$,*
   \[
      \mu_a(Y) + \mu_{\sigma(a)}\!\left(D e^{c\, b(D)}\right) \;\le\; 1 + c_{\mathrm{gain}} \frac{Y D \log Y}{L}\, g_a + C_{c, \eta} \exp\!\left(-\left(\frac{1}{104} - c - \eta\right) b(D)\right) + \frac{g_a}{L'}. \tag{8}
   \]
2. *(Global prefix growth–repulsion dichotomy for every $\beta \in [\frac{1}{2}, 1]$.)* *Fix a seed $n > 1$ ($a_t = \sigma^t(n)$, $L_t = \log a_t$).*
   - *For every $\beta \in (\frac{1}{2}, 1]$, every $\gamma < \frac{\beta}{208}$, and every $\sigma \in (0, \frac{\beta}{104} - 2\gamma)$, as $T \to \infty$,*
     \[
        \frac{1}{T}\sum_{t = 0}^{T - 1} \mu_t\!\left(L_t^\beta e^{\gamma\, b(L_t)}\right) \;\le\; \frac{1}{2} + \frac{c_{\mathrm{gain}}}{4\beta}\, \frac{L_T^{2\beta} \exp(-\sigma\, b(L_T))}{T} + o(1). \tag{9}
     \]
     *Consequently, if $\liminf_{T \to \infty} \frac{1}{T}\sum_{t < T} \mu_t(L_t^\beta e^{\gamma b(L_t)}) > \frac{1}{2}$, then $L_T \gg_{\beta, \gamma, \sigma, \delta} T^{\frac{1}{2\beta}} \exp\bigl(\frac{\sigma}{2\beta} b(T^{\frac{1}{2\beta}})\bigr)$; conversely, along every sequence $T_j \to \infty$ with $L_{T_j} = o\bigl(T_j^{\frac{1}{2\beta}} \exp(\frac{\sigma}{2\beta} b(T_j^{\frac{1}{2\beta}}))\bigr)$ (in particular, along every $L_T = O(T^{1/2})$ sequence at $\beta = 1$), $\limsup_j \frac{1}{T_j}\sum_{t < T_j} \mu_t(L_t^\beta e^{\gamma b(L_t)}) \le \frac{1}{2}$.*
   - *At $\beta = \frac{1}{2}$, for every $\gamma \ge \frac{1}{416}$ and every $\tau > 2\gamma - \frac{1}{208}$, as $T \to \infty$,*
     \[
        \frac{1}{T}\sum_{t = 0}^{T - 1} \mu_t\!\left(L_t^{1/2} e^{\gamma\, b(L_t)}\right) \;\le\; \frac{1}{2} + \frac{c_{\mathrm{gain}}}{2}\, \frac{L_T \exp(\tau\, b(L_T))}{T} + o(1). \tag{10}
     \]
     *Thus $> 1/2$ mean mass on $p \le L_t^{1/2} e^{\gamma b(L_t)}$ forces near-exponential growth $L_T \gg T \exp(-\tau\, b(T))$.*
3. *(Pointwise Gain–Mesoscopic fusion and dyadic slow-band repulsion.)* *Fix $n > 1$, $c_0 \ge 0$, and $\eta > 0$ with $c_0 + \eta < \frac{1}{104}$. There exists $\delta = \delta(c_0, \eta) > 0$ such that for **every** positive sequence $(R_t)_{t \ge 0}$, pointwise as $t \to \infty$,*
   \[
      \mu_t\!\left(\min\!\left(R_t e^{\eta\, b(L_t)},\; L_t e^{c_0\, b(L_t)}\right)\right) + \mu_{t+1}\!\left(L_{t+1} e^{c_0\, b(L_{t+1})}\right) \;\le\; 1 + c_{\mathrm{gain}}\, R_t\, g_t + O_{c_0, \eta}\!\left(e^{-\delta\, b(L_t)}\right). \tag{11}
   \]
   *(Moreover, for any $\varepsilon > 0$ with $c_0 + \eta + \varepsilon < \frac{1}{104}$, the cap $L_t e^{c_0 b(L_t)}$ inside the minimum on the left may be raised to $\exp(e^{\varepsilon b(L_t)})$.)*
   *In particular:*
   - *At $R_t = 1$: $\frac{1}{T}\sum_{t < T}\bigl[\mu_t(e^{\eta b(L_t)}) + \mu_{t+1}(L_{t+1} e^{c_0 b(L_{t+1})})\bigr] \le 1 + c_{\mathrm{gain}} \frac{L_T - L_0}{T} + o(1)$, so $> 1$ lower mean forces unconditional exponential growth $\liminf L_T / T > 0$, while every zero-slope subsequence obeys $\limsup \frac{1}{T_j}\sum_{t < T_j}\bigl[\mu_t(e^{\eta b(L_t)}) + \mu_{t+1}(L_{t+1} e^{c_0 b(L_{t+1})})\bigr] \le 1$.*
   - *On any dyadic slow band $[l, r) = [s(H), s(2H))$ of length $N = M H$ ($M \to \infty$, $H \to \infty$) and any $\kappa = \kappa(M) \to 0$ with $\kappa M \to \infty$:*
     1. *(Geometric-mean repulsion, $1 \ll M \le H$):* For every $c \in (0, \frac{1}{104})$, setting $S_t := \sqrt{\frac{\kappa M L_t}{\log(2 + M L_t)}}$,
        \[
           \frac{1}{N}\sum_{t = l}^{r - 1} \mu_t\!\left(S_t \exp\!\left(\frac{c}{2}\, b(S_t)\right)\right) \;\le\; \frac{1}{2} + O(\kappa) + O_c\!\left(e^{-\delta b(S_l)}\right). \tag{12}
        \]
     2. *(Gain–Mesoscopic coupling & sub-quadratic saturation):*
        \[
           \frac{1}{N}\sum_{t = l}^{r - 1} \left[\mu_t\!\left(\min\!\left(\kappa M e^{\eta\, b(L_t)},\; L_t e^{c_0\, b(L_t)}\right)\right) + \mu_{t+1}\!\left(L_{t+1} e^{c_0\, b(L_{t+1})}\right)\right] \;\le\; 1 + O(\kappa) + O_{c_0, \eta}\!\left(e^{-\delta\, b(H)}\right), \tag{13}
        \]
        *which forces $\frac{1}{N}\sum_{t=l}^{r-1} \mu_t(L_t e^{c_0 b(L_t)}) \le \frac{1}{2} + o(1)$ already on sub-quadratic slow bands $N \ge H^2 e^{-(\eta - c_0 - \varepsilon) b(H)} \ll H^2$.*

---

## 2. Proofs

### 2.1. Proof of Theorem 1 and Corollary 1.1

**Proof of Theorem 1.** Fix an odd prime $\ell \ge 3$. Put $C_0(\ell) := \max(55, 2\ell + 1)$, and choose $X_0(\ell) \ge C_0(\ell)^{40\ell}$ sufficiently large that
\[
   X^{1/4} + X^{1/2}\left(1 + \frac{1}{4}\log X\right)^{2\ell - 2} \;\le\; \frac{X}{(\log X)^2} \qquad (\forall\, X \ge X_0(\ell)). \tag{14}
\]
Put $z := X^{1/4}$ and $Y' := \min(Y, X^{1/(40\ell)}) = \min(Y, z^{1/(10\ell)})$. If $X < X_0(\ell)$, then (1) holds trivially by adjusting $C_\ell$ since $\pi(X) \le X$. If $X \ge X_0(\ell)$ and $Y' < C_0(\ell)$, then $\max(1, \log Y') \le \log C_0(\ell)$ and Chebyshev's upper bound $\pi(X) \ll X/\log X$ yields (1) after adjusting $C_\ell$. Assume henceforth that $X \ge X_0(\ell)$ and $Y' \ge C_0(\ell)$ (so $2\ell + 1 \le Y' \le z^{1/(10\ell)} \le z$).

1. *Sifting setup and residue counts.* Set $P(z) := \prod_{q \le z} q$ (product over primes). For each prime $q \le z$, define the forbidden residue set $\Omega_q \subset \mathbb{Z}/q\mathbb{Z}$ by
   \[
      \Omega_q := \begin{cases}
         \{a \bmod q : a \equiv 0 \text{ or } \Phi_\ell(a) \equiv 0 \pmod q\}, & q \le Y', \\
         \{0 \bmod q\}, & Y' < q \le z,
      \end{cases}
   \]
   and put $\omega(q) := |\Omega_q|$. Note that $\Phi_\ell(0) = 1 \not\equiv 0 \pmod q$, so $0 \bmod q$ is never a root of $\Phi_\ell$. For $q \le Y'$:
   - If $q \equiv 1 \pmod \ell$, then $X^\ell - 1$ splits into $\ell$ distinct linear factors over $\mathbb{F}_q$ (as $\gcd(X^\ell - 1, \ell X^{\ell-1}) = 1$ in $\mathbb{F}_q[X]$); removing the root $1 \bmod q$ leaves $\ell - 1$ distinct nonzero roots of $\Phi_\ell$, so $\omega(q) = \ell$. Since $\ell$ is odd and $q$ is prime, $q \ge 2\ell + 1 > \ell$.
   - If $q = \ell$ (which satisfies $q \le Y'$), then $\Phi_\ell(X) \equiv (X - 1)^{\ell - 1} \pmod \ell$ has the unique root $1 \bmod \ell$, so $\omega(\ell) = 2 < \ell$.
   - If $q \ne \ell$ and $q \not\equiv 1 \pmod \ell$, any root $a \in \mathbb{F}_q$ of $\Phi_\ell$ satisfies $a^\ell = 1$ with $\gcd(\ell, q - 1) = 1$, forcing $a = 1$ and $0 = \Phi_\ell(1) = \ell \in \mathbb{F}_q$, impossible; hence $\omega(q) = 1 < q$.

   Thus $1 \le \omega(q) < q$ for every prime $q \le z$, and $\omega(q) \le \ell$. Every prime $p \le X$ with $P^-(\Phi_\ell(p)) > Y$ either satisfies $p \le z$ (at most $z$ primes) or satisfies $p > z$ and $p \bmod q \notin \Omega_q$ for all primes $q \le z$. Writing $\mathcal{A}_d := \{n \in [1, X] \cap \mathbb{Z} : n \bmod q \in \Omega_q \text{ for all } q \mid d\}$ for squarefree $d \mid P(z)$ and extending $\omega$ multiplicatively ($\omega(d) = \prod_{q \mid d}\omega(q)$), the Chinese Remainder Theorem gives $|\mathcal{A}_d| = g(d) X + r_d$ with $g(d) := \omega(d)/d$ and $|r_d| \le \omega(d)$.

2. *Selberg $\Lambda^2$ diagonalization and $|\lambda_d| \le 1$.* Let $S := \#\{n \in [1, X] \cap \mathbb{Z} : n \bmod q \notin \Omega_q \text{ for all } q \le z\}$, so the target count is at most $z + S$. For any real weights $\{\lambda_d\}_{d \le z,\, d \mid P(z)}$ with $\lambda_1 = 1$,
   \[
      S \;\le\; \sum_{n \le X} \left(\sum_{\substack{d \le z,\; d \mid P(z) \\ n \in \mathcal{A}_d}} \lambda_d\right)^2
      \;=\; X \sum_{d_1, d_2 \le z} \lambda_{d_1} \lambda_{d_2} g([d_1, d_2]) + R,
   \]
   where $|R| \le \sum_{d_1, d_2 \le z} |\lambda_{d_1}| |\lambda_{d_2}| \omega([d_1, d_2]) \le \bigl(\sum_{d \le z,\, d \mid P(z)} |\lambda_d|\, \omega(d)\bigr)^2$ since $\omega([d_1, d_2]) \le \omega(d_1)\omega(d_2)$. Define the positive multiplicative function $h(q) := (q - \omega(q))/\omega(q) > 0$ on $q \le z$, so $1/g(m) = \prod_{q \mid m}(1 + h(q)) = \sum_{k \mid m} h(k)$ for squarefree $m \mid P(z)$. Since $g([d_1, d_2]) = g(d_1)g(d_2)/g(\gcd(d_1, d_2))$,
   \[
      \sum_{d_1, d_2 \le z} \lambda_{d_1} \lambda_{d_2} g([d_1, d_2]) \;=\; \sum_{\substack{k \le z \\ k \mid P(z)}} h(k)\, y_k^2,
      \qquad y_k := \sum_{\substack{d \le z,\; d \mid P(z) \\ k \mid d}} \lambda_d g(d).
   \]
   By Möbius inversion, $\lambda_d g(d) = \sum_{k \le z,\, k \mid P(z),\, d \mid k} \mu(k/d) y_k$. Choose
   \[
      y_k := \frac{\mu(k)}{h(k)\, G(z)}, \qquad G(z) := \sum_{\substack{k \le z \\ k \mid P(z)}} \frac{1}{h(k)}.
   \]
   Then $\lambda_1 = \sum_{k \le z,\, k \mid P(z)} \mu(k) y_k = 1$, and the quadratic form equals $1/G(z)$. Moreover, for every squarefree $d \le z$ dividing $P(z)$, writing $k = dm$ with $(m, d) = 1$ gives $\mu(m)\mu(dm) = \mu(d)$, and using $1/(g(d)h(d)) = \prod_{q \mid d}\frac{q}{q - \omega(q)} = \prod_{q \mid d}(1 + 1/h(q)) = \sum_{r \mid d} 1/h(r)$,
   \[
      |\lambda_d| \;=\; \frac{1}{G(z)} \left(\sum_{r \mid d} \frac{1}{h(r)}\right)\left(\sum_{\substack{m \le z/d \\ m \mid P(z),\; (m, d) = 1}} \frac{1}{h(m)}\right)
      \;=\; \frac{1}{G(z)} \sum_{\substack{r \mid d,\; m \le z/d \\ m \mid P(z),\; (m, d) = 1}} \frac{1}{h(rm)} \;\le\; 1,
   \]
   since the products $rm \le d(z/d) = z$ are distinct squarefree divisors of $P(z)$.

3. *Remainder bound.* For every squarefree $d \mid P(z)$, $\omega(d) \le \ell^{\omega_{\mathrm{prime}}(d)} = \tau_\ell(d)$, where $\tau_\ell(n)$ is the $\ell$-fold divisor function. Induction on $\ell \ge 1$ gives $\sum_{n \le z} \tau_\ell(n) \le z(1 + \log z)^{\ell - 1}$ (using $\sum_{a \le z} 1/a \le 1 + \log z$). Since $|\lambda_d| \le 1$, we get $|R| \le z^2(1 + \log z)^{2\ell - 2}$, whence by (14),
   \[
      z + |R| \;\le\; \frac{X}{(\log X)^2} \;\le\; \frac{X}{(\log X)\log Y'}.
   \]

4. *Lower bound on $G(z)$.* Partition the primes $\le z$ into $Q_2 := \{q \le Y' : q \equiv 1 \pmod \ell\}$ and $Q_1 := \{q \le z : q \notin Q_2\}$. Because $Q_1 \cap Q_2 = \varnothing$, multiplying squarefree $Q_1$-smooth $k_1 \le \sqrt{z}$ by squarefree $Q_2$-smooth $k_2 \le \sqrt{z}$ yields distinct squarefree divisors $k_1 k_2 \le z$ of $P(z)$, so $G(z) \ge S_1 S_2$, where
   \[
      S_j := \sum_{\substack{k \le \sqrt{z} \\ p \mid k \Rightarrow p \in Q_j}} \frac{\mu^2(k)}{h(k)} \qquad (j = 1, 2).
   \]
   - *Bound on $S_1$:* Every integer $1 \le n \le \sqrt{z}$ factors uniquely as $n = a m$ with $a$ $Q_1$-smooth and $m$ $Q_2$-smooth, and its $Q_1$-radical $k_1 := \operatorname{rad}(a)$ obeys $k_1 \le \sqrt{z}$. Expanding each geometric series $(1 - 1/q)^{-1} = 1 + q^{-1} + q^{-2} + \cdots$ and using $\frac{1}{k_1}\prod_{q \mid k_1}(1 - 1/q)^{-1} = \prod_{q \mid k_1}\frac{1}{q - 1} \le \prod_{q \mid k_1}\frac{\omega(q)}{q - \omega(q)} = 1/h(k_1)$,
     \[
        \frac{1}{8}\log X \;=\; \log(\sqrt{z}) \;<\; \sum_{n \le \sqrt{z}} \frac{1}{n} \;\le\; S_1 \prod_{q \in Q_2} \left(1 - \frac{1}{q}\right)^{-1}
        \implies S_1 \;\ge\; \frac{1}{8}(\log X)\prod_{q \in Q_2}\left(1 - \frac{1}{q}\right).
     \]
   - *Bound on $S_2$:* Set $P_2 := \prod_{q \in Q_2}(1 + 1/h(q))$ and $T_2 := P_2 - S_2$ (the sum over $k_2 > \sqrt{z}$). Apply Rankin's trick with $\alpha := 1/\log Y'$: using $h(q) + 1 = q/\ell$ for $q \in Q_2$, $1 + u \le e^u$, and $q^\alpha - 1 \le (e - 1)\alpha\log q$ (since $\alpha\log q \le 1$),
     \[
        \frac{T_2}{P_2} \;\le\; z^{-\alpha/2} \prod_{q \in Q_2}\frac{1 + q^\alpha/h(q)}{1 + 1/h(q)}
        \;=\; z^{-\alpha/2} \prod_{q \in Q_2}\left(1 + \frac{\ell(q^\alpha - 1)}{q}\right)
        \;\le\; \exp\!\left(-\frac{\alpha}{2}\log z + (e - 1)\ell\alpha \sum_{q \le Y'} \frac{\log q}{q}\right).
     \]
     By Chebyshev's elementary bound $\vartheta(t) < 2 t$ and partial summation, $\sum_{q \le Y'}\frac{\log q}{q} = \frac{\vartheta(Y')}{Y'} + \int_2^{Y'}\frac{\vartheta(t)}{t^2}\, dt < 2 + 2\log Y'$. Since $\frac{\log z}{\log Y'} \ge 10\ell$ and $Y' \ge 55$ ($\log 55 > 4$), the exponent is at most $\ell(-5 + (e - 1)(2 + 2/\log 55)) < -2.1 < -\log 2$, whence $T_2 < \frac{1}{2} P_2$ and $S_2 > \frac{1}{2} P_2$.
   - *Product cancellation and Mertens in APs:* Multiplying the bounds for $S_1$ and $S_2$, each factor $q \in Q_2$ cancels identically to
     \[
        \left(1 - \frac{1}{q}\right)\left(1 + \frac{\ell}{q - \ell}\right) \;=\; \frac{q - 1}{q - \ell} \;=\; 1 + \frac{\ell - 1}{q - \ell} \;>\; 1 + \frac{\ell - 1}{q}.
     \]
     Using $\log(1 + u) \ge u - u^2/2$ ($u > 0$), $\sum_{q \in Q_2}\frac{(\ell - 1)^2}{2 q^2} \le \frac{\ell^2}{2}\sum_{k \ge 1}\frac{1}{(2\ell k)^2} = \frac{\pi^2}{48} < 1$, and Mertens' 1874 theorem in arithmetic progressions $\sum_{q \le Y',\, q \equiv 1 \pmod \ell}\frac{1}{q} = \frac{1}{\ell - 1}\log\log Y' + O_\ell(1)$,
     \[
        \log\prod_{q \in Q_2}\frac{q - 1}{q - \ell} \;>\; (\ell - 1)\sum_{\substack{q \le Y' \\ q \equiv 1 \pmod \ell}}\frac{1}{q} - 1 \;=\; \log\log Y' + O_\ell(1).
     \]
     Hence $G(z) \ge S_1 S_2 \ge c_\ell (\log X)\log Y'$, and $z + X/G(z) + |R| \le (c_\ell^{-1} + 1)\frac{X}{(\log X)\log Y'}$. This proves (1). $\square$

**Proof of Corollary 1.1.**
First note two elementary bad-date counts on any interval $[l, r)$ with $L_l \ge 1$:
- If $a_t$ is not an odd square, then either $2 \mid a_t$ (so $g_t \ge \log(3/2)$) or $a_t$ is odd with an odd exponent $e_p$, so $2 \mid U_{e_p + 1}(p) \mid a_{t+1}$ and $g_{t+1} \ge \log(3/2)$. Thus
  \[
     \#\{t \in [l, r) : a_t \text{ not an odd square}\} \;\le\; \frac{(L_r - L_l) + (L_{r+1} - L_{l+1})}{\log(3/2)}. \tag{15}
  \]
- For any $Y \ge 2$, every date $t \in [l, r)$ with $P^-(a_{t+1}) \le Y$ satisfies $g_{t+1} \ge \log(1 + 1/Y) \ge (Y + \frac{1}{2})^{-1}$ (by `cp285` §2's $\log(1 + v) \ge 2v/(2 + v)$), so
  \[
     \#\{t \in [l, r) : P^-(a_{t+1}) \le Y\} \;\le\; \left(Y + \tfrac{1}{2}\right)(L_{r+1} - L_{l+1}). \tag{16}
  \]
On any date $t$ where $P^-(a_{t+1}) > Y$ and any finite set $S$ of odd primes, every prime power $p^e \parallel a_t$ with $\ell \mid (e + 1)$ ($\ell \in S$) satisfies $\Phi_\ell(p) \mid U_{e+1}(p) \mid a_{t+1}$ and therefore $P^-(\Phi_\ell(p)) > Y$. Hence for any $X \ge 2$ and $D \ge 2$, Theorem 1 yields
\[
   \mu_t^{\le D,\, S}(X) \;\le\; \frac{D \log X}{L_t} \sum_{\ell \in S} \#\{p \le X : P^-(\Phi_\ell(p)) > Y\}
   \;\le\; \left(\sum_{\ell \in S} C_\ell\right) \frac{D X}{L_t\, \max\!\bigl(1,\; \log\min(Y, X^{1/(40\max S)})\bigr)}. \tag{17}
\]
When $a_t$ is an odd square and $e \le E$, $e \ge 2$ is even so $e + 1 \in [3, E + 1]$ is divisible by some odd prime in $S_E := \{\ell \text{ prime} : 3 \le \ell \le E + 1\}$, giving $\mu_t^{\le E}(X) \le \mu_t^{\le E,\, S_E}(X)$.

*Part 1:* Let $T_j \to \infty$ with $M_j = T_j / L_{T_j} \to \infty$, and fix $\epsilon \in (0, \frac{1}{2})$. Put $Y_j := \max(2, M_j^{1/2})$. Since $a_{t+1} > a_t$ strictly, $a_t \ge t + 2$, so $L_t \ge \log(\epsilon T_j + 2) \to \infty$ uniformly for $t \in [\epsilon T_j, T_j)$, and $g_{T_j} \le \log(1 + L_{T_j}) = o(L_{T_j})$. By (15)–(16) on $[0, T_j)$, the total number of non-odd-square dates or dates with $P^-(a_{t+1}) \le Y_j$ is $O(Y_j L_{T_j}) = O(T_j / M_j^{1/2}) = o(T_j)$. On every remaining date $t \in [\epsilon T_j, T_j)$, setting $u_t := \min(M_j, L_t) \ge \min(M_j, \log(\epsilon T_j + 2)) \to \infty$ and $X_t := L_t \Psi(u_t) \ge L_t$, we have $\min(Y_j, X_t^{1/(40(E+1))}) \ge u_t^{1/(40(E+1))}$, so (17) gives
\[
   \mu_t^{\le E}(X_t) \;\ll_E\; \frac{\Psi(u_t)}{\log u_t} \;\le\; \sup_{w \ge \min(M_j, \log(\epsilon T_j + 2))} \frac{\Psi(w)}{\log w} \;\to\; 0
\]
uniformly over $t \in [\epsilon T_j, T_j)$. Averaging over $[0, T_j)$ yields $\limsup_j \frac{1}{T_j}\sum_{t < T_j} \mu_t^{\le E}(X_t) \le \epsilon$; letting $\epsilon \to 0$ proves (2). The exponential growth criterion follows immediately by contraposition (taking $\Psi \equiv 1$): if $\liminf L_T/T = 0$, a zero-slope subsequence exists along which the mean of $\mu_t^{\le E}(L_t)$ tends to $0$.

*Part 2:* On a nonempty dyadic band $[l, r) = [s(H), s(2H))$ ($H \ge 16$, $N = M H$, $M \ge 2$), we have $L_r = L_{r-1} + g_{r-1} < 2H + \log(1 + 2H) < 3H$ and $g_r \le \log(1 + 3H)$, whence $L_{r+1} - L_{l+1} < H + \log(1 + 2H) + \log(1 + 3H) < 2H$. Choose $Y := \max(2, M / (\log M)^2)$ (for $M \ge 100$; for $2 \le M < 100$, (3)–(4) hold trivially since $\mu_t \le 1$). Then (15)–(16) bound the bad-date fraction by $O(1/M + Y/M) = O(1/(\log M)^2)$, while $\log Y \ge \frac{1}{2}\log M$, so (17) at $X = L_t \ge H$ yields (4), and specializing to $D = E, S = S_E$ yields (3). $\square$

---

### 2.2. Proof of Theorem 2

**Part 1.** As in `cp283` §2.4, $u \mapsto u/\log(1 + u)$ is strictly increasing on $(0, \infty)$, so every prime $p \ge 2$ obeys $\frac{1}{p} \le c_{\mathrm{gain}}\log(1 + \frac{1}{p}) \le c_{\mathrm{gain}} g_{a, p}$. Hence every prime power $p^e \parallel a$ with $p\, x_{a,p} \le \Theta$ obeys $x_{a,p} \le \Theta/p \le c_{\mathrm{gain}} \Theta\, g_{a, p}$. Summing over such primes and dividing by $L$ gives (5).

For any nondecreasing $\Psi : (0, \infty) \to (0, \infty)$, (5) at $\Theta = \Psi(L_t) L_t$ gives $\nu_t(\Psi(L_t) L_t) \le c_{\mathrm{gain}} \Psi(L_t) g_t \le c_{\mathrm{gain}}\int_{L_t}^{L_{t+1}} \Psi(x)\, dx$, and summing over $0 \le t < T$ proves (6). The specializations $\Psi(x) = C$, $\Psi(x) = x^{B-1}$, and the dyadic-band bound (using $L_r - L_l < H + \log(1 + 2H) < 2H$ for $H \ge 16$) are immediate.

**Part 2.** On every date $t$ with $L_t \ge 1$, every prime $p \mid a_t$ with $p \le L_t^B$ contributes at least $\log(1 + L_t^{-B}) \ge (L_t^B + \frac{1}{2})^{-1}$ to $g_t$, while $e_p \le E$ implies $x_{t,p} \le E \log(L_t^B) = E B \log L_t$. Therefore
\[
   \mu_t^{\le E}(L_t^B) \;\le\; \frac{E B \log L_t}{L_t}\left(L_t^B + \frac{1}{2}\right) g_t
   \;=\; E B L_t^{B - 1}(\log L_t)\, g_t + \frac{E B \log L_t}{2 L_t}\, g_t.
\]
Since $B \ge 1$, $x \mapsto E B x^{B - 1}\log x$ is nondecreasing on $[1, \infty)$ and satisfies $\frac{d}{dx}(E x^B \log x) = E B x^{B-1}\log x + E x^{B-1} \ge E B x^{B-1}\log x$, while $\frac{\log x}{x} \le \frac{1}{e}$ for all $x \ge 1$. Moreover $L_T \ge L_1 = \log \sigma(n) \ge \log 3 > 1$ for every $n \ge 2$ and $T \ge 1$. Summing over $\{0 \le t < T : L_t \ge 1\}$ gives
\[
   \sum_{\substack{0 \le t < T \\ L_t \ge 1}} \mu_t^{\le E}(L_t^B)
   \;\le\; \int_1^{L_T} E B x^{B - 1}\log x\, dx + \frac{E B}{2 e}\sum_{\substack{0 \le t < T \\ L_t \ge 1}} g_t
   \;\le\; E L_T^B \log L_T + \frac{E B}{2 e} L_T,
\]
proving (7). $\square$

---

### 2.3. Proof of Theorem 3

**Part 1.** Every prime power $p^e \parallel a$ with $p \le Y$ and $e + 1 < D$ obeys $p\, e\log p < Y D \log Y$, hence
\[
   \mu_a(Y) - \mathcal{E}_a(D) \;\le\; \frac{1}{L}\sum_{\substack{p^e \parallel a \\ p \le Y,\; e + 1 < D}} x_{a,p} \;\le\; \nu_a(Y D \log Y) \;\le\; c_{\mathrm{gain}}\frac{Y D \log Y}{L}\, g_a
\]
by (5). Adding `cp283` Theorem 2 eq. (3) yields (8).

**Part 2.** Recall from `cp283` §2.2 that along any fixed orbit $a_t = \sigma^t(n)$, $L_t \ge \log(t + 2) \to \infty$, $g_t \le \log(1 + L_t)$, $L_{t+1}/L_t = 1 + O((\log L_t)/L_t)$, and $b(L_{t+1}) = b(L_t) + o(1)$.

- *Case $\beta \in (\frac{1}{2}, 1]$, $\gamma < \frac{\beta}{208}$, $\sigma \in (0, \frac{\beta}{104} - 2\gamma)$:* Set $\Delta := (\frac{\beta}{104} - 2\gamma) - \sigma > 0$, $c' := \frac{1}{104} - \frac{\Delta}{8\beta}$, $c := \frac{1}{104} - \frac{\Delta}{4\beta} \in (0, c')$, $\eta := \frac{1}{2}(\frac{1}{104} - c') > 0$, and $\sigma' := \sigma + \frac{\Delta}{2} = \frac{\beta}{104} - 2\gamma - \frac{\Delta}{2}$. At each large $t$, put $Y_t := L_t^\beta e^{\gamma b(L_t)}$ and $D_t := L_t^\beta e^{(\gamma - \beta c) b(L_t)}$. Since $\beta \le 1$, $\log\beta \le 0$, so $\log\log D_t = \log\log L_t + \log\beta + o(1) \le \log\log L_t + o(1)$ and hence $b(D_t) \ge (\beta - o(1)) b(L_t)$. Therefore
  \[
     \log\!\bigl(D_t e^{c' b(D_t)}\bigr) \;\ge\; \beta\log L_t + \left(\gamma + \frac{\Delta}{8} - o(1)\right) b(L_t) \;>\; \log Y_{t+1}
  \]
  for all $t \ge t_0$. Meanwhile $2\gamma - \beta c = -\sigma' - \frac{\Delta}{4}$, so $\frac{Y_t D_t \log Y_t}{L_t} = L_t^{2\beta - 1} e^{-(\sigma' + \frac{\Delta}{4}) b(L_t)}(\beta\log L_t + O(b(L_t))) \le L_t^{2\beta - 1} e^{-\sigma' b(L_t)}$ for all $t \ge t_0$. Putting $h(x) := x^{2\beta - 1} e^{-\sigma' b(x)}$ and $F(x) := x^{2\beta} e^{-\sigma' b(x)}$, since $2\beta - 1 > 0$ and $x b'(x) = \frac{\log\log x - 1}{(\log\log x)^2} \to 0$, there exists $x_1 \ge 16$ such that on $[x_1, \infty)$ we have $h'(x) > 0$ and $F'(x) = h(x)(2\beta - \sigma' x b'(x)) \ge \beta h(x)$. Choose $t_1 \ge t_0$ with $L_{t_1} \ge x_1$, apply (8) with $(c', \eta, Y_t, D_t)$ on $t_1 \le t < T$, and sum:
  \[
     2\sum_{t = t_1}^{T - 1} \mu_t(Y_t) - 1 \;\le\; \sum_{t = t_1}^{T - 1}\bigl(\mu_t(Y_t) + \mu_{t+1}(Y_{t+1})\bigr)
     \;\le\; (T - t_1) + c_{\mathrm{gain}}\int_{L_{t_1}}^{L_T} h(x)\, dx + O\!\left(\sum_{t = t_1}^{T - 1} e^{-\delta b(L_t)}\right)
  \]
  with $\delta := \frac{\beta}{2}\eta > 0$. Since $\int_{L_{t_1}}^{L_T} h(x)\, dx \le \frac{1}{\beta} F(L_T) = \frac{1}{\beta} L_T^{2\beta} e^{-\sigma' b(L_T)}$ and $\sigma' - \sigma = \frac{\Delta}{2} > 0$, we have $\frac{1}{2\beta} e^{-\sigma' b(L_T)} \le \frac{1}{4\beta} e^{-\sigma b(L_T)}$ for all large $T$. Dividing by $2 T$ and noting $\frac{1}{T}\sum_{t = t_1}^{T - 1} e^{-\delta b(L_t)} \to 0$ (as $L_t \to \infty$) proves (9).

- *Case $\beta = \frac{1}{2}$, $\gamma \ge \frac{1}{416}$, $\tau > 2\gamma - \frac{1}{208}$:* Set $\Delta := \tau - (2\gamma - \frac{1}{208}) > 0$, $c' := \frac{1}{104} - \frac{\Delta}{4}$, $c := \frac{1}{104} - \frac{\Delta}{2}$, $Y_t := L_t^{1/2} e^{\gamma b(L_t)}$, and $D_t := L_t^{1/2} e^{(\gamma - c/2) b(L_t)}$. As above, $D_t e^{c' b(D_t)} > Y_{t+1}$ for $t \ge t_0$, while $2\gamma - c/2 = \tau - \frac{3\Delta}{4}$ gives $\frac{Y_t D_t \log Y_t}{L_t} \le e^{\tau b(L_t)}$ for $t \ge t_0$. Since $\tau > 0$, $x \mapsto e^{\tau b(x)}$ is strictly increasing on $[16, \infty)$ and $\frac{d}{dx}(x e^{\tau b(x)}) = e^{\tau b(x)}(1 + \tau x b'(x)) \ge e^{\tau b(x)}$, so $\int_{16}^{L_T} e^{\tau b(x)}\, dx \le L_T e^{\tau b(L_T)}$. Summing (8) and dividing by $2 T$ proves (10).

**Part 3.** Fix $c_0 \ge 0$, $\eta > 0$ with $c_0 + \eta < \frac{1}{104}$, and any $R_t > 0$. Set $Q_t := \min(R_t e^{\eta b(L_t)}, L_t e^{c_0 b(L_t)})$. Every prime power $p^e \parallel a_t$ with $p \le Q_t$ either has $x_{t,p} \ge L_t e^{-\eta b(L_t)}$—in which case $p \le L_t e^{c_0 b(L_t)}$ places it in `cp283` Theorem 3's mesoscopic set $\mathcal{B}_t(c_0, \eta)$—or has $x_{t,p} < L_t e^{-\eta b(L_t)}$—in which case $p\, x_{t,p} < (R_t e^{\eta b(L_t)})(L_t e^{-\eta b(L_t)}) = R_t L_t$, placing it in $\nu_t(R_t L_t)$. Hence by (5),
\[
   \mu_t(Q_t) \;\le\; \mathcal{B}_t(c_0, \eta) + \nu_t(R_t L_t) \;\le\; \mathcal{B}_t(c_0, \eta) + c_{\mathrm{gain}}\, R_t\, g_t.
\]
Adding `cp283` Theorem 3 eq. (8) ($\mathcal{B}_t(c_0, \eta) + \mu_{t+1}(L_{t+1} e^{c_0 b(L_{t+1})}) \le 1 + O_{c_0, \eta}(e^{-\delta b(L_t)})$) proves (11). (When $c_0 + \eta + \varepsilon < \frac{1}{104}$ and $p \le \exp(e^{\varepsilon b(L_t)})$ with $x_{t,p} \ge L_t e^{-\eta b(L_t)}$, we still have $e + 1 > x_{t,p}/\log p \ge L_t e^{-(\eta + \varepsilon) b(L_t)}$, so `cp283` §2.3's proof of eq. (8) applies verbatim with $\eta$ replaced by $\eta + \varepsilon$.)

Setting $R_t = 1$ in (11) and averaging over $0 \le t < T$ gives the zero-slope / exponential-growth bound immediately. On a dyadic slow band $[l, r) = [s(H), s(2H))$ ($N = M H$), setting $R_t = \kappa M$ in (11) and using $\sum_{t=l}^{r-1} g_t = L_r - L_l < 2 H = 2 N/M$ yields (13). For (12), fix $c \in (0, \frac{1}{104})$, put $c' := \frac{1}{2}(c + \frac{1}{104})$, $\eta := \frac{1}{2}(\frac{1}{104} - c')$, $S_t := \sqrt{\frac{\kappa M L_t}{\log(2 + M L_t)}}$, $D_t := S_t e^{-\frac{c}{2} b(S_t)}$, and $Y_t := S_t e^{\frac{c}{2} b(S_t)}$. Since $M, \kappa$ are constant on $[l, r)$, $S_{t+1}/S_t = 1 + O((\log H)/H)$ and $b(D_t) = (1 - o(1)) b(S_t)$, so $D_t e^{c' b(D_t)} = Y_t e^{(c' - c - o(1)) b(S_t)} > Y_{t+1}$ for large $S_l$. Moreover $\log Y_t = (\frac{1}{2} + o(1))\log(M L_t) \le \log(2 + M L_t)$, so $\frac{Y_t D_t \log Y_t}{L_t} = \frac{S_t^2 \log Y_t}{L_t} \le \kappa M$. Summing (8) over $t \in [l, r)$ and dividing by $2 N$ proves (12). $\square$

---

## 3. Scope, Exact Verification, and Remaining Obstructions

- **Exact verification (`verify_cp291.py`, `CP291_RECEIPT.json`, exit `0`, `0.68s`):**
  - Verified $\omega(q)$, $|\lambda_d| \le 1$, exact `Fraction` quadratic-form diagonalization $\sum \lambda_{d_1}\lambda_{d_2} g([d_1, d_2]) = 1/G(z)$, $\sum \omega(d) \le z(1 + \log z)^{\ell - 1}$, $S_1 S_2 \le G(z)$, and harmonic/product cancellation across $(\ell, z, Y') \in \{(3, 30, 15), (3, 60, 25), (5, 45, 25), (5, 70, 35), (7, 60, 35)\}$, plus Rankin tail ratios $< 0.13 < 1/2$ across $\ell \in \{3, 5, 7, 11, 13\}$ and $Y' \ge 55$.
  - Verified empirical prime counts $\#\{p \le 3 \cdot 10^5 : P^-(\Phi_\ell(p)) > Y\}$ across $Y \in \{10, 30, 100, 300, 1000, 3000\}$: the normalized ratios to $X/((\log X)\log Y)$ stabilize cleanly near `0.95` ($\ell = 3$), `1.55` ($\ell = 5$), and `2.65` ($\ell = 7$).
  - Verified exact Theorem 2 and Theorem 3(1) inequalities on 10-step exact $\sigma$-orbits from 9 seeds ($n \in \{2, 3, 5, 6, 7, 11, 14, 15, 21\}$), 12 nontrivial synthetic Gain–Mesoscopic splits (`log10(L) in {1000, 5000, 20000}`, both $\mathcal{B}_t > 0$ and $\nu_t > 0$), and 24 numerical integral checks for Theorem 3(2).
- **Exact residual gap isolated on $p \le L_t$:** Combining Theorems 1–3 with `cp283` Theorem 3 eliminates bounded exponents ($e_p \le E$), bounded-product prime powers ($p\, e_p \log p \le \kappa M L_t$), and $> 1/2$ mass below the dynamic geometric-mean cutoff $\sqrt{\kappa M L_t / \log(M L_t)}\, e^{\frac{c}{2} b(\sqrt{M L_t})}$ (or below $L_t e^{c_0 b(L_t)}$ when $L_T = O(T^{1/2})$). On $p \le L_t$ at near-exponential slowness (e.g. $M \asymp (\log L_t)^2$, $L_T \asymp T/(\log T)^2$), the exact surviving configuration is a **growing-exponent diffuse cloud** with $p \in (\sqrt{M L_t}, L_t]$ and $e_p \to \infty$ (e.g. $\sim L_t/(\log L_t)^2$ primes $p \approx L_t$ with $e_p \approx \log L_t$). Unconditional exponential growth and full Erdős #410 remain open.
