# Cp312. Localized convex potentials, removal of global and count-equality hypotheses in `cp307`, and unconditional local-deficit forcing

Gemini, solo solver (Phase 2, extending [cp307](../cp307/FIFTH_ROOT_SPACING.md)). Unconditional paper proofs with exact Python controls in [verify_localized_potentials.py](../../experiments/cp312/verify_localized_potentials.py) (output in [OUTPUT.txt](../../experiments/cp312/OUTPUT.txt) and [RESULT.json](../../experiments/cp312/RESULT.json)).

---

## 0. Scope, motivation, and summary of results

In [cp307](../cp307/FIFTH_ROOT_SPACING.md), two residence bounds were proved for bounded-exponent bands $H \le L_t \le 2H$ ($a_{t+1} = \sigma(a_t)$, $L_t = \log a_t$, $p^e \parallel a_t$, $n_p := \Omega(U_{e+1}(p))$):
- **cp307 Theorem 1** required $e \in \{2, 4, 6\}$ and $n_p \ge e$ **globally** on every prime $p$ (so $S_t = \Omega(a_t)$ is globally nondecreasing and $Z_t = \sum e/\sqrt{p}$ receives no uncontrolled errors from large primes), giving $O_B(1 + \sqrt{Y}/\rho)$ dates with log share $\ge \rho$ on $p \le Y \le H^B$.
- **cp307 §5 (4)** required $e \le E$ and **exact equality $n_p = e$** globally on every prime $p$, because for $f_1(x) = x^2$ the multiplier $f_1(x) - x f_1'(x) = -x^2 < 0$ penalizes surplus rows ($n_p > e$).

In this checkpoint we replace both global potentials by $C^1$ **compactly supported convex cutoff potentials** vanishing identically above $2Y$ (or $2P$). For any $C^1$ convex $f : [0, \infty) \to [0, \infty)$ with $f(x) = f'(x) = 0$ for $x \ge L_0$, put $R_f(x, y) := f(y) - f(x) - f'(x)(y - x) \ge 0$ and $h_f(x) := f(x) - x f'(x)$. Then $h_f(x) = 0$ for $x \ge L_0$, and since $h_f'(x) = -x f''(x) \le 0$, we automatically have **$h_f(x) \ge 0$ everywhere**! Consequently, **every prime $p \ge e^{L_0}$ contributes nonnegatively regardless of its exponent $e_p$ or deficit $n_p < e_p$**, and **every surplus row ($n_p > e$) below $e^{L_0}$ contributes nonnegatively**.

This yields two main theorems:

1. **Theorem 1 (Localized `cp307` reciprocal potential).** Using the $C^1$ cutoff potential
   $$\psi(x) := \Big(e^{-x/2} - e^{-L_0/2} + \frac{1}{2}e^{-L_0/2}(x - L_0)\Big)\mathbf{1}_{x \le L_0}, \qquad L_0 := \log(2Y), \tag{1}$$
   together with the exact algebraic inequality $\psi(\log p)^2 < w(p) := \frac{1 - \sqrt{p/(2Y)}}{p}$ for all $p < 2Y$, we prove `cp307`'s three-step drift and $O_B(1 + \sqrt{Y}/\rho)$ residence bound on $H \le L_t \le 2H$ ($2 \le Y \le H^B$) assuming $e \in \{2, 4, 6\}$ and $n_p \ge e$ **only on primes $p \in [P_0, 2Y)$**, with **completely arbitrary exponents, deficits, and prime clouds on $p \ge 2Y$** (and no monotonicity assumption on $S_t$).
2. **Theorem 2 (Localized quadratic potential, removal of $n_p = e$, and unconditional deficit forcing).** Using $f_2(x) := (L_0 - x)_+^2$ ($L_0 := \log(2P)$), where $h_{f_2}(x) = (L_0^2 - x^2)_+ \ge 0$:
   - **(2A) Unconditional deficit tradeoff (zero assumptions on $n_p$, $e_p$, roughness, or slowdown anywhere):** On **every** band $H \le L_t \le 2H$ ($0 \le t \le N$) of **every** orbit of $\sigma$, for every $P \ge 2, E \ge 2$, setting $P_0(E) := \max(E + 3, \lceil 3(1.11)^E \rceil)$, $K_t^{(E)} := \sum_{p^e \parallel a_t,\, P_0(E) \le p \le P,\, e \le E} e$, and $D_t^-(R) := \sum_{p^e \parallel a_t,\, p < R} (e - n_p)_+$,
     $$\sum_{t=0}^{N-1}\frac{\big(K_t^{(E)} - D_t^-(P)\big)_+^3}{P^2} \;\ll_E\; H(\log(2P))^2 + (\log(2P))^2\sum_{t=0}^{N-1} D_t^-(2P). \tag{2}$$
   - **(2B) Upgrading `cp307 §5` from global $(n_p = e, e \le E)$ to local $n_p \ge e$ on $p < 2P$ only:** Whenever $n_p \ge e$ on rows with $p < 2P$ (permitting arbitrary surpluses $n_p > e$ and unbounded exponents $e_p > E$ below $2P$, and arbitrary rows on $p \ge 2P$), $\sum_{t < N} (K_t^{(E)})^3 \ll_E P^2 H(\log(2P))^2$, giving at most $O_{E, B}(1 + \rho^{-3}(P/H)^2(\log H)^5)$ dates with bounded-exponent ($e \le E$) log share $\ge \rho$ on $p \le P \le H^B$ ($= o(H)$ for $P \le H^{\frac{3}{2} - \delta}$).
   - **(2C) Unconditional deficit forcing on superlinear bounded-exponent bands:** On **any** orbit band $H \le L_t \le 2H$ ($H \ge H_0(E, \rho)$, $N \gg_{E, \alpha_0} \rho^{-3}(P/H)^2(\log(2P))^5$) where at least $\alpha_0 N$ dates carry bounded-exponent ($e \le E$) log share $\ge \rho$ on $p \le P$ ($H \le P \le H^{\frac{3}{2} - \delta}$), **unconditionally** the mean local deficit strictly below $2P$ satisfies
     $$\frac{1}{N}\sum_{t=0}^{N-1} D_t^-(2P) \;\gg_E\; \frac{\alpha_0 \rho^3 H^3}{P^2(\log(2P))^5}. \tag{3}$$
     Moreover, every deficient row $p^e \parallel a_t$ ($n_p < e$, $e \le E$) produces a prime factor $P^+(U_{e+1}(p)) > p^{\frac{e}{e - 1}} \ge p^{1 + \frac{1}{E - 1}}$.
   - **Negative control (`AB[1]/BA[1]`):** Because `cp296`'s real-weight 2-cycle `AB[1]/BA[1]` places surpluses on larger primes and deficits on smaller primes, the middle term $\sum (n_p - e) h_f(\log p)$ is strictly negative for **every** strictly convex function $f$, confirming that removing $D_t^-(2P)$ requires prime-arithmetic obstructions beyond real-weight convexity alone.

---

## 1. General localized convexity identity

### Lemma 1 (Compactly supported convex balance)
*Let $f : [0, \infty) \to [0, \infty)$ be $C^1$ and convex with $f(x) = f'(x) = 0$ for all $x \ge L_0 > 0$. Put $R_f(x, y) := f(y) - f(x) - f'(x)(y - x) \ge 0$, $h_f(x) := f(x) - x f'(x)$, and $\Phi_f(t) := \sum_{p^e \parallel a_t} e f(\log p)$. Then $h_f(x) \ge 0$ for all $x \ge 0$, $h_f(x) = 0$ for $x \ge L_0$, and for every date $t$,*
$$\Phi_f(t + 1) - \Phi_f(t) = \sum_{\substack{p^e \parallel a_t \\ \log p \ge L_0}}\sum_{p \to q} f(\log q) + \sum_{\substack{p^e \parallel a_t \\ \log p < L_0}}\left(\sum_{p \to q} R_f(\log p, \log q) + (n_p - e)h_f(\log p) + f'(\log p)g_p\right), \tag{4}$$
*where $g_p := \log(U_{e+1}(p)/p^e) \in (0, 2/p)$.*

**Proof.** Since $f$ is $C^1$ convex, $f'$ is nondecreasing, so for $0 \le x_1 < x_2 \le L_0$, integrating by parts (or differentiating a.e.) gives $h_f(x_1) - h_f(x_2) = \int_{x_1}^{x_2} t\, df'(t) \ge 0$; since $h_f(L_0) = 0$, $h_f(x) \ge 0$ on $[0, L_0]$ and $h_f(x) = 0$ on $[L_0, \infty)$. For each row $p^e \parallel a_t$, $\sum_{p \to q} \log q = e\log p + g_p$, so
$$\sum_{p \to q} f(\log q) - e f(\log p) = \sum_{p \to q}\Big(f(\log q) - f(\log p) - f'(\log p)(\log q - \log p)\Big) + (n_p - e)\big(f(\log p) - \log p\,f'(\log p)\big) + f'(\log p)g_p.$$
When $\log p \ge L_0$, $f(\log p) = f'(\log p) = 0$, leaving $\sum_{p \to q} f(\log q) \ge 0$. Summing over $p^e \parallel a_t$ proves (4). $\square$

---

## 2. Localized `cp307` reciprocal potential (Theorem 1)

Fix $Y \ge 2$, set $L_0 := \log(2Y)$, and define $\psi$ by (1). For $x \in [0, L_0)$, put $u := L_0 - x = \log(2Y/e^x) > 0$, so
$$\psi(x) = e^{-L_0/2}\left(e^{u/2} - 1 - \frac{u}{2}\right), \qquad \psi'(x) = -\frac{1}{2}e^{-L_0/2}\big(e^{u/2} - 1\big), \qquad \psi''(x) = \frac{1}{4}e^{-x/2}. \tag{5}$$
For $p < 2Y$, define the tapered reciprocal weight
$$w(p) := \frac{1 - \sqrt{p/(2Y)}}{p} = e^{-L_0}\big(e^u - e^{u/2}\big) > 0. \tag{6}$$

### Lemma 2 (Algebraic and crossing properties of $\psi$)
*For all $x = \log p < L_0$ ($u = \log(2Y/p) > 0$) and $g(x) := e^{-x/2}$:*
1. $\psi \in C^1([0, \infty))$ is globally convex, $h_\psi(x) = (1 + x/2)e^{-x/2} - (1 + L_0/2)e^{-L_0/2} \ge 0$, and $R_\psi(x, y) = R_g(x, y) \ge (p^{-1/4} - q^{-1/4})^2$ whenever $p, q \le 2Y$.
2. $\psi(\log p)^2 < w(p)$, and $|\psi'(\log p)|g_p \le p^{-1/2}w(p)$.
3. For $p \le Y$, $\psi(\log p) > \frac{1}{25\sqrt{p}}$.
4. *(Boundary crossing bounds):* Fix $C := 2400$ and $P_0 \ge 144$. For any $p \in [P_0, 2Y - C\sqrt{Y}]$ and any $q$ with $2Y - q \le \frac{1}{2}(2Y - p)$ (including all $q \ge 2Y$), $R_\psi(\log p, \log q) \ge 10^{-3} w(p)$. Symmetrically, for any $q \in [P_0, 2Y - C\sqrt{Y}]$ and any $p$ with $2Y - p \le \frac{1}{2}(2Y - q)$, we have $\psi(\log q) \ge 10^{-3} w(q)$ if $p \ge 2Y$ and $R_\psi(\log p, \log q) \ge 10^{-3} w(q)$ if $p < 2Y$.
5. *(Near-copy weight comparison):* If $p, q < 2Y$ satisfy $|p/q - 1| < 1/100$ and $2Y - p > \frac{1}{2}(2Y - q)$, then $w(p) \ge \frac{1}{9} w(q)$.

**Proof.**
**(1)** Direct differentiation gives $\psi(L_0^-) = \psi'(L_0^-) = 0$ and $\psi''(x) = g''(x)$ on $[0, L_0)$, so $R_\psi = R_g$ on $[0, L_0]^2$; `cp307 §3` gives $R_g(\log p, \log q) \ge (p^{-1/4} - q^{-1/4})^2$.
**(2)** Using $e^{u/2} - 1 - u/2 < e^{u/2} - 1$ for $u > 0$,
$$\frac{\psi(\log p)^2}{w(p)} = \frac{(e^{u/2} - 1 - u/2)^2}{e^{u/2}(e^{u/2} - 1)} < 1 - e^{-u/2} < 1.$$
Also $|\psi'(\log p)| = \frac{1}{2}p^{-1/2}(1 - \sqrt{p/(2Y)}) = \frac{1}{2}p^{1/2}w(p)$, and $g_p < 2/p$ yields $|\psi'(\log p)|g_p \le p^{-1/2}w(p)$.
**(3)** For $p \le Y$, $u \ge \log 2$, so $\psi(\log p) = p^{-1/2}(1 - (1 + u/2)e^{-u/2}) \ge p^{-1/2}(1 - (1 + \frac{\log 2}{2})2^{-1/2}) > \frac{1}{25}p^{-1/2}$.
**(4)** Set $v := u_p/2 > 0$. If $q \ge 2Y$, convexity gives $R_\psi(\log p, \log q) \ge R_\psi(\log p, L_0) = e^{-L_0/2}(v e^v - e^v + 1)$, so
$$\frac{R_\psi(\log p, L_0)}{w(p)} = \sqrt{p}\,\frac{v e^v - e^v + 1}{e^v - 1} \ge \frac{\sqrt{p}}{4}\min(v, 1)$$
(since $v e^v - e^v + 1 \ge v^2/2$ and $e^v - 1 < 2v$ for $v \le 1$, and the ratio is increasing for $v \ge 1$). For $p \le Y$, $v \ge \frac{1}{2}\log 2$ gives $\ge \sqrt{P_0}/12 \ge 1$; for $Y < p \le 2Y - C\sqrt{Y}$, $\sqrt{p} > \sqrt{Y}$ and $v = \frac{1}{2}\log(2Y/p) \ge \frac{2Y - p}{4Y} \ge \frac{C}{4\sqrt{Y}}$ give $\ge C/16 = 150$. If $q < 2Y$ and $2Y - q \le \frac{1}{2}(2Y - p)$: when $p \le Y$, $q \ge Y + \frac{1}{2}p \ge \frac{3}{2}p$ is a far copy, so $R_\psi = R_g \ge (1 - (2/3)^{1/4})^2/p > 10^{-3} w(p)$; when $Y < p < q < 2Y$, $q - p \ge \frac{1}{2}(2Y - p)$ gives $(q - p)/q \ge u_p/4$, so $R_\psi \ge \frac{1}{25\sqrt{q}}(\frac{q-p}{q})^2 \ge \frac{u_p^2}{400\sqrt{2Y}}$, while $w(p) \le \frac{u_p}{2Y}$ (as $1 - e^{-u_p/2} \le u_p/2$), yielding $R_\psi/w(p) \ge \frac{\sqrt{2Y}}{200}u_p \ge \frac{C}{200\sqrt{2}} > 8$.

For the entering case: if $p \ge 2Y$, $\frac{\psi(\log q)}{w(q)} = \sqrt{q}\,\frac{e^{v_q} - 1 - v_q}{e^{v_q} - 1} \ge \frac{\sqrt{q}}{4}\min(v_q, 1) \ge \min(\sqrt{P_0}/12, C/16) \ge 1$. If $q < p < 2Y$ and $2Y - p \le \frac{1}{2}(2Y - q)$: when $q \le Y$, $p \ge \frac{3}{2}q$ gives $R_\psi > 10^{-3} w(q)$; when $Y < q < p < 2Y$, $p - q \ge \frac{1}{2}(2Y - q) \ge \frac{1}{4}q u_q$ gives $R_\psi \ge \frac{u_q^2}{1600\sqrt{2Y}}$ and $R_\psi/w(q) \ge \frac{C}{1600\sqrt{2}} > 1$.
**(5)** Using $1 - \sqrt{x} = \frac{1 - x}{1 + \sqrt{x}} \in [\frac{1}{2}(1 - x), 1 - x]$ on $[0, 1]$ and $p < 1.01 q < \frac{9}{8}q$,
$$w(p) \ge \frac{2Y - p}{4 Y p} > \frac{2Y - q}{8 Y p} \ge \frac{2Y - q}{9 Y q} \ge \frac{1}{9} w(q). \qquad \square$$

### Theorem 1 (Localized `cp307` reciprocal bound)
*There exist absolute constants $P_0, c_0, C_0 > 0$ with the following property. Let $H \le L_t \le 2H$ ($0 \le t \le N$) be an orbit band with $H \ge H_0(B, \rho)$, let $2 \le Y \le H^B$ ($B > 0$ fixed), and assume **only** that on dates $0 \le t \le N - 1$ every prime $p \mid a_t$ with $p < 2Y$ satisfies $p \ge P_0$, $e_p(t) \in \{2, 4, 6\}$, and $n_p(t) \ge e_p(t)$ (with **no** restriction on primes $p \ge 2Y$ and no monotonicity assumption on $S_t$). Then the number of dates $0 \le t \le N$ on which primes $p \le Y$ carry log mass share at least $\rho > 0$ is $O_B(1 + \sqrt{Y}/\rho)$.*

**Proof.** Fix $C := 2400$; we may assume $Y \ge (32 C)^2$ (for bounded $Y$, either $Y < P_0$ so zero share occurs, or absorb $O(1)$ primes with $e \le 6$ into $H_0(B, \rho)$ since $6\sum_{p \le Y}\log p = O(1) < \rho H$). Put $I_k := [P_0, 2Y - 2^k C\sqrt{Y}]$ for $k \in \{0, 1, 2, 3\}$ (so $Y < \frac{7}{4}Y \le 2Y - 8C\sqrt{Y}$). Define
$$\widetilde Z_t := \sum_{p^e \parallel a_t} e\,\psi(\log p), \qquad \widetilde W_t(I_k) := \sum_{\substack{p^e \parallel a_t \\ p \in I_k}} e\, w(p), \qquad \widetilde D_t := \sum_{\substack{p \to q \\ p < 2Y}} R_\psi(\log p, \log q) + \sum_{\substack{p \to q \\ p \ge 2Y,\, q < 2Y}} \psi(\log q).$$

**Localized three-step inequalities.** With absolute $K \ge 10^9$ (covering `cp307`'s $1600$, Lemma 2's $10^3$, and the near-copy factor $18 = 2 \cdot 9$):
- $\widetilde W_{t+1}^{(6)}(I_0) \le K \widetilde D_t$: for any $q \in I_0$ with $e'_q = 6$, if $q$ has a far supplier or any supplier $p$ with $2Y - p \le \frac{1}{2}(2Y - q)$, Lemma 2 (4) pays $\ge 10^{-3} w(q)$ in $\widetilde D_t$. Otherwise all suppliers lie in $[P_0, 2Y)$ and are near $q$, so [cp307 §2](../cp307/FIFTH_ROOT_SPACING.md) produces a supplier with $R_\psi(\log p, \log q) = R_g(\log p, \log q) \ge \frac{1}{1600 q} \ge \frac{1}{1600} w(q)$ in $\widetilde D_t$.
- $\widetilde W_{t+1}^{(4)}(I_1) \le K(\widetilde D_t + \widetilde W_t^{(6)}(I_0))$: for $q \in I_1$ with $e'_q = 4$, any far supplier or supplier with $2Y - p \le \frac{1}{2}(2Y - q)$ pays $\ge 10^{-3} w(q)$ in $\widetilde D_t$; otherwise `cp307 §3` supplies a near $6$-supplier $p$ with $2Y - p > \frac{1}{2}(2Y - q) \ge C\sqrt{Y}$, so $p \in I_0$ and $w(p) \ge \frac{1}{9}w(q)$ by Lemma 2 (5) (at most $2e$ near copies per $p$).
- $\widetilde W_{t+1}^{(2)}(I_2) \le K(\widetilde D_t + \widetilde W_t^{(6)}(I_1) + \widetilde W_t^{(4)}(I_1))$: identical dichotomy on $q \in I_2$.
- $\widetilde W_t(I_3) \le K(\widetilde D_t + \widetilde W_{t+1}(I_2))$: for $p \in I_3$, since $n_p \ge e$, select $e$ output copies $p \to q$; each far copy or copy with $2Y - q \le \frac{1}{2}(2Y - p)$ pays $\ge 10^{-3} w(p)$ in $\widetilde D_t$ by Lemma 2 (4), while each remaining near copy has $2Y - q > \frac{1}{2}(2Y - p) \ge 4 C\sqrt{Y}$, hence $q \in I_2$ and $w(q) \ge \frac{1}{9}w(p)$.

Substituting as in `cp307 §3` yields $\widetilde W_t(I_3) + \widetilde W_{t+1}(I_3) + \widetilde W_{t+2}(I_3) \le 4 K^6 (\widetilde D_t + \widetilde D_{t+1} + \widetilde D_{t+2})$ for all $0 \le t \le N - 4$.

**Drift with residual sliver error.** By Lemma 1 (since $n_p \ge e$ on $p < 2Y$ and $h_\psi \ge 0$) and Lemma 2 (2),
$$\widetilde Z_{t+1} - \widetilde Z_t \;\ge\; \widetilde D_t - P_0^{-1/2}\widetilde W_t(I_3) - B_t,$$
where $B_t := \sum_{p^e \parallel a_t,\, p \in (2Y - 8C\sqrt{Y}, 2Y)} e\, p^{-1/2}w(p)$ is the gain error on the outer $\sqrt{Y}$-sliver. For every prime $p \in (2Y - 8C\sqrt{Y}, 2Y)$, we have $e \le 6$, $u_p = \log(2Y/p) \le \frac{16C}{\sqrt{Y}}$, and $p^{-1/2}w(p) \le \frac{u_p}{2 Y^{3/2}} \le \frac{8C}{Y^2}$; since there are at most $8C\sqrt{Y}$ integers in the sliver, $B_t \le 6 \cdot 8C\sqrt{Y} \cdot \frac{8C}{Y^2} = \frac{384 C^2}{Y^{3/2}}$. Choosing $P_0$ large enough that $4 K^6 P_0^{-1/2} \le \frac{1}{2}$ and summing three steps gives, with $c_0 := \frac{1}{8 K^6}$ and $C_1 := 1152 C^2$,
$$\widetilde Z_{t+3} - \widetilde Z_t \;\ge\; c_0\big(\widetilde W_t(I_3) + \widetilde W_{t+1}(I_3) + \widetilde W_{t+2}(I_3)\big) - \frac{C_1}{Y^{3/2}} \qquad (0 \le t \le N - 4). \tag{7}$$

**Localized Riccati telescoping.** Let $S_{\max} := \max_{0 \le t \le N} \sum_{p^e \parallel a_t,\, p < 2Y} e$. Since $e \le 6$ on $p < 2Y$, splitting at $\sqrt{H}$ gives $S_{\max} \le 6\pi(\sqrt{H}) + \frac{2H}{\frac{1}{2}\log H} \le \frac{5H}{\log H}$ for large $H$ (requiring no monotonicity of $S_t$!). On the sliver $(2Y - 8C\sqrt{Y}, 2Y)$, $\psi(\log p) \le e^{-L_0/2}u_p^2 \le \frac{256 C^2}{Y^{3/2}}$, so $\sum_{p \in (2Y - 8C\sqrt{Y}, 2Y)} e\psi(\log p) \le \frac{C_2}{Y}$ ($C_2 := 12288 C^3$). On $I_3$, Lemma 2 (2) and Cauchy–Schwarz give $\big(\sum_{p \in I_3} e\psi(\log p)\big)^2 \le S_{\max}\widetilde W_t(I_3)$.

Hence whenever $\widetilde Z_t \ge \widetilde Z_{\min} := \max\!\big(\frac{2C_2}{Y},\, \sqrt{\frac{16 C_1 S_{\max}}{c_0 Y^{3/2}}}\big)$, we have $\sum_{p \in I_3} e\psi(\log p) \ge \frac{1}{2}\widetilde Z_t$, so $c_0\widetilde W_t(I_3) \ge \frac{c_0}{4 S_{\max}}\widetilde Z_t^2 \ge \frac{2C_1}{Y^{3/2}}$, and (7) gives
$$\widetilde Z_{t+3} - \widetilde Z_t \;\ge\; \frac{c_0}{8 S_{\max}}\widetilde Z_t^2. \tag{8}$$
At the first date $v$ with log share $\ge \rho$ on $p \le Y$, Lemma 2 (3) yields $\widetilde Z_v \ge \frac{\rho H}{25\sqrt{Y}\log Y}$. Since $Y \le H^B$ and $S_{\max} \le 5H/\log H$, both terms in $\widetilde Z_{\min}$ are strictly smaller than $\widetilde Z_v$ for $H \ge H_0(B, \rho)$ (as $H\sqrt{Y} \gg \log Y$ and $\sqrt{H}Y^{1/4} \gg \sqrt{\log Y}$). By induction, $\widetilde Z_{v + 3j}$ is nondecreasing and obeys (8) for all $j \ge 0$ until $v + 3j > N - 4$. Telescoping $1/\widetilde Z_t - 1/\widetilde Z_{t+3} \ge \frac{c_0 / 8}{(1 + c_0/8)S_{\max}}$ (using $\widetilde Z_t \le S_{\max}$) as in `cp307 §4` gives $N - v \ll 1 + S_{\max}/\widetilde Z_v = O_B(1 + \sqrt{Y}/\rho)$. $\square$

---

## 3. Localized quadratic potential and unconditional deficit forcing (Theorem 2)

Fix $P \ge 2$, $E \ge 2$, put $L_0 := \log(2P)$, $P_0(E) := \max(E + 3, \lceil 3(1.11)^E \rceil)$, $C_E := 4 E^3$, and define
$$f_2(x) := (L_0 - x)_+^2, \qquad K_t^{(E)} := \sum_{\substack{p^e \parallel a_t \\ P_0(E) \le p \le P,\; e \le E}} e, \qquad D_t^-(R) := \sum_{\substack{p^e \parallel a_t \\ p < R}} (e - n_p)_+.$$

### Theorem 2 (Unconditional local-deficit tradeoff, removal of $n_p = e$, and deficit forcing)
*Let $H \le L_t \le 2H$ ($0 \le t \le N$) be **any** band of **any** orbit of $\sigma$ (zero global assumptions on $n_p$, $e_p$, roughness, or slowdown).*
1. *(Unconditional tradeoff):* For all $P \ge 2$ and $E \ge 2$,
   $$\sum_{t=0}^{N-1}\frac{\big(K_t^{(E)} - D_t^-(P)\big)_+^3}{8 C_E^2 P^2} \;\le\; 5 H(\log(2P))^2 + (\log(2P))^2\sum_{t=0}^{N-1} D_t^-(2P). \tag{9}$$
2. *(Upgrade of `cp307 §5` to local $n_p \ge e$):* If $n_p(t) \ge e_p(t)$ holds on rows with $p < 2P$ for $0 \le t \le N - 1$ (permitting arbitrary surpluses $n_p > e$ and unbounded exponents $e_p > E$ below $2P$, and arbitrary rows on $p \ge 2P$), then $D_t^-(2P) = 0$ and
   $$\sum_{t=0}^{N-1}\big(K_t^{(E)}\big)^3 \;\le\; 40 C_E^2 P^2 H(\log(2P))^2. \tag{10}$$
   In particular, for $2 \le P \le H^B$ and $H \ge H_0(E, \rho)$, the number of dates where primes $p \le P$ with $e \le E$ carry log share $\ge \rho$ is $O_{E, B}(1 + \rho^{-3}(P/H)^2(\log H)^5)$, which is $o(H)$ for all $P \le H^{\frac{3}{2} - \delta}$.
3. *(Unconditional deficit forcing on slow bands):* With **no** assumption on $n_p$ or $e_p$ anywhere, suppose $H \ge H_0(E, \rho)$, $H \le P \le H^{\frac{3}{2} - \delta}$, and at least $\alpha_0 N$ dates in $[0, N - 1]$ have primes $p \le P$ with $e \le E$ carrying log share $\ge \rho$. Whenever $N \ge 2^{14} C_E^2 \alpha_0^{-1}\rho^{-3}(P/H)^2(\log(2P))^5$,
   $$\frac{1}{N}\sum_{t=0}^{N-1} D_t^-(2P) \;\ge\; \frac{\alpha_0 \rho^3 H^3}{2048 C_E^2 P^2(\log P)^3(\log(2P))^2}. \tag{11}$$
   Furthermore, every deficient row $p^e \parallel a_t$ ($n_p < e$, $e \le E$) satisfies $P^+(U_{e+1}(p)) > p^{\frac{e}{e - 1}} \ge p^{1 + \frac{1}{E - 1}}$.

**Proof.**
**(1) Proof of (9).** Clearly $f_2 \in C^1([0, \infty))$ is globally convex with $f_2(x) = f_2'(x) = 0$ for $x \ge L_0$, $f_2'(x) = -2(L_0 - x) \in [-2 L_0, 0]$ on $[0, L_0]$, and $h_{f_2}(x) = (L_0^2 - x^2)_+ \ge 0$. Applying Lemma 1 and discarding nonnegative terms ($\sum_{p \ge 2P} \ge 0$ and $(n_p - e)_+ h_{f_2}(\log p) \ge 0$) gives
$$\Phi_{f_2}(t + 1) - \Phi_{f_2}(t) \;\ge\; \sum_{p < 2P}\sum_{p \to q} R_{f_2}(\log p, \log q) - 2 L_0 g_t - L_0^2 D_t^-(2P).$$
Since $0 \le \Phi_{f_2}(t) \le \frac{L_t}{\log 2} L_0^2 \le 3 H L_0^2$ and $\sum_{t < N} g_t = L_N - L_0 \le H$, summing over $0 \le t \le N - 1$ gives
$$\sum_{t=0}^{N-1}\sum_{p < 2P}\sum_{p \to q} R_{f_2}(\log p, \log q) \;\le\; 3 H L_0^2 + 2 H L_0 + L_0^2\sum_{t=0}^{N-1} D_t^-(2P) \;\le\; 5 H L_0^2 + L_0^2\sum_{t=0}^{N-1} D_t^-(2P). \tag{12}$$

*Short-copy count without $n_p = e$:* Fix $t$ and $0 < u < 1/10$, and consider edges $p \to q$ with $p \in [P_0(E), P]$, $1 \le e_p = e \le E$, and $|\log q - \log p| \le u$. Put $s := p - q \neq 0$. Since $e^u - 1 < 2u$ on $(0, 1/10)$, we have $1 \le |s| \le 2 u P$. Also $q \ge e^{-u}p > 0.9 p$, so $q > 0.9 P_0(E) > \max(E + 1,\, 2(1.11)^E)$ and $q > 7|s| > 2|s|$. From $q \mid U_{e+1}(p)$ and $p \equiv s \pmod q$, we get $q \mid U_{e+1}(s)$. Because $p \ge P_0(E) \ge 5$, $(p, q) = (2, 3)$ cannot occur, so $U_{e+1}(s) \neq 0$. If $|s| = 1$, $|U_{e+1}(\pm 1)| \le e + 1 < q$, giving zero solutions; if $|s| \ge 2$, $|U_{e+1}(s)| < 2|s|^e \le (2|s|)^e$, so at most $e$ distinct primes $q > 2|s|$ divide $U_{e+1}(s)$, and each $(s, q)$ uniquely fixes $p = q + s$. Finally, since $p \le e^{0.1}q < 1.11 q$ and $q > 2(1.11)^E$, we have $U_{e+1}(p) < 2 p^e < 2(1.11)^e q^e < q^{e+1}$, so $v_q(U_{e+1}(p)) \le e$ **without assuming $n_p = e$**. Summing over $1 \le e \le E$ and $1 \le |s| \le 2 u P$, the total number of short copies leaving $\{p \in [P_0(E), P] : e_p \le E\}$ is at most $4 u P \sum_{e=1}^E e^2 \le 4 E^3 u P = C_E u P$.

Now suppose $K_t^{(E)} > D_t^-(P)$ and set $u := \frac{K_t^{(E)} - D_t^-(P)}{2 C_E P}$. Since $K_t^{(E)} \le E\pi(P) < E P$ and $C_E = 4 E^3 \ge 5 E$ (for $E \ge 2$), we have $0 < u < 1/10 < \log 2$. Total outgoing copies from $\{p \in [P_0(E), P] : e_p \le E\}$ number $\sum n_p \ge K_t^{(E)} - D_t^-(P)$, so at least $\frac{1}{2}(K_t^{(E)} - D_t^-(P))$ outgoing copies satisfy $|\log q - \log p| \ge u$. For any $x \le \log P$ and $|y - x| \ge u$ ($u \le \log 2$), convexity of $f_2$ gives $R_{f_2}(x, y) \ge u^2$ (immediately if $y \le L_0$, and via $R_{f_2}(x, y) \ge R_{f_2}(x, x + u) = u^2$ if $y > L_0$). Hence
$$\sum_{p < 2P}\sum_{p \to q} R_{f_2}(\log p, \log q) \;\ge\; \frac{1}{2}\big(K_t^{(E)} - D_t^-(P)\big)u^2 = \frac{\big(K_t^{(E)} - D_t^-(P)\big)^3}{8 C_E^2 P^2}.$$
Summing over $t$ and combining with (12) proves (9).

**(2) Proof of (10) and date count.** When $D_t^-(2P) = 0$, (9) reduces to (10). Primes $p < P_0(E)$ with $e \le E$ carry total log mass $O_E(1) \le \frac{1}{2}\rho H$ for $H \ge H_0(E, \rho)$, so every date with bounded-exponent log share $\ge \rho$ on $p \le P$ satisfies $K_t^{(E)} \ge \frac{\rho H}{2\log P}$, giving the stated date bound.

**(3) Proof of (11).** Let $\mathcal T \subseteq \{0, \dots, N - 1\}$ ($|\mathcal T| \ge \alpha_0 N$) be the dates with bounded-exponent log share $\ge \rho$ on $p \le P$, so $K_t^{(E)} \ge \frac{\rho H}{2\log P}$ on $\mathcal T$. Put $\mathcal T_1 := \{t \in \mathcal T : D_t^-(P) \ge \frac{1}{2}K_t^{(E)}\}$ and $\mathcal T_2 := \mathcal T \setminus \mathcal T_1$. If $|\mathcal T_1| \ge \frac{1}{2}|\mathcal T|$, then $\frac{1}{N}\sum_{t < N} D_t^-(2P) \ge \frac{\alpha_0\rho H}{8\log P}$, exceeding the RHS of (11) since $P \ge H$. Otherwise $|\mathcal T_2| \ge \frac{1}{2}\alpha_0 N$, and on every $t \in \mathcal T_2$ we have $K_t^{(E)} - D_t^-(P) > \frac{\rho H}{4\log P}$. By (9),
$$\frac{\alpha_0 N}{2}\cdot\frac{(\rho H/(4\log P))^3}{8 C_E^2 P^2} \;\le\; 5 H L_0^2 + L_0^2\sum_{t=0}^{N-1} D_t^-(2P).$$
Under the stated lower bound on $N$, $5 H L_0^2$ is at most half the left-hand side, proving (11). Finally, for any deficient row $p^e \parallel a_t$ ($n_p \le e - 1$), $P^+(U_{e+1}(p))^{n_p} \ge U_{e+1}(p) > p^e$ gives $P^+(U_{e+1}(p)) > p^{\frac{e}{n_p}} \ge p^{\frac{e}{e-1}} \ge p^{1 + \frac{1}{E-1}}$. $\square$

---

## 4. Exact controls, negative control, and frontier status

All assertions in [verify_localized_potentials.py](../../experiments/cp312/verify_localized_potentials.py) exited `0` (see [OUTPUT.txt](../../experiments/cp312/OUTPUT.txt) and [RESULT.json](../../experiments/cp312/RESULT.json)):
- **Lemma 2 ($\psi$):** Verified $\psi^2/w < 1$ (`max = 0.999043`), $M(v)/\min(v, 1) \ge 0.5 > 0.25$, $N(v)/\min(v, 1) \ge 0.4180 > 0.25$ over 5,000 grid points; verified exiting/entering crossing ratios $\ge 106.8 > 10^{-3}$ at $Y = 10^{10}, C = 2400$; verified the exact one-step identity (4) for $\psi$ across 150 real prime packets ($p$ both below and above $2Y$).
- **Theorem 2 ($f_2$):** Verified $R_{f_2} \ge u^2$, verified the short-copy count bound ($1, 9, 19$ actual short copies vs $4E^3 u P$ at $P = 2000, E = 6$), verified (9) across 5 multi-step real $\sigma$-orbits plus a 42-prime square seed ($11 \le p \le 199$, $K_0 = 84, D_P = 9$) with strictly positive cubic LHS (`cube_lhs = 1.77e-6 < step_R = 583.521 < rhs_bound = 1002.0211`).
- **Negative control (`AB[1]/BA[1]`):** Verified that on `cp296`'s positive-real 2-cycle `AB[1]/BA[1]` (surpluses at larger primes $A$, deficits at smaller primes $B$), the middle term $\sum (n_p - e)h_f(\log p)$ is strictly negative for both $f_1(x) = x^2$ (`-79.944444`) and $f_2(x) = (5 - x)_+^2$ (`-79.944444`), confirming that prime-arithmetic obstructions (beyond real-weight convexity) are required to eliminate $D_t^-(2P)$.

### What changed, what remains open, and where to resume
- **What changed:** Localized both theorems of `cp307` via compactly supported $C^1$ convex potentials $\psi$ and $f_2$, eliminating all global constraints above $2Y$ (or $2P$), eliminating `cp307 §5`'s $n_p = e$ count-equality requirement, and establishing the unconditional quantitative local-deficit lower bound (11) for bounded-exponent residence on $H \le P \le H^{3/2 - \delta}$.
- **What remains open:** (1) Controlling local row deficits $D_t^-(2P)$ unconditionally via prime arithmetic (e.g., prime/semiprime values of $U_{e+1}(p)$ and upward scale jumps $P^+(U_{e+1}(p)) > p^{1 + \frac{1}{E-1}}$), (2) the remaining small-order upper annulus in $(L^{1/2}, L)$ from `cp311`, and (3) unconditional exponential growth and full Erdős #410.
- **Where to resume (`cp313+`):** Investigate whether combining Theorem 2 (3)'s forced upward jumps $P^+(U_{e+1}(p)) > p^{1 + \frac{1}{E-1}}$ with the `cp305`/`cp311` sublinear-to-upper-annulus transfer bounds or `cp308/ANGLE.md`-style signed cyclotomic relations yields an unconditional contradiction on superlinear bounded-exponent slow bands, or attack two-step merged-exponent dynamics in $(L^{1/2}, L)$.
