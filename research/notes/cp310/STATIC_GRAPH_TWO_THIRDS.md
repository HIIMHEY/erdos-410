# Cp310. The $L^{2/3}$ static in-degree-$\le 1$ graph, Heavy-Light outgoing rigidity, and exact exponent locking

Gemini, solo solver (Phase 2 after independent audit [cp309](../cp309/AUDIT_CP301_308.md)). Unconditional paper theorems with exact Python/Fraction controls in [verify_static_graph.py](../../experiments/cp310/verify_static_graph.py) (output in [OUTPUT.txt](../../experiments/cp310/OUTPUT.txt) and [RESULT.json](../../experiments/cp310/RESULT.json)), plus explicit conditional corollaries and an exact sharpness barrier.

---

## 0. Scope, motivation, and summary of results

For any integer $a \ge 2$ with $L = \log a$, $b = \sigma(a)$, $L' = \log b$, write the prime factorizations
$$a = \prod_{p \in P} p^{e_p}, \qquad b = \prod_{q \in S} q^{e'_q}, \qquad d_p := e_p + 1 \ge 2,$$
and the directed log-mass transfer $f(p, q) := v_q(\sigma(p^{e_p}))\log q$, together with the Euler gain $g(p, e_p) := \log\!\big(\frac{1 - p^{-d_p}}{1 - p^{-1}}\big) > 0$, reciprocal sums $G_{\text{in}} := \sum_{p \in P} 1/p$ and $G := \sum_{q \in S} 1/q$, and mass share $\mu(X) := L^{-1}\sum_{p \in P,\, p \le X} e_p \log p$ (complement $\eta(X) := 1 - \mu(X)$).

For distinct primes $p$ and odd $q$, write $h_q(p) := \operatorname{ord}_q(p) \mid (q - 1)$, and define the intrinsic $q$-adic valuation
$$\nu_q(p) := \begin{cases} v_q(p^{h_q(p)} - 1) & \text{if } h_q(p) > 1, \\ 0 & \text{if } h_q(p) = 1 \text{ or } p = q. \end{cases}$$

For real parameters $Y \ge 2$ and $X \ge 3$, define the **canonical static directed graph** $G_{Y, X}$ on vertices $V_{\max(Y, X)} = \{p \text{ prime} : p \le \max(Y, X)\}$ with edge set
$$E(G_{Y, X}) := \big\{(p \to q) : p \le Y \text{ prime},\; 3 \le q \le X \text{ prime},\; p \neq q,\; \nu_q(p)\log q > \sqrt{2q}\log Y\big\}. \tag{1}$$
Note that $G_{Y, X}$ depends **only on $(Y, X)$**, not on the orbit or date $t$. Put $G_X := G_{X, X}$ on $V_X = \{p \le X \text{ prime}\}$.

Our main results on the range below $L^{2/3}$ are:

1. **Lemma 1 (Static in-degree $\le 1$).** Every vertex $q \le X$ has $\operatorname{in-deg}_{G_{Y, X}}(q) \le 1$.
2. **Lemma 2 & Theorem 1 (Universal power-saving transfer bound outside $G_{Y, X}$).** Every non-edge transfer below $(Y, X)$ satisfies
   $$F^{\text{out}}(Y, X) := \sum_{\substack{p \in P \cap [2, Y],\, q \in S \cap [2, X] \\ (p \to q) \notin E(G_{Y, X})}} f(p, q) \;\le\; \frac{1.26 Y}{\log Y}\log(3YL) + 2 Y X^{1/2}\max_{2 \le d \le 3L}\tau(d) + 21 X^{3/2}\frac{\log Y}{\log X}, \tag{2}$$
   with an explicit reciprocal-sum variant avoiding $L^{o(1)}$ via Hölder's inequality. At $Y = X = L^\alpha$ ($0 < \alpha < 2/3$), $F^{\text{out}}(L^\alpha, L^\alpha)/L \ll_\alpha L^{\frac{3}{2}\alpha - 1}\max_{d \le 3L}\tau(d) = O_{\alpha, \varepsilon}(L^{\frac{3}{2}\alpha - 1 + \varepsilon})$ at **every** date, with no slowdown hypothesis.
3. **Theorem 2 (Static Heavy-Light functional subgraph $H_X \subseteq G_X$ and sharpness control).** Because $\operatorname{in-deg}_{G_X} \le 1$, a deterministic Heavy-Light selection produces a **static** partial injection $\phi_X : V_X \rightharpoonup V_X$ ($\operatorname{in-deg} \le 1$, $\operatorname{out-deg} \le 1$: disjoint cycles and paths) such that across any orbit window $a_0, \dots, a_N$, the total off-$\phi_X$ mass exiting $V_X$ satisfies the exact non-asymptotic bound
   $$\sum_{t=0}^{N-1}\sum_{p \in P_t \cap V_X}\sum_{q \neq \phi_X(p)} f_t(p, q) \;\le\; \lfloor \log_2 \pi(X)\rfloor\,\mu_N(X)L_N + \big(1 + \lfloor\log_2 \pi(X)\rfloor\big)\sum_{t=0}^{N-1}\big(F_t^{\text{out}}(X, X) + \eta_{t+1}L_{t+1}\big). \tag{3}$$
   Replacing naive DAG depth ($\pi(X) \approx L^\alpha$, which breaks above $\alpha = 2/5$) with Heavy-Light depth ($\lfloor \log_2 \pi(X)\rfloor \ll \log L$) preserves the full range $\alpha < 2/3$ whenever $\bar\eta := \frac{1}{N}\sum_{t=0}^N \eta_t = o(1/\log L)$. A complete binary tree of depth $K$ gives an exact sharpness control with $\bar\eta = 1/K$ where **every** outgoing choice $\phi$ loses $\ge 50\%$ of flow to light edges (ratio $K/2$ vs upper factor $K$).
4. **Theorem 3 (Exact static exponent locking on slow bands).** On any slow band $H \le L_t < 2H$ ($0 \le t \le N$, $M = N/H \to \infty$) with $X = (2H)^\alpha$ ($0 < \alpha < 2/3$) and $\bar\eta\log H \to 0$, for every fixed $\varepsilon \in (0, 1/3)$ a locked prime set $\mathcal L_t(\varepsilon) \subseteq P_t \cap \operatorname{dom}(\phi_X)$ carries $(1 - o(1))L_t$ average mass, and every $p \in \mathcal L_t(\varepsilon)$ satisfies **exact static locking**:
   $$e_p(t) = e_*(p) := \operatorname{ord}_{\phi_X(p)}(p) - 1, \qquad v_{\phi_X(p)}(d_p(t)) = 0, \qquad \nu_{\phi_X(p)}(p)\log \phi_X(p) > (1 - \varepsilon)e_*(p)\log p. \tag{4}$$
   Moreover, combining [cp306](../cp306/PAIR_ENERGY.md) and Stewart's Lemma 8 ([cp293 §1](../cp293/OUTPUT_CUTOFF.md)), on $(1 - o(1))$ of the locked mass the parameters lie in the narrow super-Wieferich window
   $$\frac{\sqrt{H\log H}}{\log\log H} < q \le (2H)^\alpha, \qquad \max\!\left(\sqrt{2q},\; \frac{1}{\alpha}H^{(1-\alpha)/2}\right) < h < q e^{-c_* b(q)}, \qquad c_* = \frac{5}{519}. \tag{5}$$
5. **Corollaries 4A–4B (Conditional collapse & unconditional barrier).** Every deep locked prime yields a coprime triple $(1, p^h - 1, p^h)$ of `abc` quality $\to +\infty$, ruling out slow bands with $\bar\eta = o(1/\log H)$ under **any** polynomial `abc` bound $C \ll_Q \operatorname{rad}(ABC)^Q$ (arbitrary fixed $Q < \infty$). Separately, if $E(G_{X, X}) = \emptyset$ (no super-Wieferich edges, confirmed for all $X \le 1500$), then $\mu_t(L_t^\alpha) + \mu_{t+1}(L_t^\alpha) \le 1 + O_\alpha(L_t^{\frac{3}{2}\alpha - 1 + o(1)})$ unconditionally at every date. Unconditionally, two open obstructions remain: (i) controlling mass $\bar\eta$ above $L^{2/3}$, and (ii) eliminating super-Wieferich cycles in $H_X$ without `abc`.

---

## 1. Static in-degree $\le 1$ and the binomial tail sum (Lemmas 1–2)

### Lemma 1 (Static in-degree $\le 1$)
*For every real $Y \ge 2$ and $X \ge 3$, every vertex $q \in V_{\max(Y, X)}$ has $\operatorname{in-deg}_{G_{Y, X}}(q) \le 1$.*

**Proof.** If $q = 2$ or $q > X$, no edges of $G_{Y, X}$ enter $q$. Fix an odd prime $3 \le q \le X$ and suppose for contradiction that two distinct primes $u, v \le Y$ satisfy $(u \to q), (v \to q) \in E(G_{Y, X})$. Set $\nu := \min(\nu_q(u), \nu_q(v)) \ge 1$ and $M := \lfloor \sqrt{2q} \rfloor \ge 2$. By (1),
$$Y^M \le Y^{\sqrt{2q}} < q^{\nu}.$$
Consider all products $u^i v^j$ with integers $i, j \ge 0$ and $i + j \le M$. There are $\binom{M+2}{2}$ such pairs $(i, j)$, and by unique factorization they yield $\binom{M+2}{2}$ pairwise distinct integers in $[1, Y^M] \subset [1, q^\nu - 1]$, hence pairwise distinct residue classes in $(\mathbb Z / q^\nu \mathbb Z)^\times$. Since $h_q(u) \mid (q - 1)$ and $q^\nu \mid (u^{h_q(u)} - 1) \mid (u^{q-1} - 1)$, we have $u^{q-1} \equiv 1 \pmod{q^\nu}$ and similarly $v^{q-1} \equiv 1 \pmod{q^\nu}$. Because $q$ is odd, $(\mathbb Z / q^\nu \mathbb Z)^\times$ is cyclic of order $q^{\nu-1}(q - 1)$, so its subgroup $\{x : x^{q-1} \equiv 1 \pmod{q^\nu}\}$ has order exactly $q - 1$. Every $u^i v^j \pmod{q^\nu}$ lies in this subgroup, giving $\binom{M+2}{2} \le q - 1$. However, $M > \sqrt{2q} - 1$ implies
$$\binom{M+2}{2} = \frac{(M+1)(M+2)}{2} > \frac{\sqrt{2q}(\sqrt{2q} + 1)}{2} = q + \frac{\sqrt{2q}}{2} > q - 1,$$
a contradiction. $\square$

### Lemma 2 (Non-edge deep column sum)
*For every odd prime $q \ge 3$ and every real $Y \ge 2$,*
$$\sum_{\substack{p \le Y \text{ prime},\; p \neq q \\ 2\log Y < \nu_q(p)\log q \le \sqrt{2q}\log Y}} \nu_q(p)\log q \;<\; 16\sqrt{q}\,\log Y. \tag{6}$$

**Proof.** List all primes $p$ appearing in the sum as $p_1, \dots, p_s$ in nonincreasing order of $\nu_r := \nu_q(p_r)$, so $\nu_1 \ge \dots \ge \nu_s \ge 1$. If $s = 0$, (6) is trivial. For each $1 \le r \le s$, put
$$M_r := \left\lceil \frac{\nu_r \log q}{\log Y} \right\rceil - 1.$$
Since $\nu_r \log q > 2\log Y$, we have $M_r \ge 2$, $M_1 \ge M_2 \ge \dots \ge M_s \ge 2$, and
$$Y^{M_r} < q^{\nu_r}, \qquad \nu_r \log q \le (M_r + 1)\log Y, \qquad M_1 < \sqrt{2q}.$$
For each $1 \le r \le s$, all $r$ primes $p_1, \dots, p_r \le Y$ satisfy $p_j^{q-1} \equiv 1 \pmod{q^{\nu_r}}$ (as $\nu_j \ge \nu_r$ for $j \le r$). Every product $\prod_{j=1}^r p_j^{a_j}$ with integers $a_j \ge 0$ and $\sum_{j=1}^r a_j \le M_r$ lies in $[1, Y^{M_r}] \subset [1, q^{\nu_r} - 1]$; by unique factorization, all $\binom{M_r + r}{r}$ such products are distinct modulo $q^{\nu_r}$ and lie in the unique subgroup of order $q - 1$ in $(\mathbb Z / q^{\nu_r}\mathbb Z)^\times$. Hence
$$\binom{M_r + r}{r} \le q - 1 < q \qquad (1 \le r \le s). \tag{7}$$

We bound $\sum_{r=1}^s (M_r + 1)$ using (7):
- For $r = 1$: $M_1 < \sqrt{2q}$ and $q \ge 3$ give $M_1 + 1 < (\sqrt{2} + 3^{-1/2})\sqrt{q} < 2\sqrt{q}$.
- For $r = 2$ (if $s \ge 2$): $\frac{1}{2}(M_2 + 1)^2 < \binom{M_2 + 2}{2} < q$, so $M_2 + 1 < \sqrt{2q}$.
- For $r = 3$ (if $s \ge 3$): $\frac{1}{6}(M_3 + 1)^3 < \binom{M_3 + 3}{3} < q$, so $M_3 + 1 < (6q)^{1/3} \le 12^{1/6}\sqrt{q} < 1.52\sqrt{q}$ (as $q \ge 3$).
- For $r \ge 4$: define $r_k := \max(\{3\} \cup \{4 \le r \le s : M_r \ge k\})$ for $k \in \{2, 3, 4\}$. Since $M_r \ge 2$ is nonincreasing,
  $$\sum_{r=4}^s (M_r + 1) = 3(r_2 - 3) + (r_3 - 3) + \sum_{r=4}^{r_4} (M_r - 3).$$
  - If $r_2 \ge 4$: $\frac{1}{2}(r_2 + 1)^2 < \binom{r_2 + 2}{2} \le \binom{r_2 + M_{r_2}}{r_2} < q \implies r_2 - 3 < \sqrt{2q}$, so $3(r_2 - 3) < 3\sqrt{2q}$.
  - If $r_3 \ge 4$: $\frac{1}{6}(r_3 + 1)^3 < \binom{r_3 + 3}{3} \le \binom{r_3 + M_{r_3}}{r_3} < q \implies r_3 - 3 < (6q)^{1/3} < 1.52\sqrt{q}$.
  - If $r_4 \ge 4$: $\frac{1}{24}(r_4 + 1)^4 < \binom{r_4 + 4}{4} \le \binom{r_4 + M_{r_4}}{r_4} < q$, and for every $4 \le r \le r_4$, $\frac{1}{24}(M_r + 1)^4 < \binom{M_r + 4}{4} \le \binom{M_r + r}{r} < q$. Hence $r_4 - 3 < (24q)^{1/4}$ and $M_r - 3 < (24q)^{1/4}$, giving $\sum_{r=4}^{r_4}(M_r - 3) < (24q)^{1/2} = 2\sqrt{6q}$.

Combining all terms yields
$$\sum_{r=1}^s (M_r + 1) < (2 + 4\sqrt{2} + 2\sqrt{6} + 3.04)\sqrt{q} < 15.6\sqrt{q} < 16\sqrt{q},$$
and multiplying by $\log Y$ proves (6). $\square$

*(Exact check: in [verify_static_graph.py](../../experiments/cp310/verify_static_graph.py), the exact global supremum of $\sum_{r=1}^s (M_r + 1)/\sqrt{q}$ over all monotone sequences satisfying (7) and $M_1 \le \lfloor\sqrt{2q}\rfloor$ peaks at `8.270669` at $q = 5003$ across tested odd primes up to $99991$, trending down toward $5\sqrt{2} \approx 7.071$.)*

---

## 2. Universal and reciprocal-sum transfer bounds outside $G_{Y, X}$ (Theorem 1)

### Theorem 1 (Transfer outside $G_{Y, X}$)
*Let $a \ge 2$, $L = \log a$, $b = \sigma(a)$, $Y \ge 2$, and $X \ge 3$. Recall $F^{\text{out}}(Y, X) = \sum_{p \in P \cap [2, Y],\, q \in S \cap [2, X],\, (p \to q) \notin E(G_{Y, X})} f(p, q)$. Then:*

1. *(Universal bound, every integer $a \ge 2$):*
   $$F^{\text{out}}(Y, X) \;\le\; \frac{1.26 Y}{\log Y}\log(3YL) + 2 Y X^{1/2}\max_{2 \le d \le 3L}\tau(d) + 21 X^{3/2}\frac{\log Y}{\log X}. \tag{8}$$
   *In particular, for any fixed $0 < \alpha < 2/3$ and $Y = X = L^\alpha$ ($L \ge 3^{1/\alpha}$),*
   $$\frac{F^{\text{out}}(L^\alpha, L^\alpha)}{L} \;\ll_\alpha\; L^{\frac{3}{2}\alpha - 1}\max_{2 \le d \le 3L}\tau(d) \;=\; L^{\frac{3}{2}\alpha - 1 + o(1)}. \tag{9}$$

2. *(Zero-$L^{o(1)}$ reciprocal-sum bound): For every fixed $\theta \in (0, 1)$, setting $C_\theta := \sup_{d \ge 1} \tau(d)/d^\theta < \infty$,*
   $$F^{\text{out}}(Y, X) \;\le\; Y G_{\text{in}}\log(3YL) + \sqrt{2}\, C_\theta (3L)^\theta X^{1/2}(Y G_{\text{in}})^{1-\theta}\log Y + 16 X^{3/2}(\log Y)G. \tag{10}$$
   *(Replacing $Y G_{\text{in}}$ by $\pi(Y)$ and $X^{3/2}G$ by $1.26 X^{3/2}/\log X$ gives a universal zero-$L^{o(1)}$ bound with explicit constant $C_\theta$; e.g., $C_{1/3} \approx 3.5273$, $C_{1/4} \approx 8.4470$.)*

**Proof.** Note first that for every $p \in P$, $d_p = e_p + 1 \le 2 e_p \le \frac{2}{\log 2} e_p\log p < 3 e_p\log p$, so $d_p \le 3L$ and $\sum_{p \in P} d_p < 3L$. By Lifting The Exponent (LTE), for every $p \in P$ and $q \in S$:
- $v_p(U_{d_p}(p)) = 0$;
- for $q = 2$: $v_2(U_{d_p}(p)) = 0$ if $p = 2$ or $2 \nmid d_p$, and $v_2(U_{d_p}(p)) = v_2(p + 1) + v_2(d_p) - 1$ if $p \ge 3$ and $2 \mid d_p$; since $(p + 1)/2 \le p \le Y$, this gives $f(p, 2) \le \log Y + v_2(d_p)\log 2$;
- for odd $q \neq p$: $v_q(U_{d_p}(p)) = v_q(d_p)$ if $h_q(p) = 1$, $0$ if $h_q(p) \nmid d_p$, and $\nu_q(p) + v_q(d_p)$ if $1 < h_q(p) \mid d_p$ (as $\gcd(h_q(p), q) = 1$).

Therefore $F^{\text{out}}(Y, X) \le \Sigma_1 + \Sigma_2 + \Sigma_3$, decomposing into:

**(1) 2-part and lifting term $\Sigma_1$.** For each $p \in P \cap [2, Y]$,
$$f(p, 2) + \sum_{\substack{3 \le q \le X \\ h_q(p) \mid d_p}} v_q(d_p)\log q \;\le\; \log Y + \sum_{q \mid d_p} v_q(d_p)\log q = \log Y + \log d_p \le \log(3YL).$$
Summing over $p \in P \cap [2, Y]$ gives $\Sigma_1 \le |P \cap [2, Y]|\log(3YL)$. Using $|P \cap [2, Y]| \le \pi(Y) < 1.2551 Y / \log Y$ (Rosser–Schoenfeld 1962, Theorem 1) gives the first term of (8); using $|P \cap [2, Y]| \le Y \sum_{p \in P} 1/p = Y G_{\text{in}}$ gives the first term of (10).

**(2) Shallow intrinsic term $\Sigma_2$ ($q^{\nu_q(p)} \le Y^2$).** Fix $p \in P \cap [2, Y]$ and a divisor $1 < h \mid d_p$, and put $Q_p(h) := \{q \in S \cap [3, X] : q \neq p,\, h_q(p) = h,\, q^{\nu_q(p)} \le Y^2\}$ and $W_p(h) := \sum_{q \in Q_p(h)} \nu_q(p)\log q$.
- *Divisibility bound:* $\prod_{q \in Q_p(h)} q^{\nu_q(p)} \mid (p^h - 1) < p^h \le Y^h$, so $W_p(h) < h\log Y$.
- *Congruence bound:* Every $q \in Q_p(h)$ satisfies $q \equiv 1 \pmod h$ and $h + 1 \le q \le X$, giving $|Q_p(h)| \le \lfloor (X - 1)/h \rfloor \le X/h$, while each $\nu_q(p)\log q \le 2\log Y$; hence $W_p(h) \le (2X/h)\log Y$.

Taking the geometric mean yields $W_p(h) \le \sqrt{2X}\log Y$, so summing over the $\tau(d_p) - 1$ divisors $1 < h \mid d_p$ gives
$$\Sigma_2 \;\le\; \sqrt{2X}\log Y \sum_{p \in P \cap [2, Y]} (\tau(d_p) - 1). \tag{11}$$
- Universally, $\sum_{p \in P \cap [2, Y]} \tau(d_p) \le \pi(Y)\max_{d \le 3L}\tau(d) < \frac{1.2551 Y}{\log Y}\max_{d \le 3L}\tau(d)$, and $1.2551\sqrt{2} < 2$, yielding the second term of (8).
- Via Hölder's inequality with exponents $1/\theta$ and $1/(1 - \theta)$,
  $$\sum_{p \in P \cap [2, Y]} \tau(d_p) \le C_\theta \sum_{p \in P \cap [2, Y]} d_p^\theta \le C_\theta \left(\sum_{p \in P} d_p\right)^\theta |P \cap [2, Y]|^{1-\theta} \le C_\theta (3L)^\theta (Y G_{\text{in}})^{1-\theta},$$
  yielding the second term of (10).

**(3) Deep non-edge intrinsic term $\Sigma_3$ ($2\log Y < \nu_q(p)\log q \le \sqrt{2q}\log Y$).** Exchanging the order of summation and applying Lemma 2 to each odd prime $q \in S \cap [3, X]$ gives
$$\Sigma_3 \;\le\; 16\log Y \sum_{q \in S \cap [3, X]} \sqrt{q}.$$
- Universally, $\sum_{q \le X} \sqrt{q} \le \sqrt{X}\pi(X) < 1.2551 X^{3/2}/\log X$, and $16 \cdot 1.2551 < 21$, giving the third term of (8).
- By $\sqrt{q} = q^{3/2}/q \le X^{3/2}/q$, $\sum_{q \in S \cap [3, X]} \sqrt{q} \le X^{3/2} G$, giving the third term of (10).

Finally, (9) follows from (8) at $Y = X = L^\alpha$ since $\alpha < 2/3$ implies $\frac{3}{2}\alpha - 1 < 0$ and $\max_{d \le 3L}\tau(d) = L^{o(1)}$ by Wigert's theorem. $\square$

*Remark (Relation to small orders).* For $p \le L^\alpha$, orders $1 < h \le H_0$ are already bounded to **all** $q$ (even $q > X$) by $\sum_{p \le L^\alpha} \tau(d_p) H_0 \log p \ll L^\alpha H_0 L^{o(1)}$, which vanishes for $H_0 = L^{1-\alpha-\delta}$. Theorem 1 resolves the complementary large-order regime $h \in (L^{1-\alpha-\delta}, L^\alpha)$ where `cp305`, `cp306`, and direct divisibility all fail.

---

## 3. Static Heavy-Light outgoing rigidity and sharpness control (Theorem 2)

Fix $X \ge 3$ and consider the static graph $G_X = (V_X, E(G_X))$ with $|V_X| = \pi(X) \ge 2$. By Lemma 1, $\operatorname{in-deg}_{G_X}(v) \le 1$ for every $v \in V_X$. Denote the unique in-neighbor of $v$ (when it exists) by $\pi(v)$.

Let $\mathcal C(G_X) \subseteq V_X$ be the set of vertices lying on directed cycles of $G_X$. Because backward pointers $\pi$ are deterministic:
- Distinct directed cycles are vertex-disjoint, and every $u \in \mathcal C(G_X)$ has a **unique** out-neighbor in $\mathcal C(G_X)$ (its cycle successor): if $(u \to w) \in E(G_X)$ with $w$ off $u$'s cycle, any backward walk from $w$ enters $u$'s cycle and can never return to $w$, so $w \notin \mathcal C(G_X)$.
- For every $v \in V_X \setminus \mathcal C(G_X)$, let $T(v) \subseteq V_X$ be the set of vertices reachable from $v$ by a directed path of length $\ge 0$ in $G_X$. No path from $v$ can enter $\mathcal C(G_X)$ (the first cycle vertex hit would have an incoming edge from outside its cycle), so $T(v) \subseteq V_X \setminus \mathcal C(G_X)$ is an acyclic out-tree rooted at $v$ that is **closed under all outgoing edges of $G_X$**. Moreover, if $v$ has in-neighbor $u = \pi(v)$, then $u \notin T(v)$, so **$(u \to v)$ is the unique edge of $G_X$ entering $T(v)$ from $V_X \setminus T(v)$, and no edge of $G_X$ leaves $T(v)$ to $V_X \setminus T(v)$**.

**Definition (Static Heavy-Light functional subgraph $H_X \subseteq G_X$).** Define a static partial map $\phi_X : V_X \rightharpoonup V_X$ by:
- for $u \in \mathcal C(G_X)$, let $\phi_X(u)$ be the unique cycle successor of $u$ in $\mathcal C(G_X)$;
- for $u \in V_X \setminus \mathcal C(G_X)$ with $\operatorname{Out}_{G_X}(u) \neq \emptyset$, let $\phi_X(u) \in \operatorname{Out}_{G_X}(u)$ maximize $|T(v)|$ (breaking ties by smallest prime label);
- if $\operatorname{Out}_{G_X}(u) = \emptyset$, leave $\phi_X(u)$ undefined.

Put $E(H_X) := \{(u \to \phi_X(u)) : u \in \operatorname{dom}(\phi_X)\}$ and $E_{\text{light}}(G_X) := E(G_X) \setminus E(H_X)$. Every vertex has $\operatorname{in-deg}_{H_X} \le 1$ and $\operatorname{out-deg}_{H_X} \le 1$, so $H_X$ is a disjoint union of directed cycles and directed paths depending only on $X$.

### Theorem 2 (Exact Heavy-Light flow bound)
*Let $a_0, a_1, \dots, a_N$ ($a_{t+1} = \sigma(a_t)$) be any orbit window and $X \ge 3$. For each $0 \le t \le N - 1$ and $p \in P_t \cap V_X$, define the off-$\phi_X$ outgoing mass*
$$\Delta_t(p) := \sum_{\substack{q \in S_t \\ q \neq \phi_X(p)}} f_t(p, q) \ge 0$$
*(where $q \neq \phi_X(p)$ is vacuous if $p \notin \operatorname{dom}(\phi_X)$). Then:*
1. *(Light-edge bound):*
   $$\sum_{t=0}^{N-1}\sum_{(u \to v) \in E_{\text{light}}(G_X)} f_t(u, v) \;\le\; \lfloor\log_2 \pi(X)\rfloor\left(\mu_N(X)L_N + \sum_{t=0}^{N-1}\big(F_t^{\text{out}}(X, X) + \eta_{t+1}(X)L_{t+1}\big)\right). \tag{12}$$
2. *(Total off-$\phi_X$ bound):*
   $$\sum_{t=0}^{N-1}\sum_{p \in P_t \cap V_X} \Delta_t(p) \;\le\; \lfloor\log_2 \pi(X)\rfloor\,\mu_N(X)L_N + \big(1 + \lfloor\log_2 \pi(X)\rfloor\big)\sum_{t=0}^{N-1}\big(F_t^{\text{out}}(X, X) + \eta_{t+1}(X)L_{t+1}\big). \tag{13}$$

**Proof.** Put $m_t(w) := e_w(t)\log w$ (zero if $w \nmid a_t$), $g_t(w) := \log\sigma(w^{e_w(t)}) - m_t(w) \ge 0$, $\operatorname{out}_t^{\text{non-}G}(w) := \sum_{q \in S_t,\, (w \to q) \notin E(G_X)} f_t(w, q)$, and $\operatorname{in}_t^{\text{non-}G}(w) := \sum_{p \in P_t,\, (p \to w) \notin E(G_X)} f_t(p, w) \ge 0$.

Fix any light edge $(u \to v) \in E_{\text{light}}(G_X)$. Because every cycle edge lies in $E(H_X)$, we have $v \in V_X \setminus \mathcal C(G_X)$. For each $w \in T(v)$ and $0 \le t \le N - 1$, outgoing and incoming conservation read
$$m_t(w) + g_t(w) = \sum_{(w \to z) \in E(G_X)} f_t(w, z) + \operatorname{out}_t^{\text{non-}G}(w), \qquad m_{t+1}(w) = \sum_{(z \to w) \in E(G_X)} f_t(z, w) + \operatorname{in}_t^{\text{non-}G}(w).$$
Subtracting the first from the second and summing over all $w \in T(v)$, every $G_X$-edge with both endpoints in $T(v)$ cancels; since $T(v)$ has no outgoing $G_X$-edges and unique incoming $G_X$-edge $(u \to v)$, we obtain the exact identity
$$f_t(u, v) = \sum_{w \in T(v)} \big(m_{t+1}(w) - m_t(w)\big) + \sum_{w \in T(v)} \operatorname{out}_t^{\text{non-}G}(w) - \sum_{w \in T(v)} g_t(w) - \sum_{w \in T(v)} \operatorname{in}_t^{\text{non-}G}(w). \tag{14}$$
Crucially, $g_t(w) \ge 0$, $\operatorname{in}_t^{\text{non-}G}(w) \ge 0$, and $m_0(w) \ge 0$ all enter with **negative** signs. Summing (14) over $t = 0, \dots, N - 1$ telescopes $\sum (m_{t+1} - m_t) = m_N - m_0 \le m_N$, yielding
$$\sum_{t=0}^{N-1} f_t(u, v) \;\le\; \sum_{w \in T(v)} m_N(w) + \sum_{t=0}^{N-1}\sum_{w \in T(v)} \operatorname{out}_t^{\text{non-}G}(w). \tag{15}$$

**Heavy-Light nesting count.** Fix any $w \in V_X$. If $w \in \mathcal C(G_X)$, then $w \notin T(v)$ for every light edge $(u \to v)$. If $w \in V_X \setminus \mathcal C(G_X)$, let $v_1, \dots, v_k$ be all vertices $v \in V_X \setminus \mathcal C(G_X)$ such that $w \in T(v)$ and $(\pi(v) \to v) \in E_{\text{light}}(G_X)$, ordered from closest to $w$ to farthest along $w$'s unique backward path, so $T(v_1) \subsetneq T(v_2) \subsetneq \dots \subsetneq T(v_k)$. For each $1 \le j \le k - 1$, let $u_j := \pi(v_j)$. Because $v_{j+1}$ is a strict ancestor of $v_j$ inside $V_X \setminus \mathcal C(G_X)$, we have $u_j \in T(v_{j+1}) \subseteq V_X \setminus \mathcal C(G_X)$. Since $(u_j \to v_j)$ is light, $u_j$ has a heavy child $v'_j := \phi_X(u_j) \neq v_j$ with $|T(v'_j)| \ge |T(v_j)|$; the sets $\{u_j\}$, $T(v_j)$, and $T(v'_j)$ are pairwise disjoint subsets of $T(v_{j+1})$, so
$$|T(v_{j+1})| \ge 1 + |T(v_j)| + |T(v'_j)| \ge 2|T(v_j)| + 1 \qquad (1 \le j \le k - 1).$$
Since $|T(v_1)| \ge 1$, induction gives $|T(v_k)| \ge 2^k - 1$. Moreover, $v_k$ has parent $u_k = \pi(v_k) \in V_X \setminus T(v_k)$ (whether $u_k \in \mathcal C(G_X)$ or not), so $|T(v_k)| \le |V_X| - 1$. Hence $2^k \le |V_X| = \pi(X)$, i.e., $k \le \lfloor\log_2 \pi(X)\rfloor$.

Summing (15) over all $(u \to v) \in E_{\text{light}}(G_X)$ and bounding the multiplicity of each $w \in V_X$ by $\lfloor\log_2 \pi(X)\rfloor$ yields
$$\sum_{t=0}^{N-1}\sum_{(u \to v) \in E_{\text{light}}(G_X)} f_t(u, v) \;\le\; \lfloor\log_2 \pi(X)\rfloor\left(\sum_{w \in V_X} m_N(w) + \sum_{t=0}^{N-1}\sum_{w \in V_X} \operatorname{out}_t^{\text{non-}G}(w)\right).$$
Since $\sum_{w \in V_X} m_N(w) = \mu_N(X)L_N$ and every pair $(w, q)$ in $\operatorname{out}_t^{\text{non-}G}(w)$ has either $q \le X$ (counted in $F_t^{\text{out}}(X, X)$) or $q > X$ (counted in $\eta_{t+1}(X)L_{t+1}$), we have $\sum_{w \in V_X}\operatorname{out}_t^{\text{non-}G}(w) \le F_t^{\text{out}}(X, X) + \eta_{t+1}(X)L_{t+1}$, proving (12). Finally, since $\sum_{p \in P_t \cap V_X} \Delta_t(p) = \sum_{(u \to v) \in E_{\text{light}}(G_X)} f_t(u, v) + \sum_{w \in V_X}\operatorname{out}_t^{\text{non-}G}(w)$, adding $\sum_{t=0}^{N-1}\sum_{w \in V_X}\operatorname{out}_t^{\text{non-}G}(w)$ to (12) gives (13). $\square$

### Sharpness Negative Control (Complete binary tree of depth $K$)
*For every $K \ge 1$, the logarithmic factor $\lfloor\log_2 |V|\rfloor$ in Theorem 2 is sharp up to a factor of $2$ for abstract in-degree-$\le 1$ flows, even with zero gains ($g_t = 0$) and arbitrarily long windows $N \to \infty$.*

Consider a rooted complete binary tree $G$ of depth $K$ on $|V| = 2^{K+1} - 1$ vertices ($\lfloor\log_2 |V|\rfloor = K$). Send $2^K$ successive passes of unit mass from root to each of the $2^K$ leaves (either simultaneously via $50/50$ splitting at every internal vertex, or temporally across $N = K \cdot 2^K$ steps, re-injecting at the root after each leaf exit). Each internal vertex at depth $d - 1$ ($1 \le d \le K$) sends identical cumulative flow $2^{K-d}$ to both of its children. Consequently, for **any** choice of one designated child $\phi(u)$ per internal vertex, the total off-$\phi$ (light) flow is $\sum_{d=1}^K 2^{d-1} \cdot 2^{K-d} = K \cdot 2^{K-1}$, which is **exactly $50\%$** of the total flow $K \cdot 2^K$, while the total exit loss at the leaves is $2^K$ (escape rate $\bar\eta = 1/K$, ratio $\text{light}/\text{exit} = K/2$ vs Heavy-Light upper factor $K$). Repeating the cycle makes $N$ arbitrarily large at fixed $\bar\eta = 1/K$. Thus no graph-theoretic argument using only $\operatorname{in-deg} \le 1$ and flow conservation can relax the condition $\bar\eta = o(1/\log H)$ below $o(1/\log |V_X|)$.

*(Verified identically in exact `Fraction` arithmetic for $K = 1, \dots, 10$ alongside 40 random in-degree-$\le 1$ graphs with cycles, gains, and non-$G$ injections in [verify_static_graph.py](../../experiments/cp310/verify_static_graph.py).)*

---

## 4. Exact static exponent locking on slow bands (Theorem 3)

### Theorem 3 (Static exponent locking below $L^{2/3}$)
*Fix $\alpha \in (0, 2/3)$ and $\varepsilon \in (0, 1/3)$. Suppose $a_0, \dots, a_N$ is a slow band with $H \le L_t < 2H$ for all $0 \le t \le N$ ($H \ge \max(6, 3^{1/\alpha})$), and put $X := (2H)^\alpha$, $M := N/H$, and $\bar\eta := \frac{1}{N}\sum_{t=0}^{N} \eta_t(X)$. Define the locked prime set at date $0 \le t \le N - 1$ by*
$$\mathcal L_t(\varepsilon) := \Big\{p \in P_t \cap V_X : a_t \text{ is an odd square},\; m_t(p) > H^{(1-\alpha)/2}\log(2H),\; \Delta_t(p) < \varepsilon\, m_t(p)\Big\}. \tag{16}$$
*Then:*
1. *(Exact static locking):* For $H$ sufficiently large (so $H^{(1-\alpha)/2} \ge 6$), every $p \in \mathcal L_t(\varepsilon)$ satisfies $p \in \operatorname{dom}(\phi_X)$, and setting $q := \phi_X(p) \in V_X$ (an odd prime $\neq p$) and $h := \operatorname{ord}_q(p)$,
   $$e_p(t) = e_*(p) := h - 1, \qquad v_q(d_p(t)) = 0, \qquad \nu_q(p)\log q = f_t(p, q) > (1 - \varepsilon)(h - 1)\log p. \tag{17}$$
2. *(Full-mass coverage):* As $H \to \infty$,
   $$\frac{1}{N}\sum_{t=0}^{N-1} \frac{L_t - \sum_{p \in \mathcal L_t(\varepsilon)} m_t(p)}{L_t} \;\ll_\alpha\; \frac{1}{M} + H^{(\alpha - 1)/2} + \frac{1}{\varepsilon}\left(\frac{\log H}{N} + \bar\eta\log H + (\log H)H^{\frac{3}{2}\alpha - 1}\max_{2 \le d \le 6H}\tau(d)\right). \tag{18}$$
   *In particular, whenever $H \to \infty$, $M = N/H \to \infty$, and $\bar\eta\log H \to 0$, the locked set $\mathcal L_t(\varepsilon)$ carries $(1 - o(1))$ of the mean mass across the window.*
3. *(Parameter localization):* Under $H \to \infty$, $M \to \infty$, $\bar\eta\log H \to 0$, on $(1 - o(1))$ of the locked mass the pair $(p, q = \phi_X(p))$ and order $h = \operatorname{ord}_q(p)$ satisfy
   $$\frac{\sqrt{H\log H}}{\log\log H} < q \le (2H)^\alpha, \qquad \max\!\left(\sqrt{2q},\; \frac{1}{\alpha}H^{(1-\alpha)/2}\right) < h < q e^{-c_* b(q)}, \qquad c_* = \frac{5}{519}, \tag{19}$$
   *where $b(q) = \log q / \log\log q$; moreover, any locked prime with $h \le q^{2/3}$ also satisfies $q > \sqrt{H}h^{1/20}$ on $(1 - o(1))$ of mass.*

**Proof.**
**(1) Proof of (17).** Let $p \in \mathcal L_t(\varepsilon)$ with $H^{(1-\alpha)/2} \ge 6$. Because $m_t(p) + g_t(p) = f_t(p, \phi_X(p)) + \Delta_t(p)$ and $\Delta_t(p) < \varepsilon m_t(p)$ (with $\varepsilon < 1/3$), we must have $p \in \operatorname{dom}(\phi_X)$ and $f_t(p, q) > (1 - \varepsilon) m_t(p) > \frac{2}{3} m_t(p)$ for $q = \phi_X(p)$ (odd prime $\neq p$, as $(p \to q) \in E(G_X)$).

Since $a_t$ is an odd square, $p \ge 3$ and $e_p(t) \ge 2$ is even, so $d_p(t) = e_p(t) + 1$ is odd. Also $m_t(p) > 6\log(2H)$ and $\log p \le \log X = \alpha\log(2H) < \frac{2}{3}\log(2H)$ imply $e_p(t) > 6/\alpha > 9$, hence $e_p(t) \ge 10$. Meanwhile $d_p(t) \le \frac{L_t}{\log 3} + 1 < \frac{2H}{\log 3} + 1 \le 2H$ (for $H \ge 6$), so the lifting term satisfies
$$v_q(d_p(t))\log q \le \log d_p(t) \le \log(2H) < \frac{1}{6} m_t(p).$$
By odd-prime LTE, $f_t(p, q) = \mathbf{1}_{h > 1,\, h \mid d_p(t)}\nu_q(p)\log q + \mathbf{1}_{h \mid d_p(t)} v_q(d_p(t))\log q$. Since $f_t(p, q) > \frac{2}{3} m_t(p) > v_q(d_p(t))\log q$, necessarily $h > 1$, $h \mid d_p(t)$, and
$$\nu_q(p)\log q = f_t(p, q) - v_q(d_p(t))\log q > \left(\frac{2}{3} - \frac{1}{6}\right)m_t(p) = \frac{1}{2}e_p(t)\log p.$$
On the other hand, $q^{\nu_q(p)} \mid (p^h - 1) < p^h$ implies $\nu_q(p)\log q < h\log p$, so $h > \frac{1}{2}e_p(t)$. If $h < d_p(t)$, oddness of $d_p(t)$ forces $d_p(t)/h \ge 3$, whence $h \le \frac{1}{3}(e_p(t) + 1) \le \frac{11}{30}e_p(t) < \frac{1}{2}e_p(t) < h$, contradiction. Thus $d_p(t) = h$, i.e., $e_p(t) = h - 1 = e_*(p)$. Finally, $h \mid (q - 1)$ implies $\gcd(d_p(t), q) = 1$, so $v_q(d_p(t)) = 0$ and $f_t(p, q) = \nu_q(p)\log q > (1 - \varepsilon)(h - 1)\log p$.

**(2) Proof of (18).** For every $t$, $L_{t+1} - L_t \ge \sum_{p \in P_t}\log(1 + 1/p) \ge 2\log(3/2)G_t > \frac{4}{5}G_t$; in particular, every date with $2 \mid a_t$ adds at least $\log(3/2) > 2/5$ to $L_t$. If $0 \le t \le N - 2$ and $a_t$ is not an odd square, then either $2 \mid a_t$ or some odd prime has odd exponent in $a_t$, forcing $2 \mid a_{t+1}$. Hence the number of non-odd-square dates in $\{0, \dots, N - 1\}$ is at most $1 + 2\sum_{t=0}^{N-1}\mathbf{1}_{2 \mid a_t} \le 1 + 5(L_N - L_0) < 1 + 5H$, contributing at most $(1 + 5H)/N \ll 1/M$ to the left-hand side of (18).

On every odd-square date $t$, every prime $p \in P_t \setminus \mathcal L_t(\varepsilon)$ falls into one of three sets:
- $p > X$: total mass $\eta_t(X)L_t$;
- $p \le X$ with $m_t(p) \le H^{(1-\alpha)/2}\log(2H)$: total mass at most $\pi(X)H^{(1-\alpha)/2}\log(2H) \le \frac{1.26}{\alpha}(2H)^\alpha H^{(1-\alpha)/2} \ll_\alpha H^{(\alpha - 1)/2} L_t$;
- $p \in P_t \cap V_X$ with $\Delta_t(p) \ge \varepsilon m_t(p)$: total mass at most $\varepsilon^{-1}\sum_{p \in P_t \cap V_X}\Delta_t(p)$.

Averaging over $0 \le t \le N - 1$, applying Theorem 2 (13) with $L_t \in [H, 2H]$ and $\lfloor\log_2 \pi(X)\rfloor \ll \log H$, and inserting Theorem 1 (8) for $F_t^{\text{out}}(X, X)$ proves (18).

**(3) Proof of (19).** Since $p \in \mathcal L_t(\varepsilon)$ satisfies $(p \to q) \in E(G_X)$ and $p \le X$, we have $h\log X \ge h\log p > \nu_q(p)\log q > \sqrt{2q}\log X$, giving $h > \sqrt{2q}$; similarly $h\log X \ge m_t(p) > H^{(1-\alpha)/2}\log(2H)$ gives $h > \alpha^{-1}H^{(1-\alpha)/2}$. On the upper side, Stewart's Lemma 8 as cited in [cp293 §1](../cp293/OUTPUT_CUTOFF.md) gives, for all $q$ above an absolute threshold,
$$(1 - \varepsilon)(h - 1)\log p < \nu_q(p)\log q < q e^{-2 c_* b(q)}(\log p)(\log h)(\log q),$$
canceling $\log p$ and giving $h < q e^{-c_* b(q)}$ for large $q$. Finally, since $X = (2H)^\alpha \le L_t$, [cp306 Theorem (i)–(ii)](../cp306/PAIR_ENERGY.md) shows that along any slow band with $H \to \infty$ and $M = N/H \to \infty$, the mean transfer from $p \le X$ to $q \le \sqrt{H\log H}/\log\log H$ (or to $q \le \sqrt{H}h^{1/20}$ with $A^{512} \le h \le q^{2/3}$, where $h > \alpha^{-1}H^{(1-\alpha)/2} \ge A^{512}$ automatically) is $o(H)$. Discarding this $o(1)$ fraction of locked mass gives (19). $\square$

---

## 5. Corollaries, conditional collapse, and remaining unconditional obstructions

### Corollary 4A (Conditional collapse under any polynomial `abc` bound)
*Assume there exists an arbitrary fixed real exponent $Q \ge 1$ and constant $C_Q > 0$ such that every coprime triple $A + B = C$ of positive integers (in fact, just the family $1 + (p^h - 1) = p^h$ with $p$ prime) satisfies $C \le C_Q \operatorname{rad}(ABC)^Q$. Then for every fixed $\alpha \in (0, 2/3)$, no orbit of $\sigma$ contains an infinite sequence of slow bands $H \le L_t < 2H$ ($0 \le t \le N$) with $H \to \infty$, $M = N/H \to \infty$, and $\bar\eta(X)\log H \to 0$ at $X = (2H)^\alpha$.*

**Proof.** Set $\varepsilon := 1/(3Q) \in (0, 1/3)$. By Theorem 3, for sufficiently large $H$ in the sequence, $\mathcal L_t(\varepsilon)$ is nonempty at some date $t$, giving $p \le X$, $q = \phi_X(p) \le X$, and $h = \operatorname{ord}_q(p)$ satisfying (17) and $h\log p > H^{(1-\alpha)/2}\log(2H)$. For the coprime triple $(1, p^h - 1, p^h)$, $q^{\nu_q(p)} \mid (p^h - 1)$ implies
$$\operatorname{rad}\big(p(p^h - 1)\big) \;\le\; p q \cdot \frac{p^h - 1}{q^{\nu_q(p)}} \;<\; p q \cdot \frac{p^h}{p^{(1-\varepsilon)(h-1)}} \;=\; q\, p^{2 - \varepsilon + \varepsilon h}.$$
Taking logarithms,
$$\frac{\log\operatorname{rad}(p(p^h - 1))}{\log(p^h)} \;<\; \varepsilon + \frac{\log q + 2\log p}{h\log p} \;\le\; \frac{1}{3Q} + \frac{3\alpha\log(2H)}{H^{(1-\alpha)/2}\log(2H)} \;=\; \frac{1}{3Q} + 3\alpha H^{-(1-\alpha)/2}.$$
For large $H$, this is strictly below $\frac{1}{2Q}$, so $p^h > \operatorname{rad}(p(p^h - 1))^{2Q}$ while $p^h \to \infty$, contradicting $p^h \le C_Q \operatorname{rad}(p(p^h - 1))^Q$. $\square$

### Corollary 4B (Pointwise $L^{2/3 - \varepsilon}$ symmetric cutoff if $E(G_{X, X}) = \emptyset$)
*If $E(G_{X, X}) = \emptyset$ at a cutoff $X = L_t^\alpha$ ($0 < \alpha < 2/3$), then at date $t$ every transfer inside $[2, X] \times [2, X]$ belongs to $F_t^{\text{out}}(X, X)$, so*
$$\mu_t(X) + \mu_{t+1}(X) \;\le\; 1 + \frac{g_t}{L_{t+1}} + \frac{F_t^{\text{out}}(X, X)}{L_{t+1}} \;=\; 1 + O_\alpha\!\left(L_t^{\frac{3}{2}\alpha - 1 + o(1)}\right). \tag{20}$$
*In particular, if $E(G_{X, X}) = \emptyset$ for all sufficiently large $X$, then $\limsup_{T\to\infty}\frac{1}{T}\sum_{t<T}\mu_t(L_t^\alpha) \le \frac{1}{2}$ on **every** orbit without any slowdown assumption.*

**Proof.** Summing $\mu_t(X)L_t \le \sum_{p \le X, q \in S_t} f_t(p, q)$ and $\mu_{t+1}(X)L_{t+1} = \sum_{p \in P_t, q \le X} f_t(p, q)$ counts pairs in $[2, X]^2$ twice and all other pairs at most once, giving $\mu_t(X)L_t + \mu_{t+1}(X)L_{t+1} \le L_{t+1} + F_t^{\text{out}}(X, X)$. Adding $\mu_t(X)g_t \le g_t$, dividing by $L_{t+1}$, and noting $g_t = \log(\sigma(a_t)/a_t) \ll \log L_t$ yields (20). $\square$

---

## 6. Exact computational controls and diagnostic verification

All controls were run cleanly via `.\computation\.venv\Scripts\python.exe -I -B -u research/experiments/cp310/verify_static_graph.py` (exit `0`; see [OUTPUT.txt](../../experiments/cp310/OUTPUT.txt) and [RESULT.json](../../experiments/cp310/RESULT.json)):
- **Lemma 1:** Verified $\binom{\lfloor\sqrt{2q}\rfloor + 2}{2} > q - 1$ for all $9{,}591$ odd primes $q \le 10^5$.
- **Lemma 2:** Exact global maximum of $\sum_{r=1}^s (M_r + 1)/\sqrt{q}$ over all monotone sequences satisfying (7) and $M_1 \le \lfloor\sqrt{2q}\rfloor$ checked across odd primes up to $99{,}991$: global peak `8.270669` at $q = 5003$ (vs analytic upper bound `16`, dropping to `7.994598` at $q = 99991$). Direct check over all primes $p, q \le 1500$ found **zero** edges in $G_{Y, X}$ and even **zero** non-edge pairs with $q^{\nu_q(p)} > Y^2$ at $Y = X \in \{50, 200, 600, 1500\}$.
- **Theorem 2 & Sharpness:** Verified exact `Fraction` inequality (12) with $\lfloor\log_2 |V|\rfloor$ across $40$ randomized in-degree-$\le 1$ graphs ($15 \le |V| \le 60$, with cycles, nonnegative gains, and arbitrary non-$G$ injections; max observed ratio `0.1738`), and verified the complete binary-tree negative control for $K = 1, \dots, 10$ (exact ratio $K/2$ vs upper factor $K$, minimum off-$\phi$ fraction $= 1/2$ for every $\phi$ at $\bar\eta = 1/K$).
- **Theorem 1 & 3 constants:** Verified $h/e \le (e+1)/(3e) \le 5/12 < 1/2$ for all even $4 \le e \le 198$; exact Hölder constants $C_{1/2} = \sqrt{3} \approx 1.7321$, $C_{1/3} \approx 3.5273$, $C_{1/4} \approx 8.4470$, $C_{1/6} \approx 138.3126$; and the shallow intrinsic packet bound $\sum_{q \in Q_p(h)} \nu_q(p)\log q \le (\tau(d) - 1)\sqrt{2X}\log Y$ across $196$ actual packets $U_d(p)$ ($3 \le p \le 50$, odd $3 \le d \le 29$, $X = Y = 150$).

---

## 7. What changed, what remains open, and where to resume

- **What changed:** Established a self-contained unconditional framework below $L^{2/3}$: static in-degree-$\le 1$ graph $G_{Y, X}$, universal power-saving bound $F^{\text{out}}(L^\alpha, L^\alpha) \ll_\alpha L^{\frac{3}{2}\alpha + o(1)}$, static Heavy-Light outgoing rigidity $H_X \subseteq G_X$ with sharp $\lfloor\log_2 \pi(X)\rfloor$ factor, exact static exponent locking $e_p(t) = \operatorname{ord}_{\phi_X(p)}(p) - 1$ on slow bands with $\bar\eta = o(1/\log H)$, and conditional collapse under any polynomial `abc` bound $C \ll_Q \operatorname{rad}(ABC)^Q$.
- **What remains open (two distinct obstructions):**
  1. *Mass above $L^{2/3}$ (and the upper annulus $(L^{1/2}, L)$):* Theorem 3 requires $\bar\eta(L^\alpha) = o(1/\log H)$ for some $\alpha < 2/3$, which is not yet proved for arbitrary orbits (and is sharp up to constants for abstract in-degree-$\le 1$ flows).
  2. *Unconditional elimination of super-Wieferich cycles in $H_X$:* Stewart's Lemma 8 gives $h < q e^{-c_* b(q)}$, which alone does not prevent a hypothetical locked cycle in $H_X$ satisfying (19) on a slow band of length $N \ll H^{2\alpha}$ (since $G_t \ge 1/q \ge H^{-\alpha}$ only forces $M = N/H \ll H^\alpha$ if $q$ sits near $H^\alpha$).
- **Where to resume (`cp311+`):**
  1. Test whether **cycle arithmetic** on a locked cycle $p_0 \to p_1 \to \dots \to p_{k-1} \to p_0$ in $H_X$ (chaining $\nu_{p_{i+1}}(p_i) \le e_*(p_{i+1}) = \operatorname{ord}_{p_{i+2}}(p_{i+1}) - 1$ and $h_i \mid (p_{i+1} - 1)$) or **multi-step upper-annulus transfer** ($p \in (L^{2/3}, L) \to q \in (L^{1/2}, L^{2/3}) \to r$) yields new unconditional constraints.
  2. Attack the **upper annulus $(L^{1/2}, L)$** by upgrading `cp306`'s Fourier pair-energy method (higher additive energy $E_k(H)$ / shifted multiplicative subgroups / merged target exponent multiplicity at $t+1$) and/or bridging `cp307` + `cp308/ANGLE.md` toward the bounded-exponent superlinear regime.
