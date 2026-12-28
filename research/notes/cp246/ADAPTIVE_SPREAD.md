# Cp246. Zero-Loss Adaptive Log-Martingale Spread and Unconditional Mod-5 Asymmetry

Unconditional solo paper deductions valid on **every** actual orbit segment $a_0, a_1, \dots, a_N$ ($a_0 > 1$) with **no** bound on width, exponents, or count changes. This eliminates the dispersion loss $C_t$ of [cp243/SPREAD.md](../cp243/SPREAD.md) by replacing uniform copy counts with purely combinatorial backward weights.

---

## 1. Combinatorial Backward Weights and Zero-Loss Log-Martingale

Given any actual orbit segment $a_0, \dots, a_N$ with transfer matrices $m_{tij} = v_{p_{t+1, j}}(U_{e_{ti}}(p_{ti}))$, define positive rational weights $w_{ti} > 0$ backwards from $t = N$ to $t = 0$ by:
$$w_{N, j} := 1, \qquad w_{t, i} := \frac{1}{e_{ti}} \sum_j m_{tij} w_{t+1, j} \quad (0 \le t < N). \tag{1}$$
Note that $w_{ti}$ depends **only** on the exponents and transfer matrices (not on the primes). By column sums $\sum_i m_{tij} = e_{t+1, j}$, the total weighted slot count is identically constant:
$$\sum_i e_{ti} w_{ti} = \sum_j e_{N, j} = \Omega(a_N) =: s \qquad (0 \le t \le N).$$
Define probability measures $\pi_t(i) = e_{ti} w_{ti} / s$, row-stochastic matrices $B_{t, ij} = m_{tij} w_{t+1, j} / (e_{ti} w_{ti})$ (satisfying $\pi_t B_t = \pi_{t+1}$), and rescaled log-primes $\tilde{x}_{ti} = (\log p_{ti}) / w_{ti} > 0$. Writing $h_{ti} = e_{ti} \log p_{ti}$ and $g_{ti} = \log(U_{e_{ti}}(p_{ti})/p_{ti}^{e_{ti}})$, every row satisfies the exact identity
$$(B_t \tilde{x}_{t+1})_i = \tilde{x}_{ti}\!\left(1 + \frac{g_{ti}}{h_{ti}}\right). \tag{2}$$

**Theorem 1 (Zero-Loss Adaptive Log-Variance Inequality).** *Define the nonnegative within-row scale-invariant AM–GM log-deficit*
$$\Delta_{\log}(t, i) := \log\!\left(\sum_j B_{t, ij} \tilde{x}_{t+1, j}\right) - \sum_j B_{t, ij} \log \tilde{x}_{t+1, j} \;\ge\; 0.$$
*Then on every actual orbit segment $a_0, \dots, a_N$ ($a_0 > 1$), with **zero** $C_t$-type loss term:*
$$\boxed{\;\sum_{t=0}^{N-1} \sum_i \pi_t(i)\, \Delta_{\log}(t, i) \;\le\; \log(2 L_N) + \frac{4}{\log 2}(L_N - L_0).\;} \tag{3}$$
*If moreover every prime dividing $a_0, \dots, a_{N-1}$ exceeds $Y \ge 2$, the factor $4 / \log 2$ improves to $4 / \log Y$.*

*Proof.* By (2), $\log(B_t \tilde{x}_{t+1})_i = \log \tilde{x}_{ti} + \log(1 + g_{ti}/h_{ti})$. Multiply $\Delta_{\log}(t, i)$ by $\pi_t(i)$, sum over $i$, and use $\sum_i \pi_t(i) B_{t, ij} = \pi_{t+1}(j)$:
$$\sum_i \pi_t(i)\,\Delta_{\log}(t, i) = \mathbb{E}_{\pi_t}[\log \tilde{x}_t] - \mathbb{E}_{\pi_{t+1}}[\log \tilde{x}_{t+1}] + \sum_i \pi_t(i)\log\!\left(1 + \frac{g_{ti}}{h_{ti}}\right).$$
Telescoping over $0 \le t < N$ gives
$$\sum_{t=0}^{N-1} \sum_i \pi_t(i)\,\Delta_{\log}(t, i) = \mathbb{E}_{\pi_0}[\log \tilde{x}_0] - \mathbb{E}_{\pi_N}[\log \tilde{x}_N] + \sum_{t=0}^{N-1} \sum_i \pi_t(i)\log\!\left(1 + \frac{g_{ti}}{h_{ti}}\right).$$
Bound the three terms on the right:
1. By concavity of $\log$, $\mathbb{E}_{\pi_0}[\log \tilde{x}_0] \le \log(\mathbb{E}_{\pi_0}[\tilde{x}_0]) = \log(L_0 / s) \le \log L_N$.
2. Since $w_{N, j} = 1$, $\tilde{x}_{N, j} = \log p_{N, j} \ge \log 2$, so $-\mathbb{E}_{\pi_N}[\log \tilde{x}_N] \le -\log\log 2 < \log 2$.
3. For every $i$ at date $t$, $g_{ti} = \log(U_{e_{ti}}(p_{ti})/p_{ti}^{e_{ti}}) < \log(1 + 1/(p_{ti}-1)) \le 2/p_{ti}$ (for $p_{ti} \ge 2$, check $p=2$: $U_e(2)/2^e < 2 \implies g_{ti} < \log 2 < 2/2$; for $p \ge 3$: $1/(p-1) \le 3/(2p) < 2/p$). Hence $g_{ti} / h_{ti} \le \frac{2}{p_{ti} \log p_{ti}} \le \frac{2}{P^-(a_t) \log P^-(a_t)}$. Since $g_t \ge \log(1 + 1/P^-(a_t)) \ge \frac{1}{2 P^-(a_t)}$ and $\sum_i \pi_t(i) = 1$,
   $$\sum_i \pi_t(i)\log\!\left(1 + \frac{g_{ti}}{h_{ti}}\right) \le \frac{2}{P^-(a_t)\log P^-(a_t)} \le \frac{4}{\log P^-(a_t)}\, g_t.$$
Summing over $t < N$ proves (3) and its $Y$-rough refinement. $\blacksquare$

**Theorem 2 (Zero-Drift Convex Level-Crossing Bound).** *For every convex nondecreasing function $\phi : [0, \infty) \to \mathbb{R}$, with $\Delta_\phi(t, i) := \sum_j B_{t, ij}\phi(\tilde{x}_{t+1, j}) - \phi((B_t \tilde{x}_{t+1})_i) \ge 0$,*
$$\sum_{t=0}^{N-1} \sum_i \pi_t(i)\,\Delta_\phi(t, i) \;\le\; \mathbb{E}_{\pi_N}[\phi(\log p_{N, \cdot})] - \mathbb{E}_{\pi_0}[\phi(\tilde{x}_0)].$$
*In particular, for every threshold $a \ge 0$ with $\phi_a(x) = (x - a)_+$,*
$$\sum_{t=0}^{N-1} \sum_i \pi_t(i)\,\Delta_{\phi_a}(t, i) \;\le\; \frac{L_N}{\Omega(a_N)}, \tag{4}$$
*and for $\phi(x) = x^2$, $\sum_{t=0}^{N-1} \sum_i \pi_t(i)\operatorname{Var}_{B_t}(\tilde{x}_{t+1} \mid i) \le \frac{1}{\Omega(a_N)}\sum_j e_{N, j}(\log p_{N, j})^2$.*

*Proof.* Since $(B_t \tilde{x}_{t+1})_i = \tilde{x}_{ti} + d_{ti} \ge \tilde{x}_{ti}$ and $\phi$ is nondecreasing, $\phi((B_t \tilde{x}_{t+1})_i) \ge \phi(\tilde{x}_{ti})$. Multiplying $\Delta_\phi(t, i)$ by $\pi_t(i)$, summing over $i$, and telescoping over $t < N$ drops the drift term with favorable sign. Taking $\phi_a(x) = (x - a)_+ \le x$ gives $\mathbb{E}_{\pi_N}[\phi_a] \le \mathbb{E}_{\pi_N}[\log p_N] = L_N / \Omega(a_N)$. $\blacksquare$

**Consequence on slow bands:** Whenever $L_N / N \to 0$ (arbitrary width and exponents, no $C_t$ hypothesis), Theorem 1 forces $\frac{1}{N}\sum_{t<N} \mathbb{E}_{\pi_t}[\Delta_{\log}(t, I)] \to 0$, so along almost every edge $(i \to j)$ sampled under $\pi_t(i) B_{t, ij}$, the **relative** log ratio matches the combinatorial weight ratio:
$$\frac{\log p_{t+1, j}}{\log p_{ti}} = (1 + o(1))\frac{w_{t+1, j}}{w_{ti}}.$$

---

## 2. Unconditional Mod-5 Asymmetry for Two-Factor Quadratic Rows (Zero Size Test)

Combining [cp239/QUADRATIC.md](../cp239_draft/QUADRATIC.md) (Q1) with [cp243/MOD5.md](../cp243/MOD5.md) §2 removes the size test $F_2$ completely from the residue-$4$ count, isolating the exact orientation forced on two-factor quadratic rows:

**Proposition 3.** *At any good update $t$ as in [cp243/MOD5.md](../cp243/MOD5.md) (dates $t-1, t, t+1, t+2$ coprime to $30$, exponents in $\{2, 4\}$), partition the $U$ two-factor quadratic rows $F(p) = q r$ ($q < p < r$) into:*
- *$U_{4 > 2}$: those with larger factor $r \equiv 4 \pmod 5$ and smaller factor $q \equiv 2 \pmod 5$;*
- *$U_{2 > 4}$: those with larger factor $r \equiv 2 \pmod 5$ and smaller factor $q \equiv 4 \pmod 5$.*

*Let $B'_{(3)}$ count quartic targets at date $t+1$ congruent to $3 \pmod 5$. Then unconditionally (with no nearness test, no $F_2$, and no $C_t$):*
$$3 U_{4 > 2} \;\le\; U_{2 > 4} + 8 B'_{(3)} + 4 E_2. \tag{5}$$

*Proof.* Every two-factor quadratic row has $F(p) = q r$ with $q < p < r$ (as $p^2 < F(p) < (p+1)^2$) and $\{q, r\} \equiv \{2, 4\} \pmod 5$. By Q1, the larger outputs $r > p$ of all $U$ two-factor rows are pairwise distinct quartic targets at date $t+1$. Hence there are at least $U_{4 > 2}$ distinct quartic targets $\equiv 4 \pmod 5$, requiring at least $4 U_{4 > 2}$ incoming copies of residue $4 \pmod 5$. On the supply side (as in `MOD5.md` §2), residue-$4$ copies come from $n_i = 1$ ($0$ copies), $n_i = 2$ ($U = U_{4>2} + U_{2>4}$ copies), $n_i = 3$ (type $(3, 4, 4)$, at most $2 \cdot 4 B'_{(3)} = 8 B'_{(3)}$ copies), and $n_i \ge 4$ (at most $4 E_2$ copies). Comparing yields $4 U_{4>2} \le U_{4>2} + U_{2>4} + 8 B'_{(3)} + 4 E_2$, proving (5). $\blacksquare$

In particular, whenever $B'_{(3)}$ and $E_2$ are negligible, at least $3/4$ of all two-factor quadratic rows must put their **smaller** prime in $4 \pmod 5$ and their **larger** prime in $2 \pmod 5$ — exactly the orientation realized by Model $\mathcal{M}_5$ ($U_{4>2} = 0, U_{2>4} = U$).

---

## 3. Scope and Open Gap

Theorem 1 gives **relative** log accuracy $\log q / \log p = (1 + o(1)) w_q / w_p$ with zero $C_t$ loss, which is weaker than the **absolute** accuracy $|\log q - (w_q/w_p)\log p| < \eta$ needed by `CAPACITY §2` or `POWERS (1)`. Moreover, the combinatorial weights $w_{ti}$ can drift arbitrarily far from bounded ratios on general non-stationary orbits. Closing the gap to unconditional exponential growth requires controlling either the dispersion of $w_{ti}$ or combining Theorem 1 with an arithmetic obstruction insensitive to bounded-factor prime spreads.
