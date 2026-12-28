# Cp248. The Beaded-Necklace Barrier and Conditional Exclusion of Arbitrary Binary Switching (`cp235/SWITCH.md`)

Two complementary structural results pinpointing the exact remaining frontier after [TRUNCATED_ENERGY_AND_SUBEXPANDER.md](TRUNCATED_ENERGY_AND_SUBEXPANDER.md):
1. **(Unconditional symbolic barrier)** The **Beaded Necklace of Large-Girth Expanders** simultaneously clears all local bounds, all finite moduli, fixed-$k$ conditional `SharpHigherABC` ([cp244/EXPANSION.md](../cp244/EXPANSION.md)), and $O(H)$ prime repulsion (surviving up to $N \asymp M^{1-\varepsilon} H$).
2. **(Conditional exclusion under rational `SharpHigherABC`)** Arbitrary non-periodic binary switching in [cp235/SWITCH.md](../cp235/SWITCH.md) is ruled out at exponential growth rate $N \ll H$ by combining Truncated Concave Energy, `cp244/EXPANSION.md`, exact rational Cramer inversion of the $(r_1/r_2, q_1/q_2)$ ratio pair, Morse–Hedlund periodicity, and [cp246/PRIME_REPULSION.md](../cp246/PRIME_REPULSION.md) Theorem 1.

Numerical/symbolic verifications are in [verify_cp248.py](../../experiments/cp248/verify_cp248.py) ([RESULT.json](../../experiments/cp248/RESULT.json)).

---

## 1. The Beaded Necklace of Large-Girth $\mathcal{M}_5^{\mathrm{alt}}$ Expanders

Fix $\varepsilon \in (0, 1)$ and let $M = L \cdot K$ with $L \asymp M^{1 - \varepsilon}$ and $K \asymp M^\varepsilon$.
1. Take $L$ copies $G^{(1)}, \dots, G^{(L)}$ of a $K$-sheeted covering graph of the alternating 160-slot barrier model $\mathcal{M}_5^{\mathrm{alt}}$ ([cp246/MODEL_M5_BARRIER.md](../cp246/MODEL_M5_BARRIER.md)) having girth $\ge c_0 \log K = \Omega(\varepsilon \log M)$ and uniform internal spectral gap $\gamma_{\mathrm{int}} \ge \gamma_* > 0$ (existing for all large $K$ by standard random/Ramanujan lifts of regular multigraphs).
2. In each bead $G^{(r)}$, choose two edges $e_r^-, e_r^+$ of the same role type $(B_{21} \to Q)$ at graph distance $\ge \frac{1}{4}\operatorname{girth}(G^{(r)})$ from one another, and rewire them cyclically around the ring ($e_r^+$ connects bead $r$ to bead $r + 1 \pmod L$, preserving all exact role types and multiplicities).

**Proposition 1 (Sharpness of the Sub-Expander Wall).** *The resulting $M$-sheeted covering graph $\mathcal{N}_{L, K}$ of $\mathcal{M}_5^{\mathrm{alt}}$ satisfies:*
1. *(Equitable cover & modular feasibility)* *It is a balanced $M$-sheeted cover of $\mathcal{M}_5^{\mathrm{alt}}$ with exact integer weights $\{3, 4, 5, 6, 8\}$, exponents $\{2, 4\}$, permanent $F_2 / W' = 1/3$, and admits matching-marginal residue lifts modulo every $L_0 = \operatorname{lcm}(30, M')$.*
2. *(Logarithmic girth $\implies$ immunity to fixed-$k$ `SharpHigherABC`)* *$\operatorname{girth}(\mathcal{N}_{L, K}) = \Omega(\varepsilon \log M) \to \infty$, so every induced subgraph on any fixed number $k$ of vertices is a forest, expanding by $> c_e$ on every transition and passing all local bounds (`Q1`, `Q5`, `CAPACITY`, `POWERS`, `MOD5`, `SPREAD`, `ADAPTIVE_SPREAD`, `ANGLE`, `cp159 §5`, single-row `abc`, and fixed-$k$ `cp244/EXPANSION`).*
3. *(Slow mixing $\gamma \asymp M^{-(2 - \varepsilon)}$)* *For the bead-constant test vector $f(r, v) = \cos(2\pi r / L)$ (depending only on bead index $r \in \mathbb{Z}/L\mathbb{Z}$), $\operatorname{Var}_\pi(f) = \frac{1}{2}$, whereas the Dirichlet energy comes solely from the $L$ inter-bead bridges: $\mathcal{E}(f) = \Theta\!\left(\frac{L}{M}\cdot L^{-2}\right) = \Theta(L^{-2} K^{-1}) = \Theta(M^{-(2 - \varepsilon)})$. Consequently:*
   - *The linear-regime prime-repulsion collapse time (Theorem 4 of [TRUNCATED_ENERGY_AND_SUBEXPANDER.md](TRUNCATED_ENERGY_AND_SUBEXPANDER.md)) is $k \asymp \frac{H}{M \gamma} \asymp M^{1 - \varepsilon} H \gg H$.*
   - *Any smooth bead profile $\tilde{x}_t(r, v) = \bar{x} + \alpha_N e^{-\lambda_1(N - t)} \cos(2\pi r / L)$ with $N \ll M^{1 - \varepsilon} H$ preserves prime separation $\gg M^{-2} \gg e^{-3 \bar{x}}$ across every vertex.*

Thus breaking through from $N \ll M H$ to $N \ll H$ on general unbounded-width bounded-weight covers requires a mechanism that sees cycles of length $\Theta(\log M)$ globally without incurring $\exp(\Omega(M \log M))$ wiring-entropy loss.

---

## 2. Conditional Exponential-Growth Exclusion of `cp235/SWITCH.md` under Rational `SharpHigherABC`

While arbitrary non-periodic switching at bounded width ($\Omega(a_t) \le K$) remains open unconditionally at exponential rate $N \ll_K H$, combining our new Truncated Concave Energy theorem with [cp244/EXPANSION.md](../cp244/EXPANSION.md) and [cp246/PRIME_REPULSION.md](../cp246/PRIME_REPULSION.md) Theorem 1 resolves [cp235/SWITCH.md](../cp235/SWITCH.md) conditionally at exact exponential rate $N \ll H$.

**Theorem 2 (Conditional on rational `SharpHigherABC`).** *Assume rational `SharpHigherABC` as in [cp244/EXPANSION.md](../cp244/EXPANSION.md). Every actual inclusive divisor-sum orbit segment $a_0, \dots, a_N$ following the switching valuation matrices $(A, B_{a_t})$ ($a_t \in \{959, 989\}$) of [cp235/SWITCH.md](../cp235/SWITCH.md) (with arbitrary non-periodic binary digit schedule) satisfies*
$$N \;\ll\; 1 + \log a_N.$$

*Proof.* Restrict to a dyadic band $H \le L_t < 2 H$ ($H$ sufficiently large) and write $w_{ti}$ for the purely combinatorial backward weights of `ADAPTIVE_SPREAD` ($s = \Omega(a_N) = 1612$). As established in [cp235/SWITCH.md](../cp235/SWITCH.md), the invariant normalized $R$-weight rectangle $\mathcal{R}_{\mathrm{box}} = \{(u, 44 - 3v - u, v) : u \in [22.8, 23.2],\, v \in [2.9, 3.1]\}$ is strictly contracted into disjoint sub-rectangles by the invertible maps $K_{959}, K_{989}$ (eigenvalues $|\lambda_2|, |\lambda_3| \le 0.076$), so $w_{ti} \in [w_{\min}, W_{\max}] \subset [0.19, 340]$ and every 2-step transition has uniform spectral gap $\gamma_0 \ge 0.90$.

1. **$O(1)$ clean-date reduction via Truncated Concave Energy.** By Corollary 3 of [TRUNCATED_ENERGY_AND_SUBEXPANDER.md](TRUNCATED_ENERGY_AND_SUBEXPANDER.md) (with fixed $s = 1612$ and $\gamma_0 \ge 0.90$), at most $C_0 = O(1)$ dates in the entire band $[0, N]$ can have $\min_i \tilde{x}_{ti} \le \frac{1}{4}\bar{x}_0$. For $H$ sufficiently large, $\frac{1}{4} w_{\min} \bar{x}_0 > \log 13$, so outside $C_0 = O(1)$ dates every date $a_t$ is coprime to $3$ (and odd-square by the schedule exponents $(2,2,1608)$ and $(4,4,12)$). Deleting these $O(1)$ dates leaves a contiguous clean subinterval $I$ of length $|I| \ge N / (C_0 + 1)$ on which every prime satisfies $p_{ti} > e^{c_0 H}$ and every date is an odd square coprime to $3$.

2. **Two-prime exceptional loci at both $Q$- and $R$-dates.** On every interior $Q$-date $2t \in I$ and following $R$-date $2t+1 \in I$, the real weights satisfy
   - At $Q$-date $2t$ ($p_1^2 p_2^2 p_3^{1608}$): $2 \log p_1 + 2 \log p_2 \ge \frac{139}{176} L_{2t} > 0.78 L_{2t}$ (for $H$ large), so $c_2(h_1 + h_2) = 2(h_1 + h_2) > 1.56 L_{2t} > L_{2t+1}$.
   - At $R$-date $2t+1$ ($q_1^4 q_2^4 q_3^{12}$): $4 \log q_1 + 4 \log q_2 \ge \frac{138}{176} L_{2t+1} > 0.78 L_{2t+1}$, so $c_4(h'_1 + h'_2) = \frac{3}{2}(h'_1 + h'_2) > 1.17 L_{2t+1} > L_{2t+2}$.

   Applying [cp244/EXPANSION.md](../cp244/EXPANSION.md) with $k = 2, \eta = 1/20$ to both pairs forces $P_{2, 1/20}(p_1^3, p_2^3) = 0$ and $P_{2, 1/20}(q_1^5, q_2^5) = 0$ at every interior pair $(2t, 2t+1) \in I$. By `EXPANSION.md` §3 Bullet 2, there exist fixed finite sets $\mathcal{S}_Q, \mathcal{S}_R \subset \mathbb{Q}_{>0}$ and a constant $C_1$ such that
   $$\frac{\log p_{2t, 1}}{\log p_{2t, 2}} \in \mathcal{S}_Q + O\!\left(\frac{1}{H}\right), \qquad \frac{\log q_{2t+1, 1}}{\log q_{2t+1, 2}} \in \mathcal{S}_R + O\!\left(\frac{1}{H}\right). \tag{1}$$
   *(Remark: computation in [verify_cp248.py](../../experiments/cp248/verify_cp248.py) shows the single ratio $\log q_1 / \log q_2$ has an overlap at depth $3$ on the Cantor set, so using both consecutive ratios is essential.)*

3. **Exact global Cramer inversion to $(u, v) \in \mathcal{R}_{\mathrm{box}}$.** Parametrize the normalized $R$-vector $r = 176\, x_{2t+1} / L_{2t+1} = (u, 44 - 3v - u, v) + O(e^{-c_0 H})$ and $q = D_Q^{-1} A r = (\frac{1}{2}(44 + 2v + u), \frac{1}{2}(88 + v - u), \dots)$. Setting $c_1 = r_1 / r_2$ and $c_2 = q_1 / q_2$ yields the exact linear system in $(u, v)$:
   $$(1 + c_1) u + 3 c_1 v = 44 c_1, \qquad \frac{1 + c_2}{2}\, u + \left(1 - \frac{c_2}{2}\right) v = 22(2 c_2 - 1),$$
   whose exact determinant is
   $$\det(c_1, c_2) \;=\; -2 c_1 c_2 - \frac{c_1 + c_2}{2} + 1.$$
   On the image of $\mathcal{R}_{\mathrm{box}}$, $c_1 \in [1.80, 2.00]$ and $c_2 \in [1.05, 1.10]$ (verified in [RESULT.json](../../experiments/cp248/RESULT.json)), so $|\det(c_1, c_2)| \ge 4.205 > 0$ uniformly! Hence $(c_1, c_2) \mapsto (u, v)$ is a uniform bi-Lipschitz global bijection on $\mathcal{R}_{\mathrm{box}}$. By (1), every interior date $2t + 1 \in I$ has normalized $R$-vector $(u_t, v_t)$ within $O(1 / H)$ of a fixed finite set $\mathcal{Z} \subset \mathcal{R}_{\mathrm{box}}$ of size $M_* := |\mathcal{S}_Q| \cdot |\mathcal{S}_R| = O(1)$.

4. **Cylinder separation, finite Morse–Hedlund, and prime repulsion.** Since $K_{959}(\mathcal{R}_{\mathrm{box}})$ and $K_{989}(\mathcal{R}_{\mathrm{box}})$ are disjoint compact sets separated by a fixed gap $\delta_0 > 0$ and the inverses $K_a^{-1}$ have bounded Lipschitz norm $\Lambda \le 30$, any two distinct binary words of length $k_1$ have cylinders in $\mathcal{R}_{\mathrm{box}}$ separated by at least $\delta_0 \Lambda^{-k_1}$. Choose $k_1 := \lfloor \frac{1}{2\log \Lambda} \log H \rfloor$; for large $H$, $\delta_0 \Lambda^{-k_1} \gg 1/H$, so every $O(1/H)$-ball around a point of $\mathcal{Z}$ meets at most one length-$k_1$ cylinder. Thus the switching word $W$ on the interior of $I$ has at most $M_*$ distinct factors of length $k_1$. For $H$ large enough that $k_1 > M_*$, finite Morse–Hedlund applies: since $1 \le p_W(1) \le p_W(2) \le \dots \le p_W(k_1) \le M_* < k_1$, some $\ell < k_1$ satisfies $p_W(\ell + 1) = p_W(\ell) \le M_*$, forcing every length-$\ell$ factor occurring before the last position to have a unique right extension, and hence forcing $W$ after at most $M_*$ initial steps to be strictly periodic with period $d \le M_*$.
   A periodic switching word of period $d \le M_*$ admits fixed positive integer weights of total $S(d) \le S_{\max}(M_*) = O(1)$ with connected blocks of length $2$. Applying [cp246/PRIME_REPULSION.md](../cp246/PRIME_REPULSION.md) Theorem 1 yields $|I| \ll_{M_*} 1 + H$, hence $N \ll H$ across the dyadic band and $N \ll 1 + \log a_N$ globally. $\blacksquare$
