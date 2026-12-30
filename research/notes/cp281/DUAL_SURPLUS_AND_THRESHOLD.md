# Cp281. Uniform-temperature dual surplus localization and the exact phase-transition span $\beta^* = 96/59$ on clean $\{2,4\}$ chains

Unconditional solo solver paper results (Phase 2, Route 1; independent audit pending). This note extends [cp276 RECIPROCAL.md](../cp276_draft/RECIPROCAL.md) and [cp270 DISPERSION.md](../cp270/DISPERSION.md) in two directions:

1. **Span-free, width-free Uniform-in-$\alpha$ Dual Surplus & Reciprocal Localization (Theorem 1).** We prove that the near-equality arithmetic obstruction of `cp276` holds **uniformly across all inverse temperatures $\alpha \ge 1$** with absolute constants on **both** the reciprocal measure $Z_i(\alpha) = \sum h^{-\alpha}$ and the **dual positive-moment measure** $W_i(\alpha) = \sum h^{+\alpha}$. This yields an unconditional span-free, width-free residence bound $m \ll 1 + M_m + \sum_{i<m} C_i^+$ charging only **surplus** rows ($c_h > 8$, with zero $-\eta$ loss in the Jensen bound), proves $m \ll 1 + M_m$ for all surplus-free clean $\{2,4\}$ chains at arbitrary prime span and arbitrary width, and establishes quantitative exponential localization of deficits to $h_{\min}(i)$ and surpluses to $h_{\max}(i)$ on any slow clean $\{2,4\}$ chain.
2. **Exact Phase Transition at $\beta^* = 96/59 \approx 1.627119$ for Clean $\{2,4\}$ Intervals (Theorems 2 and 3).** Combining an iterated count-8 double-chain analysis and a unified 5-factor quartic budget $\widetilde E_i = 2 f_{i+1} + h_{i+1} - z_i$ with `cp276 RECIPROCAL` (1), we prove unconditional linear residence $N \ll_\beta 1 + \log a_N$ for **all** fixed $\beta < 96/59$ and $P \ge P_0(\beta)$ (improving `cp276`'s $29/18 \approx 1.611111$, with an absolute implied constant for all $\beta < 13/8 = 1.625$). Conversely, right at **$\beta^* = 96/59$** (well below `cp270/CONTROL`'s $5/3$), we construct an explicit 56-high / 84-low **simple (0/1) bipartite stationary clean $\{2,4\}$ symbolic control** obeying all leading-log row balances, full columns, mod-3/4/5 congruences (on the 1x graph with no cloning), per-vertex `Q1` rising capacity, and both-endpoint near-double capacity — alongside a compact 24-high / 36-low simple-bipartite control at $\beta = 23/14 \approx 1.642857$. Both controls are blocked as exact prime realizations in $O(\log P)$ returns by the canonical backward DP ceiling of [cp274 Theorem 2](../cp274/TEMPLATE_FREE_MECHANISMS.md), pinpointing that further progress past $\beta^* = 96/59$ must use positive Euler gains or higher arithmetic rather than zero-gain leading-log/mod-5/capacity bounds.

All exact rational checks, explicit simple bipartite graphs, and canonical DP tests are verified in [verify_cp281.py](../../experiments/cp281/verify_cp281.py) ([RESULT.json](../../experiments/cp281/RESULT.json)).

---

## 1. Statements

Adopt the clean $\{2,4\}$ two-step chain setup of [cp276 RECIPROCAL.md](../cp276_draft/RECIPROCAL.md) §1: high sets $H_0, H_1, \dots, H_m$ of primes $> 5$ with full exponent $4$ ($h \equiv 1 \pmod 3$, $h \not\equiv 1 \pmod 5$, hence $h \ge 7$ always), intervening low sets of primes $> 5$ with full exponent $2$ ($q \equiv 2 \pmod 3$, $q \equiv 1 \pmod 5$), full receiving columns, $G(h) = 1 + \dots + h^4$, $F(q) = 1 + q + q^2$, $n_q = \Omega(F(q))$, two-step endpoint list length $c_h = \sum_q v_q(G(h)) n_q$, $B_i = |H_i|$, $M_i = \sum_{h \in H_i} \log h$, and $\eta_i = 8(M_{i+1} - M_i) > 0$.

For any real exponent $\alpha \ge 1$, define at each position $i \in \{0, \dots, m\}$:
\[
   Z_i(\alpha) := \sum_{h \in H_i} h^{-\alpha}, \qquad
   D_i(\alpha) := \frac{1}{Z_i(\alpha)} \sum_{\substack{h \in H_i \\ c_h < 8}} h^{-\alpha}, \qquad
   C_i(\alpha) := \frac{1}{Z_i(\alpha)} \sum_{\substack{h \in H_i \\ c_h < 8}} h^{-\alpha} \log h,
\]
and the **dual surplus functionals**
\[
   W_i(\alpha) := \sum_{h \in H_i} h^{\alpha}, \qquad
   U_i(\alpha) := \frac{1}{W_i(\alpha)} \sum_{\substack{h \in H_i \\ c_h > 8}} h^{\alpha}, \qquad
   C_i^+(\alpha) := \frac{1}{W_i(\alpha)} \sum_{\substack{h \in H_i \\ c_h > 8}} \left(1 - \frac{8}{c_h}\right) h^{\alpha} \log h.
\]

**Theorem 1 (Uniform-in-$\alpha$ Dual Surplus and Reciprocal Localization).**
There exist **absolute** constants $\epsilon, \gamma, a, b > 0$ (independent of $\alpha \ge 1$, prime span, width, and seed) such that on every clean $\{2,4\}$ step $H_i \to H_{i+1}$ and for **every** $\alpha \ge 1$:
1. *(Uniform near-equality growth.)*
   \[
      \alpha \eta_i \le \epsilon \text{ and } D_i(\alpha) \le \epsilon \;\Longrightarrow\; Z_{i+1}(\alpha) \ge (1 + \gamma) Z_i(\alpha), \tag{1a}
   \]
   \[
      \alpha \eta_i \le \epsilon \text{ and } U_i(\alpha) \le \epsilon \;\Longrightarrow\; W_{i+1}(\alpha) \ge (1 + \gamma) W_i(\alpha). \tag{1b}
   \]
2. *(Global step-by-step lower bounds.)* On every step, without restriction on $\eta_i$, $D_i(\alpha)$, or $U_i(\alpha)$,
   \[
      \log \frac{Z_{i+1}(\alpha)}{Z_i(\alpha)} \ge a - b \alpha \bigl(\eta_i + C_i(\alpha)\bigr), \qquad
      \log \frac{W_{i+1}(\alpha)}{W_i(\alpha)} \ge a - b \alpha \bigl(\eta_i + C_i^+(\alpha)\bigr). \tag{2}
   \]
3. *(Telescoping residence bounds.)* Writing $h_{\min}(i) = \min H_i$ and $h_{\max}(i) = \max H_i$, for every $\alpha \ge 1$,
   \[
      m \;\ll\; \log(2 + B_m) + \alpha \left( \log h_{\min}(0) + (M_m - M_0) + \sum_{i < m} C_i(\alpha) \right), \tag{3a}
   \]
   \[
      m \;\ll\; \log(2 + B_m) + \alpha \left( \log \frac{h_{\max}(m)}{h_{\max}(0)} + (M_m - M_0) + \sum_{i < m} C_i^+(\alpha) \right), \tag{3b}
   \]
   with absolute implied constants.

**Corollary 1A (Surplus-free chains at arbitrary span and width).** Setting $\alpha = 1$ in (3b), every clean $\{2,4\}$ chain satisfies $m \ll 1 + M_m + \sum_{i<m} C_i^+(1)$. In particular, any clean $\{2,4\}$ chain with **no surpluses** ($c_h \le 8$ everywhere) obeys $m \ll 1 + M_m$ with an absolute implied constant, at arbitrary prime span and arbitrary width.

**Corollary 1B (Exponential bottom-deficit and top-surplus localization).** On a clean $\{2,4\}$ chain of length $m$ with widths $B_i \le B$ and maximum prime $\le Q$:
- If at every step $i < m$, every deficit prime ($c_h < 8$) satisfies $\log h \ge \log h_{\min}(i) + \Delta$ for some $\Delta > 0$, then choosing $\alpha = \max\!\bigl(1,\ \frac{2}{\Delta} \log(C_0 B (\log Q) / \Delta)\bigr)$ absorbs $\sum b\alpha C_i(\alpha) \le \frac{a}{2} m$ and yields
  \[
     m \;\ll\; \log(2 + B) + \left(1 + \frac{\log(2 + B(\log Q)/\Delta)}{\Delta}\right) \bigl(\log h_{\min}(0) + M_m - M_0\bigr). \tag{4a}
  \]
- Symmetrically, if at every step $i < m$, every surplus prime ($c_h > 8$) satisfies $\log h \le \log h_{\max}(i) - \Delta$, then
  \[
     m \;\ll\; \log(2 + B) + \left(1 + \frac{\log(2 + B(\log Q)/\Delta)}{\Delta}\right) \left(\log \frac{h_{\max}(m)}{h_{\max}(0)} + M_m - M_0\right). \tag{4b}
  \]
In particular, any slow clean $\{2,4\}$ chain ($m \gg M_m \log M_m$) must simultaneously sustain persistent deficits within multiplicative factor $e^{O(\log M_m)}$ of $h_{\min}(i)$ **and** persistent surpluses within factor $e^{O(\log M_m)}$ of $h_{\max}(i)$.

**Theorem 2 (Sharp exponential residence up to $\beta < 96/59$).** Fix any $\beta \in (8/5, 96/59)$ (where $96/59 \approx 1.6271186$). There exists $P_0(\beta)$ such that any actual interval $a_0, \dots, a_N$ with all exponents in $\{2,4\}$ and all primes in $[P, P^\beta]$ for $P \ge P_0(\beta)$ satisfies
\[
   N \;\ll_\beta\; 1 + \log a_N. \tag{5}
\]
Moreover, for every fixed $\beta < 13/8 = 1.625$ and $P \ge P_0(\beta)$, the implied constant in (5) is **absolute** (independent of $\beta$, $P$, width, and seed).

**Theorem 3 (Tightness of $\beta^* = 96/59$: explicit stationary symbolic controls).**
1. Right at $\beta^* = 96/59$, there exists an explicit 56-high / 84-low **simple (0/1) bipartite stationary symbolic clean $\{2,4\}$ control** on the four high weights $\{59, 61, 64, 72\}$ (in units of $(\log P)/59$, low weights in $[60, 96]$) with persistent deficit fraction $2/7$ ($16$ count-7 rows, $24$ count-8 rows, $16$ count-9 rows), satisfying exact leading-log row conservation, full columns, mod-3, mod-4 (directly on the 1x graph), and mod-5 packet congruences, per-vertex `Q1` rising capacity, and both-endpoint near-double capacity.
2. At $\beta = 23/14 \approx 1.642857 < 5/3$, there exists a compact 24-high / 36-low simple (0/1) bipartite stationary symbolic control on the three high weights $\{14, 15, 17\}$ (deficit fraction $1/3$) satisfying all the same constraints on the 1x graph.
3. Both controls are **symbolic leading-log barriers** (no prime realization is claimed); exact prime realization of either role table is excluded in $O(\log P)$ returns by the canonical backward DP ceiling of `cp274` Theorem 2.

---

## 2. Proof of Theorem 1 (Uniform-in-$\alpha$ Dual Surplus & Reciprocal Localization)

Suppress the index $i$ and write primes for $H_{i+1}$. Every receiving prime $r \in H'$ appears $8$ times across the two-step lists, and $\sum_{r \text{ in } h} \log r = 8 \log h + \eta_h$ with $\eta_h > 0$ and $\sum_h \eta_h = \eta = 8(M' - M)$. Put $d_{hr} := \log(h/r)$, so $\sum_{r \text{ in } h} d_{hr} = -\eta_h$ whenever $c_h = 8$.

### 2.1. Exact identities and AM-GM / Jensen bounds for all $\alpha \ge 1$

Define for every $h \in H$:
\[
   J_h^{(-\alpha)} := \frac{1}{8} \sum_{r \text{ in } h} \left(\frac{h}{r}\right)^\alpha, \qquad
   \widetilde J_h^{(\alpha)} := \frac{1}{8} \sum_{r \text{ in } h} \left(\frac{r}{h}\right)^\alpha.
\]
Then $Z'(\alpha)/Z(\alpha) = \sum_h (h^{-\alpha}/Z(\alpha)) J_h^{(-\alpha)}$ and $W'(\alpha)/W(\alpha) = \sum_h (h^\alpha / W(\alpha)) \widetilde J_h^{(\alpha)}$ are exact. By AM-GM on the $c_h$ positive summands:
\[
   J_h^{(-\alpha)} \ge \frac{c_h}{8} \exp\!\left(\alpha\left(1 - \frac{8}{c_h}\right)\log h - \frac{\alpha \eta_h}{c_h}\right), \qquad
   \widetilde J_h^{(\alpha)} \ge \frac{c_h}{8} \exp\!\left(\alpha\left(\frac{8}{c_h} - 1\right)\log h + \frac{\alpha \eta_h}{c_h}\right). \tag{6}
\]
Now check the per-row log lower bounds for **every $\alpha \ge 1$** and every clean high prime $h \ge 7$:
- **Reciprocal side $J_h^{(-\alpha)}$:** For $c_h \ge 8$, $\log J_h^{(-\alpha)} \ge -\alpha \eta_h / 8$. For $1 \le c_h \le 7$, $\log J_h^{(-\alpha)} \ge -\log 8 - 7\alpha \log h - \alpha \eta_h$. By Jensen's inequality (and $\sum_h (h^{-\alpha}/Z(\alpha))\eta_h \le \eta$),
  \[
     \log \frac{Z'(\alpha)}{Z(\alpha)} \;\ge\; -\alpha \eta - (\log 8) D(\alpha) - 7\alpha C(\alpha). \tag{7a}
  \]
- **Dual surplus side $\widetilde J_h^{(\alpha)}$:** For $c_h = 8$, $\widetilde J_h^{(\alpha)} \ge e^{\alpha \eta_h/8} > 1$, so $\log \widetilde J_h^{(\alpha)} > 0$. For $1 \le c_h \le 7$, since $h \ge 7$ and $\alpha \ge 1$,
  \[
     \widetilde J_h^{(\alpha)} \;\ge\; \frac{c_h}{8} \cdot 7^{8/c_h - 1} \;\ge\; \frac{7}{8} \cdot 7^{1/7} \;>\; 1.155 \;>\; 1,
  \]
  so $\log \widetilde J_h^{(\alpha)} > 0$ (**zero loss**, not even $-\alpha\eta_h$!). For $c_h \ge 9$, $\frac{c_h}{8} > 1$ and $\frac{\alpha\eta_h}{c_h} > 0$, so $\log \widetilde J_h^{(\alpha)} > -\alpha(1 - 8/c_h)\log h$. By Jensen's inequality,
  \[
     \log \frac{W'(\alpha)}{W(\alpha)} \;\ge\; -\alpha C^+(\alpha). \tag{7b}
  \]

### 2.2. Uniform-in-$\alpha$ near-equality contraction (proof of (1a) and (1b))

We give the proof for **both** signs $\sigma \in \{-1, +1\}$ simultaneously (writing $M_\sigma := \sum_h h^{\sigma \alpha}$, so $M_{-1} = Z(\alpha)$ and $M_{+1} = W(\alpha)$, and writing $J_h^\sigma := \frac{1}{8} \sum_{r \text{ in } h} (r/h)^{\sigma \alpha}$).

Suppose (1a) (if $\sigma = -1$) or (1b) (if $\sigma = +1$) fails for every choice of absolute $\epsilon, \gamma > 0$. Then there exists a sequence of clean two-step transitions with exponents $\alpha_n \ge 1$ such that
\[
   \alpha_n \eta_n \to 0, \qquad E_n \to 0, \qquad \frac{M'_\sigma}{M_\sigma} \le 1 + o(1),
\]
where $E_n := D_n(\alpha_n)$ when $\sigma = -1$ and $E_n := U_n(\alpha_n)$ when $\sigma = +1$.

1. **Uniform prime growth.** Since $\alpha_n \ge 1$ and $\alpha_n \eta_n \to 0$, we have $\eta_n \to 0$, forcing $\min h \to \infty$ and $\min q \to \infty$ uniformly (as $\eta_h > 1/h$ and $g_2(q) > 1/q$).
2. **Concentration on $c_h = 8$ in both source and endpoint measures.** Split $M_\sigma = S_{<8} + S_8 + S_{>8}$ and $M'_\sigma = T_{<8} + T_8 + T_{>8}$ where $T_* = \sum_{c_h \in *} h^{\sigma \alpha_n} J_h^\sigma$.
   - When $\sigma = -1$: $S_{<8} = E_n M_{-1} = o(M_{-1})$; on $c_h = 8$, $J_h^{-1} \ge 1 - \alpha_n \eta_n / 8 = 1 - o(1)$; on $c_h \ge 9$, $J_h^{-1} \ge \frac{9}{8} h^{\alpha_n/9} e^{-\alpha_n \eta_n/9} \ge (\frac{9}{8} - o(1))$. Thus $(1 + o(1)) M_{-1} \ge M'_{-1} \ge (1 - o(1))(M_{-1} - S_{<8}) + (\frac{1}{8} - o(1)) S_{>8}$, forcing $S_{>8} = o(M_{-1})$, hence $S_8 = (1 - o(1))M_{-1}$, hence $T_8 \ge (1 - o(1)) M_{-1}$, and therefore $T_{<8} + T_{>8} = M'_{-1} - T_8 = o(M_{-1})$.
   - When $\sigma = +1$: $S_{>8} = E_n M_{+1} = o(M_{+1})$; on $c_h = 8$, $J_h^{+1} \ge 1$; on $c_h \le 7$, $J_h^{+1} \ge 1.155$. Thus $(1 + o(1)) M_{+1} \ge M'_{+1} \ge (1 - o(1)) M_{+1} + 0.155 S_{<8} + T_{>8}$, forcing $S_{<8} = o(M_{+1})$, hence $S_8 = (1 - o(1)) M_{+1}$, hence $T_8 \ge S_8 = (1 - o(1)) M_{+1}$, and therefore $T_{<8} + T_{>8} = M'_{+1} - T_8 = o(M_{+1})$.
   In both cases, all non-eight rows carry $o(M_\sigma)$ mass in **both** source and endpoint measures.
3. **Uniform contraction in the rescaled variable $u_{hr} := -\sigma \alpha_n \log(h/r) = \sigma \alpha_n \log(r/h)$.**
   On every row with $c_h = 8$, $\sum_{r \text{ in } h} u_{hr} = \sigma \alpha_n \eta_h$, and with $\phi(u) := e^u - 1 - u \ge 0$,
   \[
      J_h^\sigma = 1 + \frac{\sigma \alpha_n \eta_h}{8} + R_h, \qquad R_h := \frac{1}{8} \sum_{r \text{ in } h} \phi(u_{hr}) \ge 0.
   \]
   Since $T_8 \le (1 + o(1)) M_\sigma$, $S_8 = (1 - o(1)) M_\sigma$, and $\alpha_n \eta_n \to 0$, we obtain
   \[
      \frac{1}{M_\sigma} \sum_{c_h = 8} h^{\sigma \alpha_n} R_h \longrightarrow 0.
   \]
   For any fixed tolerance $\delta_0 > 0$, let $E(\delta_0) := \{h : c_h = 8,\ \max_{r \text{ in } h} |u_{hr}| > \delta_0\}$ and $c(\delta_0) := \min(\phi(\delta_0), \phi(-\delta_0)) > 0$. Then
   \[
      \sum_{h \in E(\delta_0)} h^{\sigma \alpha_n} \le \frac{8}{c(\delta_0)} \sum_{c_h = 8} h^{\sigma \alpha_n} R_h = o_{\delta_0}(M_\sigma),
   \]
   and since $J_h^\sigma \le (1 + \alpha_n \eta_n) + R_h$ (using $0 < \eta_h \le \eta_n$),
   \[
      \sum_{h \in E(\delta_0)} h^{\sigma \alpha_n} J_h^\sigma \le (1 + o(1)) \sum_{h \in E(\delta_0)} h^{\sigma \alpha_n} + \sum_{c_h = 8} h^{\sigma \alpha_n} R_h = o_{\delta_0}(M_\sigma).
   \]
   Choosing $\delta_0 \to 0$ slowly enough along the sequence, call the remaining $c_h = 8$ rows **regular**. On every regular row, $|u_{hr}| \le \delta_0 = o(1)$ uniformly! This simultaneously yields **both**:
   - **Measure equivalence:** $r^{\sigma \alpha_n} / h^{\sigma \alpha_n} = e^{u_{hr}} = 1 + o(1)$ uniformly (with **zero** $\alpha_n$-dependence!), AND
   - **Prime-ratio equivalence:** because $\alpha_n \ge 1$, $|\log(r/h)| = |u_{hr}|/\alpha_n \le \delta_0 = o(1)$, so $r/h = 1 + o(1)$ uniformly!
4. **Good low primes, retained regular rows, and §3 arithmetic obstruction.**
   Declare a low prime $q$ **good** iff both incoming copies come from regular rows. Every nongood $q$ has at least one discarded incoming copy whose endpoint list equals its other copy, so all endpoint occurrences of nongood $q$ cost $o(M_\sigma)$. Removing every regular row touching a nongood $q$ costs $o(M_\sigma)$ in both measures because $r^{\sigma \alpha_n} = (1 + o(1)) h^{\sigma \alpha_n}$ uniformly on regular rows. Call the remaining regular rows **retained** (total source mass $(1 - o(1))M_\sigma$).

   Now apply [cp276 RECIPROCAL.md](../cp276_draft/RECIPROCAL.md) §3 verbatim:
   - The proofs that $n_q \le 3$ for every good $q$ (`cp243` powers test, ruling out repeated suppliers by $G(h) \equiv 2 \pmod 3$) and that at most one good small low row ($n_q \in \{1, 2\}$) can hit any given target $r$ use **only** $r/h = 1 + o(1)$ and $\min h, \min q \to \infty$ (independent of $\alpha_n$ and $\sigma$).
   - Every retained row has $s_h \ge 2$ with equality uniquely at $(2, 3, 3)$. Because $r^{\sigma \alpha_n} = (1 + o(1)) h^{\sigma \alpha_n}$ uniformly on retained rows,
     \[
        (1 - o(1)) \sum_{h \text{ ret}} s_h h^{\sigma \alpha_n} \le 2 \sum_{r \text{ hit by good small}} r^{\sigma \alpha_n} \le 2 M'_\sigma = (2 + o(1)) M_\sigma.
     \]
   - This concentrates $(1 - o(1))M_\sigma$ on $(2, 3, 3)$, drives singleton and residue-$3$ target mass to $o(M_\sigma)$, pairs residues $2$ and $4$ on good doubles to mass $(\frac{1}{2} + o(1)) M_\sigma$ each (since $(r_2/r_4)^{\sigma \alpha_n} = e^{u_{h, r_2} - u_{h, r_4}} = 1 + o(1)$), and bounds good-triple supply to residue $4$ by $(8 + o(1)) M'_{\sigma, 3} = o(M_\sigma)$ (since every triple supplying residue $4$ also supplies residue $3$, and its three endpoints share $r_a^{\sigma \alpha_n}/r_b^{\sigma \alpha_n} = 1 + o(1)$). Good doubles supply at most $M'_{\sigma, 4} = (\frac{1}{2} + o(1)) M_\sigma$ of the $4 M'_{\sigma, 4} = (2 + o(1)) M_\sigma$ target copies at residue $4$, yielding $2 \le \frac{1}{2}$, contradiction. This proves (1a) and (1b).

### 2.3. Proof of (2), (3a)–(3b), and Corollaries 1A–1B

For $c_h \ge 9$ we have $1 - 8/c_h \ge 1/9$ and $h \ge 7$, so $U_i(\alpha) \le \frac{9}{\log 7} C_i^+(\alpha) \le \frac{9}{\log 7} \alpha C_i^+(\alpha)$; similarly $D_i(\alpha) \le \frac{1}{\log 7} C_i(\alpha) \le \frac{1}{\log 7} \alpha C_i(\alpha)$. Put $c_0 := \min(\epsilon, \frac{\log 7}{9}\epsilon) > 0$ and $a := \log(1 + \gamma) > 0$.
- Whenever $\alpha(\eta_i + C_i(\alpha)) \le c_0$, we have $\alpha \eta_i \le \epsilon$ and $D_i(\alpha) \le \epsilon$, so (1a) gives $\log(Z_{i+1}(\alpha)/Z_i(\alpha)) \ge a$. Otherwise $\alpha(\eta_i + C_i(\alpha)) > c_0$, while (7a) gives $\log(Z_{i+1}(\alpha)/Z_i(\alpha)) \ge -(7 + \frac{\log 8}{\log 7})\alpha(\eta_i + C_i(\alpha)) > -9 \alpha(\eta_i + C_i(\alpha))$. Setting $b := 9 + a/c_0$ proves the first inequality of (2).
- Identically, whenever $\alpha(\eta_i + C_i^+(\alpha)) \le c_0$, (1b) gives $\log(W_{i+1}(\alpha)/W_i(\alpha)) \ge a$; otherwise (7b) gives $\ge -\alpha C_i^+(\alpha)$, so the same $a, b$ prove the second inequality of (2).

Telescoping (2) over $0 \le i < m$:
- Using $Z_0(\alpha) \ge h_{\min}(0)^{-\alpha}$, $Z_m(\alpha) \le B_m h_{\min}(m)^{-\alpha} \le B_m$, and $\sum \eta_i = 8(M_m - M_0)$ yields (3a).
- Using $W_0(\alpha) \ge h_{\max}(0)^{\alpha}$ and $W_m(\alpha) \le B_m h_{\max}(m)^{\alpha}$ yields (3b).

For Corollary 1A ($\alpha = 1$), $\log(h_{\max}(m)/h_{\max}(0)) \le M_m$ and $\log(2 + B_m) \ll 1 + M_m$. For Corollary 1B, if every deficit prime satisfies $\log h \ge \log h_{\min}(i) + \Delta$, then
\[
   C_i(\alpha) \le \frac{B (h_{\min}(i) e^\Delta)^{-\alpha} \log Q}{h_{\min}(i)^{-\alpha}} = B (\log Q) e^{-\alpha \Delta}.
\]
Choosing $\alpha := \max\!\bigl(1,\ \frac{2}{\Delta}\log(C_0 B(\log Q)/\Delta)\bigr)$ for a sufficiently large absolute constant $C_0$ ensures $b \alpha C_i(\alpha) \le b \alpha B (\log Q) e^{-\alpha \Delta} \le a/2$ at every step $i < m$ (using $u e^{-u/2} \le 2/e$ for $u = \alpha \Delta$), absorbing the entire $\sum b\alpha C_i(\alpha)$ term into $\frac{a}{2} m$ in (2) and yielding (4a). The proof of (4b) is identical. $\square$

---

## 3. Proof of Theorem 2 (Sharp Exponential Residence for $\beta < 96/59$)

Fix $\beta \in (8/5, 96/59)$, put $\ell := \log P$, and normalize prime logs by $x(p) := (\log p)/\ell \in [1, \beta]$. Let $P \ge P_0(\beta)$ be sufficiently large. Take an interior parity chain of tagged high dates $0, 1, \dots, m$ spanning the interval up to a bounded endpoint loss (as in `cp270` §2 and `cp276` §4, so $N \le 2m + 6$).

### 3.1. Factor counts and the unified 5-factor budget

1. Since $\beta < 2$, every interior low prime $q$ has $P^2 < F(q) \le P^{2\beta} + P^\beta + 1 < P^4$, so $n_q \in \{2, 3\}$.
2. By `cp239 Q1`, at most one double $q < r$ can supply a given larger prime $r$, so the largest high prime $h_{\max}$ at any tagged or receiving high date must be hit by a triple $F(q) = h_1 h_2 h_{\max}$. Thus every high prime $h$ obeys
   \[
      x(h) \le 2\beta - 2 + o(1). \tag{8}
   \]
3. Since $4(2\beta - 2) = 8\beta - 8 < 5.02 < 7$, every quartic packet $G(h)$ has either **$3$** or **$5$** low factors (odd by mod 3, $\ge 3$ by $G(h) > P^4$).
   - If $\Omega(G(h)) = 5$: every triple satisfies $x(q) \ge 3/2 - o(1)$, so a triple together with four factors $\ge P$ would force $4 x(h) \ge 5.5 - o(1) > 8\beta - 8$, impossible. Hence all five low factors of a 5-factor quartic are doubles, giving exact count **$c_h = 10$**. Note also that $x(h) \ge 5/4 - o(1)$ for every 5-factor quartic, whereas for every 3-factor quartic $h^4 < G(h) = q_1 q_2 q_3 \le P^{3\beta}$ gives the **exact** inequality $x(h) < \frac{3}{4}\beta$!
   - If $\Omega(G(h)) = 3$: every double obeys $x(q) \le 2\beta - 2 + o(1)$ by (8), so three doubles would give $4 \le 3(2\beta - 2) + o(1) < 4$ (as $\beta < 5/3$), impossible. Hence $c_h \in \{7, 8, 9\}$.

Thus every tagged high prime has exact count $c_h \in \{7, 8, 9, 10\}$, with $c_h = 10 \iff \Omega(G(h)) = 5$. Partition $H_i = S_7(i) \sqcup S_8(i) \sqcup S_9(i) \sqcup S_{10}(i)$ with cardinalities $z_i, e_i, h_i, f_i$, and write $S_{\ge 9} = S_9 \cup S_{10}$. Full receiving columns give $8(B_{i+1} - B_i) = 2 f_i + h_i - z_i$. Defining
\[
   \widetilde E_i := (2 f_{i+1} + h_{i+1}) - z_i \qquad (0 \le i < m),
\]
exact telescoping yields
\[
   \sum_{i=0}^{m-1} \widetilde E_i = (8 B_m + 2 f_m + h_m) - (8 B_0 + 2 f_0 + h_0) \le 10 B_{\max}. \tag{9}
\]

### 3.2. Universal lower bound $\widetilde E_i \ge \mathbf{1}_{f_{i+1} \ge 1} + c_i / 2$

Call a low double $q$ at date $i + \frac{1}{2}$ **$\ge 9$-rising** if its larger endpoint $r_2 \in S_{\ge 9}(i+1)$, and call a count-8 prime $p \in S_8(i)$ **charged** if its unique double factor $q$ is $\ge 9$-rising; write $c_i$ for the number of charged count-8 primes at date $i$.

First, every $r \in S_7(i+1) \cup S_8(i+1)$ has at least one double ($\le 2\beta - 2 + o(1)$) and two other factors ($\le \beta$), so
\[
   x(r) \le \frac{(2\beta - 2) + 2\beta}{4} + o(1) = \beta - \frac{1}{2} + o(1). \tag{10}
\]
Now take any $p \in S_7(i)$ with doubles $q_1 \le q_2$ and triple $q_3 \le P^\beta$. Since $x(q_1) + x(q_2) > 4 - \beta$, we have $x(q_2) > 2 - \frac{1}{2}\beta > \beta - \frac{1}{2} + o(1)$ (as $\beta < 5/3$), so $q_2$ is always $\ge 9$-rising. Split $S_7(i)$ into $S_7^{(1)}(i)$ ($z_i^{(1)}$ primes where $q_1$ is also $\ge 9$-rising) and $S_7^{(2)}(i)$ ($z_i^{(2)}$ primes where $q_1$ is not $\ge 9$-rising).

For any $p \in S_7^{(2)}(i)$, the larger endpoint of $q_1$ lies in $S_7(i+1) \cup S_8(i+1)$, so (10) gives $x(q_1) \le \beta - \frac{1}{2} + o(1)$, whence
\[
   x(q_2) \ge 4 - \beta - (\beta - \tfrac{1}{2}) - o(1) = \tfrac{9}{2} - 2\beta - o(1).
\]
Using (8) on the larger endpoint $r_2$ of $q_2$, the smaller endpoint $r_1$ of $q_2$ satisfies
\[
   x(r_1) \ge 2 x(q_2) - x(r_2) \ge (9 - 4\beta) - (2\beta - 2) - o(1) = 11 - 6\beta - o(1) > \frac{3}{4}\beta,
\]
where the strict inequality holds because $\beta < 96/59 < 44/27$. Since every 3-factor quartic obeys $x(r) < \frac{3}{4}\beta$, **both endpoints $r_1, r_2$ of $q_2$ must lie in $S_{10}(i+1)$**.

Applying `Q1` rising uniqueness (at most one rising double per target, and at most two incoming high copies per double):
- Counting incoming copies to all $\ge 9$-rising doubles gives
  \[
     2 z_i^{(1)} + z_i^{(2)} + c_i \le 2(h_{i+1} + f_{i+1}). \tag{11}
  \]
- Counting incoming copies to doubles with **both** endpoints in $S_{10}(i+1)$: if $f_{i+1} = 0$, no such double exists and $z_i^{(2)} = 0$; if $f_{i+1} \ge 1$, the smallest prime in $S_{10}(i+1)$ cannot be the larger endpoint of any such double, so at most $f_{i+1} - 1$ such doubles exist, giving
  \[
     z_i^{(2)} \le 2\bigl(f_{i+1} - \mathbf{1}_{f_{i+1} \ge 1}\bigr). \tag{12}
  \]
Adding (11) and (12) and dividing by $2$ yields, at every tagged step $0 \le i < m$,
\[
   \widetilde E_i = (2 f_{i+1} + h_{i+1}) - z_i \;\ge\; \mathbf{1}_{f_{i+1} \ge 1} + \frac{c_i}{2} \;\ge\; 0. \tag{13}
\]

### 3.3. Iterated count-8 double chain and completion of Theorem 2

Set $\Delta(\beta) := 8 - \frac{59}{12}\beta > 0$ (positive precisely for $\beta < 96/59$), and define the fixed window length
\[
   K(\beta) := 1 + \left\lceil \log_4\!\left(\frac{\beta / 12}{\Delta(\beta)}\right) \right\rceil.
\]
We claim that for every tagged step $i$ with $z_i > 0$ and $i + K(\beta) + 1 \le m$,
\[
   \sum_{t=0}^{K(\beta)} \widetilde E_{i+t} \;\ge\; 1. \tag{14}
\]
Indeed, suppose $z_i > 0$:
- **Case A:** $f_{i+s} \ge 1$ for some $s \in \{1, \dots, K(\beta) + 1\}$. Then (13) gives $\widetilde E_{i+s-1} \ge 1$, proving (14).
- **Case B:** $f_{i+1} = f_{i+2} = \dots = f_{i + K(\beta) + 1} = 0$. Then every high prime at dates $i+1, \dots, i + K(\beta) + 1$ is a 3-factor quartic, so $x(r) < \frac{3}{4}\beta$ **exactly** on all those dates, and every double at dates $i + \frac{1}{2}, \dots, i + K(\beta) + \frac{1}{2}$ obeys $x(q) < \frac{3}{4}\beta$ **exactly**. Consequently:
  - Every marked double $q$ of a count-7 prime $p \in S_7(i)$ obeys $x(q) > 4 - \frac{3}{4}\beta - \beta = 4 - \frac{7}{4}\beta$, and both of its endpoints $r_1, r_2 \in H_{i+1}$ obey
    \[
       x(r_1) > 2 x(q) - \frac{3}{4}\beta > 8 - \frac{17}{4}\beta = \frac{2}{3}\beta + \Delta(\beta).
    \]
  - At every date $j \in \{i+1, \dots, i + K(\beta)\}$, every count-7 prime obeys $x(p) < \frac{5}{8}\beta < \frac{2}{3}\beta$ (and every count-8 prime obeys $x(p) < \frac{11}{16}\beta$).
  - **Subcase B1:** Every marked double at date $i + \frac{1}{2}$ has smaller endpoint $r_1 \in S_9(i+1)$. Since $z_i \ge 1$, there are at least $z_i$ distinct marked doubles, all with both endpoints in $S_9(i+1)$; the smallest prime of $S_9(i+1)$ cannot be a larger endpoint of any marked double, so $z_i \le h_{i+1} - 1$ and $\widetilde E_i = h_{i+1} - z_i \ge 1$.
  - **Subcase B2:** Some marked double has smaller endpoint $r^{(0)} \in H_{i+1} \setminus S_9(i+1)$. Follow the unique double's larger endpoint recursively: while $r^{(t)} \notin S_9(i + 1 + t)$, since $x(r^{(t)}) > \frac{2}{3}\beta > \frac{5}{8}\beta$ and $f_{i+1+t} = 0$, we must have $r^{(t)} \in S_8(i + 1 + t)$. Its unique double $q^{(t)}$ and larger endpoint $r^{(t+1)} \in H_{i+2+t}$ satisfy
    \[
       x(r^{(t+1)}) > x(q^{(t)}) > 4 x(r^{(t)}) - 2\beta \;\Longrightarrow\; x(r^{(t+1)}) - \frac{2}{3}\beta > 4\left(x(r^{(t)}) - \frac{2}{3}\beta\right).
    \]
    By induction, $x(r^{(t)}) > \frac{2}{3}\beta + 4^t \Delta(\beta)$ until hitting $S_9$. Because $x(r^{(t)}) < \frac{3}{4}\beta = \frac{2}{3}\beta + \frac{1}{12}\beta$ on the entire window and $4^{K(\beta)} \Delta(\beta) \ge \frac{1}{12}\beta$, there is a first $T \in \{1, \dots, K(\beta)\}$ with $r^{(T)} \in S_9(i + 1 + T)$. Then $r^{(T-1)} \in S_8(i + T)$ is a **charged** count-8 prime at date $i + T$, so $c_{i+T} \ge 1$, and (13) forces the integer $\widetilde E_{i+T} \ge 1/2$, hence $\widetilde E_{i+T} \ge 1$.

This proves (14). Summing (14) over all $i < m - K(\beta)$ with $z_i > 0$ and applying (9) yields
\[
   \#\{0 \le i < m : z_i > 0\} \;\le\; K(\beta) + (K(\beta) + 1) \sum_{j=0}^{m-1} \widetilde E_j \;\le\; K(\beta) + 10(K(\beta) + 1) B_{\max}.
\]
Substituting into [cp276 RECIPROCAL.md](../cp276_draft/RECIPROCAL.md) (1) (where each deficit step has $C_i \le \beta \log P$, non-deficit steps have $C_i = 0$, and $4 B_{\max} \log P \le \log a_N$ with $B_{\max} \ge 1$) yields $N \ll_\beta 1 + \log a_N$, proving (5).

Finally, when $\beta < 13/8 = 1.625$: (8) gives $4(2\beta - 2) < 5$, so $f_j = 0$ identically; furthermore, at $t = 0$, $4(8 - \frac{17}{4}\beta) - 2\beta = 32 - 19\beta > \frac{11}{16}\beta$ (as $\beta < 13/8 < 512/315$), so $r^{(1)}$ already exceeds the count-8 ceiling and lies in $S_9(i+2)$. Thus $K(\beta) = 1$ suffices uniformly for all $\beta < 13/8$, giving $\#\{z_i > 0\} \le 1 + 18 B_{\max}$ and an **absolute** implied constant in (5). $\square$

---

## 4. Exact Stationary Symbolic Controls at $\beta^* = 96/59$ and $\beta = 23/14$ (Theorem 3)

The proof of Theorem 2 fails precisely at $\beta^* = 96/59$ because $8 - \frac{17}{4}\beta^* = \frac{2}{3}\beta^*$ locks onto the fixed point $B = \frac{2}{3}\beta$ of the count-8 map $x \mapsto 4x - 2\beta$, allowing a stationary near double $q = B$ to trap the count-8 chain forever without creating a charged count-8 prime.

### 4.1. Exact 56-high / 84-low simple bipartite control at $\beta^* = 96/59$

In units of $(\log P)/59$, the high weights are $\{59, 61, 64, 72\}$ (note $64 = \frac{2}{3}\cdot 96$ and $72 = \frac{3}{4}\cdot 96$) and the low weights lie in $[60, 96]$ (span $96/59 \approx 1.627119$). All low primes have residue $2 \bmod 3$, $1 \bmod 5$, and $1 \bmod 4$; all high primes have residue $1 \bmod 3$.

| High class $(w, \bmod 5, \bmod 4)$ | Count | $c_h$ | Low outputs (weights) |
| --- | ---: | ---: | --- |
| $(59, 2, 1),\ (59, 3, 1),\ (59, 4, 3)$ | $4,\ 11,\ 1$ ($16$ total) | $7$ (deficit) | $(68, 72, 96)$ |
| $(61, 3, 1),\ (61, 4, 3)$ | $8,\ 8$ ($16$ total) | $8$ | $(60, 91, 93)$ |
| $(64, 2, 3),\ (64, 4, 1)$ | $4,\ 4$ ($8$ total) | $8$ (fixed point) | $(64, 96, 96)$ |
| $(72, 2, 3),\ (72, 4, 1)$ | $8,\ 8$ ($16$ total) | $9$ (surplus) | $(96, 96, 96)$ |

| Low role (weight, kind) | Count | High outputs $(w, \bmod 5)$ |
| --- | ---: | --- |
| $L_{60}$ (far double) | $8$ | $(59, 2),\ (61, 4)$ |
| $L_{64}$ (near double) | $4$ | $(64, 2),\ (64, 4)$ |
| $L_{68}$ (far double) | $8$ | $(64, 2),\ (72, 4)$ |
| $L_{72}$ (near double) | $8$ | $(72, 2),\ (72, 4)$ |
| $L_{91a}$ (triple) | $4$ | $(59, 2),\ (59, 2),\ (64, 2)$ |
| $L_{91b}$ (triple) | $4$ | $(59, 3),\ (59, 4),\ (64, 4)$ |
| $L_{93}$ (triple) | $8$ | $(61, 3),\ (61, 4),\ (64, 4)$ |
| $L_{96a}$ (triple) | $24$ | $(59, 3),\ (61, 3),\ (72, 2)$ |
| $L_{96b}$ (triple) | $16$ | $(59, 3),\ (61, 4),\ (72, 4)$ |

All high-to-low rows are distinct-factor triples ($4w = q_1 + q_2 + q_3$) with low in-degrees equal to $2$; all low-to-high rows are distinct-factor doubles/triples ($2q = \sum h_j$) with high in-degrees equal to $4$, mod-$5$ product $\equiv 3$, and mod-$4$ product $\equiv 3$ directly on the 1x graph. On the double capacity bounds: at weight $72$, the $8$ far doubles $L_{68}$ rise 1-to-1 into $(72, 4)$, while the $8$ near doubles $L_{72}$ pair $(72, 2)$ (rising) and $(72, 4)$ (falling) 1-to-1, satisfying both per-vertex `Q1` rising capacity $\le 1$ and both-endpoint near-double capacity $\le 1$ simultaneously.

### 4.2. Compact 24-high / 36-low simple bipartite control at $\beta = 23/14$

In units of $(\log P)/14$, the three high weights are $\{14, 15, 17\}$ ($8$ each; $24$ total, $36$ low primes, span $23/14 \approx 1.642857$):
- High roles: $h = 14$ ($4$ of $(2,3\bmod 4)$, $4$ of $(4,1\bmod 4)$, count $7$) $\to (16, 17, 23)$; $h = 15$ ($2$ of $(2,1\bmod 4)$, $5$ of $(3,1\bmod 4)$, $1$ of $(4,3\bmod 4)$, count $8$) $\to (14, 23, 23)$; $h = 17$ ($4$ of $(2,1\bmod 4)$, $4$ of $(4,3\bmod 4)$, count $9$) $\to (22, 23, 23)$.
- Low roles (all $\equiv 1 \pmod 4$): $L_{14}$ ($4$, near double) $\to (14,2),(14,4)$; $L_{16}$ ($4$, far double) $\to (15,4),(17,2)$; $L_{17}$ ($4$, near double) $\to (17,2),(17,4)$; $L_{22}$ ($4$, triple) $\to (14,2),(15,3),(15,3)$; $L_{23a}$ ($8$, triple) $\to (14,2),(15,2),(17,2)$; $L_{23b}$ ($12$, triple) $\to (14,4),(15,3),(17,4)$.

### 4.3. Computational verification and `cp274` DP obstruction

Running `.\computation\.venv\Scripts\python.exe -B research/experiments/cp281/verify_cp281.py research/experiments/cp281/RESULT.json` (archived in [RESULT.json](../../experiments/cp281/RESULT.json)):
1. Verifies all rational inequalities in Theorem 2 and the uniform-in-$\alpha$ AM-GM lower bounds $\frac{c}{8} 7^{8/c-1} > 1.155$ for $1 \le c \le 7$.
2. Certifies via exact rational linear programming (`flint.fmpq_mat`) and independent integer graph checks both explicit 0/1 simple bipartite realizations (`56/84` at $\beta^* = 96/59$ and `24/36` at $\beta = 23/14$) with mod-3/4/5, `Q1`, and both-endpoint near-double capacity on the 1x graph.
3. Evaluates the canonical backward DP ceiling of [cp274 Theorem 2](../cp274/TEMPLATE_FREE_MECHANISMS.md): the exact role tables are driven below $v < 1$ in $6, 9, 12$ returns on the $96/59$ control and $8, 12, 17$ returns on the $23/14$ control at $\delta_0 = 10^{-4}, 10^{-6}, 10^{-8}$ respectively ($O(\log P)$ returns), confirming that neither symbolic control can be realized as a long exact prime orbit.

**Strategic implication.** Theorem 2 and Theorem 3 completely settle the zero-gain leading-log + mod-5 + `Q1`/near-double capacity phase transition for clean $\{2,4\}$ intervals at $\beta^* = 96/59$. Breaking past $\beta^* = 96/59$ (toward unbounded span and full clean $\{2,4\}$ exponential residence) requires coupling positive Euler gains or higher arithmetic (such as `cp274` Theorems 1–3 and `cp276 TIED`) with changing scales rather than refining zero-gain span bounds.
