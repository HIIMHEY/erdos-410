# Repaired width-3 $Y$-rough barrier, $3$-divisibility isolation, and bounded positive-slope regimes

This note records the Solver outcomes on the three open fronts beyond $\alpha = \frac{99}{100}$ partial-coverage density: (1) formalizing the mod-7/mod-19 obstruction to `cp228`'s barrier and constructing a repaired $Y$-rough width-3 period-2 barrier `(2, 2, 1608) \leftrightarrow (4, 4, 12)` that passes all modular, single-row, pairwise, and `quadSquareRatio` checks; (2) isolating the exact obstruction to removing $3 \mid a_t$ from `HALF_CORE` using `CP231.elevenNotDvdQuad`; and (3) summarizing the state of bounded positive-slope subsequences $L_{T_j}/T_j \to c \in (0, \infty)$. All computations are verified in replay.py (local archive) / RESULT.json (local archive).

---

## 1. Mod-7/mod-19 obstructions and the repaired $Y$-rough width-3 barrier `(2, 2, 1608) \leftrightarrow (4, 4, 12)`

### 1.1 Formally verified mod-7 and mod-19 obstructions (`CP231.mod7Mod19BarrierObstruction`)
In the period-2 width-3 pattern $Q_1^2 Q_2^2 Q_3^{\ell-1} \leftrightarrow R_1^4 R_2^4 R_3^f$ where $U_\ell(Q_3) = R_1 R_2$, $F(Q_1) F(Q_2) = R_1^3 R_2^3 R_3^f$, $U_5(R_1) = S_1 S_2 S_3^{m_1}$, $U_5(R_2) = S_1 S_3^{m_2}$, and $U_{f+1}(R_3) = S_2 S_3^{m_3}$ ($m_3 \ge 1$):
* **$3$-freeness forces $3 \mid f$:** Since $R_1, R_2, R_3 > 3$ divide $F(Q_1) F(Q_2)$, all three satisfy $R_j \equiv 1 \pmod 3$, so $a_2 = U_5(R_1) U_5(R_2) U_{f+1}(R_3) \equiv 2 \cdot 2 \cdot (f+1) \equiv f + 1 \pmod 3$. Since $a_2$ is a $3$-free square, $f + 1 \equiv 1 \pmod 3$, ruling out $f = 10, 16$.
* **Mod-$7$ and mod-$19$ kills (`CP231.mod7Mod19BarrierObstruction`):** When $p = f + 1$ is prime, $S_2, S_3 > p$ dividing $U_p(R_3)$ force $S_2 \equiv S_3 \equiv 1 \pmod p$, hence by period 2 also $Q_2 \equiv Q_3 \equiv 1 \pmod p$, $U_5(R_1) \equiv U_5(R_2) \equiv Q_1 \pmod p$, and $3(Q_1^2 + Q_1 + 1) \equiv R_1^3 R_2^3 R_3^{p-1} \pmod p$. CP231.lean (local archive) formally proves this congruence system has **zero solutions** for $p = 7$ ($f = 6$, refuting the arbitrary-$Y$ claim of cp228 CORE_GAIN §3 (local archive)) and for $p = 19$ ($f = 18$).

### 1.2 Minimal prime-length survivor: `(2, 2, 1608) \leftrightarrow (4, 4, 12)`
Taking the minimal surviving prime length $f + 1 = 13$ ($f = 12 \equiv 0 \pmod 3$) with $c$-split $(c_1, c_2) = (5, 7)$, weights $(r_1, r_2, r_3) = (23, 12, 3)$, and prime $\ell = 1609 \equiv 49 \pmod{195}$ ($\ell \equiv 1 \pmod 3$, $\ell \equiv 4 \pmod 5$, $\ell \equiv 10 \pmod{13}$):
* **Date $2t$:** $a_{2t} = Q_1^2 Q_2^2 Q_3^{1608}$ with packets $F(Q_1) = R_1^2 R_2 R_3^5$, $F(Q_2) = R_1 R_2^2 R_3^7$, $U_{1609}(Q_3) = R_1 R_2$;
* **Date $2t+1$:** $a_{2t+1} = R_1^4 R_2^4 R_3^{12}$ with packets $U_5(R_1) = S_1 S_2 S_3^{m_1}$, $U_5(R_2) = S_1 S_3^{m_2}$, $U_{13}(R_3) = S_2 S_3^{m_3}$ ($m_1 + m_2 + m_3 = 1608$).

Exact rational verification in RESULT.json (local archive) confirms this repaired barrier passes **every** local check simultaneously:
1. **All 6 single-row `abc` qualities strictly $< 1$:** $0.9865, 0.9623, 0.99938 (= 1609/1610)$ at Date $2t$ and $0.9869, 0.9914, 0.9745$ at Date $2t+1$.
2. **All 6 nontrivial pairwise ratios strictly $< 1$** under both `CP229.sharpCofactorCancel` (max $0.6400$ on $(R_1, R_2)$) and `CP229.sharpSquarePartCancel` (max $0.5505$ on $(R_1, R_2)$), fixing M5 of `cp228` by auditing all 6 pairs including $(Q_1, Q_3)$ and $(Q_2, Q_3)$.
3. **Escapes `CP230.quadSquareRatio`:** $F(Q_1) / F(Q_2) = (R_1 / R_2) R_3^{-2}$ is never a square because $R_1, R_2$ have opposite parities in $F(Q_1)$ and $F(Q_2)$.
4. **Individual-packet modular compatibility:** Explicit residue witnesses $(Q_1, Q_2, Q_3, R_1, R_2, R_3, m_1, m_2, m_3)$ satisfying all six individual packet equations (including $U_{1609}(Q_3) \equiv R_1 R_2 \pmod p$ and $m_1 + m_2 + m_3 \equiv 1608 \pmod{p-1}$) are verified for **every** prime $p \in \{3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 1609\}$.
5. **Vanishing core coverage on alternating dates:** At Date $2t+1$, the shared core is $D_{2t+1}^* = S_3$, carrying relative weight $\log S_3 / \log(S_1 S_2 S_3) = 0.0003086 = O(1/\ell) \to 0$ (while Date $2t$ has core share $0.9211$), showing that half of all dates escape `HALF_CORE` at every fixed $\alpha > 0$.

---

## 2. Isolating the $3$-divisibility obstruction in `HALF_CORE`

In cp229 HALF_CORE (local archive) ($\alpha = \frac{1}{2} + \varepsilon$), fixed-orbit recovery assumes $3 \nmid a_i$. Suppose instead that $3 \mid a_i$ occurs on an $\alpha$-core-unmarked window (where `CORE_WIDTH` already bounds $\omega(a_j) \le K$ without $3$-freeness, and $v_3(a_i) \le K^2$ by cp226 RECOVERY §4 (local archive)):
1. **Non-$3^4$ collapse ($v_3(a_i) \neq 4$):** By Bennett–Levin Proposition 1, $U_{v_3(a_i)+1}(3)$ is nonsquare, so $D_i^* \mid U_{v_3(a_i)+1}(3)$ forces $X_i^* \le (K^2 + 1)\log 3$, and by $\alpha$-core coverage ($\alpha > 1/2$),
   \[
     X_i = \log D_i \le \frac{1}{\alpha} X_i^* \le 2(K^2 + 1)\log 3 =: X_{\mathrm{small}}(K).
   \]
   Consequently **100% of $D_i$** (both $D_i^*$ and $M_i$) lies inside the fixed finite set $C_{\mathrm{small}} = \{q \le \exp(X_{\mathrm{small}})\}$, and every nonquadratic row of $a_i$ has bounded height $O_{Y, M, \alpha}(1)$. Whenever two consecutive dates satisfy $X_j, X_{j+1} \le X_{\mathrm{small}}$, cp226 RECOVERY §4 (local archive) (`cp221/UNIFORM_GCD` + `cp221/MASS (2)` peeling on $C_{\mathrm{small}}$) recovers $a_j$ into a finite $O_{Y, M, \alpha}(1)$ list independent of $L$.
2. **The unique square-packet channel ($3^4 \parallel a_i \implies 11^2 \mid a_{i+1}$):** If $v_{11}(a_{i+1}) < E$, then $U_{v_{11}+1}(11)$ is nonsquare and bounded, again forcing $X_{i+1} \le \frac{1}{\alpha} E \log 11 = O_{Y, M, \alpha}(1)$. The **only** way $3 \mid a_i$ avoids collapsing either $X_i$ or $X_{i+1}$ to $O(1)$ is a bounded-prime high-power collision $11^E \mid a_{i+1}$.
3. **Formal isolation of $11$ (`CP231.elevenNotDvdQuad`):** CP231.lean (local archive) formally proves $11 \nmid n^2 + n + 1$ for all $n \in \mathbb{N}$ and $3 \nmid U_{2k+1}(11)$ for all $k \in \mathbb{N}$. Hence **zero** quadratic rows of $a_i$ can supply $11$ to $a_{i+1}$ (and $11^e$ can never supply $3$ back to $a_{i+2}$). Every copy of $11$ beyond $11^2$ (from $3^4$) must come from nonquadratic rows of $a_i$; by Mark 3 ($\eta = 0.01$), each nonquadratic row $p^e \parallel a_i$ ($e \ge 4$) satisfies $v_{11}(U_{e+1}(p))\log 11 \le 0.265 H_i(p) + 4$, forcing
   \[
     H_{i+1}(11) \le 0.265 B_i^{\mathrm{all}} + 5 K.
   \]
4. **Exact remaining obstacles to full $3$-inclusive `HALF_CORE`:** Removing $3 \mid a_t$ completely from `HALF_CORE` (without adding a new mark) reduces to two concrete edge cases: (a) a bounded-prime high-power collision $r^E \mid a_{i+1}$ ($r \mid U_{v_3+1}(3)$, $r \le 3^{K^2+1}$), where $H_{i+1}(r) \to \infty$ at sublinear scale $\sim \sqrt{L}$ avoids collapsing $X_{i+1}$ to $O(1)$; and (b) an isolated $3^4 \parallel a_i$ date with $Q_i = 0$ and a single unknown $e > E$ row alongside a recorded $e_1 = 4$ row.

---

## 3. Bounded positive-slope subsequences $L_{T_j}/T_j \to c \in (0, \infty)$

Combining PARTIAL_DENSITY.md (local archive) Corollary 2 with cp229 HALF_CORE (local archive) maps out the bounded positive-slope landscape cleanly:
* **Small positive slopes:**
  * For $c < \frac{1}{5}\log(4/3) \approx 0.057536$ (absolute constant, independent of $Y, M$), failure to be a width-2 unmarked odd square has lower time density $\ge \frac{1}{5} - \frac{c}{\log(4/3)} > 0$.
  * For $c < \frac{1}{11}\log(1 + 1/Y_1)$, failure to be $\frac{99}{100}$-core-unmarked has lower time density $\ge \frac{1}{11} - \frac{c}{\log(1 + 1/Y_1)} > 0$ (forcing $\log M_t > \frac{1}{100}\log D_t$ on positive density under classical `abc`).
* **Arbitrary bounded slopes $c \in (0, \infty)$:**
  * By PARTIAL_DENSITY.md (local archive) Corollary 2(3), on every subsequence $T_j \to \infty$, **either** bounded primes $p \le Y_1$ appear on upper time density $\ge 1/22$, **or** $\frac{99}{100}$-core-unmarked failures occur on lower time density $\ge 1/22$ (eliminating the "sparse primorial spikes + complete-coverage plateaus" scenario).
  * Independently, cp229 HALF_CORE (local archive) yields $\gg_{n, Y, \varepsilon} \frac{c T_j}{\log\log T_j}$ dates with either $3 \mid a_t$ or $\log M_t > (\frac{1}{2} - \varepsilon)\log D_t$ (under classical `abc`).
* **Open status:** Neither bounded positive-slope subsequences nor zero-slope subsequences are excluded overall; both frozen polarities of Erdős #410 (`reference/410.lean` and `research/Research410/Targets.lean`) remain **OPEN**.
