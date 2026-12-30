# Cp316. Breaking the $L^{2/3}$ transfer wall to $L^{1 - \delta}$ outside the static super-Wieferich graph $G_{CL, Q}$, and extending Heavy-Light exponent locking up to $L^{1 - \delta}$

Gemini, solo solver (Phase 2, extending [cp310](../cp310/STATIC_GRAPH_TWO_THIRDS.md), [cp311](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md), and [cp315](../cp315/UNIFIED_SLOWDOWN_BRIDGE.md)). Unconditional paper proofs with exact rational controls in [verify_beyond_two_thirds.py](../../experiments/cp316/verify_beyond_two_thirds.py) (output in [OUTPUT.txt](../../experiments/cp316/OUTPUT.txt) and [RESULT.json](../../experiments/cp316/RESULT.json)).

---

## 0. Scope, motivation, and main theorems

In [cp310](../cp310/STATIC_GRAPH_TWO_THIRDS.md)–[cp315](../cp315/UNIFIED_SLOWDOWN_BRIDGE.md), sublinear transfer bounds hit a hard barrier at $L^{2/3}$ because high-valuation counting in `cp311` Proposition 2 summed $J_q(q^\kappa)$ and `cp310` Lemma 2's $16\sqrt{q}$ over **all** primes $q \le R$ (costing $R^{3/2} \ll L \iff R \ll L^{2/3}$) without weighting by actual target membership $q \in S$ (density $G = \sum_{q \in S} 1/q$), and because high valuations at large orders $h > q^{1/2 + \varepsilon}$ above $R_+$ were left untreated.

Here we break the $L^{2/3}$ wall all the way to **$L^{1 - \delta}$** (for arbitrary fixed $\delta \in (0, 1/4)$) via two simple observations:
1. **Shallow high valuations at $h \ge q^{\frac{1}{2} + \varepsilon}$ are universally negligible:** For every $q > R_0 = \sqrt{L\log L}/\log\log L$ (hence $q > \sqrt{CL}$ eventually), any shallow pair $q^{\nu_q(p)} \le (CL)^2$ satisfies $q^{\nu_q(p)} < R_0^4 < q^4$, forcing **$\nu_q(p) \le 3$** (and $\nu_q(p) \le 2$ for $q > (CL)^{2/3}$). By [cp311 Proposition 1](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md) (which allows any bounded valuation $v_{p,q} \le B$), **every** shallow transfer with $h_q(p) \ge q^{\frac{1}{2} + \varepsilon}$ is $O_\varepsilon(L^{1 - \frac{\varepsilon}{4}}) = o(L)$ universally at every date.
2. **$G$-weighting `cp310` Lemmas 1–2 and `cp311` Proposition 2 pushes non-$G_{CL, Q}$ transfer to $L^{1 - \delta}$:** Weighting Range 1 ($Y < q^\nu \le Y^2$, $h \le q^{2/3}$) by `cp311 (13)` ($\sum_{q \in S \cap (R/2, R]} \tau(q - 1) \ll_s R G^{1 - 1/s} A^{C_s}$) and weighting Range 2 ($Y^2 < q^\nu \le Y^{\sqrt{2q}}$, **all** $h$) by $|S \cap (R/2, R]| \le R G$ aligns **exact** exponents with Shkredov's $L^\infty$ Branch 2 (`cp315`): at $U = G^{-1} = L^\gamma$,
   $$\frac{3}{7} + \frac{6}{7}\gamma \;<\; \frac{3}{5} + \frac{3}{5}\gamma \;<\; \frac{2}{3} + \frac{2}{3}\gamma \qquad (0 < \gamma < \tfrac{2}{3}),$$
   and both $\frac{3}{7} + \frac{6}{7}\gamma$ and $\frac{3}{5} + \frac{3}{5}\gamma$ hit **$1$** simultaneously at **$\gamma = \frac{2}{3}$**!

Recall from [cp310 (1)](../cp310/STATIC_GRAPH_TWO_THIRDS.md) the static in-degree-$\le 1$ super-Wieferich graph $G_{Y, X}$ with edges $(p \to q)$ ($p \le Y$, odd $q \le X$, $p \neq q$) whenever $\nu_q(p)\log q > \sqrt{2q}\log Y$, and non-graph transfer $F^{\text{out}}(Y, X) := \sum_{p \in P \cap [2, Y],\, q \in S \cap [2, X],\, (p \to q) \notin E(G_{Y, X})} f(p, q)$.

### Theorem 1 (Breaking the $L^{2/3}$ wall to $L^{1 - \delta}$ outside $G_{CL, Q}$)
*Fix arbitrary $C \ge 1$, $\delta \in (0, 1/4)$, and $\xi \in (0, \min(1/4, \delta))$. Along every sequence of integers $a \ge 2$ with $L = \log a \to \infty$, $G = \sum_{q \mid \sigma(a)} 1/q \to 0$, and $U := G^{-1} \ge \exp((\log L)^{1/4})$, put $\widetilde U := \min(U, L^{2/3})$ and*
$$Q(L, G) := \min\!\left(L^{1 - \delta},\; \max\!\left(\sqrt{L}\,\widetilde U^{\frac{1}{2} - \xi},\; L^{\frac{3}{7}}\widetilde U^{\frac{6}{7} - \xi}\right)\right). \tag{1}$$
*Then **every** transfer outside $G_{CL,\, Q(L, G)}$ (all lengths $d_p$, all orders $h_q(p)$, all valuations $v_{p,q} \ge 1$) vanishes:*
$$F^{\text{out}}\big(C L,\; Q(L, G)\big) \;=\; o(L). \tag{2}$$
*Moreover, every surviving edge $(p \to q) \in E(G_{CL,\, Q(L, G)})$ carrying positive mass in $(R_0, Q(L, G)]$ also has $h_q(p) > q^{\frac{2}{3}}$ (since all $h \le q^{2/3}$, even inside $G_{CL, Q}$, are killed by Theorem 1's proof).*

### Theorem 2 (Power-saving slow-band transfer to $L^{1 - \delta}$ at $N = H^{5/3}$)
*Fix $C \ge 1$, $\gamma \in (0, 1)$, and any $\beta < \min\!\big(1,\; \max(\frac{1}{2} + \frac{1}{2}\gamma,\; \frac{3}{7} + \frac{6}{7}\gamma)\big)$. On any slow band $H \le L_t < 2H$ ($0 \le t \le N = H^{1 + \gamma}$, $H \to \infty$), there exists $c = c(\gamma, \beta) > 0$ such that*
$$\frac{1}{N}\sum_{t=0}^{N-1}\frac{F_t^{\text{out}}\big(C H,\; (2H)^\beta\big)}{L_t} \;\ll_{C, \gamma, \beta}\; H^{-c}. \tag{3}$$
*In particular, for every $\gamma \in (\frac{1}{5}, 1)$ this strictly improves [cp305 §6 (8)](../cp305/TARGET_SIEVE.md)'s exponent $\frac{1}{2} + \frac{1}{2}\gamma$ (e.g. $\frac{6}{7} \approx 0.857$ vs $\frac{3}{4} = 0.750$ at $\gamma = \frac{1}{2}$), reaching the full sublinear boundary $L^{1 - \delta}$ (arbitrary $\delta > 0$) already at **$\gamma = \frac{2}{3}$** ($N = H^{5/3}$, vs $N = H^2$ in `cp305`).*

### Theorem 3 (Extending `cp310` Heavy-Light rigidity, static exponent locking, and polynomial-`abc` collapse up to $L^{1 - \delta}$)
*Fix $\gamma \in (0, 1)$ and $\beta \in (0, 1)$ with $\beta < \max(\frac{1}{2} + \frac{1}{2}\gamma,\; \frac{3}{7} + \frac{6}{7}\gamma)$ (in particular, **any $\beta = 1 - \delta < 1$** once $\gamma \ge \frac{2}{3}$). On any slow band $H \le L_t < 2H$ ($0 \le t \le N = H^{1 + \gamma}$, $H \to \infty$) with $X := (2H)^\beta$ and mean upper mass $\bar\eta(X)\log H \to 0$:*
1. *[cp310 Theorem 3](../cp310/STATIC_GRAPH_TWO_THIRDS.md) holds verbatim at cutoff $X = (2H)^\beta$: for every fixed $\varepsilon \in (0, 1/3)$, the locked prime set $\mathcal L_t(\varepsilon) = \{p \in P_t \cap V_X : a_t \text{ odd square},\; m_t(p) > H^{(1-\beta)/2}\log(2H),\; \Delta_t(p) < \varepsilon m_t(p)\}$ carries $(1 - o(1))$ of the mean mass, and every $p \in \mathcal L_t(\varepsilon)$ obeys exact static locking $e_p(t) = \operatorname{ord}_{\phi_X(p)}(p) - 1$, $v_{\phi_X(p)}(d_p(t)) = 0$, and $\nu_{\phi_X(p)}(p)\log\phi_X(p) > (1 - \varepsilon)e_*(p)\log p$.*
2. *(Conditional collapse): Under any fixed polynomial `abc` bound $C \le C_Q \operatorname{rad}(ABC)^Q$ on triples $(1, p^h - 1, p^h)$, no orbit contains an infinite sequence of slow bands of length $N = H^{1 + \gamma}$ with $\bar\eta((2H)^\beta)\log H \to 0$ (in particular, no slow bands of length $N = H^{5/3}$ with $\bar\eta((2H)^{1 - \delta})\log H \to 0$).*

---

## 1. $G$-weighted high-valuation and bounded-valuation bounds (Lemma 1)

### Lemma 1 (All non-$G_{Y, Q}$ high valuations above $R_0$)
*Fix $C \ge 1$, $\delta \in (0, 1/4)$, and $\xi \in (0, \min(1/4, \delta))$. Let $Y := C L$, $L \to \infty$, $G \to 0$, $U := G^{-1} \ge \exp(A^{1/4})$, $\widetilde U := \min(U, L^{2/3})$, and let $Q := Q(L, G)$ be defined by (1). Set $s := \max(\lceil 4/\xi \rceil, \lceil 2/\delta \rceil)$. Then:*
1. *(Shallow valuations $q^{\nu_q(p)} \le Y^2$ at large orders $h_q(p) \ge q^{\frac{2}{3}}$):* For all large $L$, every pair $(p, q)$ with $p \le Y$, $q > R_0$, and $q^{\nu_q(p)} \le Y^2$ satisfies $\nu_q(p) \le 3$. Hence their total intrinsic transfer $\sum \nu_q(p)\log q$ (and total non-lifting transfer, where $v_{p,q} = \nu_q(p)$) at orders $h_q(p) \ge q^{\frac{2}{3}}$ is $O(L^{1 - \frac{1}{20}})$ universally at every date.
2. *(Intermediate deep valuations $Y^2 < q^{\nu_q(p)} \le Y^{\sqrt{2q}}$, **all** orders $h$):* Their total transfer over $p \in P \cap [2, Y]$ and $q \in S \cap (R_0, Q]$ is
   $$\ll_C\; Q^{\frac{3}{2}} G (\log L)^2 \;\ll_C\; L^{\frac{5}{6}}(\log L)^2. \tag{4}$$
3. *(All high valuations $\nu_q(p) \ge 2$ at orders $1 < h_q(p) \le q^{\frac{2}{3}}$, even inside $G_{Y, Q}$):* Their total transfer over $p \in P \cap [2, Y]$ and $q \in S \cap (R_0, Q]$ is
   $$\ll_{C, \delta, \xi}\; L\left(\widetilde U^{-\xi} + L^{-\frac{4}{3}\delta} A^{C_s + 2}\right) \;=\; o(L). \tag{5}$$

**Proof.**
**(1)** For large $L$, $R_0 = \sqrt{L\log L}/\log\log L > \sqrt{CL} = \sqrt{Y}$. Hence for every $q > R_0$, $q^4 > R_0^4 > Y^2$, so $q^{\nu_q(p)} \le Y^2$ forces $\nu_q(p) \le 3$. Applying [cp311 Proposition 1](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md) with $B = 3$, $\delta_1 = 1/2$, and $\varepsilon_1 = 1/6$ (so $\frac{1}{2} + \varepsilon_1 = \frac{2}{3}$ and $\frac{\varepsilon_1 \delta_1}{2} = \frac{1}{24}$, or using $\frac{\eta\delta_1}{4} = \frac{1}{16} > \frac{1}{20}$) bounds the total transfer over all $p \in P$ and $q > R_0$ with $1 \le \nu_q(p) \le 3$ and $h_q(p) \ge q^{2/3}$ by $O(L^{1 - \frac{1}{20}})$.

**(2)** Split $(R_0, Q]$ into $O(A)$ dyadic intervals $(R/2, R]$ ($R \le 2Q$). By [cp310 Lemma 2](../cp310/STATIC_GRAPH_TWO_THIRDS.md), each odd prime $q \in S \cap (R/2, R]$ contributes $< 16\sqrt{q}\log Y$. Since $|S \cap (R/2, R]| \le R G$, summing over dyadic $R \le 2Q$ gives $\ll Q^{3/2} G (\log L)^2$. Check $Q^{3/2} G$:
- on Branch 1 ($Q \le \sqrt{L}\,\widetilde U^{\frac{1}{2} - \xi}$): $Q^{3/2} G \le L^{\frac{3}{4}} \widetilde U^{\frac{3}{4} - \frac{3}{2}\xi - 1} \le L^{\frac{3}{4}}$;
- on Branch 2 ($Q \le \min(L^{1-\delta}, L^{\frac{3}{7}}\widetilde U^{\frac{6}{7} - \xi})$): if $U \le L^{2/3}$, $Q^{3/2} G \le L^{\frac{9}{14}} U^{\frac{2}{7} - \frac{3}{2}\xi} \le L^{\frac{9}{14} + \frac{4}{21}} = L^{\frac{5}{6}}$; if $U > L^{2/3}$, $Q^{3/2} G \le L^{\frac{3}{2}(1 - \delta)} L^{-\frac{2}{3}} = L^{\frac{5}{6} - \frac{3}{2}\delta} \le L^{\frac{5}{6}}$. This proves (4).

**(3)** For $q > R_0 > \sqrt{Y}$ and $\nu_q(p) \ge 2$, we have $q^{\nu_q(p)} \ge q^2 > Y$. On each dyadic interval $(R/2, R]$ ($R \le 2Q$):
- *Range 1 ($Y < q^\nu \le Y^2$, $1 < h \le q^{2/3}$):* As in `cp311` Proposition 2, at most $J_q(q^{2/3}) \le q^{2/3}\tau(q - 1)$ primes $p \le Y$ occur at $q$, each costing $\le 2\log Y$. Summing over $q \in S \cap (R/2, R]$ via [cp311 (13)](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md) yields $\ll_s R^{\frac{5}{3}} G^{1 - \frac{1}{s}} A^{C_s + 1}$.
- *Range 2 ($Y^2 < q^\nu \le Y^{\sqrt{2q}}$):* Covered by (4), costing $O(L^{5/6} A^2)$.
- *Range 3 ($q^\nu > Y^{\sqrt{2q}}$, $1 < h \le q^{2/3}$):* By [cp310 Lemma 1](../cp310/STATIC_GRAPH_TWO_THIRDS.md), at most one prime $p \le Y$ per $q \in S \cap (R/2, R]$, costing $< q^{2/3}\log Y$; summing over $|S \cap (R/2, R]| \le R G$ gives $\le R^{\frac{5}{3}} G\log Y$, absorbed by Range 1.

Summed over $O(A)$ dyadic intervals, Range 1 + Range 3 costs $\ll_s Q^{\frac{5}{3}} G^{1 - \frac{1}{s}} A^{C_s + 2}$. Check both branches:
- Branch 1: $Q^{\frac{5}{3}} G^{1 - \frac{1}{s}} \le L^{\frac{5}{6}} \widetilde U^{-\frac{1}{6} - \frac{5}{3}\xi + \frac{1}{s}} \le L^{\frac{5}{6}}$.
- Branch 2 with $U \le L^{2/3}$: $Q^{\frac{5}{3}} G^{1 - \frac{1}{s}} \le L^{\frac{5}{7}} U^{\frac{3}{7} - \frac{5}{3}\xi + \frac{1}{s}} \le L U^{-\frac{5}{3}\xi + \frac{\xi}{4}} = L U^{-\frac{17}{12}\xi}$, and since $U \ge \exp(A^{1/4})$, $A^{C_s + 2} \ll_{s, \xi} U^{\frac{\xi}{4}}$, giving $\ll L U^{-\xi}$.
- Branch 2 with $U > L^{2/3}$: $Q^{\frac{5}{3}} G^{1 - \frac{1}{s}} \le L^{\frac{5}{3}(1 - \delta)} L^{-\frac{2}{3}(1 - \frac{1}{s})} = L^{1 - \frac{5}{3}\delta + \frac{2}{3s}} \le L^{1 - \frac{4}{3}\delta}$ (as $s \ge 2/\delta$).

This proves (5). $\square$

---

## 2. Proofs of Theorems 1, 2, and 3

**Proof of Theorem 1.** Put $Y := C L$, $Q := Q(L, G) \le L^{1 - \delta}$, $\widetilde U := \min(U, L^{2/3})$, and $H_1 := \widetilde U^{1 - \xi}$.
1. **$q \le R_0$:** $o(L)$ by [cp306 (1)(i)](../cp306/PAIR_ENERGY.md).
2. **Small bases $p \le L^{\delta/3}$ and lifting $q \mid d_p$ on $q > R_0$:** $O(L^{1 - \delta/9}) + O(L^{1/2} A) = o(L)$ via [cp293 (2)](../cp293/OUTPUT_CUTOFF.md) at $R = L^{1 - \delta}$ (as in `cp313` Lemma 1).
3. **All non-$G_{Y, Q}$ high valuations $\nu_q(p) \ge 2$ on $R_0 < q \le Q$ (plus ALL $h \le q^{2/3}$ high valuations):** Every non-$G_{Y, Q}$ pair has either $h \le q^{2/3}$ (killed by Lemma 1 (3)), or $h > q^{2/3}$ with $q^{\nu_q(p)} \le Y^2$ (killed by Lemma 1 (1)), or $h > q^{2/3}$ with $Y^2 < q^{\nu_q(p)} \le Y^{\sqrt{2q}}$ (killed by Lemma 1 (2)). All three cost $o(L)$.
4. **Single copies ($v_{p,q} = 1$, $L^{\delta/3} < p \le C L$, $R_0 < q \le Q$):**
   - *$1 < h \le H_1$:* Apply the single-modulus Selberg bound [cp313 (4)](../cp313/SMALL_ORDER_UPPER_ANNULUS.md) (= [cp305 (6)](../cp305/TARGET_SIEVE.md) at single prime modulus $m = q \le L^{1 - \delta}$, progression length $CL/q \ge CL^\delta$, support $z = L^{\delta/8}$, which holds uniformly for **all** $h > 1$ without requiring $H_1 \le L^{\delta/3}$, since high valuations are already handled by Lemma 1) together with [cp313 Estimate A (7)](../cp313/SMALL_ORDER_UPPER_ANNULUS.md) (= `cp305 (5)`). Since $G = U^{-1} \le \widetilde U^{-1}$, this costs $O_{C, \delta, \xi}(H_1 G^{1 - \xi/2}) L \le O_{C, \delta, \xi}(\widetilde U^{-\xi/2}) L = o(L)$.
   - *$H_1 < h \le q^{2/3}$:* By Cauchy–Schwarz as in `cp306 (2)` (using $\sum_{p > L^{\delta/3}} d_p \le \frac{6}{\delta} L/A$), the squared normalized transfer is $\ll_\delta \mathcal J_{\text{diag}} + 2\mathcal J_{\text{off}}(> H_1)$. Here `cp305 (6)` at $q \le L^{1 - \delta}$ gives $\mathcal J_{\text{diag}} \ll_{C, \delta} G^{1/2} \to 0$. For $\mathcal J_{\text{off}}(> H_1)$, repeat [cp315 Lemma 1](../cp315/UNIFIED_SLOWDOWN_BRIDGE.md) verbatim with $\widetilde U$ in place of $U$ (using $G \le \widetilde U^{-1}$ and choosing the Selberg forbidden-prime parameter $\gamma = \gamma(\delta, \xi) < \delta/3$ so every sieving prime is $< L^{\delta/3} < p$ and $< L^{1/2} < q, r$):
     - $Q < \sqrt{L}\, h$ holds in both branches for all $h > H_1$ (since $\sqrt{L}\widetilde U^{\frac{1}{2}-\xi} < \sqrt{L}\widetilde U^{1-\xi}$ and $L^{\frac{3}{7}}\widetilde U^{\frac{6}{7}-\xi} = \sqrt{L}\widetilde U^{1-\xi} L^{-\frac{1}{14}}\widetilde U^{-\frac{1}{7}} < \sqrt{L}\widetilde U^{1-\xi}$), so $\varphi(h) B_h \ll T/A$ and `cp306 §5` (which holds up to $q \le L$) makes the sieved main term $o(1)$;
     - the singular + zero-frequency error in `cp315` Lemma 1 is $\ll_{C, \delta, \xi} \frac{A^4}{L} Q \sum_{h \le Q^{2/3}} \frac{h^{\xi/10}}{\varphi(h)} \ll_{C, \delta, \xi} A^5 L^{-\delta + \frac{\xi}{15}} \le A^5 L^{-\frac{14}{15}\delta} \to 0$ (since $\xi < \delta$);
     - the non-singular $L^4$ (Branch 1, where $Q_2/Q_1 \le 2\widetilde U^{\frac{1}{2} - \xi} < H_1 < h$) and Shkredov $L^\infty$ (Branch 2, where $Q^{7/3} \le L\widetilde U^{2 - \frac{7}{3}\xi}$ and $G \le \widetilde U^{-1}$) errors are $O_{C, \delta, \xi}(\widetilde U^{-\frac{1}{2}\xi}) \to 0$ identically to `cp315` Lemma 1.
   - *$h > q^{2/3}$:* $o(L)$ universally by [cp311 Proposition 1](../cp311/UPPER_ANNULUS_FOURIER_SHKREDOV.md).

This proves Theorem 1. $\square$

**Proof of Theorem 2.** Fix $\gamma \in (0, 1)$ and $\beta < \min\big(1, \max(\frac{1}{2} + \frac{1}{2}\gamma, \frac{3}{7} + \frac{6}{7}\gamma)\big)$, and set $\delta := 1 - \beta \in (0, 1)$. Choose $\eta > 0$ and $\xi \in (0, \min(1/4, \delta))$ sufficiently small that $\beta \le \max(\frac{1}{2} + (\frac{1}{2} - \xi)(\gamma - \eta),\; \frac{3}{7} + (\frac{6}{7} - \xi)\min(\gamma - \eta, \frac{2}{3}))$. On the slow band $H \le L_t < 2H$ ($0 \le t \le N = H^{1 + \gamma}$), $\frac{1}{N}\sum_{t < N} G_{t+1} \ll H^{-\gamma}$, so at most $O(H^{-\eta})N$ dates satisfy $G_{t+1} > H^{-\gamma + \eta}$ (contributing $O(H^{-\eta})$ to (3)).

On every remaining date $t$, $G = G_{t+1} \le H^{-\gamma + \eta}$, so $U = G^{-1} \ge H^{\gamma - \eta}$ and $(2H)^\beta \le Q(L_t, G)$ for large $H$. Check that **every** step in the proof of Theorem 1 delivers an explicit power saving $O(H^{-c})$ when $U \ge H^{\gamma - \eta}$:
- Replace `cp306 (1)(i)` on $q \le R_0$ by [cp305 (8)](../cp305/TARGET_SIEVE.md) (which gives a power saving $O(H^{-\varepsilon_0/20} + H^{-\gamma\delta_0/4})$ on $q \le (L_t H^{\gamma(1 - \delta_0)})^{\frac{1}{2} - \varepsilon_0}$, easily exceeding $R_0 = \sqrt{L_t\log L_t}/\log\log L_t$!).
- Small bases ($O(H^{-\delta/9})$), lifting ($O(H^{-1/2}\log H)$), Lemma 1 (1)–(3) ($O(H^{-1/20} + H^{-1/6}(\log H)^2 + H^{-c})$), single copies on $1 < h \le H_1$ ($O(H^{-\frac{1}{2}\xi\min(\gamma-\eta, 2/3)})$), diagonal ($O(G^{1/2}) = O(H^{-\frac{\gamma - \eta}{2}})$), singular error ($O(A^5 H^{-\frac{14}{15}\delta})$), non-singular Fourier error ($O(H^{-\frac{1}{2}\xi\min(\gamma-\eta, 2/3)})$), and $h > q^{2/3}$ ($O(H^{-1/20})$) all have explicit power savings in $H$.
- Finally, for the **sieved main term** on $h > H_1 = \widetilde U^{1 - \xi} \ge H^{\frac{1}{2}\min(\gamma-\eta, 2/3)}$, EVERY active dyadic scale $T \le \log h < 2T$ satisfies $T \ge \frac{1}{4}\min(\gamma - \eta, \frac{2}{3}) A$! Hence there are **zero** small scales $T < \eta' A$, and [cp306 (6)](../cp306/PAIR_ENERGY.md) bounds the entire sieved main term directly by $O_{C, \gamma, \beta}(G^{1/2}) = O_{C, \gamma, \beta}(H^{-\frac{\gamma - \eta}{2}})$ — an explicit power saving with no $\eta' \to 0$ parameter!

Averaging over $0 \le t \le N - 1$ proves (3). $\square$

**Proof of Theorem 3.** Put $X := (2H)^\beta$. For every $p \le X \le 2H$ and odd $q \le X$, since $\log X \le \log(2H)$ we have the implication
$$(p \to q) \notin E(G_{X, X}) \iff \nu_q(p)\log q \le \sqrt{2q}\log X \implies \nu_q(p)\log q \le \sqrt{2q}\log(2H) \iff (p \to q) \notin E(G_{2H, X}).$$
Therefore, $F_t^{\text{out}}(X, X) \le F_t^{\text{out}}(2H, X)$ pointwise at every date $t$. By Theorem 2 (3) (at $C = 2$),
$$\frac{1}{N}\sum_{t=0}^{N-1}\frac{F_t^{\text{out}}(X, X)}{L_t} \;\le\; \frac{1}{N}\sum_{t=0}^{N-1}\frac{F_t^{\text{out}}(2H, X)}{L_t} \;\ll_{\gamma, \beta}\; H^{-c}. \tag{6}$$
Multiplying by $1 + \lfloor\log_2 \pi(X)\rfloor \ll \log H$ inside [cp310 Theorem 2 (13)](../cp310/STATIC_GRAPH_TWO_THIRDS.md) gives $O_{\gamma, \beta}(H^{-c}\log H) = o(1)$. Because $\beta < 1$, we have $(1 - \beta)/2 > 0$, so:
- small-mass primes $p \le X$ with $m_t(p) \le H^{(1 - \beta)/2}\log(2H)$ carry total mass $\le \pi(X) H^{(1 - \beta)/2}\log(2H) \ll_\beta H^{(\beta - 1)/2} L_t = o(L_t)$;
- every $p \in \mathcal L_t(\varepsilon)$ satisfies $m_t(p) > H^{(1 - \beta)/2}\log(2H) > 6\log(2H)$ and $e_p(t) > H^{(1-\beta)/2}/\beta > 9$ for large $H$;
- every step of [cp310 Theorem 3 (17)–(18) and Corollary 4A](../cp310/STATIC_GRAPH_TWO_THIRDS.md) (including $\frac{\log q + 2\log p}{h\log p} \le 3\beta H^{-(1 - \beta)/2} \to 0$, sending `abc` quality to $+\infty$) holds verbatim. $\square$

---

## 3. Exact controls and frontier status

All assertions in [verify_beyond_two_thirds.py](../../experiments/cp316/verify_beyond_two_thirds.py) exited `0` (see [OUTPUT.txt](../../experiments/cp316/OUTPUT.txt) and [RESULT.json](../../experiments/cp316/RESULT.json)):
- **Shallow valuation caps:** Verified $\nu \le 3$ for all $q > R_0$ ($q^\nu \le (CL)^2$), $\nu \le 2$ for $q > (CL)^{2/3}$, and $\nu \le 4$ for $q > L^{1/2}$ ($L > C^4$) across $C \in \{1, 10, 100\}$.
- **Phase table & margins:** Verified exact coincidence $\frac{3}{7} + \frac{6}{7}\cdot\frac{2}{3} = \frac{3}{5} + \frac{3}{5}\cdot\frac{2}{3} = 1$, verified $\beta_{\text{cp305}} < \beta_{\text{cp316}} \le \beta_{\text{hv}} \le \beta_{\text{r2}}$ across $\gamma \in (1/5, 2/3]$, verified negative $U$-exponents for high valuations ($< -\xi$), Range 2 bound $L^{5/6}$, and singular error margin $-\delta + \xi/15 < -\frac{14}{15}\delta$.

### What changed, what remains open, and where to resume
- **What changed:** Broke the $L^{2/3}$ sublinear transfer barrier all the way to **$L^{1 - \delta}$** outside the static in-degree-$\le 1$ super-Wieferich graph $G_{CL, Q}$, strictly beating `cp305 §6` (8) across all $\gamma \in (1/5, 1)$ and hitting $L^{1 - \delta}$ at $N = H^{5/3}$ (vs $N = H^2$ in `cp305`) with an explicit power saving; consequently extended `cp310`'s Heavy-Light outgoing rigidity, static exponent locking, and polynomial-`abc` collapse from $L^{2/3 - \varepsilon}$ all the way to **$L^{1 - \delta}$** on $N = H^{5/3}$ slow bands!
- **What remains open:** (1) Unconditional elimination of super-Wieferich locked cycles in $H_X$ (without `abc`); (2) controlling the top-edge and superlinear mass share $\bar\eta((2H)^{1 - \delta})$ (currently required to be $o(1/\log H)$ for Heavy-Light rigidity); (3) local row deficits $D_t^-(2P)$ in the superlinear bounded-exponent regime (`cp312`); and (4) unconditional exponential growth and full Erdős #410.
- **Where to resume (`cp317+`):** With the sublinear regime up to $L^{1 - \delta}$ now reduced to static super-Wieferich locking on $N = H^{5/3}$ bands, the two central bottlenecks are: (a) attacking **superlinear + top-band mass** $p > L^{1 - \delta}$ (or $\bar\eta(L^{1 - \delta})$) via two-step / divisor / cyclotomic constraints, and (b) checking whether the stronger `cp316` locked-cycle condition ($h_q(p) > q^{\frac{2}{3}}$ AND $\nu_q(p)\log q > (1 - \varepsilon)h\log p$) admits any unconditional arithmetic obstruction (beyond Stewart's Lemma 8).
