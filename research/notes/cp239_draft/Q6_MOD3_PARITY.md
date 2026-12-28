# Theorem Q6: Breaking the $1/3$ Unbounded-Width Barrier via Mod-$3$ Parity of $\Phi_5(p)$

New solo paper proof strictly sharpening [QUADRATIC_AUDIT.md](QUADRATIC_AUDIT.md) (Q4) and [Q5_WIDTH_AND_ATG.md](Q5_WIDTH_AND_ATG.md) (Q5) at **every** $\sigma_* \in (0, 1]$, and unconditionally breaking the $1/3$ time-scale mean width barrier down to $39/119 \approx 0.327731$ already at $M = H$ ($\sigma_* \ge 1/2$). Supporting exact LP computations and exhaustive verification over all $1{,}124$ primes $p \equiv 1 \pmod 3$ up to $20{,}000$ are recorded in [verify_elliptic_and_q6.py](../../experiments/cp239_gemini/verify_elliptic_and_q6.py) ([ELLIPTIC_Q6_RESULT.json](../../experiments/cp239_gemini/ELLIPTIC_Q6_RESULT.json)). The complete arithmetic and duality core is independently Comparator-verified in Mod3ParityQ6.lean (local archive) (Audit239.mod3ParityAndQ6 (local archive)).

---

## 1. Main Theorem

Fix any consecutive interval of $N = M H$ dates of an actual inclusive divisor-sum orbit $a_t = \sigma^{[t]}(n)$ lying in the logarithmic-height band $H \le L_t < 2 H$ ($M \ge 2$, $H$ sufficiently large). Put $J = \log N$ and $\sigma_* = \frac{\log M}{J} \in [0, 1]$.

**Theorem 1 (Q6 — Unconditional Sub-$1/3$ Time-Scale Width Bound).** *For every consecutive band interval of $N = M H$ dates in $[H, 2 H)$ with $M \ge H$ (i.e. $\frac{1}{2} \le \sigma_* \le 1$) and $H$ sufficiently large (uniformly in the seed $n > 1$):*
\[
 \left\langle \frac{J \, \omega(a_t)}{L_t} \right\rangle \;\le\; \frac{39}{119} + O\!\left(\frac{\log(2 J)}{J} + \frac{1}{M}\right),
 \qquad \frac{39}{119} = 0.32773109\ldots < \frac{1}{3}.
\]
*Moreover, for every $\sigma_* \in (0, \frac{1}{2})$, the exact directed-flow + mod-$3$ parity LP strictly beats Q5 (e.g. $18/53 \approx 0.3396$ vs Q5's $5/14 \approx 0.3571$ at $\sigma_* = 1/3$, and $255/773 \approx 0.3299 < 1/3$ already at $\sigma_* = 9/20$).*

---

## 2. Proof of Theorem Q6 ($\sigma_* \ge 1/2$)

Set $K := J - \log J$, $r_* := \log M - 2 \log J$, $\sigma' := r_* / K = \sigma_* - O(\frac{\log J}{J})$, $\gamma' := \frac{1 - \sigma'}{\sigma'} \le 1 + O(\frac{\log J}{J})$, and $D_t := \sum_{p \mid a_t} (K - \log p)_+$. By R2 ([RESIDENCE.md](RESIDENCE.md)), $\langle D_t / L_t \rangle \le 2 / J$. Restrict to **good dates** $t$ in the band such that:
1. $a_t, a_{t+1}, a_{t+2}$ are odd squares coprime to $3$ and $5$;
2. $P^-(a_{t+1}) > e^{r_*} = M / J^2$;
3. $t$ and $t + 1$ lie inside the band.

By R2, the number of bad dates is $O(H + N / J^2) = O(N / M + N / J^2)$, perturbing all normalized averages by $O(1/M + 1/J)$.

At every good date $t$, every prime $p \mid a_t$ has even exponent $e_p \ge 2$ and satisfies $p \equiv 1$ or $2 \pmod 3$. Partition the primes of $a_t$ into five disjoint classes:
- $A_t^{(2)}$: $e_p = 2$ (necessarily $p \equiv 2 \pmod 3$, since $p \equiv 1 \pmod 3 \implies 3 \mid \sigma(p^2) \mid a_{t+1}$);
- $A_t^{(41)}$: $e_p = 4$ and $p \equiv 1 \pmod 3$;
- $A_t^{(42)}$: $e_p = 4$ and $p \equiv 2 \pmod 3$;
- $A_t^{(61)}$: $e_p \ge 6$ and $p \equiv 1 \pmod 3$;
- $A_t^{(62)}$: $e_p \ge 6$ and $p \equiv 2 \pmod 3$.

For each class $a \in \{2, 41, 42, 61, 62\}$, set $C_t^{(a)} := |A_t^{(a)}|$ and $X_t^{(a)} := \sum_{p \in A_t^{(a)}} e_p \log p$. For each pair of classes $(a, b)$, define the directed log-mass flow and slot flow
\[
 F_{a \to b}(t) := \sum_{p \in A_t^{(a)}} \sum_{q \in A_{t+1}^{(b)}} v_q(\sigma(p^{e_p})) \log q,
 \qquad
 S_{a \to b}(t) := \sum_{p \in A_t^{(a)}} \sum_{q \in A_{t+1}^{(b)}} v_q(\sigma(p^{e_p})).
\]

### Step 1 (Forbidden Modular Transfers and Exact Mass/Slot Relations)
1. **Mod-$3$ exclusion from $A_t^{(2)}$:** Every prime $q \mid \sigma(p^2) = p^2 + p + 1$ (with $3 \nmid a_{t+1}$) satisfies $q \equiv 1 \pmod 3$, so $F_{2 \to b}(t) = 0$ for $b \in \{2, 42, 62\}$.
2. **Mod-$5$ exclusion from $A_t^{(41)} \cup A_t^{(42)}$:** Every prime $q \mid \sigma(p^4) = \Phi_5(p)$ (with $5 \nmid a_{t+1}$) satisfies $q \equiv 1 \pmod 5$, hence $5 \mid \sigma(q^4)$; since $5 \nmid a_{t+2}$, $q \notin A_{t+1}^{(41)} \cup A_{t+1}^{(42)}$, so $F_{a \to b}(t) = 0$ for $a, b \in \{41, 42\}$.
3. **Exact mass conservation:** Summing $\log \sigma(p^{e_p}) = e_p \log p + g_p$ ($g_p > 0$, $\sum g_p = L_{t+1} - L_t$) yields
   \[
    F_{2 \to 41} + F_{2 \to 61} = X_t^{(2)} + g_t^{(2)}, \qquad
    X_{t+1}^{(41)} = F_{2 \to 41} + F_{61 \to 41} + F_{62 \to 41}, \qquad
    X_{t+1}^{(42)} = F_{61 \to 42} + F_{62 \to 42},
   \]
   and $F_{42 \to 2} \le X_t^{(42)} + g_t^{(42)}$, $F_{61 \to 2} + F_{61 \to 41} + F_{61 \to 42} \le X_t^{(61)} + g_t^{(61)}$, $F_{62 \to 2} + F_{62 \to 41} + F_{62 \to 42} \le X_t^{(62)} + g_t^{(62)}$.
4. **Size floors:** Since $e_p K \le e_p \log p + e_p (K - \log p)_+$, we have $4 K C_t^{(41)} \le X_t^{(41)} + 4 D_t$, $4 K C_t^{(42)} \le X_t^{(42)} + 4 D_t$, $6 K C_t^{(61)} \le X_t^{(61)} + 6 D_t$, and $6 K C_t^{(62)} \le X_t^{(62)} + 6 D_t$.
5. **Bounded-multiplicity slots into $A_{t+1}^{(2)}$:** Because every $q \in A_{t+1}^{(2)}$ has $f_q = 2$,
   \[
    2 K C_{t+1}^{(2)} = K(S_{41 \to 2} + S_{42 \to 2} + S_{61 \to 2} + S_{62 \to 2}),
    \qquad K S_{a \to 2} \le F_{a \to 2} + 2 D_{t+1} \quad (a \in \{42, 61, 62\}).
   \]

### Step 2 (Mod-$3$ Parity Obstruction on $A_t^{(41)}$ and Exact $\sigma' \ge 1/2$ Cancellation)
For every $p \in A_t^{(41)}$ ($p \equiv 1 \pmod 3$), $\Phi_5(p) = 1 + p + p^2 + p^3 + p^4 \equiv 5 \equiv 2 \pmod 3$. Therefore the multiplicity count
\[
 k_2(p) := \sum_{\substack{q \mid \Phi_5(p) \\ q \equiv 2 \pmod 3}} v_q(\Phi_5(p))
\]
is an **odd positive integer** ($k_2(p) \in \{1, 3, 5, \dots\}$; formally verified in Audit239.mod3ParityAndQ6 (local archive)). Define
\[
 u_2(p) := \frac{\log \Phi_5(p)}{K} + \frac{1}{K} \sum_{\substack{q \mid \Phi_5(p) \\ q \equiv 2 \pmod 3}} v_q(\Phi_5(p)) (K - \log q)_+,
 \qquad d_p := \frac{(K - \log p)_+}{K} \ge 0.
\]
Since $(K - \log q)_+ \ge K - \log q$ and $\sum_{q \equiv 2 (3)} v_q(\Phi_5(p)) \log q \le \log \Phi_5(p)$, we have $u_2(p) \ge k_2(p)$, while $\log \Phi_5(p) > 4 \log p$ gives $u_2(p) + 4 d_p \ge 4$. Because $k_2(p)$ is odd:
- if $k_2(p) \le 3$, then $k_2(p) + 5 \le 8 \le 2 u_2(p) + 8 d_p$;
- if $k_2(p) \ge 5$, then $k_2(p) + 5 \le 2 k_2(p) \le 2 u_2(p) + 8 d_p$.

Multiplying $k_2(p) + 5 \le 2 u_2(p) + 8 d_p$ by $K$ and summing over $p \in A_t^{(41)}$ (noting every prime factor $q \mid \Phi_5(p)$ with $q \equiv 2 \pmod 3$ lies in $A_{t+1}^{(2)} \cup A_{t+1}^{(62)}$ by mod-$5$ exclusion!) yields
\[
 K S_{41 \to 2} + 5 K C_t^{(41)} \;\le\; 2 X_t^{(41)} + 2 g_t^{(41)} + 8 D_t + 4 D_{t+1}
 + \sum_{q \in A_{t+1}^{(62)}} m_{41 \to q} \bigl(2 (K - \log q)_+ - K\bigr),
\]
where we kept the $K S_{41 \to 62} = \sum_{q \in A_{t+1}^{(62)}} m_{41 \to q} K$ term from $k_2(p)$ on the left! Now observe that for **every** $\lambda \ge K / 2$,
\[
 2 (K - \lambda)_+ - K \le 0.
\]
Since $\sigma' = \sigma_* - O(\frac{\log J}{J}) \ge \frac{1}{2} - O(\frac{\log J}{J})$, every $q \in A_{t+1}^{(62)}$ satisfies $\log q \ge \sigma' K$, hence $2(K - \log q)_+ - K \le O(\frac{\log J}{J}) \log q$, so the last sum is bounded by $O(\frac{\log J}{J} L_{t+1})$!

### Step 3 (Q1 Non-Rising Source Bound with Dual Directed Shortfall)
Split $A_t^{(2)}$ into rising rows $A_t^{(2, \uparrow)}$ (having a prime factor $q(p) > p$ of $F(p) = p^2 + p + 1$, which lies in $A_{t+1}^{(41)} \cup A_{t+1}^{(61)}$ and is injective by Q1) and non-rising rows $A_t^{(2, \downarrow)}$. Let $R_{41}(t), R_{61}(t)$ count the rising rows mapping into $A_{t+1}^{(41)}, A_{t+1}^{(61)}$ respectively. Then $R_{41} \le C_{t+1}^{(41)}$, $R_{61} \le C_{t+1}^{(61)}$, and by injectivity $K R_{61} \le F_{2 \to 61} + D_{t+1}$.

Summing Q5's unclipped source bound over $p \in A_t^{(2, \downarrow)}$ gives
\[
 3 K C_t^{(2)} \;\le\; K R_{41} + K R_{61} + X_t^{(2)} + 2 D_t + 4 D_{t+1} + g_t^{(2)} + \mathrm{SH}_{61}(t),
\]
where $\mathrm{SH}_{61}(t) := \sum_{q \in A_{t+1}^{(61)}} m_{2, \downarrow \to q} (K - \log q)_+$ satisfies **both**:
1. **Factored bound ($f_q \ge 6$):** $\mathrm{SH}_{61}(t) \le \gamma'(X_{t+1}^{(61)} - 6 K C_{t+1}^{(61)}) + 6(1 + \gamma') D_{t+1}$;
2. **Directed non-rising edge bound:** Since $(K - \log q)_+ \le \gamma' \log q$ for $\log q \ge \sigma' K$ and the rising rows already account for $\sum_{q \in A_{t+1}^{(61)}} m_{2, \uparrow \to q} \log q \ge K R_{61} - D_{t+1}$ of $F_{2 \to 61}$,
   \[
    \mathrm{SH}_{61}(t) \;\le\; \gamma' \sum_{q \in A_{t+1}^{(61)}} m_{2, \downarrow \to q} \log q
    \;\le\; \gamma' (F_{2 \to 61} - K R_{61}) + \gamma' D_{t+1}.
   \]

### Step 4 (Exact Integer Dual Certificate for $39/119$)
Dividing by $L_t$, averaging over the band (shifting date $t+1$ to $t$ with error $O(1/N + 1/M + 1/J)$ as in Q4/Q5), and noting $\gamma' \le 1 + O(\frac{\log J}{J})$ on $\sigma_* \ge 1/2$, we obtain the exact linear system verified in Audit239.mod3ParityAndQ6 (local archive) with $\varepsilon = O(\frac{\log(2 J)}{J} + \frac{1}{M})$ and $\gamma = 1$. Taking the exact positive integer linear combination:
- $29 \times$ Q1 source bound (splitting $29\,\mathrm{sh}_{61} = 19\,\mathrm{sh}_{61}^{\text{factored}} + 10\,\mathrm{sh}_{61}^{\text{edge}}$), $29 \times (r_{41} \le c_{41})$, $19 \times (r_{61} \le c_{61})$, $10 \times (f_{2 \to 41} + f_{2 \to 61} \le x_2)$, $10 \times (x_{41} \le f_{2 \to 41} + f_{61 \to 41} + f_{62 \to 41})$;
- $16 \times$ class-$2$ slots + $16 \times$ mod-$3$ parity on $A^{(41)}$ + $16 \times$ class-$42$/$61$/$62$ flow bounds;
- size floors with weights $17$ ($4 c_{41} \le x_{41}$), $39$ ($4 c_{42} \le x_{42}$), $4$ ($6 c_{61} \le x_{61}$), $23$ ($6 c_{62} \le x_{62}$);
- $39 \times$ total mass ($x_2 + x_{41} + x_{42} + x_{61} + x_{62} \le 1$),

every intermediate variable cancels identically (leaving non-negative slack $37 c_{42} + 19 c_{62} + 6 f_{61 \to 41} + 6 f_{62 \to 41} \ge 0$), yielding
\[
 119 (c_2 + c_{41} + c_{42} + c_{61} + c_{62}) \;\le\; 39 + 373\,\varepsilon,
\]
and hence $\langle J \omega(a_t) / L_t \rangle \le \frac{39}{119} + O(\frac{\log(2 J)}{J} + \frac{1}{M})$. $\blacksquare$

---

## 3. Comparison Table Across $\sigma_* \in (0, 1]$ and Tightness of $39/119$

From [ELLIPTIC_Q6_RESULT.json](../../experiments/cp239_gemini/ELLIPTIC_Q6_RESULT.json):

| $\sigma_* = \frac{\log M}{\log N}$ | Q4 ([QUADRATIC_AUDIT.md](QUADRATIC_AUDIT.md)) | Q5 ([Q5_WIDTH_AND_ATG.md](Q5_WIDTH_AND_ATG.md)) | **Q6 (exact LP)** | **Q6 (decimal)** |
|---|---|---|---|---|
| $1/10$ | $0.371795$ | $52/140 = 0.371429$ | $468/1277$ | $0.366484$ |
| $1/5$ | $0.368421$ | $11/30 = 0.366667$ | $88/247$ | $0.356275$ |
| $1/4$ | $0.366667$ | $4/11 = 0.363636$ | $48/137$ | $0.350365$ |
| $1/3$ | $0.363636$ | $5/14 = 0.357143$ | $18/53$ | $0.339623$ |
| $2/5$ | $0.361111$ | $7/20 = 0.350000$ | $75/224$ | $0.334821$ |
| $9/20$ | $0.359155$ | $12/35 = 0.342857$ | $255/773$ | $0.329884$ |
| **$1/2$ ($M = H$)** | $0.357143$ | $1/3 = 0.333333$ | **$39/119$** | **$0.327731$** |
| **$1$** | $0.333333$ | $1/3 = 0.333333$ | **$39/119$** | **$0.327731$** |

**Tightness of $39/119$:** The bound $39/119$ is achieved with zero shortfall by the symbolic stationary factorization model:
- $A^{(2)}$ ($c_2 = 24/119$, $x_2 = 57/119$): $15/119$ rising primes of log $K$ (each $\sigma(p^2) = q_1 q_2$ of log $K$ into $A^{(41)} \cup A^{(61)}$) and $9/119$ non-rising primes of log $\frac{3}{2} K$ (each $\sigma(p^2) = q_1 q_2 q_3$ of log $K$ into $A^{(41)}$);
- $A^{(41)}$ ($c_{41} = 14/119$, $x_{41} = 56/119$, all log $K$): $9/119$ factor as $\Phi_5(p) = q_1 q_2 q_3$ ($\frac{3}{2} K, \frac{3}{2} K, K$ in $A^{(2)}$) and $5/119$ factor as $\Phi_5(p) = q_1 q_2 q_3 r$ ($K, K, K$ in $A^{(2)}$ and $K$ in $A^{(61)}$);
- $A^{(61)}$ ($c_{61} = 1/119$, $x_{61} = 6/119$, all log $K$): each receives $1$ slot from $A^{(2)}$ and $5$ slots from $A^{(41)}$, and factors as $\Phi_7(r) = q_1 \cdots q_6$ (all log $K$ in $A^{(2)}$).

This model satisfies all size, mod-$3$, mod-$4$, mod-$5$, mod-$7$, Q1, Quartic Injection, and Subset-Collision constraints simultaneously.
