# Cp282. Stewart-exponent ceilings, unrestricted sub-critical target exclusion, and two-step caps on Type-II atoms

Unconditional solo solver paper results (Phase 2, Route 3; independent audit pending). No `abc` hypothesis, width bound, or exponent bound is used. This note combines [cp277 CONDENSATION.md](../cp277_draft/CONDENSATION.md) (audited in `cp279`), [cp208 SEPARATION.md](../cp208/SEPARATION.md) §1, [cp210 LOG_PROFILE.md](../cp210/LOG_PROFILE.md), and [Stewart (2013), Acta Math. 211, Theorem 2, eq. (9)](https://projecteuclid.org/journals/acta-mathematica/volume-211/issue-2/On-divisors-of-Lucas-and-Lehmer-numbers/10.1007/s11511-013-0105-y.pdf#page=4) to establish four new unconditional condensation and Type-II atom obstructions:

1. **Universal Stewart Exponent Ceiling (Theorem 1).** On any large-exponent transfer $m_{pq}\log q \ge \delta x_p$ into an odd prime $q$, the factor $\log p$ cancels identically in Stewart's Theorem 2 (9), forcing $e \le \frac{2}{\delta} q (\log q)\exp(-b(q)/52)$ and $q \ge \frac{\delta}{2} e \exp(b(e)/53)$ for **every** prime $p$ of **arbitrary** size (macroscopic or diffuse).
2. **Unrestricted-Exponent Sub-Critical Target Exclusion & Growing-$K$ Joint Cap (Theorem 2).** For any fixed $K \ge 1$ and $c \in (0, 1/52)$, **all** prime powers $p^e \parallel a$ with $p \le L$ (**arbitrary** exponents $e \ge 1$, **no** diffuse hypothesis — including macroscopic atoms) contribute $o(L)$ total mass to any $K$ odd targets $q_1, \dots, q_K \le L \exp(c\, b(L))$. For every fixed $B \ge 1$, all large-exponent rows with $p \le L^B$ likewise contribute $o(L)$. Meanwhile `cp277` (2) for bounded exponents $e \le E$ extends verbatim to slowly growing target counts $K(L) = o(\min(\log L, \log(L/X)))$ (in particular $K(L) = o(\log L)$ whenever $X \le L^{1-\eta}$).
3. **Logarithmic Mass Floor and Coupled Window for Polynomial Targets (Theorem 3).** Upgrades `cp277` §3 Item 2 for polynomial targets $q \le L^A$ from $x_p = L^{1-o(1)}$ to the logarithmic floor $x_p \gg_{\eta, A} (L \log\log L)/\log L$ (at most $O_{\eta, A}(\log L / \log\log L)$ eligible rows) together with the coupled exponent ceiling $\log d_p \ll_{\eta, A} (\log L)/\psi$ on rows with $x_p \le L/\psi$.
4. **Pointwise and Time-Averaged Two-Step Caps on Sub-Critical Type-II Atoms (Theorem 4).** On **every** actual orbit $a_t = \sigma^t(n)$ ($n > 1$, with **no** zero-slope hypothesis), for every fixed rank cutoff $K \ge 1$, the top-$K$ odd prime powers $A_t(K)$ with $q \le L_t \exp(b(L_t)/600)$ obey the pointwise consecutive-date repulsion $\alpha_t(K) + \alpha_{t+1}(K) \le 1 + o_K(1)$ and time-average bound $\limsup_{T\to\infty} \frac{1}{T}\sum_{t<T} \alpha_t(K) \le 1/2$. On any zero-slope subsequence $L_{T_j}/T_j \to 0$ whose prime mass stays polynomial-size on average, the cap on atoms $q \le L_t$ sharpens unconditionally to **$1/3$**.

Exact algebraic identities and prime-packet LTE/Stewart checks are recorded in [verify_cp282.py](../../experiments/cp282/verify_cp282.py) ([RESULT.json](../../experiments/cp282/RESULT.json)).

---

## 1. Notation and Statements

Let $a > 1$, $L = \log a$, and for each full prime power $p^e \parallel a$ set $d = e + 1$, $x_p = e \log p$, $U_e(p) = 1 + p + \dots + p^e$, and $m_{pq} = v_q(U_e(p))$ for odd prime $q \mid \sigma(a)$. Put $b(u) := (\log u)/(\log\log u)$ for $u > e^e$, and for a list of $K$ distinct odd targets $q_1, \dots, q_K$ set $B_p := \sum_{j=1}^K m_{pq_j} \log q_j$.

**Theorem 1 (Universal Stewart exponent ceiling).** Fix $\delta \in (0, 1)$. There exists a threshold $E_\delta \ge 2$ depending only on $\delta$ such that for **every** integer $a > 1$, **every** prime power $p^e \parallel a$ with $e \ge E_\delta$ (arbitrary base prime $p$, macroscopic or diffuse), and **every** odd prime $q \mid \sigma(a)$ satisfying $m_{pq} \log q \ge \delta x_p$,
\[
   e \;\le\; \frac{2}{\delta}\, q (\log q) \exp\!\left(-\frac{b(q)}{52}\right), \qquad
   q \;\ge\; \frac{\delta}{2}\, e \exp\!\left(\frac{b(e)}{53}\right). \tag{1}
\]

**Theorem 2 (Sub-critical target exclusion and growing-$K$ bounded-exponent cap).**
1. *(Unrestricted exponents on $p \le L$.)* Fix $K \ge 1$ and $c \in (0, 1/52)$. Along any sequence $a > 1$ with $L = \log a \to \infty$ and any choice of $K$ distinct odd primes $q_1, \dots, q_K \le L \exp(c\, b(L))$,
   \[
      \sum_{\substack{p^e \parallel a \\ p \le L}} \sum_{j=1}^K m_{pq_j} \log q_j \;=\; o(L). \tag{2}
   \]
2. *(Large exponents on polynomial primes $p \le L^B$.)* Fix $K \ge 1$, $B \ge 1$, $c \in (0, 1/52)$, and $\eta > 0$. There exists $E = E(K, \eta)$ such that for all $q_1, \dots, q_K \le L \exp(c\, b(L))$,
   \[
      \sum_{\substack{p^e \parallel a \\ p \le L^B,\ e \ge E}} \sum_{j=1}^K m_{pq_j} \log q_j \;\le\; \eta L + o_{K, B, c, \eta}(L). \tag{3}
   \]
   In particular, all uniformly diverging-exponent inputs with $p \le L^B$ (atomic or diffuse) contribute $o(L)$.
3. *(Growing target count $K(L)$ in `cp277` (1)–(2).)* Fix $E \ge 1$. For any set $I$ of rows with $e \le E$ and $x_p \le X = L/\psi(L)$ ($\psi(L) \to \infty$), and any sequence of $K = K(L)$ distinct odd targets satisfying $K(L) = o\bigl(\min(\log L,\ \log \psi(L))\bigr)$ (in particular $K(L) = o(\log L)$ whenever $X \le L^{1-\eta}$ for fixed $\eta > 0$),
   \[
      \sum_{p \in I} \Bigl(B_p - (\log p - \log L)_+\Bigr)_+ \;=\; o(L). \tag{4}
   \]

**Theorem 3 (Sharp logarithmic floor and exponent-mass coupling for polynomial targets).** Fix $A \ge 1$ and $\delta \in (0, 1)$, and let $E_\delta$ be as in `cp277` §2. For any odd prime $q \le L^A$ ($L$ sufficiently large):
1. All rows with $e \ge E_\delta$ and $x_p \le X$ contribute at most $\delta L + O\!\left(X \frac{A \log L}{\log\log L}\right)$ to $q$. In particular, any diverging-exponent contribution from rows with $x_p = o\!\left(\frac{L \log\log L}{\log L}\right)$ is $o(L)$, so non-vanishing mass must concentrate on at most $O_{\eta, A}\!\left(\frac{\log L}{\log\log L}\right)$ rows obeying $x_p \gg_{\eta, A} \frac{L \log\log L}{\log L}$.
2. For every $\psi \in [1, \frac{\log L}{\log\log L}]$ and every $C > 0$, all rows with $e \ge E_\delta$, $x_p \le L/\psi$, and $\log d_p \ge C A (\log L)/\psi$ contribute at most $\delta L + O(L/C)$ to $q$. Thus any diffuse diverging-exponent family ($X = L/\psi(L)$, $\psi(L) \to \infty$) feeding $q \le L^A$ concentrates inside the coupled window
   \[
      x_p \in \left[c \frac{L \log\log L}{\log L},\ \frac{L}{\psi(L)}\right], \qquad
      \log d_p \le C \frac{\log L}{\psi(L)}, \qquad
      \log p \ge L^{1 - O(1/\psi(L))}. \tag{5}
   \]

**Theorem 4 (Unconditional two-step caps on sub-critical Type-II atoms).** Fix a seed $n > 1$, let $a_t = \sigma^t(n)$, $L_t = \log a_t$, and fix a rank cutoff $K \ge 1$. Let $S_t(K)$ denote the $K$ largest-mass odd prime powers in $a_t$, and set
\[
   A_t(K) := \left\{ q \in S_t(K) : q \le L_t \exp\!\left(\frac{b(L_t)}{600}\right) \right\}, \qquad
   A_t^{\le L}(K) := \left\{ q \in S_t(K) : q \le L_t \right\},
\]
with log-mass shares $\alpha_t(K) := L_t^{-1}\sum_{q \in A_t(K)} x_{t,q}$, $\alpha_t^{\le L}(K) := L_t^{-1}\sum_{q \in A_t^{\le L}(K)} x_{t,q}$, and total prime-cutoff share $\mu_t(Y) := L_t^{-1}\sum_{p \le Y} x_{t,p}$.
1. *(Unconditional pointwise and time-average bounds for **every** orbit $n > 1$, no zero-slope hypothesis.)* As $t \to \infty$,
   \[
      \alpha_t(K) + \mu_{t+1}\!\left(L_{t+1}\exp\!\left(\frac{b(L_{t+1})}{600}\right)\right) \;\le\; 1 + o_K(1), \qquad
      \alpha_{t+1}(K) + \mu_t(L_t) \;\le\; 1 + o_K(1). \tag{6}
   \]
   In particular, $\alpha_t(K) + \alpha_{t+1}(K) \le 1 + o_K(1)$ at every pair of consecutive large dates, and
   \[
      \limsup_{T \to \infty} \frac{1}{T} \sum_{t < T} \alpha_t(K) \;\le\; \frac{1}{2}. \tag{7}
   \]
2. *(Sharpened polynomial-prime cap on zero-slope subsequences.)* Along any zero-slope subsequence $L_{T_j}/T_j \to 0$ and for every fixed $B \ge 1$,
   \[
      \limsup_{j \to \infty} \frac{1}{T_j} \sum_{t < T_j} \alpha_t^{\le L}(K) \;\le\;
      \frac{B - 1}{3 B - 1} + \frac{B + 1}{3 B - 1}\left(1 - \liminf_{j \to \infty} \frac{1}{T_j} \sum_{t < T_j} \mu_t(L_t^B)\right). \tag{8}
   \]
   In particular, if primes stay polynomial-size on average ($\lim_{B \to \infty} \liminf_j \frac{1}{T_j}\sum_{t < T_j} \mu_t(L_t^B) = 1$, i.e. $u < \infty$ almost surely in `cp210`), then
   \[
      \limsup_{j \to \infty} \frac{1}{T_j} \sum_{t < T_j} \alpha_t^{\le L}(K) \;\le\; \frac{1}{3}. \tag{9}
   \]

---

## 2. Proofs

### 2.1. Proof of Theorem 1

By [Stewart (2013), Acta Math. 211, Theorem 2, eq. (9)](https://projecteuclid.org/journals/acta-mathematica/volume-211/issue-2/On-divisors-of-Lucas-and-Lehmer-numbers/10.1007/s11511-013-0105-y.pdf#page=4) (cf. [cp118 STEWART_CUTOFF.md](../cp118/solver/coordinator/STEWART_CUTOFF.md) and [cp208 SEPARATION.md](../cp208/SEPARATION.md) §1), there exists an absolute constant $q_0 \ge 100$ (uniform across all primes $p$ since $\omega(p \cdot 1) = 1$) such that for every distinct pair of primes $p \ne q$ with $q \ge q_0$ and every integer $h \ge 2$ with $q \nmid h$,
\[
   v_q(p^h - 1) \;<\; q \exp\!\left(-\frac{b(q)}{52}\right) \log p. \tag{10}
\]
Choose $E_\delta \ge \max(E_\delta^{\rm cp277}, \frac{2}{\delta} q_0)$ sufficiently large in terms of $\delta$, where $E_\delta^{\rm cp277}$ ensures $\log(e+1) < \frac{\delta}{2} e \log 2$ for all $e \ge E_\delta$.

Let $p^e \parallel a$ with $e \ge E_\delta$ and $m_{pq}\log q \ge \delta x_p$ for an odd prime $q \mid \sigma(a)$. Necessarily $p \ne q$. Set $d = e + 1$ and $h_p = \operatorname{ord}_q(p)$. As in [cp277](../cp277_draft/CONDENSATION.md) §2, LTE gives $m_{pq} = v_q(d)$ if $h_p = 1$, which would yield $m_{pq}\log q \le \log d < \frac{\delta}{2} x_p$, contradiction. Hence $h_p \ge 2$, $h_p \mid \gcd(q-1, d)$ (in particular $q \nmid h_p$ and $q > h_p$), and $m_{pq} = v_q(p^{h_p} - 1) + v_q(d)$. Subtracting $v_q(d)\log q \le \log d < \frac{\delta}{2} x_p$ yields
\[
   \frac{\delta}{2} e \log p = \frac{\delta}{2} x_p \le v_q(p^{h_p} - 1)\log q < h_p \log p \implies h_p > \frac{\delta}{2} e \implies q > h_p > \frac{\delta}{2} E_\delta \ge q_0.
\]
Applying (10) with $h = h_p$ gives
\[
   \frac{\delta}{2} e \log p \;\le\; v_q(p^{h_p} - 1) \log q \;<\; q (\log q) \exp\!\left(-\frac{b(q)}{52}\right) \log p.
\]
Dividing both sides by $\log p > 0$ proves the first inequality of (1).

For the second inequality of (1): if $q \ge e^2$, it holds trivially for large $E_\delta$. If $\frac{\delta}{2} e < q < e^2$, then $\log q < 2 \log e$ and (since $b(u)$ is increasing on $(e^e, \infty)$) $b(q) \ge b(\frac{\delta}{2} e) = b(e) - O_\delta(1/\log\log e)$. Rearranging the first inequality gives
\[
   q \;\ge\; \frac{\delta}{4 \log e}\, e \exp\!\left(\frac{b(e)}{52} - O_\delta\!\left(\frac{1}{\log\log e}\right)\right) \;\ge\; \frac{\delta}{2}\, e \exp\!\left(\frac{b(e)}{53}\right)
\]
after increasing $E_\delta$ in terms of $\delta$. $\square$

### 2.2. Proof of Theorem 2

**Parts 1 and 2.** Fix $K \ge 1$, $B \ge 1$, $c \in (0, 1/52)$, and $\eta > 0$. Set $\delta := \min(\eta, 1/2)$, $\delta' := \delta / K$, and $E := E_{\delta'}$ from Theorem 1 (also satisfying `cp277` §2 for $\delta'$). Pick $\theta \in (52 c, 1)$, so $\kappa := \theta/52 - c > 0$.

Consider all rows $p^e \parallel a$ with $p \le L^B$ and $e \ge E$:
- Unselected rows ($B_p < \delta x_p$) contribute at most $\delta \sum_p x_p \le \delta L \le \eta L$.
- Each selected row ($B_p \ge \delta x_p$) sends at least $\delta' x_p$ to some target $q_j$ ($1 \le j \le K$). Fix $j \in \{1, \dots, K\}$ and consider all rows with $p \le L^B$, $e \ge E_{\delta'}$, and $m_{pq_j}\log q_j \ge \delta' x_p$:
  - *If $q_j \le L^\theta$:* Since $h_p < q_j \le L^\theta$ and $\frac{\delta'}{2} x_p < h_p \log p \le L^\theta B \log L$, every such row obeys $x_p \le X_1 := \frac{2 K B}{\delta} L^\theta \log L$. By `cp277` (6) with $\omega(q_j - 1) \ll \log L$, their total contribution to $q_j$ is $\ll X_1 \log L \ll_{K,B,\delta} L^\theta (\log L)^2 = o(L)$.
  - *If $L^\theta < q_j \le L \exp(c\, b(L))$:* For $L > e^{e/\theta}$, we have $\log\log(L^\theta) = \log\log L + \log\theta < \log\log L$, so
    \[
       b(q_j) > b(L^\theta) = \frac{\theta \log L}{\log\log L + \log\theta} > \theta b(L).
    \]
    By Theorem 1, every selected row with $p \le L^B$ satisfies
    \[
       x_p = e \log p \;\le\; \frac{2 K B}{\delta} q_j (\log q_j) \exp\!\left(-\frac{b(q_j)}{52}\right) \log L \;\le\; \frac{4 K B}{\delta} L (\log L)^2 \exp(-\kappa b(L)) =: X_2.
    \]
    Applying `cp277` (6) with $\omega(q_j - 1) \ll \frac{\log L}{\log\log L}$ bounds their total contribution to $q_j$ by $\ll X_2 \frac{\log L}{\log\log L} \ll_{K, B, \delta} L \frac{(\log L)^3}{\log\log L} \exp(-\kappa b(L)) = o(L)$.
Summing over $j = 1, \dots, K$ proves (3).

For Part 1 ($p \le L$, arbitrary $e \ge 1$): split at $E = E_{\eta/K}$. Rows with $e \ge E$ contribute $\le \eta L + o_{K,c,\eta}(L)$ by (3) with $B = 1$. Rows with $e < E$ satisfy $x_p \le E \log L = o(L)$ and $(\log p - \log L)_+ = 0$, so `cp277` (2) bounds their contribution by $o_{K, E}(L)$. Letting $\eta \to 0$ proves (2).

**Part 3 (growing $K(L)$).** Track the exact $K$-dependence in the proof of `cp277` (1)–(2):
- In `cp277` (1), on each geometric shell $y = \log p \in [T, (1 + \epsilon/4)T)$ descending from $X$, rounding each $m_{pq_j}\log q_j$ down to a multiple $c_j \cdot \frac{\epsilon T}{4K}$ yields $\sum_{j=1}^K c_j \le S := \lfloor 8(E+1)K/\epsilon \rfloor$ (since $B_p \le (E+1)y \le 2(E+1)T$). The number of patterns is at most $\binom{S+K}{K} \le \left(\frac{e(S+K)}{K}\right)^K \le \left(\frac{25(E+2)}{\epsilon}\right)^K$. For each pattern and each $d \in \{2, \dots, E+1\}$, CRT gives at most $d^K$ residue classes modulo $Q$ ($\log Q > y$), contributing at most $2(E+1)T$ each. Summing $T$ geometrically ($\sum T \le \frac{5}{\epsilon} X$) yields
  \[
     \sum_{p \in I} \bigl(B_p - (1+\epsilon)\log p\bigr)_+ \;\le\; C_{E, \epsilon}^K X
  \]
  for a constant $C_{E, \epsilon}$ depending only on $E, \epsilon$.
- In `cp277` (2), fix $A > 1$ and $\epsilon \in (0, 1/4)$. Rows with $y > A\log L$ contribute at most $C_{E, \epsilon}^K X + (\epsilon + 1/A) L$. On $y \le A \log L$, partitioning into $\lceil A/\epsilon \rceil$ intervals $[T - \epsilon\log L, T]$ and rounding down to multiples of $\frac{\epsilon\log L}{K}$ gives at most $\left(\frac{3(E+2)A}{\epsilon}\right)^K$ patterns, at most $E(E+1)^K$ roots mod $Q$ per pattern, and at most $1 + L^{1-\epsilon}$ integers $< e^T$ per residue class, for a total of at most $C_{E, A, \epsilon}^K L^{1-\epsilon}\log L$ from rows with excess $> 3\epsilon\log L$, while all remaining rows with $y \le A\log L$ contribute at most $O_E(\sqrt L \log L) + 6\epsilon L$.

Whenever $X = L/\psi(L)$ ($\psi(L) \to \infty$) and $K(L) = o\bigl(\min(\log L,\ \log\psi(L))\bigr)$, both $C_{E,\epsilon}^{K(L)} X = o(L)$ and $C_{E,A,\epsilon}^{K(L)} L^{1-\epsilon}\log L = o(L)$ for every fixed $A > 1$ and $\epsilon \in (0, 1/4)$. Letting $A \to \infty$ and $\epsilon \to 0$ yields (4). $\square$

### 2.3. Proof of Theorem 3

Let $q \le L^A$ be an odd prime.
1. Every $q \le L^A$ satisfies $\omega(q - 1) \ll \frac{\log q}{\log\log(3 + q)} \ll \frac{A \log L}{\log\log L}$. For rows with $e \ge E_\delta$ and $x_p \le X$, unselected rows ($m_{pq}\log q < \delta x_p$) contribute at most $\delta L$, while selected rows contribute $\ll X \omega(q - 1) \ll X \frac{A \log L}{\log\log L}$ by `cp277` (6). Since $\sum_p x_p = L$, there are at most $O_{\eta, A}(\log L / \log\log L)$ rows with $x_p \gg_{\eta, A} (L \log\log L)/\log L$.
2. For any $\psi \in [1, \frac{\log L}{\log\log L}]$ and $C > 0$, set $D := \exp(C A (\log L)/\psi) > e$ (for large $L$). Applying `cp277` (6) with $X = L/\psi$ and lower length cutoff $D$ bounds selected rows by $\ll \frac{L}{\psi} \cdot \frac{\log(q-1)}{\log D} \le \frac{L}{\psi} \cdot \frac{A\log L}{C A (\log L)/\psi} = \frac{L}{C}$. Combining Parts 1 and 2 on a diffuse family with $X = L/\psi(L)$ ($\psi(L) \to \infty$) yields $\log p = x_p / e_p \ge \frac{c L \log\log L}{(\log L) L^{C A / \psi(L)}} = L^{1 - O(1/\psi(L))}$, proving (5). $\square$

### 2.4. Proof of Theorem 4

For any integer $a_t > 1$ with $a_{t+1} = \sigma(a_t)$ and $g_t = L_{t+1} - L_t = \sum_p g_{t,p} > 0$, exact additivity of valuations gives $x_{t+1, r} = \sum_p v_r(U_{e_p}(p))\log r$ and $\sum_r v_r(U_{e_p}(p))\log r = x_{t,p} + g_{t,p}$. Hence for **any** subsets $Q \subset \{p \mid a_t\}$ and $R \subset \{r \mid a_{t+1}\}$,
\[
   \frac{1}{L_{t+1}} \sum_{r \in R} x_{t+1, r} \;\le\; \frac{1}{L_t} \sum_{p \in Q} \sum_{r \in R} v_r(U_{e_p}(p))\log r + \left(1 - \frac{1}{L_t} \sum_{p \in Q} x_{t,p}\right) + \frac{g_t}{L_t}. \tag{11}
\]
Because $a_t$ is strictly increasing, $L_t \to \infty$; by Gronwall's bound $\sigma(a_t)/a_t \ll \log\log a_t$, we have $g_t \le \log(1 + L_t) = o(L_t)$ uniformly as $t \to \infty$ for every fixed seed $n > 1$. Thus $L_{t+1}/L_t \to 1$ and $b(L_{t+1}) = b(L_t) + o(1)$ uniformly. In particular, for all sufficiently large $t$, $L_{t+1}\exp(b(L_{t+1})/600) \le L_t \exp(b(L_t)/200)$.

**Part 1 (arbitrary orbit $n > 1$).**
- *First inequality of (6):* Take $Q = A_t(K)$ and $R = \{r \mid a_{t+1} : r \le R_{t+1}\}$ where $R_{t+1} := L_{t+1}\exp(b(L_{t+1})/600)$. Fix $\epsilon > 0$. Any $q \in A_t(K)$ with $x_{t,q} \le \frac{\epsilon}{K} L_t$ contributes at most $\frac{\epsilon}{K} L_t + g_{t,q}$ to $R$. For any $q \in A_t(K)$ with $x_{t,q} > \frac{\epsilon}{K} L_t$, we have $q \le L_t \exp(b(L_t)/600)$, so $\log q \le (1 + o(1))\log L_t$ and $d_q = e_q + 1 > \frac{\epsilon L_t}{K \log q} \gg_{K, \epsilon} L_t / \log L_t$. Consequently $\log d_q \ge \log L_t - \log\log L_t - O_{K,\epsilon}(1)$ and $\log\log d_q \le \log\log L_t$, giving $b(d_q) \ge b(L_t) - 1 - o(1)$. Applying [cp208 SEPARATION.md](../cp208/SEPARATION.md) (1) ($S(q, d_q) \ll \sqrt{d_q} (\log q) \exp(-b(d_q)/1000)$):
  \[
     \sum_{r \le R_{t+1}} v_r(U_{e_q}(q))\log r \;\le\; \sqrt{R_{t+1}}\, S(q, d_q)
     \;\ll_{K, \epsilon}\; L_t (\log L_t)^{1/2} \exp\!\left(\left(\frac{1}{1200} - \frac{1}{1000}\right) b(L_t)\right) = o_{K, \epsilon}(L_t),
  \]
  since $\frac{1}{1200} - \frac{1}{1000} = -\frac{1}{6000} < 0$. Summing over the $\le K$ primes in $A_t(K)$ and letting $\epsilon \to 0$ gives $o_K(L_t)$ total transfer from $A_t(K)$ to $R$. Plugging into (11) yields the first inequality of (6).
- *Second inequality of (6):* Take $Q = \{p \mid a_t : p \le L_t\}$ and $R = A_{t+1}(K)$. Since $|A_{t+1}(K)| \le K$ and every $q \in A_{t+1}(K)$ obeys $q \le L_t \exp(b(L_t)/200)$ for large $t$, Theorem 2 Part 1 bounds the transfer from $Q$ to $A_{t+1}(K)$ by $o_K(L_t)$. Plugging into (11) yields the second inequality of (6).
- Since $\alpha_{t+1}(K) \le \mu_{t+1}(R_{t+1})$, the first inequality of (6) immediately implies $\alpha_t(K) + \alpha_{t+1}(K) \le 1 + o_K(1)$ pointwise as $t \to \infty$. Averaging over $0 \le t < T$ gives (7).

**Part 2 (zero-slope subsequence $L_{T_j}/T_j \to 0$).**
Fix $B \ge 1$ and $\epsilon > 0$, and let $E = E(K, \epsilon)$ from Theorem 2 Part 2 (with $c = 1/200$). At any large **odd-square** date $t$ (all $e_p \ge 2$), partition all prime powers $p^e \parallel a_t$ into four disjoint sets and bound their transfer into $A_{t+1}(K)$:
1. $p \le L_t$: contributes $o_K(L_t)$ by Theorem 2 Part 1.
2. $L_t < p \le L_t^B$ with $e_p \ge E$: contributes $\le \epsilon L_t + o_{K, B, \epsilon}(L_t)$ by Theorem 2 Part 2.
3. $L_t < p \le L_t^B$ with $2 \le e_p < E$: every row obeys $x_{t,p} \le E B \log L_t = o(L_t)$ automatically, and $(\log p - \log L_t)_+ \le (1 - 1/B)\log p \le \frac{B-1}{2B} x_{t,p}$ since $e_p \ge 2$. By `cp277` (2), these rows together contribute at most $\frac{B-1}{2B}\bigl(\mu_t(L_t^B) - \mu_t(L_t)\bigr) L_t + o_{K, B, \epsilon}(L_t)$.
4. $p > L_t^B$: contributes at most $\bigl(1 - \mu_t(L_t^B)\bigr) L_t + g_t$.

Using $\alpha_{t+1}^{\le L}(K) \le \alpha_{t+1}(K)$ and $\mu_t(L_t) \ge \alpha_t^{\le L}(K)$ together with the exact identity
\[
   \bigl(1 - \mu_t(L_t^B)\bigr) + \frac{B - 1}{2 B}\bigl(\mu_t(L_t^B) - \mu_t(L_t)\bigr)
   \;\le\; \frac{B - 1}{2 B} + \frac{B + 1}{2 B}\bigl(1 - \mu_t(L_t^B)\bigr) - \frac{B - 1}{2 B}\,\alpha_t^{\le L}(K),
\]
we obtain at every large odd-square date $t$:
\[
   \alpha_{t+1}^{\le L}(K) + \frac{B - 1}{2 B}\,\alpha_t^{\le L}(K) \;\le\;
   \frac{B - 1}{2 B} + \frac{B + 1}{2 B}\bigl(1 - \mu_t(L_t^B)\bigr) + \epsilon + o_{K, B, \epsilon}(1) + \frac{g_t}{L_t}. \tag{12}
\]
By [cp201 §1](../cp201/SLOW.md) / [cp210 §2](../cp210/LOG_PROFILE.md), non-odd-square dates before $T_j$ number $O(L_{T_j}) = o(T_j)$ along a zero-slope subsequence, contributing $o(1)$ to the time average of (12). Averaging (12) over $0 \le t < T_j$, dividing by $1 + \frac{B-1}{2B} = \frac{3B - 1}{2B}$, and letting $\epsilon \to 0$ yields (8). Letting $B \to \infty$ under $\lim_{B\to\infty}\liminf_j \overline{\mu}(L^B) = 1$ gives (9). $\square$

---

## 3. Scope and Remaining Obstruction

- Theorems 1–4 are **completely unconditional** (no `abc`, no bounded width, no bounded exponent) and tighten the condensation and Type-II atom boundaries of `cp277` and `cp210` up to the sub-exponential Stewart barrier $L \exp(c\, b(L))$.
- **What remains open on Route 3:**
  1. Super-critical Type-II atoms $q \in [L^{1+\epsilon}, \exp(o(L))]$ (such as a cycle between $r \approx L^2$ and $s \approx L^{1.5}$ via huge Wieferich valuations $s^{L/\log L} \mid r^{L/\log L} - 1$) remain open unconditionally (blocked only by `abc` via `cp210` $v + v' \le 1$).
  2. The all-diffuse regime ($\alpha_t(K) \to 0$ for all $K$) is untouched by atomic target caps.
  3. On polynomial targets $q \le L^A$ with $q > L \exp(b(L)/52)$, up to $O(\log L / \log\log L)$ diffuse diverging-exponent rows inside the coupled window (5) can still pass `cp277` (6).
