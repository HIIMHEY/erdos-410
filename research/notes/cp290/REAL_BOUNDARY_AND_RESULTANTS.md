# Cp290. Universal Resultant Collision Exclusion, the Real-Weight $\lambda = 1/16$ & $\lambda = 1/32$ Boundary Theorem, and Linear Integer-Slot Residence through $s = 43$

Solo Gemini solver paper proofs and exact standalone computations, following the sealed pre-repair audit [cp289](../cp289/AUDIT_CP285_288.md). Independent audit pending; no Lean formalisation or Comparator check is claimed here. All estimates concern actual inclusive divisor-sum intervals $a_0, \dots, a_N$ ($a_0 > 1$, $a_{t+1} = \sigma(a_t)$, $H = \log a_N$). Both fixed-seed unconditional exponential growth and full Erdős #410 remain open.

This note establishes three main results, generalizing [cp280](../cp280/SEPARATION_REPAIR.md) and [cp288](../cp288/INTEGER_SLOTS.md) both qualitatively (removing the integer-weight restriction at the exact $\lambda = 1/16$ and $\lambda = 1/32$ boundaries) and quantitatively (extending integer-slot linear residence from $s \le 35$ to $s \le 43$, and introducing universal discrepancy/resultant obstructions valid for arbitrary real weights, width, and exponents):

1. **Theorem 1 (Pure Paper — Universal Ultra-Tight Discrepancy, Resultant Collision, and Prime-Packet Chain Exclusion).** On the `cp278` §3 (6) ultra-tight prefix $[0, W]$ of *any* real-weight orbit (arbitrary width, arbitrary bounded exponents, arbitrary positive real balanced weights $w_{ti} \in [\lambda, 1]$ with finite minimum set $\mathcal M$, $m = \min \mathcal M$), no edge $p \to q$ with $w_p = w_q = w$ and multiplicity $k \ge 1$ can violate $(e_p - k) w \ge (e_p - k + 1) m$; no two distinct suppliers $p_1 \ne p_2$ with $w_{p_1} = w_{p_2} = w$ can share a target prime $q$ of weight $v > e_1 e_2(w - m)$ (in particular, **no two minimum-weight primes can ever share a prime target**, and **no layer on $[0, W)$ can have all weights equal to $m$**); and no fixed-length directed chain of prime packets starting at weight $m$ can hit weight $m$. Even with zero column tests (`--bare` mode), these paper obstructions annihilate integer totals $S = 16, 18, 20$ (and default $S = 22$) to zero.
2. **Theorem 2 (Real-Weight $\lambda = 1/16$ and $\lambda = 1/32$ Boundary Theorem — Arbitrary Real Weights).** For *arbitrary* positive real balanced weights $w_{ti} \ge \lambda$ (no integer-weight restriction, arbitrary irrational weights and switching):
   - at $\lambda = 1/16$ (with **no** finite minimum-set assumption $\mathcal M$): $N = O(\log(2 + H))$ with an absolute constant;
   - at $\lambda \ge 1/32$ (with layer minima in a finite set $\mathcal M$): $N = O_{\mathcal M}(1 + H)$ (closing the exact $\lambda = 1/32$ boundary where `cp280` Theorem 1 jumped from $O(1 + H)$ to $O((1 + H)^2)$);
   - for general $\lambda > 0$ (with layer minima in $\mathcal M$): $N \ll_{\lambda, \mathcal M} (1 + H)^{\lceil 1/(16\lambda) \rceil - 1}$ (dropping `cp280` Theorem 1 part 2's exponent strictly by $1$ at every boundary $\lambda = 1/(16 k)$).
3. **Theorem 3 (Weak-Closeness Integer-Slot Exclusion at $s = 18, 20$ and Linear Residence through $s = 43$).** Combining composite cyclotomic factorization ($U_e(p) = \prod_{c \mid (e+1), c > 1} \Phi_c(p)$), the elementary **Quadratic Square-Parity Lemma** ($u^2 F(p_2) = v^2 F(p_1) \implies v > \frac{8}{3} p_1$), and 2-step joint modular stitching empties weak-closeness ($|x_{ti} - A| \le 10^{-5}$) weight graphs at $s = 16, 18, 20$. Consequently, for positive integer balanced weights of constant total $s$:
   $$N = O(\log(2 + H)) \quad (16 \le s \le 21), \qquad N = O(1 + H) \quad (22 \le s \le 43),$$
   with absolute constants, pushing `cp288`'s linear residence bound from $s \le 35$ to $s \le 43$.

---

## 1. Theorem 1 — Universal Ultra-Tight Discrepancy and Resultant Collision Exclusion

Let $a_0, \dots, a_N$ ($a_0 > 1$) be an actual inclusive divisor-sum interval with distinct prime labels $p_{ti}$, full merged exponents $e_{ti} \le E$, multiplicities $m_{tij} = v_{p_{t+1,j}}(U_{e_{ti}}(p_{ti}))$, and positive **real** balanced weights $w_{ti} \in [\lambda, 1]$ satisfying
$$\sum_j m_{tij} w_{t+1,j} = e_{ti} w_{ti}, \qquad \sum_i e_{ti} w_{ti} = 1.$$
Put $x_{ti} = (\log p_{ti}) / w_{ti}$. Assume on a prefix $[0, W]$ (with $W \le N - 2$, so every date $t \le W$ is an odd square with all exponents $e_{ti} \ge 2$ even) that there exist $m \in [\lambda, 1]$ ($m \le w_{ti}$ everywhere on $[0, W]$), $C > 0$, and $A > 0$ such that
$$|x_{ti} - A| \le C (N + 1) e^{-m A} \qquad (\forall\, 0 \le t \le W,\ \forall i), \tag{1}$$
with $\log(N + 1) = o(A)$ as $A \to \infty$. By [cp278 §3 (6)](../cp278_draft/CONNECTIONS.md) (audited at `cp279` and `cp284`), whenever layer minima lie in a finite set $\mathcal M$ with $m = \min \mathcal M$, (1) holds automatically on the prefix $[0, W]$ preceding $O_\lambda(1 + H)$ reserved disjoint connected intervals, with $A \gg_\lambda H$ and $\log N = o(H)$ uniformly from protected [cp238](../cp238_work/FINAL_VERIFICATION_AUDIT.md).

**Theorem 1.** *There is a threshold $A_1 = A_1(\lambda, E, C)$ (and $A_1(\lambda, E, C, d)$ for part (c)) such that whenever (1) holds with $A \ge A_1$ and $(N + 1) e^{-\eta A} \le 1$ (for a small $\eta > 0$ depending on the parameters below; automatic along any family with $\log(N+1) = o(A)$), every step $t \to t + 1$ in $[0, W)$ satisfies all three laws:*

1. **(Equal-Weight Discrepancy Bound.)** *For every directed edge $p \to q$ ($p \mid a_t$, $q \mid a_{t+1}$) with $w_p = w_q = w$, even exponent $e = e_p \ge 2$, and multiplicity $k = m_{pq} \ge 1$:*
   $$(e - k) w \;\ge\; (e - k + 1) m. \tag{2}$$
   *In particular, if $w_p = w_q = m$, no such edge can exist ($k = 0$); if $w_p = m$ and $e_p = 2$, then $U_2(p) = q$ must be a single prime packet of weight $2m$.*
2. **(Universal Resultant Collision Exclusion.)** *For every pair of distinct primes $p_1 \ne p_2$ at date $t$ with equal weight $w_{p_1} = w_{p_2} = w$ and even exponents $e_1, e_2 \ge 2$ sharing any common prime factor $q \mid \gcd(U_{e_1}(p_1), U_{e_2}(p_2))$ of weight $v = w_q$:*
   $$v \;\le\; e_1 e_2 (w - m). \tag{3}$$
   *In particular, **no two distinct minimum-weight primes ($w = m$) can ever share a prime target $q$** (of any weight or exponents), and **no date $t \in [0, W)$ can have $w_{ti} = m$ for all $i$**.*
3. **(Minimum-Weight Prime-Packet Chain Exclusion.)** *For any fixed $d \ge 1$, there is no directed path $p_0 \to p_1 \to \dots \to p_d$ in $[0, W]$ such that $w_{p_0} = w_{p_d} = m$ and $p_{r+1} = U_{e_r}(p_r)$ is a single prime packet for every $0 \le r \le d - 2$ (with $p_d \mid U_{e_{d-1}}(p_{d-1})$).*

### Proof

**(1)** Let $p \mid a_t, q \mid a_{t+1}$ have $w_p = w_q = w$ and $q^k \mid U_e(p)$ ($1 \le k \le e$). Since $U_e(p) \equiv 1 \pmod p$, we have $p \ne q$, so $\delta := p - q$ is a nonzero even integer. By (1),
$$|\delta| = q\left|e^{w(x_p - x_q)} - 1\right| \ll_{C} (N + 1) e^{(w - m) A},$$
while $q = e^{w A + o(1)}$, so $(1 + |\delta|)/q \ll (N + 1) e^{-m A} \to 0$. Expanding $U_e(q + \delta)$ by Taylor's theorem gives
$$U_e(q + \delta) \equiv T := \sum_{r = 0}^{k - 1} f_{e, r+1}(\delta)\, q^r \equiv 0 \pmod{q^k}, \qquad f_{e, r+1}(\delta) := \frac{U_e^{(r)}(\delta)}{r!} = \sum_{j = r}^{e} \binom{j}{r} \delta^{j - r} \in \mathbb{Z}[\delta].$$
Crucially, for every $0 \le r \le e - 1$ and every **even** integer $\delta$, the $j = r$ term equals $\binom{r}{r} = 1$ while every $j > r$ term is divisible by $\delta \in 2\mathbb{Z}$; hence
$$f_{e, r+1}(\delta) \equiv 1 \pmod 2 \qquad (\forall\, \delta \in 2\mathbb{Z}).$$
In particular, $f_{e, k}(\delta) \ne 0$ for every even integer $\delta$. Since $f_{e, k}$ is a polynomial of degree $e - k + 1$ with leading coefficient $\binom{e}{k - 1} \ge 1$ and never vanishes on $2\mathbb{Z}$, there exists a constant $c_{e, k} > 0$ depending only on $e, k$ such that $|f_{e, k}(\delta)| \ge c_{e, k}(1 + |\delta|)^{e - k + 1}$ for all $\delta \in 2\mathbb{Z}$. For every $0 \le r \le k - 2$, $|f_{e, r+1}(\delta)| q^r \le C_e (1 + |\delta|)^{e - r} q^r$, whose ratio to $c_{e, k}(1 + |\delta|)^{e - k + 1} q^{k - 1}$ is $O_e(((1 + |\delta|)/q)^{k - 1 - r}) = o(1)$. Hence for large $A$, the $r = k - 1$ term strictly dominates the lower terms, forcing $T \ne 0$ and
$$q^k \le |T| \le 2 C_e (1 + |\delta|)^{e - k + 1} q^{k - 1} \implies q \ll_e (1 + |\delta|)^{e - k + 1} \ll_{e, C} (N + 1)^{e - k + 1} e^{(e - k + 1)(w - m) A}.$$
Taking logarithms, dividing by $A$, and letting $A \to \infty$ (with $\log(N+1)/A \to 0$) yields $w \le (e - k + 1)(w - m)$, i.e., $(e - k) w \ge (e - k + 1) m$. (For $k = e$ this forces $0 \ge m$, impossible; for $w = m$ it forces $k \le 0$, impossible; for $w_p = m, e_p = 2$, every target has $w'_j > m$, so $\sum_j m_{pj} < 2$, forcing a single prime packet $U_2(p) = q$ with $w_q = 2m$.)

**(2)** Let $p_1 \ne p_2$ at date $t$ have $w_{p_1} = w_{p_2} = w$ and share a prime divisor $q \mid \gcd(U_{e_1}(p_1), U_{e_2}(p_2))$ of weight $v$. Set $\Delta := p_2 - p_1 \in 2\mathbb{Z} \setminus \{0\}$. By (1), $|\Delta| \ll_C (N + 1) e^{(w - m) A}$. Since $X = p_1$ is a common root modulo $q$ of the monic integer polynomials $U_{e_1}(X)$ and $U_{e_2}(X + \Delta)$, $q$ divides their Sylvester resultant
$$R_{e_1, e_2}(\Delta) := \operatorname{Res}_X\!\big(U_{e_1}(X),\; U_{e_2}(X + \Delta)\big) \in \mathbb{Z}[\Delta].$$
We claim $R_{e_1, e_2}(\Delta) \ne 0$ for every $\Delta \in 2\mathbb{Z} \setminus \{0\}$. Indeed, $R_{e_1, e_2}(\Delta) = 0$ iff there exist complex roots $\zeta_1$ of $U_{e_1}$ and $\zeta_2$ of $U_{e_2}$ with $\zeta_2 - \zeta_1 = \Delta$. Since every root of $U_e$ is a root of unity of odd order dividing $e + 1$ ($\ne 1$), $|\zeta_1| = |\zeta_2| = 1$, so $|\Delta| = |\zeta_2 - \zeta_1| \le 2$. Because $\Delta$ is a nonzero even integer, the only possibility is $|\Delta| = 2$, which forces $\zeta_2 = -\zeta_1$. Raising $\zeta_2 = -\zeta_1$ to the odd integer $L = \operatorname{lcm}(e_1 + 1, e_2 + 1)$ gives $1 = \zeta_2^L = (-\zeta_1)^L = (-1)^L \zeta_1^L = -1$, a contradiction. Therefore $R_{e_1, e_2}(\Delta)$ is a nonzero integer of degree $e_1 e_2$ in $\Delta$, giving
$$e^{v A + o(1)} = q \le |R_{e_1, e_2}(\Delta)| \ll_{e_1, e_2} (1 + |\Delta|)^{e_1 e_2} \ll_{e_1, e_2, C} (N + 1)^{e_1 e_2} e^{e_1 e_2 (w - m) A}.$$
Taking logarithms and dividing by $A$ gives $v \le e_1 e_2 (w - m)$. At $w = m$ this gives $v \le 0$, impossible. Finally, if a date $t \in [0, W)$ had $w_{ti} = m$ for all $i$, then the packets $U_{e_{ti}}(p_{ti})$ would be pairwise coprime (and width $1$ is immediate); since $a_{t+1} = \prod_i U_{e_{ti}}(p_{ti})$ is an odd square, every $U_{e_{ti}}(p_{ti})$ would be a perfect square, contradicting the Power Test for bounded $e \le E$ (and Ljunggren's 1943 theorem uniformly for all even $e \ge 2$ and $p > 3$).

**(3)** Suppose $p_0 \to p_1 \to \dots \to p_d$ has $w_{p_0} = w_{p_d} = m$ and $p_{r+1} = U_{e_r}(p_r)$ for $0 \le r \le d - 2$, with $p_d \mid U_{e_{d-1}}(p_{d-1})$. Put $\delta := p_0 - p_d \in 2\mathbb{Z}$ (allowing $\delta = 0$). By (1), $|\delta| \ll_C (N + 1)$. Inductively $p_r \equiv \Phi_r(\delta) \pmod{p_d}$ where $\Phi_0(\delta) = \delta$ and $\Phi_{r+1}(\delta) = U_{e_r}(\Phi_r(\delta))$, so $p_d \mid \Phi_d(\delta)$. For every even $e \ge 2$ and every $x \in \mathbb{Z}$, $U_e(x) = \sum_{j=0}^{e/2 - 1} x^{2j}(x^2 + x) + 1 \ge 1$ (since $x^2 + x \ge 0$ on $\mathbb{Z}$), so $\Phi_d(\delta) \ge 1$ is strictly positive. Meanwhile $\Phi_d(\delta) \ll_{E, d} (1 + |\delta|)^{E^d} \ll_{E, d, C} (N + 1)^{E^d} = e^{o(A)} < e^{m A + o(1)} = p_d$, a contradiction. $\blacksquare$

### Exact Demonstration on Bare $S = 16, 18, 20$ and Default $S = 22$
The standalone script [verify_ultra_tight.py](../../experiments/cp290/verify_ultra_tight.py) ([ULTRA_TIGHT_RECEIPT.json](../../experiments/cp290/ULTRA_TIGHT_RECEIPT.json)) independently checks:
- oddness of $f_{e, k}(\delta)$ across all `792` test triples ($2 \le e \le 16$ even, $1 \le k \le e$, $\delta \in 2\mathbb{Z} \cap [-10, 10]$) and exact SymPy resultant nonvanishing across `200` cases ($e_1, e_2 \in \{2,4,6,8\}$, $\Delta \in 2\mathbb{Z} \cap [-20, 20] \setminus \{0\}$);
- with **zero column tests** (`--bare` mode, dropping all three `cp288` column tests), Theorem 1 (1)–(3) + composite cyclotomic factorization (below) annihilate every global minimum $m_{\min} \ge 1$ for $S = 16$ (`m=1` stages `[356, 56, 39, 32]`, `pp=28`, mod `3 -> 8`, mod `5 -> 0`), $S = 18$ (`m=1` stages `[884, 135, 128]`, `pp=12`, mods `3,5,4,3,7,5 -> 0`), and $S = 20$ (`m=1` stages `[6258, 667, 639, 638]`, `pp=445`, mods `3,5,4,3,7 -> 0`), and in default mode annihilate $S = 22$ (`m=1` stages `[17435, 707, 540, 299, 288]`, `pp=20`, mod `3 -> 6`, mod `5 -> 0`).

---

## 2. Two Weak-Closeness Obstructions (Composite Cyclotomic Factorization & Quadratic Square-Parity)

Before proving Theorems 2 and 3, we record two general local filters that require **only** weak closeness ($|x_{ti} - A| \le 10^{-5}$ or height bounds), costing **no** extra suffix contraction beyond `cp288` §3:

1. **Composite Cyclotomic Factorization.** For any even exponent $e \ge 2$ and prime $p > e + 1$,
   $$U_e(p) = \prod_{\substack{c \mid (e + 1) \\ c > 1}} \Phi_c(p).$$
   The factors $\Phi_c(p)$ are pairwise coprime: if a prime $q$ divided both $\Phi_{c_1}(p)$ and $\Phi_{c_2}(p)$ ($c_1 \ne c_2$), then $q \mid \operatorname{Res}(\Phi_{c_1}, \Phi_{c_2}) \mid (e + 1)$, contradicting $q > e + 1$. Every prime factor $q \mid \Phi_c(p)$ has $\operatorname{ord}_q(p) = c$, so $q \equiv 1 \pmod \ell$ for **every** prime $\ell \mid c$; thus no target prime $q \mid \Phi_c(p)$ can have target exponent $b$ with $\ell \mid (b + 1)$ for any $\ell \mid c$. Moreover $\log \Phi_c(p) = \phi(c) \log p + O_e(p^{-1})$, so the prime powers of row $p$ must partition into disjoint prime subsets matching $\Phi_c(p)$ of leading weights $\phi(c) w_p$. For every prime-power $c = \ell^a$ ($\Phi_c(p) = U_{\ell - 1}(p^{\ell^{a-1}})$), the same Laurent expansion as `cp288` §2 (or Nagell–Ljunggren for $c = 3, 9$) shows $\Phi_c(p)$ is never a $k$-th power ($k > 1$) for large $p$, so the exponents assigned to $\Phi_c(p)$ have $\gcd = 1$.
2. **Quadratic Square-Parity Lemma.** Let $p_1 < p_2$ be two distinct odd primes with $e = 2$, $F(p_1) = \prod_j q_j^{m_{1,j}}$, and $F(p_2) = \prod_j q_j^{m_{2,j}}$ such that $m_{1,j} \equiv m_{2,j} \pmod 2$ for every $j$. Define the odd positive integers
   $$u := \prod_j q_j^{\max(0,\, (m_{1,j} - m_{2,j})/2)}, \qquad v := \prod_j q_j^{\max(0,\, (m_{2,j} - m_{1,j})/2)}.$$
   Then $u^2 F(p_2) = v^2 F(p_1)$ with $v > u \ge 1$. Multiplying by $4$ gives
   $$\big(u(2 p_2 + 1)\big)^2 - \big(v(2 p_1 + 1)\big)^2 = 3(v^2 - u^2).$$
   Because both $X = u(2 p_2 + 1)$ and $Y = v(2 p_1 + 1)$ are odd integers with $X > Y > 0$, we have $X - Y \ge 2$, hence
   $$3 v^2 > 3(v^2 - u^2) = (X - Y)(X + Y) \ge 2(2 Y + 2) > 8 v p_1 \implies v > \frac{8}{3} p_1. \tag{4}$$
   Consequently, under $|x_{ti} - A| \le 10^{-5}$ with $S \cdot 10^{-5} < \log(8/3) \approx 0.9808$ (for arbitrary positive real or integer weights):
   - if $w_1 < w_2$ (forcing $p_1 < p_2$ for large $A$), the weight $\operatorname{wt}(v) = \sum_j \frac{(m_{2,j} - m_{1,j})_+}{2} w'_j$ must satisfy $\operatorname{wt}(v) > w_1$;
   - if $w_1 = w_2$, then whichever of $p_1, p_2$ is smaller, $\log v \le \frac{1}{2} \log F(p_{\max}) = w_1 A + O(w_1 10^{-5})$ while $\log p_{\min} = w_1 A + O(w_1 10^{-5})$, contradicting $v > \frac{8}{3} p_{\min}$. Hence **no two equal-weight quadratic rows can have the same mod-2 exponent parity vector**.

---

## 3. Theorem 2 — The Real-Weight $\lambda = 1/16$ and $\lambda = 1/32$ Boundary Theorem

**Theorem 2.** *Let $a_0, \dots, a_N$ ($a_0 > 1$, $H = \log a_N$) be an actual inclusive divisor-sum interval admitting **arbitrary positive real** balanced weights $w_{ti} \ge \lambda$ ($\sum_j m_{tij} w_{t+1,j} = e_{ti} w_{ti}$, $\sum_i e_{ti} w_{ti} = 1$, no integer-weight restriction).*
1. *(Close-Log Exclusion at $\lambda = 1/16$.) There exist absolute constants $A_0, K_0$ (explicitly $K_0 = 200$) such that no interval of length $\ge K_0$ admits positive real balanced weights $w_{ti} \ge 1/16$ satisfying $|(\log p_{ti})/w_{ti} - A| \le A^{-10}$ for a common $A \ge A_0$.*
2. *(Unrestricted $\lambda = 1/16$.) If $\lambda = 1/16$ (with **no** finite minimum-set assumption $\mathcal M$), then $N = O(\log(2 + H))$ with an absolute constant.*
3. *(Linear Residence at $\lambda = 1/32$ and General $\lambda > 0$.) If layer minima lie in a fixed finite set $\mathcal M \subset [\lambda, 1]$, then for every $\lambda \ge 1/32$, $N = O_{\mathcal M}(1 + H)$; and for every $\lambda > 0$,*
   $$N \ll_{\lambda, \mathcal M} (1 + H)^{\lceil 1/(16 \lambda) \rceil - 1}. \tag{5}$$

### Proof of Part 1 (Finite Automaton at $\lambda = 1/16$)
Suppose an interval of length $K_0 = 200$ admits real balanced weights $w_{ti} \ge 1/16$ with $|x_{ti} - A| \le A^{-10}$ for large $A$. Set $X := \exp(A/16 - A^{-5})$. On every interior date ($0 \le t \le K_0 - 2$), $a_t$ is an odd square (all $e_{ti} \ge 2$ even) with width $\ge 2$ (by the Power Test), and for large $A$:
- every prime satisfies $x_{ti}^{\rm log} := \log_X p_{ti} = \frac{w_{ti}(A + O(A^{-10}))}{A/16 - A^{-5}} = 16 w_{ti} + O(A^{-6}) > 1$ strictly (so $p_{ti} > X$);
- $\log_X a_t = \sum_i e_{ti} x_{ti}^{\rm log} = \frac{A + O(A^{-10})}{A/16 - A^{-5}} = 16 + O(A^{-6}) < H_{\max} := 16.001$;
- $\Omega(a_t) = \sum_i e_{ti} \le 16 \sum_i e_{ti} w_{ti} = 16$, so the sorted exponent shape $a = (e_1, \dots, e_r)$ belongs to the `58` even-exponent partitions with width $\ge 2$ and $\sum e_i \le 16$ (`37` shapes with $\sum e_i \le 14$, and `21` boundary shapes with $\sum e_i = 16$).

Each edge $(a, b, M)$ obeys the following exact necessary conditions for sufficiently large $A$:
1. **Single-prime packets and Power Test:** $\gcd(e_i, M_{i1}, \dots) = 1$, and any single-prime row ($U_{e_i}(p_i) = q^k$) has $k = 1$ (finitely many prime solutions to $U_e(p) = q^k$ for $e \le 14, 2 \le k \le 16$ by Siegel's theorem / `cp232 §13.1`).
2. **Length-9 ($e = 8$) exclusion into $\sum b_j \le 14$:** If $e_i = 8$ and $\sum b_j \le 14$, every factor of $U_8(p) = F(p) F(p^3)$ is $1 \pmod 3$, hence has target exponent $b_j \ge 4$. At most $\lfloor 14/4 \rfloor = 3$ such primes exist, so by coprimality of $F(p)$ and $F(p^3)$ and Nagell–Ljunggren (as in `cp232 §13.1`), either $F(p^3)$ is prime (giving $b_1 y_1 > 24 > H_{\max}$) or $F(p) = q_1$ is prime ($b_1 y_1 > 8 x_p$) and $F(p^3) = q_2^{m_2} q_3^{m_3}$ uses two primes with $b_2, b_3 \ge 4$. If $(b_1, b_2, b_3)$ is $(6,4,4)$ or $(4,6,4)$, the height exceeds $18 > H_{\max}$; if $(4,4,4)$, then $1 \le m_2, m_3 \le 4$ with $\gcd(m_2, m_3) = 1$ (since $F(p^3)$ is neither a square nor a cube by elementary Laurent expansion):
   - $(m_2, m_3) = (4, 3)$ forces $6 x_p = 4 y_2 + 3 y_3 + O(p^{-3}) \ge 7 - o(1) \implies x_p \ge 7/6 - o(1) \implies 8 x_p + 4 y_2 + 4 y_3 \ge 52/3 - o(1) > 17 > H_{\max}$;
   - $m_2 + m_3 = 6$ has no coprime pair in $[1, 4]^2$;
   - $(4, 1)$ gives $y_3 = 6 x_p - 4 y_2 + o(1) \ge 1 \implies 8 x_p + 4 y_2 + 4 y_3 = 32 x_p - 12 y_2 + o(1) \ge 14 x_p + 3 - o(1) \ge 17 > H_{\max}$;
   - $(3, 2)$ gives $8 x_p + 4 y_2 + 4 y_3 = 20 x_p - 2 y_2 + o(1) \ge 16 x_p + 4/3 - o(1) \ge 52/3 - o(1) > 17 > H_{\max}$ (and smaller $(m_2, m_3)$ give larger heights).
   Hence no shape with $e = 8$ can transition into any shape with $\sum b_j \le 14$.
3. **Exact boundary weights when $\sum e_i = 16$ or $\sum b_j = 16$:**
   - If $\sum e_i = 16$, then $1 = \sum e_i w_i \ge \frac{1}{16}\sum e_i = 1$ forces $w_i = 1/16$ for **every** $i$, hence $x_i^{\rm log} = 1 + O(A^{-6})$ for all $i$. Thus $\sum_j m_{ij} \le e_i$ (with equality if $\sum b_j = 16$), $\operatorname{upper}(b, M_i) \ge e_i - 10^{-3}$, every supplier has $p_i < 2 q_j$ (so `cp286` §1 gives $\le 1$ quadratic supplier per column and `cp243 POWERS` bounds $\binom{r+k}{r} \le e + 1$ for every $e, k$), and by (4) no two quadratic rows share a mod-2 parity vector.
   - If $\sum b_j = 16$, then $y_j^{\rm log} = 1 + O(A^{-6})$ for all $j$, which fixes the exact rational source coordinates $x_i^{\rm log} = (\sum_j m_{ij})/e_i + O(A^{-6}) \ge 1$. All three `cp288` column tests, composite cyclotomic factorization, and the Quadratic Square-Parity Lemma (4) (since $\log_X(8/3) \asymp A^{-1} \gg A^{-6}$) apply with these exact rational weights.
   - If $\sum e_i \le 14$ and $\sum b_j \le 14$, the `cp232 §13.2` linear height bounds (`H_max = 16.001`), `quadSquareRatio`, and composite cyclotomic factorization apply.
4. **2-step compatibility & modular/stitch pruning:** Compatible consecutive edges $(e_1, e_2)$ satisfy the `cp232 §13.2` 2-step height bounds (with `H_max = 16.001` and conservative tolerance $1/50$) when $\sum b_j \le 14$, and the exact 2-step transfer equality $\sum_j v_{ij} z_j = \sum_k m_{ik} + O(A^{-6})$ when $\sum b_j = 16$.

The standalone exact script [verify_real_lambda16.py](../../experiments/cp290/verify_real_lambda16.py) ([REAL_LAMBDA16_RECEIPT.json](../../experiments/cp290/REAL_LAMBDA16_RECEIPT.json)) enumerates all `11,334` canonical $S_a \times S_b$ orbits, shape-prunes to `8,226`, runs modular peeling `(3, 5, 7, 3, 5, 7)` to `2,569`, runs 2-step joint `(3, 5, 7)` stitching to `473`, runs post-stitch modular peeling `(4, 8, 9, 11, 13, 3, 5, 7, 11, 13, 3, 5, 7)` down to `3` edges (all with $\sum a_i, \sum b_j \le 14$), and empties to **`0`** in 1 final stitch round. The total number of active pruning rounds is `72` (trimming radius $\le 72$, or $\le 78$ even under double-charging stitch rounds), well within $K_0 = 200$.

### Proof of Parts 2 and 3
- **Part 2 ($\lambda = 1/16$, no $\mathcal M$):** Partition $[0, N]$ into greedy shortest connected prefixes $I_1, \dots, I_K$ plus a disconnected or empty remainder $I_{\rm rem}$, as in `cp288` §3. Reserve the last $R = C \lceil \log(2 + H) \rceil$ greedy connected pieces (and $I_{\rm rem}$). Every disconnected suffix piece (after deleting its last connecting step) and $I_{\rm rem}$ has a connected component of mass $s_\alpha \le 1/2$, hence normalized real weights $w / s_\alpha \ge 2 \cdot (1/16) = 1/8 > 1/16$; by `cp280` Theorem 1 part 1 (audited at `cp284`, requiring **no** finite $\mathcal M$), every such piece has $O(1)$ length, so the suffix costs $O(\log(2 + H))$. On the prefix $[0, T]$, `cp278` §§2–3 support propagation (requiring at most $17$ reserved pieces) + weak contraction with $C$ large enough that $\rho_{1/16}^R H \le H^{-10}$ (and Euler drift $O(N e^{-c H}) = o(H^{-10})$ by uniform `cp238`) yields $|x_{ti} - A| \le A^{-10}$ with $A \gg H$. By Part 1, $T < K_0 = 200$ for large $H$, giving $N = O(\log(2 + H))$ with an absolute constant.
- **Part 3 ($\lambda = 1/32$ and general $\lambda > 0$):** At $\lambda = 1/32$, reserve $R = C \lceil \log(2 + H) \rceil$ greedy connected pieces + $I_{\rm rem}$. Every disconnected suffix piece has a sub-half component of normalized floor $\ge 2(1/32) = 1/16$, hence length $O(\log(2 + H))$ by Part 2 (using no $\mathcal M$!); total suffix length is $O(\log^2(2 + H))$. On the prefix $[0, T]$, $|x_{ti} - A| \le A^{-10}$ with $A \gg H$. Every disconnected prefix piece has a component $C_\alpha$ of mass $s_\alpha \in [1/16, 1/2]$ (since $C_\alpha$ has at least one even exponent $\ge 2$ of weight $\ge 1/32$, $s_\alpha \ge 1/16$!). Its normalized real weights satisfy $w' = w / s_\alpha \ge 1/16$ and its normalized coordinates $x' = s_\alpha x$ satisfy $|x'_{ti} - A'| \le s_\alpha A^{-10} \le (A')^{-10}$ with $A' = s_\alpha A \ge A/16 \gg H$. By Part 1, every disconnected prefix piece has length $< K_0 = 200$, so every greedy piece on $[0, T]$ has length $\le K_0$. By `cp278` Theorem 1 (using $\mathcal M$), there are $O_{\mathcal M}(1 + H)$ greedy pieces on $[0, T]$, giving $N = O_{\mathcal M}(1 + H) + O(\log^2(2 + H)) = O_{\mathcal M}(1 + H)$.
- **General $\lambda > 0$:** Repeat `cp280` Theorem 1 part 2's group-refinement recursion, stopping a branch whenever some group has mass $s \le 16 \lambda$ (including equality $s = 16 \lambda$!). Set $k := \lceil 1/(16 \lambda) \rceil - 1$, so $\frac{1}{k + 1} \le 16 \lambda < \frac{1}{k}$. At depth $k - 1$ (a partition into $k$ parallel groups all of mass $> 16 \lambda$), reserve $R = C_\lambda \lceil \log(2 + H) \rceil$ simultaneous-connection pieces of `cp278` Theorem 1 plus the disconnected remainder. Whenever any piece disconnects after deleting its last step, at least one group $g$ splits, producing $\ge k + 1$ parallel groups whose masses sum to $1$; by the pigeonhole principle, the minimum resulting group has mass $\le 1/(k + 1) \le 16 \lambda$, and because all $k$ pre-split groups had mass $> 16 \lambda$, this small group must be a newly split sub-component $C_\alpha \subset g$! On the suffix, $C_\alpha$ has normalized floor $\ge 1/16$, hence length $O(\log(2 + H))$ by Part 2 (total suffix cost $O_\lambda(\log^2(2 + H))$). On the prefix $[0, T]$, each group $g$ satisfies $|x_{ti}^{(g)} - A_g| \le A_g^{-10}$ with $A_g \gg_\lambda H_g \to \infty$ (uniformly by `cp238` as in `cp278` §3), so $C_\alpha \subset g$ (having mass $s_\alpha \ge 2\lambda$) inherits $|x'_{ti} - A'| \le (A')^{-10}$ with $A' = (s_\alpha/s_g) A_g \gg_\lambda H_g$ and normalized floor $\ge 1/16$, giving length $< K_0 = 200$ by Part 1. By `cp278` Theorem 1, there are $O_{\lambda, \mathcal M}(1 + H)$ prefix pieces, so depth $k - 1$ costs $O_{\lambda, \mathcal M}(1 + H)$ per interval, and the $k - 1$ preceding levels each multiply by at most $O_{\lambda, \mathcal M}(1 + H)$, proving (5). $\blacksquare$

---

## 4. Theorem 3 — Integer-Slot Exclusion at $s = 18, 20$ and Linear Residence through $s = 43$

**Theorem 3.** *For positive integer balanced weights of constant total $s$ on an actual inclusive divisor-sum interval $a_0, \dots, a_N$ ($a_0 > 1$, $H = \log a_N$):*
1. *For $s \in \{16, 18, 20\}$, there exist absolute constants $A_0, K_0$ such that no interval of length $\ge K_0$ satisfies $|x_{ti} - A| \le 10^{-5}$ for a common $A \ge A_0$. (For odd $s \in \{17, 19, 21\}$, no two consecutive large-prime odd-square layers exist.)*
2. *Consequently, with absolute implied constants:*
   $$N = O(\log(2 + H)) \quad (16 \le s \le 21), \qquad N = O(1 + H) \quad (22 \le s \le 43). \tag{6}$$

### Proof
**Part 1:** The standalone column-based exact $S_A \times S_B$ canonical-orbit script [verify_integer_s18_s20.py](../../experiments/cp290/verify_integer_s18_s20.py) ([INTEGER_S18_S20_RECEIPT.json](../../experiments/cp290/INTEGER_S18_S20_RECEIPT.json)) enforces the `cp288` §2 filters (Power Test, composite-length order test, Column Tests 1–3) together with the two §2 weak-closeness filters (Composite Cyclotomic Factorization and the Quadratic Square-Parity Lemma (4)), followed by modular peeling `(3, 5, 3, 7, 5, 3, 4, 8, 9, 11, 13, 3, 5, 7)` and 2-step joint modular stitching on `[3, 5, 7, 8, 9, 11, 13]`:
- $S = 16$: `90` shapes, canonical orbit stages `[1909, 783, 566, 505]` (exact row-vs-column orbit set equality verified!), `FINAL = 0` in `14` active pruning rounds (`5.3s`);
- $S = 18$: `142` shapes, canonical orbit stages `[7986, 3865, 2394, 2061]` (exact row-vs-column orbit set equality verified!), `FINAL = 0` in `38` active pruning rounds (`37.9s`, without needing joint stitching);
- $S = 20$: `240` shapes, canonical orbit stages `[46201, 25213, 20134, 19470]`, peeling to `71` canonical orbits followed by 2-step joint stitching `[[71, 241], [33, 120], [8, 10], [0, 0]]`, `FINAL = 0` in `57` active pruning rounds (`95.9s`).

Every active round trims at most 1 edge per end (so $K_0 = 200$ amply suffices for all $s \le 20$).

**Part 2:** Identical to [cp288 §3](../cp288/INTEGER_SLOTS.md) (audited at `cp289`):
- For $16 \le s \le 21$: reserve $O(\log(2+H))$ greedy connected pieces + remainder. Every disconnected suffix piece has a component of total $\le \lfloor 21/2 \rfloor = 10 < 16$, costing $O(1)$ by `cp280`, so the suffix costs $O(\log(2+H))$; the prefix satisfies $|x_{ti} - A| \le 10^{-5}$ for large $H$, hence has length $< K_0 = O(1)$ by Part 1. Thus $N = O(\log(2+H))$.
- For $22 \le s \le 43$: every disconnected suffix piece has a component of total $\le \lfloor 43/2 \rfloor = 21$, costing $O(\log(2+H))$ by the preceding case, so the suffix costs $O(\log^2(2+H))$. On the prefix $[0, T]$, every disconnected piece has a sub-half component of total $\le 21$ inheriting $|x_{ti} - A| \le 10^{-5}$ in original integer units, hence length $< K_0 = O(1)$ by Part 1 (for $16 \le s_G \le 21$) or `cp280` (for $s_G \le 15$). By `cp278` Theorem 1 (finite palette $\{j/s : 1 \le j \le s\}$), there are $O(1 + H)$ greedy pieces on $[0, T]$, giving $N = O(1 + H)$. $\blacksquare$

---

## 5. Honest Limitations and Reproduction Record

- **Open problems:** Fixed-seed unconditional exponential growth $\liminf L_T / T > 0$ and full Erdős #410 remain open. Theorem 2 still requires a uniform weight floor $\lambda \ge 1/32$ (and finite $\mathcal M$ for linear residence at $1/32$, though **not** at $1/16$); Theorem 3 still requires bounded integer total $s \le 43$; Theorem 1's ultra-tight prefix costs $O(1 + H)$ reserved connections and does not by itself eliminate $O(1 + H)$ suffix losses when $\lfloor s/2 \rfloor \ge 22$.
- **Computational dependencies:** Theorem 1 is a pure paper theorem (its script demonstrates its strength on bare $S = 16, 18, 20$ and default $S = 22$ and checks small symbolic instances). Theorem 2 and Theorem 3 depend on the exact finite computations below; independent reimplementation and paper audit are pending.
- **Environment:** Windows PowerShell 5.1, working directory `<checkout-root>`, pinned `.\computation\.venv\Scripts\python.exe` (CPython `3.12.13`, `sympy 1.14.0`).

```powershell
.\computation\.venv\Scripts\python.exe -u -I -B research\experiments\cp290\verify_ultra_tight.py
.\computation\.venv\Scripts\python.exe -u -I -B research\experiments\cp290\verify_real_lambda16.py
.\computation\.venv\Scripts\python.exe -u -I -B research\experiments\cp290\verify_integer_s18_s20.py
```

SHA-256 inventory (lowercase) of scripts and receipts (`research/experiments/cp290/`):
- `f7bbd5c5582cb536080e5d28e66e9b266966b4fe6f731a297c7dcb1fc37871b0` — `verify_ultra_tight.py`
- `bba6e0db9d2411dd040fd700c079c761633b979814551e2604d49c1aac0ec5f5` — `ULTRA_TIGHT_RECEIPT.json`
- `192147970cc70c0069ca61bbf2316aa8c9a450bc268c089e0075b8b1c7783c6c` — `verify_real_lambda16.py`
- `5d51421ecaede97c863f50dbb0b09d307ef642aa7aeda1e3ca410cfebabe271e` — `REAL_LAMBDA16_RECEIPT.json`
- `dc752fbc6685f9c9b4b04c01d8b311d52f2276b45c282f0188bfa2a2521f7d57` — `verify_integer_s18_s20.py`
- `183d953e387273e204928f4d0eac0f28685a9f184df53ac22aa2e391034c8ed7` — `INTEGER_S18_S20_RECEIPT.json`
